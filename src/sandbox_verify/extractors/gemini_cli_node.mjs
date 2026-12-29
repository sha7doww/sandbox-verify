#!/usr/bin/env node
/**
 * Real compiled upstream `gemini-cli` policy runner.
 *
 * Loads and executes the UNMODIFIED compiled JavaScript emitted by `tsc` under
 * `targets/.build/gemini-cli/`:
 *   - `sandbox/macos/seatbeltArgsBuilder.js` -> `buildSeatbeltProfile`
 *   - `sandbox/linux/bwrapArgsBuilder.js`    -> `buildBwrapArgs`
 *
 * Uses Node's `module.registerHooks` solely to provide link-time stubs for
 * unrelated, uncalled npm packages (e.g. `shell-quote`, `web-tree-sitter`,
 * `mnemonist`) and sparse-excluded non-sandbox modules that are transitively
 * imported by `services/sandboxManager.js` and `utils/shell-utils.js`.
 * Every file present in `targets/.build/gemini-cli/` is loaded and executed
 * verbatim from disk without patching.
 *
 * NEVER invokes `/usr/bin/sandbox-exec` or `bwrap`.
 */

import fs from 'node:fs';
import { registerHooks } from 'node:module';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import util from 'node:util';

const STUB_SCHEME = 'sandbox-verify-stub:';

const NPM_STUB_SOURCES = new Map([
  [
    'shell-quote',
    `
const fail = (name) => () => {
  throw new Error('Unexpected runtime call to stubbed dependency shell-quote.' + name);
};
export const quote = fail('quote');
export const parse = fail('parse');
export default { quote, parse };
`,
  ],
  [
    'web-tree-sitter',
    `
export class Language {}
export class Parser {}
export class Query {}
export default { Language, Parser, Query };
`,
  ],
  [
    'mnemonist',
    `
export class LRUCache {
  constructor() {}
  has() { return false; }
  get() { return undefined; }
  set() { return this; }
}
export default { LRUCache };
`,
  ],
  [
    'isbinaryfile',
    `
export async function isBinaryFile() {
  throw new Error('Unexpected runtime call to stubbed dependency isbinaryfile.isBinaryFile');
}
export default { isBinaryFile };
`,
  ],
  [
    'mime/lite',
    `
export default {
  getType() {
    throw new Error('Unexpected runtime call to stubbed dependency mime/lite.getType');
  },
};
`,
  ],
  [
    'strip-ansi',
    `
export default function stripAnsi(input) {
  return String(input);
}
`,
  ],
  [
    '@xterm/headless',
    `
export class Terminal {}
export default { Terminal };
`,
  ],
  [
    '@iarna/toml',
    `
export default {
  parse() {
    throw new Error('Unexpected runtime call to stubbed dependency @iarna/toml.parse');
  },
  stringify() {
    throw new Error('Unexpected runtime call to stubbed dependency @iarna/toml.stringify');
  },
};
`,
  ],
  [
    'zod',
    `
const zProxy = new Proxy(
  function () { return zProxy; },
  {
    get(_target, prop) {
      if (prop === 'then') return undefined;
      return zProxy;
    },
  },
);
export const z = zProxy;
export default { z };
`,
  ],
]);

const MISSING_FILE_STUB_SOURCES = new Map([
  ['tool-error.js', 'export const ToolErrorType = Object.freeze({}); export default { ToolErrorType };'],
  ['storage.js', 'export class Storage {} export default { Storage };'],
  [
    'memoryTool.js',
    "export function getCurrentGeminiMdFilename() { return 'GEMINI.md'; } export default { getCurrentGeminiMdFilename };",
  ],
]);

function readPayload() {
  const args = process.argv.slice(2);
  let inputPath = null;
  for (let i = 0; i < args.length; i += 1) {
    if (args[i] === '--input' && i + 1 < args.length) {
      inputPath = args[i + 1];
      i += 1;
    } else if (args[i] === '--help' || args[i] === '-h') {
      process.stdout.write(
        'Usage: node gemini_cli_node.mjs [--input <payload.json>]\n'
      );
      process.exit(0);
    }
  }
  const raw = inputPath ? fs.readFileSync(inputPath, 'utf8') : fs.readFileSync(0, 'utf8');
  return JSON.parse(raw);
}

function isWithinDirectory(candidatePath, rootPath) {
  const rel = path.relative(rootPath, candidatePath);
  return rel !== '' && !rel.startsWith('..') && !path.isAbsolute(rel);
}

function installEsmHooks(buildRoot) {
  const resolvedBuildRoot = fs.realpathSync(buildRoot);
  const stubbedImports = new Set();

  registerHooks({
    resolve(specifier, context, nextResolve) {
      if (specifier.startsWith(STUB_SCHEME)) {
        return { url: specifier, shortCircuit: true };
      }
      if (specifier.startsWith('node:')) {
        return nextResolve(specifier, context);
      }

      // First try standard Node resolution (loads all real compiled files verbatim).
      try {
        return nextResolve(specifier, context);
      } catch (err) {
        const code = err && typeof err === 'object' ? err.code : undefined;
        if (
          code !== 'ERR_MODULE_NOT_FOUND' &&
          code !== 'ERR_PACKAGE_PATH_NOT_EXPORTED' &&
          code !== 'MODULE_NOT_FOUND'
        ) {
          throw err;
        }
      }

      // Bare npm specifier not installed in `targets/.build/gemini-cli`.
      if (
        !specifier.startsWith('.') &&
        !specifier.startsWith('/') &&
        !specifier.startsWith('file:')
      ) {
        if (NPM_STUB_SOURCES.has(specifier)) {
          stubbedImports.add(`npm:${specifier}`);
          return {
            url: `${STUB_SCHEME}npm/${encodeURIComponent(specifier)}`,
            shortCircuit: true,
          };
        }
        throw new Error(`Unrecognized missing bare module specifier: ${specifier}`);
      }

      // Sparse-excluded relative module imported from inside `buildRoot`.
      if (context.parentURL && context.parentURL.startsWith('file:')) {
        const parentDir = path.dirname(fileURLToPath(context.parentURL));
        const resolvedCandidate = path.resolve(parentDir, specifier);
        const parentReal = fs.existsSync(parentDir) ? fs.realpathSync(parentDir) : parentDir;
        if (
          (parentReal === resolvedBuildRoot || isWithinDirectory(parentReal, resolvedBuildRoot)) &&
          !fs.existsSync(resolvedCandidate)
        ) {
          const baseName = path.basename(resolvedCandidate);
          stubbedImports.add(`missing:${baseName}`);
          return {
            url: `${STUB_SCHEME}missing/${encodeURIComponent(baseName)}`,
            shortCircuit: true,
          };
        }
      }

      throw new Error(
        `Failed to resolve module ${specifier} from ${context.parentURL ?? '<entry>'}`
      );
    },

    load(url, context, nextLoad) {
      if (!url.startsWith(STUB_SCHEME)) {
        return nextLoad(url, context);
      }
      const rest = url.slice(STUB_SCHEME.length);
      if (rest.startsWith('npm/')) {
        const pkgName = decodeURIComponent(rest.slice('npm/'.length));
        const source = NPM_STUB_SOURCES.get(pkgName);
        if (!source) {
          throw new Error(`No stub source registered for npm package: ${pkgName}`);
        }
        return { format: 'module', shortCircuit: true, source };
      }
      if (rest.startsWith('missing/')) {
        const baseName = decodeURIComponent(rest.slice('missing/'.length));
        const source =
          MISSING_FILE_STUB_SOURCES.get(baseName) ?? 'export default {};';
        return { format: 'module', shortCircuit: true, source };
      }
      throw new Error(`Invalid stub URL: ${url}`);
    },
  });

  return stubbedImports;
}

async function main() {
  const payload = readPayload();
  if (!payload || typeof payload !== 'object') {
    throw new Error('Expected JSON object payload');
  }
  const { buildRoot, backend } = payload;
  if (!buildRoot || typeof buildRoot !== 'string') {
    throw new Error('Missing required string field: buildRoot');
  }
  if (backend !== 'sbpl' && backend !== 'bwrap') {
    throw new Error(`Unsupported backend: ${String(backend)} (expected "sbpl" or "bwrap")`);
  }

  // Capture upstream debugLogger console output so stdout remains strict JSON.
  const diagnostics = [];
  const captureConsole = (level) => (...args) => {
    const line = util.format(...args);
    diagnostics.push(`[${level}] ${line}`);
    process.stderr.write(`[gemini-cli:${level}] ${line}\n`);
  };
  console.log = captureConsole('log');
  console.info = captureConsole('info');
  console.debug = captureConsole('debug');
  console.warn = captureConsole('warn');

  const stubbedImports = installEsmHooks(buildRoot);

  if (backend === 'sbpl') {
    const entryPath = path.join(
      buildRoot,
      'sandbox',
      'macos',
      'seatbeltArgsBuilder.js'
    );
    if (!fs.existsSync(entryPath)) {
      throw new Error(`Compiled seatbeltArgsBuilder.js not found: ${entryPath}`);
    }

    if (typeof payload.tmpdir === 'string' && payload.tmpdir.length > 0) {
      process.env.TMPDIR = payload.tmpdir;
      delete process.env.TMP;
      delete process.env.TEMP;
    }

    if (typeof payload.nodeRootPath === 'string' && payload.nodeRootPath.length > 0) {
      process.execPath = path.join(payload.nodeRootPath, 'bin', 'node');
    }

    if (payload.includeHostEnvPaths) {
      if (typeof payload.envPath === 'string') {
        process.env.PATH = payload.envPath;
      }
    } else {
      delete process.env.PATH;
    }

    const mod = await import(pathToFileURL(entryPath).href);
    const profile = mod.buildSeatbeltProfile({
      resolvedPaths: payload.resolvedPaths,
      networkAccess: Boolean(payload.networkAccess),
      workspaceWrite: Boolean(payload.workspaceWrite),
    });

    process.stdout.write(
      JSON.stringify({
        target: 'gemini-cli',
        backend: 'sbpl',
        compilerExecutionMode: 'real_upstream_node',
        entrypoint: 'sandbox/macos/seatbeltArgsBuilder.js',
        nodeVersion: process.version,
        stubbedImports: Array.from(stubbedImports).sort(),
        diagnostics,
        profile,
      }) + '\n'
    );
    return;
  }

  // backend === 'bwrap'
  const entryPath = path.join(
    buildRoot,
    'sandbox',
    'linux',
    'bwrapArgsBuilder.js'
  );
  if (!fs.existsSync(entryPath)) {
    throw new Error(`Compiled bwrapArgsBuilder.js not found: ${entryPath}`);
  }

  const mod = await import(pathToFileURL(entryPath).href);
  const bwrapArgs = await mod.buildBwrapArgs({
    resolvedPaths: payload.resolvedPaths,
    workspaceWrite: Boolean(payload.workspaceWrite),
    networkAccess: Boolean(payload.networkAccess),
    maskFilePath: payload.maskFilePath ?? '/tmp/gemini-cli-mask',
    isReadOnlyCommand: Boolean(payload.isReadOnlyCommand),
  });

  process.stdout.write(
    JSON.stringify({
      target: 'gemini-cli',
      backend: 'bwrap',
      compilerExecutionMode: 'real_upstream_node',
      entrypoint: 'sandbox/linux/bwrapArgsBuilder.js',
      nodeVersion: process.version,
      stubbedImports: Array.from(stubbedImports).sort(),
      diagnostics,
      bwrapArgs,
    }) + '\n'
  );
}

main().catch((err) => {
  process.stderr.write(`${err && err.stack ? err.stack : String(err)}\n`);
  process.exit(1);
});
