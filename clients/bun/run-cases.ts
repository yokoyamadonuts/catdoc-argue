// usage: bun clients/bun/run-cases.ts <exe> <casesdir>
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";

const [exe, casesDir] = process.argv.slice(2);
if (!exe || !casesDir) {
  console.error("usage: run-cases.ts <exe> <casesdir>");
  process.exit(2);
}

const names = readdirSync(casesDir, { withFileTypes: true })
  .filter((d) =>
    d.isDirectory() && existsSync(join(casesDir, d.name, "input.json"))
  )
  .map((d) => d.name)
  .sort();

let passed = 0;
for (const n of names) {
  // raw bytes (a Buffer, not a decoded string): cases/invalid-utf8 holds a 0xFF byte
  const input = readFileSync(join(casesDir, n, "input.json"));
  const expected = readFileSync(join(casesDir, n, "expected.json"), "utf8");
  const r = Bun.spawnSync([exe], { stdin: input });
  const actual = r.stdout.toString("utf8");
  if (r.exitCode === 0 && actual === expected) passed++;
  else {console.error(
      `FAIL ${n} (exit ${r.exitCode})\n  expected: ${expected}\n  actual:   ${actual}\n  stderr:   ${r.stderr.toString()}`,
    );}
}
console.log(`bun: ${passed}/${names.length} passed`);
process.exit(passed === names.length && names.length > 0 ? 0 : 1);
