/**
 * Live CI proof-carrying static analysis verification runner.
 *
 * Reads artifacts produced by `fistful demo --out <dir>` and
 * `fistful verify-completeness --json <dir>/completeness.json`, binds each
 * artifact to an opaque compile-time name via `@gdp-ts/core`'s `name()`, runs
 * all four trusted provers, and emits `<dir>/gdp-release-certificate.json`.
 */

import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { name } from "@gdp-ts/core";
import { emitVerifiedReleaseCertificate } from "./gate/release-certificate.ts";
import {
  type BugSuiteReport,
  type CompletenessReport,
  type PipelineReport,
  type ReleaseCertificate,
  type TableArtifact,
  parseBugSuiteReport,
  parseCompletenessReport,
  parseJsonUnknown,
  parsePipelineReport,
  parseTableArtifact,
} from "./lib/ids.ts";
import { proveCompletenessVerified } from "./proofs/completeness.ts";
import { proveFalsePositiveFree } from "./proofs/false-positive-free.ts";
import { proveSmtSoundness } from "./proofs/smt-soundness.ts";
import { proveZeroFalseNegatives } from "./proofs/zero-false-negatives.ts";

export function verifyStaticAnalysisBundle(
  rawTables: TableArtifact,
  rawReport: PipelineReport,
  rawBugs: BugSuiteReport,
  rawCompleteness: CompletenessReport,
): ReleaseCertificate {
  return name(rawTables, rawReport, rawBugs, (tables, report, bugs) =>
    name(rawCompleteness, (completeness) => {
      const smtSoundness = proveSmtSoundness(tables);
      if (!smtSoundness) {
        throw new Error("PROOF FAILED: SmtSoundnessVerified — tables contain unverified or inconsistent rows");
      }
      const completenessProof = proveCompletenessVerified(completeness);
      if (!completenessProof) {
        throw new Error("PROOF FAILED: CompletenessVerified — completeness verification failed or incomplete");
      }
      const falsePositiveFree = proveFalsePositiveFree(tables, report);
      if (!falsePositiveFree) {
        throw new Error("PROOF FAILED: ZeroFalsePositives — alarms remain or report does not match tables");
      }
      const zeroFalseNegatives = proveZeroFalseNegatives(tables, bugs);
      if (!zeroFalseNegatives) {
        throw new Error("PROOF FAILED: ZeroFalseNegatives — soundness regression on true_bugs.c");
      }
      return emitVerifiedReleaseCertificate(tables, report, bugs, completeness, {
        smtSoundness,
        completeness: completenessProof,
        falsePositiveFree,
        zeroFalseNegatives,
      });
    }),
  );
}

function loadJson(dir: string, filename: string): unknown {
  const fullPath = resolve(dir, filename);
  return parseJsonUnknown(readFileSync(fullPath, "utf8"));
}

const isMain = process.argv[1]?.endsWith("ci-verify.ts") ?? false;
if (isMain) {
  const outDir = process.argv[2] ?? "../out";
  const tables = parseTableArtifact(loadJson(outDir, "tables.json"));
  const report = parsePipelineReport(loadJson(outDir, "report.json"));
  const bugs = parseBugSuiteReport(loadJson(outDir, "bug_suite.json"));
  const completeness = parseCompletenessReport(loadJson(outDir, "completeness.json"));

  const cert = verifyStaticAnalysisBundle(tables, report, bugs, completeness);
  const certPath = resolve(outDir, "gdp-release-certificate.json");
  writeFileSync(certPath, `${JSON.stringify(cert, null, 2)}\n`, "utf8");

  console.log("PASS [@gdp-ts/core CI Proof Gate]");
  console.log(`  Proofs minted   : ${Object.values(cert.proofs).join(", ")}`);
  console.log(`  Tables / rows   : ${cert.summary.tables} tables, ${cert.summary.rows} SMT-verified rows`);
  console.log(`  Completeness    : ${cert.summary.completenessEntries} entries verified at width ${cert.summary.completenessWidth}`);
  console.log(`  Safe checks     : ${cert.summary.safeChecksProven} proven safe (${cert.summary.falsePositivesEliminated} false positives eliminated)`);
  console.log(`  Soundness check : ${cert.summary.realBugsCaught} real vulnerabilities caught (0 false negatives)`);
  console.log(`  Certificate     : ${certPath}`);
}
