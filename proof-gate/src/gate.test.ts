import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { verifyStaticAnalysisBundle } from "./ci-verify.ts";
import {
  parseBugSuiteReport,
  parseCompletenessReport,
  parsePipelineReport,
  parseTableArtifact,
} from "./lib/ids.ts";

function makeValidFixtures() {
  const tables = parseTableArtifact({
    schema: "fistful.tables.v1",
    summary: { total_tables: 2, total_rows: 3 },
    tables: [
      { domain: "kb", width: 32, entries: [{ smt_verified: true }, { smt_verified: true }] },
      { domain: "ucr", width: 32, entries: [{ smt_verified: true }] },
    ],
  });
  const report = parsePipelineReport({
    baseline: { total_checks: 38, alarms: 32 },
    deployed: { total_checks: 38, safe: 38, alarms: 0 },
    eliminated_false_positives: 32,
    funnel: { verified_entries: 3, failed_verifications: 0 },
    library_summary: { total_tables: 2, total_rows: 3 },
  });
  const bugs = parseBugSuiteReport({
    schema: "fistful.bug_suite.v1",
    suite: "true_bugs.c",
    total_checks: 7,
    baseline_alarms: 6,
    deployed_alarms: 6,
    zero_false_negatives: true,
  });
  const completeness = parseCompletenessReport({
    schema: "fistful.completeness.v1",
    width: 3,
    entries_checked: 32,
    errors: [],
    verified: true,
  });
  return { tables, report, bugs, completeness };
}

describe("@gdp-ts/core static analysis release proof gate", () => {
  it("mints all four proofs and emits a verified release certificate for valid evidence", () => {
    const { tables, report, bugs, completeness } = makeValidFixtures();
    const cert = verifyStaticAnalysisBundle(tables, report, bugs, completeness);
    assert.equal(cert.schema, "fistful.gdp-release-certificate.v1");
    assert.deepEqual(cert.proofs, {
      smtSoundness: "SmtSoundnessVerified",
      completeness: "CompletenessVerified",
      falsePositiveFree: "ZeroFalsePositives",
      zeroFalseNegatives: "ZeroFalseNegatives",
    });
    assert.equal(cert.summary.falsePositivesEliminated, 32);
    assert.equal(cert.summary.realBugsCaught, 6);
  });

  it("rejects tables containing an unverified SMT row", () => {
    const { report, bugs, completeness } = makeValidFixtures();
    const badTables = parseTableArtifact({
      schema: "fistful.tables.v1",
      summary: { total_tables: 1, total_rows: 2 },
      tables: [
        { domain: "kb", width: 32, entries: [{ smt_verified: true }, { smt_verified: false }] },
      ],
    });
    assert.throws(
      () => verifyStaticAnalysisBundle(badTables, report, bugs, completeness),
      /SmtSoundnessVerified/,
    );
  });

  it("rejects completeness reports with counterexamples", () => {
    const { tables, report, bugs } = makeValidFixtures();
    const badComp = parseCompletenessReport({
      schema: "fistful.completeness.v1",
      width: 3,
      entries_checked: 32,
      errors: ["UNSOUND backward completeness claim"],
      verified: false,
    });
    assert.throws(
      () => verifyStaticAnalysisBundle(tables, report, bugs, badComp),
      /CompletenessVerified/,
    );
  });

  it("rejects pipeline reports with remaining false positives or mismatched table counts", () => {
    const { tables, bugs, completeness } = makeValidFixtures();
    const badReport = parsePipelineReport({
      baseline: { total_checks: 38, alarms: 32 },
      deployed: { total_checks: 38, safe: 37, alarms: 1 },
      eliminated_false_positives: 31,
      funnel: { verified_entries: 3, failed_verifications: 0 },
      library_summary: { total_tables: 2, total_rows: 3 },
    });
    assert.throws(
      () => verifyStaticAnalysisBundle(tables, badReport, bugs, completeness),
      /ZeroFalsePositives/,
    );
  });

  it("rejects bug suite reports with any false negative (missed real vulnerability)", () => {
    const { tables, report, completeness } = makeValidFixtures();
    const unsoundBugs = parseBugSuiteReport({
      schema: "fistful.bug_suite.v1",
      suite: "true_bugs.c",
      total_checks: 7,
      baseline_alarms: 6,
      deployed_alarms: 5,
      zero_false_negatives: false,
    });
    assert.throws(
      () => verifyStaticAnalysisBundle(tables, report, unsoundBugs, completeness),
      /ZeroFalseNegatives/,
    );
  });
});
