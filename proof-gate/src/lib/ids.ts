/**
 * Branded static-analysis artifact types and strict runtime schema parsers.
 *
 * Per the gdp-ts recipe: brand each artifact kind here so a TableArtifact can
 * never be confused with a PipelineReport, BugSuiteReport, or CompletenessReport.
 */

declare const TABLE_BRAND: unique symbol;
declare const REPORT_BRAND: unique symbol;
declare const BUG_SUITE_BRAND: unique symbol;
declare const COMPLETENESS_BRAND: unique symbol;

export interface TableEntryRecord {
  readonly smt_verified: boolean;
}

export interface TableRecord {
  readonly domain: string;
  readonly width: number;
  readonly entries: readonly TableEntryRecord[];
}

export interface TableArtifact {
  readonly [TABLE_BRAND]: "TableArtifact";
  readonly schema: "fistful.tables.v1";
  readonly totalTables: number;
  readonly totalRows: number;
  readonly tables: readonly TableRecord[];
}

export interface PipelineReport {
  readonly [REPORT_BRAND]: "PipelineReport";
  readonly baselineChecks: number;
  readonly baselineAlarms: number;
  readonly deployedChecks: number;
  readonly deployedSafe: number;
  readonly deployedAlarms: number;
  readonly eliminatedFalsePositives: number;
  readonly verifiedEntries: number;
  readonly failedVerifications: number;
  readonly libraryTables: number;
  readonly libraryRows: number;
}

export interface BugSuiteReport {
  readonly [BUG_SUITE_BRAND]: "BugSuiteReport";
  readonly schema: "fistful.bug_suite.v1";
  readonly suite: string;
  readonly totalChecks: number;
  readonly baselineAlarms: number;
  readonly deployedAlarms: number;
  readonly zeroFalseNegatives: boolean;
}

export interface CompletenessReport {
  readonly [COMPLETENESS_BRAND]: "CompletenessReport";
  readonly schema: "fistful.completeness.v1";
  readonly width: number;
  readonly entriesChecked: number;
  readonly errors: readonly string[];
  readonly verified: boolean;
}

export interface ReleaseCertificate {
  readonly schema: "fistful.gdp-release-certificate.v1";
  readonly generatedAt: string;
  readonly proofs: {
    readonly smtSoundness: "SmtSoundnessVerified";
    readonly completeness: "CompletenessVerified";
    readonly falsePositiveFree: "ZeroFalsePositives";
    readonly zeroFalseNegatives: "ZeroFalseNegatives";
  };
  readonly summary: {
    readonly tables: number;
    readonly rows: number;
    readonly completenessWidth: number;
    readonly completenessEntries: number;
    readonly safeChecksProven: number;
    readonly falsePositivesEliminated: number;
    readonly realBugsCaught: number;
  };
}

function asRecord(v: unknown, label: string): Record<string, unknown> {
  if (typeof v !== "object" || v === null || Array.isArray(v)) {
    throw new Error(`Expected object for ${label}`);
  }
  return v as Record<string, unknown>;
}

function asNumber(v: unknown, label: string): number {
  if (typeof v !== "number" || !Number.isFinite(v)) {
    throw new Error(`Expected finite number for ${label}`);
  }
  return v;
}

function asBoolean(v: unknown, label: string): boolean {
  if (typeof v !== "boolean") {
    throw new Error(`Expected boolean for ${label}`);
  }
  return v;
}

function asString(v: unknown, label: string): string {
  if (typeof v !== "string") {
    throw new Error(`Expected string for ${label}`);
  }
  return v;
}

export function parseTableArtifact(raw: unknown): TableArtifact {
  const obj = asRecord(raw, "tables.json");
  const schema = asString(obj["schema"], "tables.schema");
  if (schema !== "fistful.tables.v1") {
    throw new Error(`Unsupported tables schema: ${schema}`);
  }
  const summary = asRecord(obj["summary"], "tables.summary");
  const rawTables = obj["tables"];
  if (!Array.isArray(rawTables)) {
    throw new Error("Expected array for tables.tables");
  }
  const tables: TableRecord[] = rawTables.map((t, idx) => {
    const tr = asRecord(t, `tables[${idx}]`);
    const rawEntries = tr["entries"];
    if (!Array.isArray(rawEntries)) {
      throw new Error(`Expected array for tables[${idx}].entries`);
    }
    const entries: TableEntryRecord[] = rawEntries.map((e, j) => {
      const er = asRecord(e, `tables[${idx}].entries[${j}]`);
      return { smt_verified: asBoolean(er["smt_verified"], `tables[${idx}].entries[${j}].smt_verified`) };
    });
    return {
      domain: asString(tr["domain"], `tables[${idx}].domain`),
      width: asNumber(tr["width"], `tables[${idx}].width`),
      entries,
    };
  });

  return {
    schema: "fistful.tables.v1",
    totalTables: asNumber(summary["total_tables"], "tables.summary.total_tables"),
    totalRows: asNumber(summary["total_rows"], "tables.summary.total_rows"),
    tables,
  } as unknown as TableArtifact;
}

export function parsePipelineReport(raw: unknown): PipelineReport {
  const obj = asRecord(raw, "report.json");
  const baseline = asRecord(obj["baseline"], "report.baseline");
  const deployed = asRecord(obj["deployed"], "report.deployed");
  const funnel = asRecord(obj["funnel"], "report.funnel");
  const libSum = asRecord(obj["library_summary"], "report.library_summary");

  return {
    baselineChecks: asNumber(baseline["total_checks"], "baseline.total_checks"),
    baselineAlarms: asNumber(baseline["alarms"], "baseline.alarms"),
    deployedChecks: asNumber(deployed["total_checks"], "deployed.total_checks"),
    deployedSafe: asNumber(deployed["safe"], "deployed.safe"),
    deployedAlarms: asNumber(deployed["alarms"], "deployed.alarms"),
    eliminatedFalsePositives: asNumber(obj["eliminated_false_positives"], "eliminated_false_positives"),
    verifiedEntries: asNumber(funnel["verified_entries"], "funnel.verified_entries"),
    failedVerifications: asNumber(funnel["failed_verifications"], "funnel.failed_verifications"),
    libraryTables: asNumber(libSum["total_tables"], "library_summary.total_tables"),
    libraryRows: asNumber(libSum["total_rows"], "library_summary.total_rows"),
  } as unknown as PipelineReport;
}

export function parseBugSuiteReport(raw: unknown): BugSuiteReport {
  const obj = asRecord(raw, "bug_suite.json");
  const schema = asString(obj["schema"], "bug_suite.schema");
  if (schema !== "fistful.bug_suite.v1") {
    throw new Error(`Unsupported bug suite schema: ${schema}`);
  }
  return {
    schema: "fistful.bug_suite.v1",
    suite: asString(obj["suite"], "bug_suite.suite"),
    totalChecks: asNumber(obj["total_checks"], "bug_suite.total_checks"),
    baselineAlarms: asNumber(obj["baseline_alarms"], "bug_suite.baseline_alarms"),
    deployedAlarms: asNumber(obj["deployed_alarms"], "bug_suite.deployed_alarms"),
    zeroFalseNegatives: asBoolean(obj["zero_false_negatives"], "bug_suite.zero_false_negatives"),
  } as unknown as BugSuiteReport;
}

export function parseCompletenessReport(raw: unknown): CompletenessReport {
  const obj = asRecord(raw, "completeness.json");
  const schema = asString(obj["schema"], "completeness.schema");
  if (schema !== "fistful.completeness.v1") {
    throw new Error(`Unsupported completeness schema: ${schema}`);
  }
  const rawErrors = obj["errors"];
  if (!Array.isArray(rawErrors)) {
    throw new Error("Expected array for completeness.errors");
  }
  const errors = rawErrors.map((e, i) => asString(e, `completeness.errors[${i}]`));
  return {
    schema: "fistful.completeness.v1",
    width: asNumber(obj["width"], "completeness.width"),
    entriesChecked: asNumber(obj["entries_checked"], "completeness.entries_checked"),
    errors,
    verified: asBoolean(obj["verified"], "completeness.verified"),
  } as unknown as CompletenessReport;
}

export function parseJsonUnknown(text: string): unknown {
  return JSON.parse(text) as unknown;
}
