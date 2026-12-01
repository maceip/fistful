/**
 * Trusted prover module: ZeroFalsePositives<T, R>.
 *
 * Cryptographically binds `T` (`tables.json`) to `R` (`report.json`) via SHA-256
 * (`T.sha256 === R.tablesSha256`) and verifies zero remaining alarms, independent
 * 2w-bit LangRef auditor execution, and exact item counts.
 */

import { defineProof, type Named, type Proof } from "@gdp-ts/core";
import type { PipelineReport, TableArtifact } from "../lib/ids.ts";

const ZeroFalsePositives = defineProof("ZeroFalsePositives");

export interface ZeroFalsePositives<T, R> extends Proof<"ZeroFalsePositives", [T, R]> {}

export function proveFalsePositiveFree<T, R>(
  tables: Named<T, TableArtifact>,
  report: Named<R, PipelineReport>,
): ZeroFalsePositives<T, R> | null {
  const t = tables.value;
  const r = report.value;
  if (t.sha256 !== r.tablesSha256) {
    return null;
  }
  if (r.deployedChecks <= 0 || r.deployedAlarms !== 0) {
    return null;
  }
  if (
    r.eliminatedFalsePositives <= 0 ||
    r.deployedSafe + r.deployedUnreachable !== r.deployedChecks
  ) {
    return null;
  }
  const totalItems = t.totalRows + t.totalParametricRules;
  if (
    !r.independentAuditorUsed ||
    r.failedVerifications !== 0 ||
    r.verifiedEntries !== totalItems
  ) {
    return null;
  }
  if (
    r.libraryTables !== t.totalTables ||
    r.libraryRows !== t.totalRows ||
    r.libraryParametricRules !== t.totalParametricRules
  ) {
    return null;
  }
  return ZeroFalsePositives.prove(tables, report);
}
