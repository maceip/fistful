/**
 * Trusted prover module: ZeroFalsePositives<T, R>.
 *
 * Verifies that deploying table artifact `T` onto the safe benchmark suite
 * produced pipeline report `R` with:
 *   - zero remaining alarms (`deployedAlarms === 0`)
 *   - strictly positive false-positive elimination (`eliminatedFalsePositives > 0`)
 *   - exact match between `T`'s table/row counts and `R`'s audited library summary
 *   - zero SMT audit failures in `R`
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
  if (r.deployedChecks <= 0 || r.deployedAlarms !== 0) {
    return null;
  }
  if (r.eliminatedFalsePositives <= 0 || r.deployedSafe !== r.deployedChecks) {
    return null;
  }
  if (r.failedVerifications !== 0 || r.verifiedEntries !== t.totalRows) {
    return null;
  }
  if (r.libraryTables !== t.totalTables || r.libraryRows !== t.totalRows) {
    return null;
  }
  return ZeroFalsePositives.prove(tables, report);
}
