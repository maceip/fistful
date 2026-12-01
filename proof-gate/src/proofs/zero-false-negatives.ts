/**
 * Trusted prover module: ZeroFalseNegatives<T, B>.
 *
 * Cryptographically binds `T` (`tables.json`) to `B` (`bug_suite.json`) via SHA-256
 * (`T.sha256 === B.tablesSha256`) AND verifies exact alarm-set inclusion:
 * every baseline vulnerability alarm key (`fn:line:rule_id:expr`) in `true_bugs.c`
 * must remain present in `B.deployedAlarmKeys` (never mere count equality!).
 */

import { defineProof, type Named, type Proof } from "@gdp-ts/core";
import type { BugSuiteReport, TableArtifact } from "../lib/ids.ts";

const ZeroFalseNegatives = defineProof("ZeroFalseNegatives");

export interface ZeroFalseNegatives<T, B> extends Proof<"ZeroFalseNegatives", [T, B]> {}

export function proveZeroFalseNegatives<T, B>(
  tables: Named<T, TableArtifact>,
  bugs: Named<B, BugSuiteReport>,
): ZeroFalseNegatives<T, B> | null {
  const t = tables.value;
  const b = bugs.value;
  if (t.sha256 !== b.tablesSha256) {
    return null;
  }
  if (
    b.libraryTables !== t.totalTables ||
    b.libraryRows !== t.totalRows ||
    b.libraryParametricRules !== t.totalParametricRules
  ) {
    return null;
  }
  if (!b.zeroFalseNegatives || b.baselineAlarms <= 0 || b.missedAlarmKeys.length > 0) {
    return null;
  }
  if (
    b.baselineAlarmKeys.length !== b.baselineAlarms ||
    b.deployedAlarmKeys.length !== b.deployedAlarms
  ) {
    return null;
  }
  const deployedSet = new Set(b.deployedAlarmKeys);
  for (const baseKey of b.baselineAlarmKeys) {
    if (!deployedSet.has(baseKey)) {
      return null;
    }
  }
  return ZeroFalseNegatives.prove(tables, bugs);
}
