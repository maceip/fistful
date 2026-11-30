/**
 * Trusted prover module: ZeroFalseNegatives<T, B>.
 *
 * Verifies that deploying table artifact `T` onto the true-vulnerability suite `B`
 * (`benchmarks/true_bugs.c`) preserved 100% soundness: every real vulnerability
 * caught by the baseline analyzer is still caught with `T` deployed.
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
  if (t.totalRows <= 0) {
    return null;
  }
  if (!b.zeroFalseNegatives || b.baselineAlarms <= 0) {
    return null;
  }
  if (b.deployedAlarms !== b.baselineAlarms) {
    return null;
  }
  return ZeroFalseNegatives.prove(tables, bugs);
}
