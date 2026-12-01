/**
 * Trusted prover module: CompletenessVerified<C>.
 *
 * Verifies that the forward/backward completeness table (POPL 2027 §4.2)
 * passed true exhaustive finite-width enumeration across all arities
 * (including ternary Op.SELECT) with zero counterexamples.
 */

import { defineProof, type Named, type Proof } from "@gdp-ts/core";
import type { CompletenessReport } from "../lib/ids.ts";

const CompletenessVerified = defineProof("CompletenessVerified");

export interface CompletenessVerified<C> extends Proof<"CompletenessVerified", [C]> {}

export function proveCompletenessVerified<C>(
  report: Named<C, CompletenessReport>,
): CompletenessVerified<C> | null {
  const r = report.value;
  if (
    !r.verified ||
    !r.exhaustiveEnumerated ||
    r.errors.length > 0 ||
    r.entriesChecked < 32 ||
    r.width < 3 ||
    r.totalConcreteEvaluations < 100_000
  ) {
    return null;
  }
  return CompletenessVerified.prove(report);
}
