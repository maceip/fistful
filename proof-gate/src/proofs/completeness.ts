/**
 * Trusted prover module: CompletenessVerified<C>.
 *
 * Verifies that the forward/backward completeness table (POPL 2027 §4.2)
 * passed exhaustive finite-width verification with zero counterexamples.
 */

import { defineProof, type Named, type Proof } from "@gdp-ts/core";
import type { CompletenessReport } from "../lib/ids.ts";

const CompletenessVerified = defineProof("CompletenessVerified");

export interface CompletenessVerified<C> extends Proof<"CompletenessVerified", [C]> {}

export function proveCompletenessVerified<C>(
  report: Named<C, CompletenessReport>,
): CompletenessVerified<C> | null {
  const r = report.value;
  if (!r.verified || r.errors.length > 0 || r.entriesChecked <= 0 || r.width < 3) {
    return null;
  }
  return CompletenessVerified.prove(report);
}
