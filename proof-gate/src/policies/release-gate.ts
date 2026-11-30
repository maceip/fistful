/**
 * Pure type-level policy composition (requires zero trust — no defineProof).
 *
 * A StaticAnalysisReleaseProof<T, R, B, C> can only be assembled if all four
 * independent verification proofs were produced about the exact named artifacts
 * T (tables), R (pipeline report), B (bug suite report), and C (completeness report).
 */

import type { CompletenessVerified } from "../proofs/completeness.ts";
import type { ZeroFalsePositives } from "../proofs/false-positive-free.ts";
import type { SmtSoundnessVerified } from "../proofs/smt-soundness.ts";
import type { ZeroFalseNegatives } from "../proofs/zero-false-negatives.ts";

export interface StaticAnalysisReleaseProof<T, R, B, C> {
  readonly smtSoundness: SmtSoundnessVerified<T>;
  readonly completeness: CompletenessVerified<C>;
  readonly falsePositiveFree: ZeroFalsePositives<T, R>;
  readonly zeroFalseNegatives: ZeroFalseNegatives<T, B>;
}
