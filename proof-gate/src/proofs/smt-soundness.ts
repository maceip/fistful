/**
 * Trusted prover module: SmtSoundnessVerified<T>.
 *
 * Verifies that every single synthesized lookup-table row in `tables` carries
 * a Bitwuzla SMT soundness verification stamp (`smt_verified === true`) and
 * that the library is non-empty and self-consistent.
 */

import { defineProof, type Named, type Proof } from "@gdp-ts/core";
import type { TableArtifact } from "../lib/ids.ts";

const SmtSoundnessVerified = defineProof("SmtSoundnessVerified");

export interface SmtSoundnessVerified<T> extends Proof<"SmtSoundnessVerified", [T]> {}

export function proveSmtSoundness<T>(
  tables: Named<T, TableArtifact>,
): SmtSoundnessVerified<T> | null {
  const artifact = tables.value;
  if (artifact.totalTables <= 0 || artifact.totalRows <= 0) {
    return null;
  }
  if (artifact.tables.length !== artifact.totalTables) {
    return null;
  }
  let countedRows = 0;
  for (const tbl of artifact.tables) {
    if (tbl.entries.length === 0) {
      return null;
    }
    for (const entry of tbl.entries) {
      if (!entry.smt_verified) {
        return null;
      }
      countedRows += 1;
    }
  }
  if (countedRows !== artifact.totalRows) {
    return null;
  }
  return SmtSoundnessVerified.prove(tables);
}
