/**
 * Compile-time negative proof tests (mirrors rauchg/gdp-ts's `mistakes.ts`).
 *
 * Every `@ts-expect-error` below MUST remain a real TypeScript compile error.
 * If any security boundary weakens and a bad call starts compiling, `tsc --noEmit`
 * immediately fails CI with "Unused '@ts-expect-error' directive".
 */

import { name } from "@gdp-ts/core";
import { emitVerifiedReleaseCertificate } from "./gate/release-certificate.ts";
import type {
  BugSuiteReport,
  CompletenessReport,
  PipelineReport,
  TableArtifact,
} from "./lib/ids.ts";
import { proveCompletenessVerified } from "./proofs/completeness.ts";
import { proveFalsePositiveFree } from "./proofs/false-positive-free.ts";
import { proveSmtSoundness } from "./proofs/smt-soundness.ts";
import { proveZeroFalseNegatives } from "./proofs/zero-false-negatives.ts";

export function mistakeRawUnNamedArtifact(
  rawTables: TableArtifact,
  rawReport: PipelineReport,
  rawBugs: BugSuiteReport,
  rawCompleteness: CompletenessReport,
): void {
  name(rawTables, rawReport, rawBugs, (tables, report, bugs) =>
    name(rawCompleteness, (completeness) => {
      const smtSoundness = proveSmtSoundness(tables);
      const comp = proveCompletenessVerified(completeness);
      const fpFree = proveFalsePositiveFree(tables, report);
      const noFn = proveZeroFalseNegatives(tables, bugs);
      if (!smtSoundness || !comp || !fpFree || !noFn) return;

      // Mistake 1: passing a raw un-named TableArtifact instead of Named<T, TableArtifact>
      emitVerifiedReleaseCertificate(
        // @ts-expect-error raw TableArtifact cannot stand in for Named<T, TableArtifact>
        rawTables,
        report,
        bugs,
        completeness,
        { smtSoundness, completeness: comp, falsePositiveFree: fpFree, zeroFalseNegatives: noFn },
      );
    }),
  );
}

export function mistakeSwappedTableProof(
  tablesA: TableArtifact,
  tablesB: TableArtifact,
  rawReport: PipelineReport,
  rawBugs: BugSuiteReport,
  rawCompleteness: CompletenessReport,
): void {
  name(tablesA, tablesB, rawReport, (tA, tB, report) =>
    name(rawBugs, rawCompleteness, (bugs, completeness) => {
      // Prove SMT soundness on tablesA, but try to deploy tablesB!
      const smtA = proveSmtSoundness(tA);
      const comp = proveCompletenessVerified(completeness);
      const fpB = proveFalsePositiveFree(tB, report);
      const noFnB = proveZeroFalseNegatives(tB, bugs);
      if (!smtA || !comp || !fpB || !noFnB) return;

      emitVerifiedReleaseCertificate(tB, report, bugs, completeness, {
        // @ts-expect-error SmtSoundnessVerified<TA> does not prove soundness for TB!
        smtSoundness: smtA,
        completeness: comp,
        falsePositiveFree: fpB,
        zeroFalseNegatives: noFnB,
      });
    }),
  );
}

export function mistakeMissingProof(
  rawTables: TableArtifact,
  rawReport: PipelineReport,
  rawBugs: BugSuiteReport,
  rawCompleteness: CompletenessReport,
): void {
  name(rawTables, rawReport, rawBugs, (tables, report, bugs) =>
    name(rawCompleteness, (completeness) => {
      const smtSoundness = proveSmtSoundness(tables);
      const comp = proveCompletenessVerified(completeness);
      const fpFree = proveFalsePositiveFree(tables, report);
      if (!smtSoundness || !comp || !fpFree) return;

      // Mistake 3: omitting zeroFalseNegatives proof
      emitVerifiedReleaseCertificate(
        tables,
        report,
        bugs,
        completeness,
        // @ts-expect-error missing required zeroFalseNegatives proof
        { smtSoundness, completeness: comp, falsePositiveFree: fpFree },
      );
    }),
  );
}

export function mistakeNullableUncheckedProof(
  rawTables: TableArtifact,
  rawReport: PipelineReport,
  rawBugs: BugSuiteReport,
  rawCompleteness: CompletenessReport,
): void {
  name(rawTables, rawReport, rawBugs, (tables, report, bugs) =>
    name(rawCompleteness, (completeness) => {
      const smtSoundness = proveSmtSoundness(tables);
      const comp = proveCompletenessVerified(completeness);
      const fpFree = proveFalsePositiveFree(tables, report);
      const noFn = proveZeroFalseNegatives(tables, bugs);
      if (!comp || !fpFree || !noFn) return;

      emitVerifiedReleaseCertificate(tables, report, bugs, completeness, {
        // @ts-expect-error SmtSoundnessVerified<T> | null was not null-checked!
        smtSoundness,
        completeness: comp,
        falsePositiveFree: fpFree,
        zeroFalseNegatives: noFn,
      });
    }),
  );
}

export function mistakeEscapedProof(rawTables: TableArtifact) {
  // Mistake 5: attempting to smuggle a Proof out of its `name()` scope
  // @ts-expect-error existential name N cannot escape the name() callback
  return name(rawTables, (tables) => proveSmtSoundness(tables));
}
