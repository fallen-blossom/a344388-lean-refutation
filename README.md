# A344388: a Lean refutation of the proposed equality

This artifact refutes the [Left to Solve formal statement of OEIS A344388](https://lefttosolve.com/p/oeis-a344388). The claim would identify the deterministic recurrence constant `exp L` with the limit of the mesh estimates in Wright and Trefethen's Table 1. The proof shows that `L > 0.05588265`, while the Table 1 sequence is eventually at most `exp(0.05588265)`. The lower bound uses the deterministic recurrence; the upper bound uses a finite angular certificate with rigorous Gaussian integration, error bounds and passage to the mesh limit. See [issue #267861](https://github.com/lefttosolve2/open-math-agents/issues/267861) for an earlier independent numerical discussion.

## Verify

- [`src/CompleteModular.lean`](src/CompleteModular.lean) ends with `theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344388.main)`. [`verification.log`](verification.log) records the completed modular Lean run. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for the final declaration. The final check took 134.236 seconds with the dependency modules already compiled; this is not a clean rebuild time.
- [`OfficialPinned.lean`](OfficialPinned.lean) is the unchanged upstream statement (Git blob `606408938f2f8f4546d107fc2a2a371c44d3443d`, credited there to @saphitv). The copy under `src/OMAStatements/` narrows the imports for reproducing the same statement. The upstream `main` has a placeholder; the disproof proves the negation of its *type* and does not rely on that placeholder.
- Run `python3 replay.py` to check all 1,821 source hashes and the dependency graph. To compile, use Lean 4.33.1 and a checkout of [Mathlib at the pinned commit](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its compiled dependencies, then run `python3 replay.py --replay --mathlib /path/to/mathlib4`. Replay compiles modules in dependency order and can resume after interruption. No compiled files are distributed here.

This is the modular source artifact for review. The experimental single-file form is larger than the platform ceiling and has not been accepted or checked as a single-file submission. See [the intake question](https://github.com/lefttosolve2/open-math-agents/issues/269106).

Proof and artifact: @fallen-blossom, with AI assistance. For attribution and licensing of the upstream formal statement, see `NOTICE` and `LICENSE`. The mathematical formulation and literature references are retained in `OfficialPinned.lean`.
