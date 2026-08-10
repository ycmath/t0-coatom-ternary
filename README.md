# T₀ Is a Maximal Clone on the Three-Element Domain

**Won Chul Yang** — public edition v1.0 (2026)

DOI: [10.5281/zenodo.21866478](https://doi.org/10.5281/zenodo.21866478)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) &mdash; the series hub (map, citation DAG, DOIs, release standards).

A self-contained, machine-verified Słupecki-style proof that
T₀ = Pol({0}) — the clone of 0-preserving operations on D = {0, 1, 2} —
is a **maximal clone** (a coatom of the clone lattice on D).

The coatom status of T₀ is classical (an instance of Rosenberg's
classification of maximal clones). The contribution of this note is the
**endpoint fact in isolation**: a short direct proof with no
classification machinery and no arity reduction — one nonpreserving
operation buys a nonzero constant at every arity, and a 0-preserving
guard discriminated by that constant reconstructs every operation — fully
kernel-verified in core Lean 4.

Companion note to *Finite-Energy Epistemic Logic with Conservative
Pointed Extension and Negation Geometry* (Paper I), whose scope note
deliberately stops short of any maximal-clone claim; this note discharges
exactly that remaining citation for the one clone in question.

## Contents

```
paper/              the note (md + LaTeX + PDF)
lean/wcy_oc_lean/   the Lean 4 development (core only; no mathlib):
    Ternary.lean    D = Fin 3, Op n, T₀ (InT0), t0_is_clone
    Theory.lean     the bridge T₀ = Pol({0})
    Coatom.lean     CloG (the join T₀ ∨ ⟨g⟩), constC, guardOp_inT0,
                    generates_full (jump lemma), cloG_le (minimality),
                    t0_maximal / t0_proper / t0_is_coatom
    axcheck.log     per-theorem #print axioms of a clean build
verification/       independent exhaustive replay of the finite
                    ingredients (guard table, constant compositions,
                    486 jump-lemma witness families) — all pass
```

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned), no `native_decide`, no
  `sorry`, no `axiom` declarations. Kernel axiom profile at most
  `[propext, Quot.sound]`; `t0_proper` needs only `[propext]`.
- **Replay**: `verification/coatom_replay_v1.py` — exhaustive over all
  unary/binary guards and all nonpreserving unary generators; frozen
  output alongside.

To rebuild:

```
cd lean/wcy_oc_lean
lake build
```

## Companion releases

- *Finite-Energy Epistemic Logic with Conservative Pointed Extension and
  Negation Geometry* (Paper I):
  https://github.com/ycmath/finite-energy-epistemic-logic
  (DOI: 10.5281/zenodo.21800031). The Lean modules `Ternary`/`Theory`
  here are shared with Paper I's companion development.
- *The Price of NOT on D4* (Paper II):
  https://github.com/ycmath/price-of-not-on-d4
  (DOI: 10.5281/zenodo.21800033).

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematical argument of this
note is the author's, developed inside the author's research programme
around Paper I; AI assistance (Anthropic Claude family) was used for the
Lean 4 mechanization, its adversarial audit, and the preparation of the
manuscript from the mechanized proof, with the Lean 4 kernel as the
acceptance gate for the verification layer. The coatom status of T₀ is
classical; the contribution here is the self-contained endpoint proof and
its complete machine verification. Corrections are invited.

## License

- Lean artifacts and verification scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
