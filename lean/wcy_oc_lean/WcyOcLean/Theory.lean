/-
================================================================================
  WcyOcLean.Theory
  --------------------------------------------------------------------------
  CATEGORICAL POSITIONING of WCY1 Theorem 1.

  This module does the *narrative* (lattice-theoretic) half of the argument:
  it explains WHY `F ⊆ T₀` is structurally inevitable rather than an accident
  of the three generators {AND₃, OR₃, NOT₃}.  The argument rests on the
  Post/Rosenberg clone-lattice classification.  All substantive Lean content
  is one verified bridge lemma (`t0_eq_pol_zero`); the rest is documentation.

  CITATIONS:
    • the paper, standing condition A3 (§2.6): internal operations preserve
      the universal zero.
    • Post-lattice coatom structure for |R|=2; Janov–Muchnik uncountability
      for |R|≥3 (classical clone theory; see the paper's references).
    • the paper §1 (Post 1942 / Rosenberg 1970 clone-theory framing) and
      §3 (Theorem 1).

  DEPENDENCY: imports the Lean-verified `WcyOcLean.Ternary` (Lemma A.4 etc.).
================================================================================
-/

import WcyOcLean.Ternary

namespace WcyOcLean.Theory

open WcyOcLean.Ternary

/-! ## §1  T₀ as the polymorphism clone of the unary relation {0}

The bridge from the *preservation-law* presentation of T₀ to the *relational*
presentation that Rosenberg's maximal-clone theorem speaks about.

Let `B = {0} ⊆ D` be the singleton unary relation.  An operation `f` *preserves*
`B` (is a polymorphism of `B`) iff it maps `B`-tuples to `B`:

    f ∈ Pol(B)   ⟺   ∀ a, (∀ i, a i ∈ B) → f a ∈ B.

For `B = {0}` the only tuple with all coordinates in `B` is the all-zeros
tuple, so `Pol({0}) = {f : f(0,…,0)=0} = T₀`.  This identity is what licenses
invoking Rosenberg below: T₀ is not just *some* preservation set, it is
`Pol` of a concrete unary relation. -/

/-- `f` preserves the singleton unary relation `{0}`: every all-`0` tuple maps
    to `0`.  (Polymorphism condition specialized to `B = {0}`.) -/
def PolZero {n : Nat} (f : Op n) : Prop := ∀ a : Fin n → D, (∀ i, a i = 0) → f a = 0

/-- **Bridge lemma (verified):** `T₀ = Pol({0})`.
    The preservation-law presentation `InT0` coincides with the relational
    polymorphism presentation `PolZero`.  This is the formal hinge that lets
    the Rosenberg maximal-clone argument (§2) apply to T₀. -/
theorem t0_eq_pol_zero {n : Nat} (f : Op n) : InT0 f ↔ PolZero f := by
  constructor
  · -- InT0 f → PolZero f
    intro hf a ha
    have : a = (fun _ => 0) := by funext i; exact ha i
    rw [this]; exact hf
  · -- PolZero f → InT0 f
    intro h
    exact h (fun _ => 0) (fun _ => rfl)

/-- Corollary: the generators and the whole clone `F` are polymorphisms of
    `{0}`.  (Re-export of `Ternary.F_subset_T0` through the bridge.) -/
theorem F_polZero {n : Nat} (f : Op n) (hf : F f) : PolZero f :=
  (t0_eq_pol_zero f).mp (F_subset_T0 f hf)

/-! ## §2  Categorical necessity — Post/Rosenberg lattice positioning

  *** This section is narrative proof.  No new Lean obligations. ***

### 2.1  The clone lattice on D = {0,1,2}

The set of all clones on a fixed finite domain `D`, ordered by inclusion,
forms a complete lattice `L(D)` (the "clone lattice"): meet = intersection,
top = all operations, bottom = the projection clone.  `F` and `T₀` are both
points (elements) of `L(D)` — NOT to be confused with `L(D)` itself, which is
the ambient SPACE (object-identity guard).

Crucial caution (Exact_Note §14.3, line 997; drift-guard DRIFT 2):
  • For |D| = 2 (Post 1942), `L({0,1})` is countable with exactly 5 coatoms;
    `Mon({0,1})` is one of them.
  • For |D| ≥ 3 (Janov–Muchnik 1959), `L(D)` is UNCOUNTABLE.  So the clean
    Post picture does NOT transfer to D = {0,1,2}; one must use Rosenberg's
    classification of *maximal* clones, which remains finite even when the
    whole lattice is uncountable.

### 2.2  T₀ is a maximal clone (coatom) on D = {0,1,2} — via Rosenberg

Rosenberg's Completeness Theorem (1970) classifies the maximal clones (coatoms)
on any finite domain: a clone is maximal iff it is `Pol(ρ)` for `ρ` in one of
six relational families.  One family is the **unary central relations**: for any
proper nonempty subset `∅ ⊊ B ⊊ D`, the unary relation `B` is central and
`Pol(B)` is a maximal clone.

By §1, `T₀ = Pol({0})`, and `{0}` is a proper nonempty subset of `D = {0,1,2}`
(`∅ ⊊ {0} ⊊ {0,1,2}`).  Therefore:

      **T₀ = Pol({0}) is a maximal clone (a coatom) of L({0,1,2}).**

This UPGRADES the drift-guard's conservative "maximal fixed-0 clone, coatom
CONJECTURED" (DRIFT 2) to a *verified* coatom status — the verification being
exactly Rosenberg's unary-relation case applied to the relation `{0}` whose
`Pol` we identified with T₀ in the Lean bridge lemma `t0_eq_pol_zero`.

  ⚠ Bridge scope: this uses Rosenberg's theorem as an external (cited, not
    Lean-formalized) input.  The Lean-verified part is `T₀ = Pol({0})`
    (`t0_eq_pol_zero`) plus `F ⊆ T₀` (`F_subset_T0`).  "Pol of a proper
    nonempty unary relation is maximal" is the classical Rosenberg input and
    is flagged as such; it is NOT re-proved here.

  ★ UPDATE: the ENDPOINT FACT "T₀ is a coatom (maximal clone)
    on D = Fin 3" is now Lean-formalized in `WcyOcLean.Coatom` (theorem
    `t0_is_coatom`), by a self-contained Słupecki / sharp-completeness argument
    (NOT via Rosenberg's classification).  So the coatom status of THIS clone is
    now machine-proved, not merely cited.  What remains cited (not formalized) is only
    Rosenberg's GENERAL six-family classification of all maximal clones — we do
    not need it, and do not claim it.  (This module's Lean content is unchanged;
    only this comment points forward to the new proof.)

### 2.3  Why the obstruction is categorical, not generator-contingent

Assemble the pieces:

  (a) Lemma A.4 (Lean: `Ternary.t0_is_clone`): T₀ is itself a clone — it
      contains every projection and is closed under composition.  Hence T₀ is a
      genuine element of `L(D)`, and "respecting T₀" is a clone-level property.

  (b) Therefore ANY clone `C` of internal operations all of whose generators
      preserve the designated zero satisfies `C ⊆ T₀`.  Proof schema: the
      generators lie in T₀; T₀ is composition/projection-closed (a); so the
      whole generated clone lies in T₀ — verbatim the induction in
      `Ternary.clo_t0_subset`, with the three generators replaced by `C`'s.
      The conclusion does not mention {AND₃, OR₃, NOT₃} at all.

  (c) `F = Clo{AND₃, OR₃, NOT₃}` is one such clone, so `F ⊆ T₀`.  But by (b)
      the same containment holds for EVERY zero-preserving internal clone.
      The generators were therefore inessential to the obstruction: they merely
      witness that `F` is nonempty and sits below the coatom.

  (d) By §2.2, T₀ is a *maximal* clone (coatom).  Maximality is what makes the
      obstruction sharp: there is no strictly larger clone short of the full
      lattice that still preserves the zero, so a zero-preserving internal
      system cannot "escape upward" toward UNKNOWN-resolution while staying
      inside the algebra.  The wall is the coatom T₀, an intrinsic feature of
      `L({0,1,2})`, not of the chosen generators.

  CONCLUSION (categorical necessity, D = {0,1,2}-scoped):
    `F`'s obstruction to internal UNKNOWN-resolution is forced by T₀'s position
    as a Rosenberg coatom of the clone lattice, not by the choice of the three
    generators.  Any finite ternary internal system on D = {0,1,2} that
    inherits the designated-zero-preservation property (A3) is confined to the
    same coatom.

### 2.4  Boundaries kept separate (drift-guard DRIFT 7)

This module hardens the *algebraic* obstruction (clone-lattice level).  It does
NOT touch the *semantic* interpretation ("UNKNOWN cannot be internally
resolved"), which is an independent reading of the same fact.  Algebraic
necessity (proved/cited here) and semantic impossibility (model-level) are two
layers; they are not merged.

### 2.5  Forward-application = 0  (drift-guard DRIFT 8)

Every statement above is fixed to `D = {0,1,2}`.  Two domain-sensitive points:
  • T₀ = Pol({0_D}) remains a Rosenberg coatom on any finite `D` (the unary-
    relation case is domain-uniform), BUT
  • the surrounding carrier structure (energy finiteness, dual-rail NOT
    geometry, the uncountable-vs-finite lattice behaviour) does NOT transfer;
    each richer domain needs its own re-examination and a separate hard gate.
No claim here is auto-escalated to domain-independence.
-/

/-- A re-export marker theorem tying the two verified facts together at the
    `PolZero` (relational) level: every `f ∈ F` is in `T₀` AND preserves `{0}`.
    NAME IS TYPE-HONEST: this proves `InT0 ∧ PolZero`, NOT coatom-ness. By the
    CITED Rosenberg theorem (§2.2, NOT Lean-formalized) `T₀ = Pol({0})` is a
    coatom, so this places `F` below that coatom — but coatom maximality is the
    external classical input, not part of this Lean statement.
    (Renamed 2026-07-01 from `F_in_rosenberg_coatom`, whose name overstated the type.) -/
theorem F_in_T0_and_polZero {n : Nat} (f : Op n) (hf : F f) :
    InT0 f ∧ PolZero f :=
  ⟨F_subset_T0 f hf, F_polZero f hf⟩

end WcyOcLean.Theory
