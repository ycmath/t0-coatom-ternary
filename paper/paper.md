# T₀ Is a Maximal Clone on the Three-Element Domain: A Self-Contained, Machine-Verified Słupecki-Style Argument

**Won Chul Yang** — Independent Researcher, Seoul, Republic of Korea — wcy0969@gmail.com

*Public edition v1.0 (2026). Companion note to* Finite-Energy Epistemic
Logic with Conservative Pointed Extension and Negation Geometry *(Paper I,
DOI: 10.5281/zenodo.21800031), whose scope note deliberately stops short of
any maximal-clone claim. Every result below is machine-verified in
dependency-minimal Lean 4 (core only; no mathlib; no `native_decide`; no
`sorry`; kernel axiom profile at most `[propext, Quot.sound]`).*

**Abstract.** On the three-element domain D = {0, 1, 2}, let T₀ be the
clone of 0-preserving operations, T₀ = Pol({0}). That T₀ is a maximal
clone (a coatom of the clone lattice on D) is classical: it is an instance
of Rosenberg's classification of maximal clones, in the family of unary
central relations. This note gives a short, fully self-contained proof of
the endpoint fact alone — no classification machinery, no Sierpiński-style
arity reduction — by a Słupecki-style discrimination argument: if g fails
to preserve 0, then the constant c = g(0, …, 0) ≠ 0 is generated at every
arity, and a 0-preserving guard operation discriminated by that constant
reconstructs every operation of every arity. The proof is arity-uniform
and is machine-verified end to end in core Lean 4; the Lean statement
packages maximality, properness, and clonehood as one theorem. The
argument uses only c ≠ 0, so it transfers verbatim to Pol({d}) on any
finite domain; we state and verify it for the three-element domain used by
the companion paper and claim nothing beyond it.

**Keywords:** clone theory; maximal clones; coatoms; functional
completeness; three-valued logic; Lean 4.

**MSC 2020:** 03B50, 08A40, 06B23.

---

## 1 Introduction

On a two-element domain the lattice of clones is countable and completely
described by Post [3]. On any finite domain with at least three elements
the lattice is of cardinality continuum [1], and the workable summit of
its structure theory is Rosenberg's theorem [4] (see also the monograph [2]): the maximal clones
(coatoms) fall into six families of polymorphism clones Pol(ρ). The clone

T₀ = { f : Dⁿ → D, n ≥ 1 | f(0, …, 0) = 0 } = Pol({0})

on D = {0, 1, 2} is an instance of the unary-central-relation family, so
its coatom status is classical.

This note isolates and proves that endpoint fact directly. The motivation
comes from the companion paper [6], where T₀ is the load-bearing
preservation law for a ternary logic of explicit unresolved states: its
Theorem 1 proves the containment F ⊆ T₀ for the internal core together
with an audited escape profile, and its scope note deliberately refrains
from any maximal-clone claim, citing the classification literature
instead. Here we discharge exactly that remaining citation for the one
clone in question, with a proof short enough to verify by machine in full:

> **Theorem** (coatom, Theorem 5.1 below). *T₀ is a clone, T₀ is proper
> (T₀ ≠ O_D), and every clone that contains T₀ together with at least one
> operation outside T₀ is the full clone O_D. Hence T₀ is a coatom of the
> clone lattice on D.*

The proof is a discrimination argument in the spirit of Słupecki's
completeness criterion [5]: one nonpreserving operation buys a nonzero
constant at every arity, and a 0-preserving guard turns that constant into
a switch that reconstructs arbitrary operations. There is no induction on
arity, no reduction to unary or binary generators, and no use of any
classification theorem. Correspondingly, the note claims nothing about
the other maximal clones and does not reprove any part of [4].

Everything below is machine-verified in core Lean 4 (Section 6); the Lean
development is shipped with this note and builds with kernel axiom profile
at most `[propext, Quot.sound]`.

## 2 Preliminaries

Fix D = {0, 1, 2}. For n ≥ 1, an n-ary operation is a map f : Dⁿ → D; we
write O_D for the set of all operations of all arities. A **clone** on D
is a set C ⊆ O_D that contains all projections πᵢⁿ(x₁, …, x_n) = xᵢ and is
closed under composition: if h ∈ C is k-ary and f₁, …, f_k ∈ C are n-ary,
then the n-ary operation a ↦ h(f₁(a), …, f_k(a)) is in C.

Define

T₀ = { f ∈ O_D | f(0, …, 0) = 0 }.

**Lemma 2.1** (T₀ is a clone). *Every projection lies in T₀, and T₀ is
closed under composition.*

*Proof.* A projection maps the all-zeros tuple to 0. If h and f₁, …, f_k
all preserve 0, then evaluating the composite at the all-zeros tuple gives
h(f₁(0, …, 0), …, f_k(0, …, 0)) = h(0, …, 0) = 0. ∎

Equivalently, T₀ = Pol({0}): an operation preserves the unary relation
{0} exactly when it maps the all-zeros tuple to 0, since the all-zeros
tuple is the only tuple with all coordinates in {0}. (This bridge, and
Lemma 2.1, are the Lean facts `t0_eq_pol_zero` and `t0_is_clone` from the
companion development.)

For a fixed operation g (of any arity), write ⟨T₀ ∪ {g}⟩ for the smallest
clone containing every member of T₀ together with g — the lattice join of
T₀ and the clone generated by g. Concretely, ⟨T₀ ∪ {g}⟩ is generated
inductively by: every f ∈ T₀; the operation g; every projection; and
closure under composition. (Lean: the inductive predicate `CloG g`;
minimality is Theorem 4.1 below.)

## 3 The Jump Lemma

Throughout this section, fix g of arity n_g with g ∉ T₀, and set

c := g(0, …, 0) ≠ 0.

**Lemma 3.1** (constants at every arity). *For every arity m, the m-ary
constant operation κ_c(x₁, …, x_m) = c lies in ⟨T₀ ∪ {g}⟩.*

*Proof.* For each of the n_g inner slots take the m-ary constant-0
operation, which preserves 0 and hence lies in T₀. Composing g with these
inner operations yields the m-ary operation
a ↦ g(0, …, 0) = c, which is κ_c. ∎

**Lemma 3.2** (the guard is 0-preserving). *For any m-ary operation b,
define the (m+1)-ary guard operation*

t_b(u, x₁, …, x_m) = 0 if u = 0, and b(x₁, …, x_m) otherwise.

*Then t_b ∈ T₀.*

*Proof.* At the all-zeros input the first argument is u = 0, so the guard
takes its first branch and returns 0. ∎

**Theorem 3.3** (jump lemma; sharp completeness over T₀). *If g ∉ T₀,
then ⟨T₀ ∪ {g}⟩ = O_D: every operation of every arity lies in the
generated clone.*

*Proof.* Let b be any m-ary operation. Consider the composition of the
guard t_b ∈ T₀ (Lemma 3.2) with the (m+1)-tuple of m-ary inner operations

(κ_c, π₁ᵐ, …, π_mᵐ),

where κ_c ∈ ⟨T₀ ∪ {g}⟩ by Lemma 3.1 and each projection is a clone
generator. The composite is the m-ary operation

a ↦ t_b(c, a₁, …, a_m).

Since c ≠ 0, the guard takes its second branch on every input, so the
composite equals b pointwise. All ingredients lie in ⟨T₀ ∪ {g}⟩ and the
clone is closed under composition, so b ∈ ⟨T₀ ∪ {g}⟩. As b was arbitrary
(at arbitrary arity), ⟨T₀ ∪ {g}⟩ = O_D. ∎

Note that the argument is uniform in the arity of b and never inspects g
beyond the single value c = g(0, …, 0).

## 4 Minimality of the Generated Clone

The jump lemma is a statement about the *smallest* clone above
T₀ ∪ {g}; the following standard induction confirms that the inductive
object used in Section 3 (and in the Lean development) is that smallest
clone, so the jump transfers to every clone containing T₀ and g.

**Theorem 4.1** (minimality). *Let C be any clone with T₀ ⊆ C and g ∈ C.
Then ⟨T₀ ∪ {g}⟩ ⊆ C.*

*Proof.* By induction on the inductive generation of ⟨T₀ ∪ {g}⟩. The base
cases — a member of T₀, the operation g itself, a projection — lie in C
by hypothesis (for projections, because C is a clone). For the
composition case, the induction hypothesis places the outer operation and
every inner operation in C, and C is closed under composition. ∎

## 5 The Coatom Theorem

**Theorem 5.1** (T₀ is a coatom of the clone lattice on D). *The
following three statements hold.*

1. ***Maximality.*** *Every clone C with T₀ ⊆ C that contains some
   operation g ∉ T₀ is the full clone: C = O_D. Hence no clone lies
   strictly between T₀ and O_D.*
2. ***Properness.*** *T₀ ≠ O_D.*
3. ***Clonehood.*** *T₀ is itself a clone.*

*Proof.* (1) Let C be such a clone and b any operation. By
Theorem 3.3, b ∈ ⟨T₀ ∪ {g}⟩, and by Theorem 4.1, ⟨T₀ ∪ {g}⟩ ⊆ C, so
b ∈ C. (2) The unary constant-1 operation maps 0 to 1 ≠ 0, so it lies in
O_D but not in T₀. (3) Lemma 2.1. ∎

**Remark 5.2** (domain uniformity — not claimed as a theorem). The proofs
of Lemmas 3.1–3.2 and Theorems 3.3–5.1 use exactly two facts about the
setting: that {0} is a one-element subset of the domain, and that
c ≠ 0 for the escaping operation. They therefore transfer verbatim to
Pol({d}) for any element d of any finite domain with at least two
elements. The present note states and machine-verifies the result only
for D = {0, 1, 2}, the domain of the companion paper; no auto-escalation
to other domains is claimed, matching the scope discipline of [6].

**Remark 5.3** (relation to the classical literature). Rosenberg's
theorem [4] classifies *all* maximal clones on a finite domain; the
present argument produces no information about any clone other than T₀.
Conversely, the classification proof is far from machine-verified;
isolating the endpoint fact is what makes a complete kernel-checked proof
short. The discrimination shape — one violation buys a constant, a
preserving guard turns the constant into a switch — is the pattern of
Słupecki's completeness criterion [5]; the version here is "sharp" in
that the base is the entire clone T₀ rather than a small generating set,
which is exactly what the coatom statement requires.

## 6 Mechanization

The note ships with a Lean 4 development (core only, no mathlib, no
`native_decide`, no `sorry`; toolchain pinned; kernel axiom profile at
most `[propext, Quot.sound]`, several finite facts axiom-free):

- `WcyOcLean.Ternary` — the domain `D = Fin 3`, operations `Op n`, `T₀`
  as `InT0`, and Lemma 2.1 (`t0_is_clone`, and the containment facts used
  by the companion paper);
- `WcyOcLean.Theory` — the bridge `T₀ = Pol({0})` (`t0_eq_pol_zero`);
- `WcyOcLean.Coatom` — this note: the inductive join `CloG g`
  (Section 2), Lemma 3.1 (`constC`), Lemma 3.2 (`guardOp_inT0`),
  Theorem 3.3 (`generates_full`), Theorem 4.1 (`cloG_le`),
  Theorem 5.1 (`t0_maximal`, `t0_proper`, packaged as `t0_is_coatom`).

The shipped `axcheck.log` records the per-theorem `#print axioms` output
of a clean build. A small replay script exhaustively checks the finite
ingredients (the guard table, the constant compositions, and jump-lemma
witnesses at low arity) independently of Lean.

## References

1. Yu. I. Janov, A. A. Muchnik. *On the existence of k-valued closed
   classes without a finite basis.* Doklady Akademii Nauk SSSR,
   127:44–46, 1959. (Continuum of clones for every domain with at least
   three elements.)
2. Dietlinde Lau. *Function Algebras on Finite Sets.* Springer, 2006.
   doi:10.1007/3-540-36023-9.
3. Emil L. Post. *The Two-Valued Iterative Systems of Mathematical
   Logic.* Princeton University Press, 1941. doi:10.1515/9781400882366.
4. Ivo G. Rosenberg. *Complete sets of operations for finite algebras.*
   Mathematische Nachrichten, 44(1–6):253–258, 1970.
   doi:10.1002/mana.19700440120.
5. Jerzy Słupecki. *Kryterium pełności wielowartościowych systemów
   logiki zdań.* Comptes Rendus des Séances de la Société des Sciences
   et des Lettres de Varsovie, Cl. III, 32:102–109, 1939. English
   translation: *A criterion of fullness of many-valued systems of
   propositional logic.* Studia Logica 30:153–157, 1972.
   doi:10.1007/BF02120845.
6. Won Chul Yang. *Finite-Energy Epistemic Logic with Conservative
   Pointed Extension and Negation Geometry.* Public edition v1.0, 2026.
   DOI: 10.5281/zenodo.21800031.
   https://github.com/ycmath/finite-energy-epistemic-logic

---

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematical argument of this
note is the author's, developed inside the author's research programme
around the companion paper [6]; AI assistance (Anthropic Claude family)
was used for the Lean 4 mechanization, its adversarial audit, and the
preparation of this manuscript from the mechanized proof, with the Lean 4
kernel as the acceptance gate for the verification layer. No claim of
academic priority is made beyond full disclosure of how the work was
produced: the coatom status of T₀ is classical [4]; the contribution here
is the self-contained endpoint proof and its complete machine
verification. Corrections are invited.

Licenses: Apache-2.0 (Lean artifacts and verification scripts),
CC BY 4.0 (text).
