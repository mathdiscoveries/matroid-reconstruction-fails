/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Palomar Challenge Specification: `MatroidReconst`

Oxley, *Matroid Theory* (2nd ed.), Problem 15.4.3 (minor reconstruction, Brylawski 1986 and
Miller 1997): a matroid on at least two elements would be determined up to isomorphism from its
deck of single-element deletions and contractions. The headline theorem
`oxley_15_4_3_refuted` exhibits two non-isomorphic 8-element matroids with the same aligned
minor deck.

## Modelling choices (trust boundary)

* Matroids are Mathlib `Matroid α` values on a finite type with ground set `Set.univ`.
* `MatroidIso M N` is a bundled matroid isomorphism: a bijection of ground sets carrying independent
  sets exactly onto independent sets.
* The minor deck is aligned over the ambient type: `HasAlignedDeck M N s` takes an ambient-type
  bijection `s : α ≃ β` and tests `M ＼ {e} ≅ N ＼ {s e}` and `M ／ {e} ≅ N ／ {s e}` for every
  ambient label `e : α`. For full-ground presentations (`M.E = Set.univ`, `N.E = Set.univ`), this
  coincides with the standard ground-set aligned minor deck; on proper-ground matroids it also
  tests labels outside `M.E`.
* Sparse paving matroids of rank `r` are given through their circuit-hyperplane family `H`; the
  bases are the `r`-subsets outside `H`.
* Graph isomorphism `≃g`, edge deletion and induced subgraphs are Mathlib's `SimpleGraph` API.

Every theorem here is stated verbatim from the `MatroidReconst` library; `Solution.lean`
re-exports that library and the kernel comparator checks that each statement matches.
-/

@[expose] public section

namespace MatroidReconst

section Defs

open Set Matroid

/-- A bundled matroid isomorphism `MatroidIso M N` between two Mathlib matroids `M : Matroid α`
and `N : Matroid β`: a bijection `toEquiv : M.E ≃ N.E` between their ground sets
preserving independence of subsets of the ground set. -/
structure MatroidIso {α β : Type*} (M : Matroid α) (N : Matroid β) where
  toEquiv : M.E ≃ N.E
  indep_iff' : ∀ I : Set M.E, M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (toEquiv '' I))


/-- A family `H` of `r`-subsets of a finite ground type `α` satisfies the **sparse paving**
condition if every member of `H` has cardinality `r`, any two distinct members of `H`
satisfy `(h₁ ∩ h₂).card + 2 ≤ r` (equivalently `|h₁ ∩ h₂| ≤ r - 2` in `ℤ`, forcing
`|H| ≤ 1` when `r < 2` without `ℕ`-subtraction truncation), and at least one `r`-subset of `α`
lies outside `H`. -/
structure IsSparsePaving {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (H : Finset (Finset α)) : Prop where
  card_eq : ∀ h ∈ H, h.card = r
  inter_le : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → (h₁ ∩ h₂).card + 2 ≤ r
  exists_base : ∃ B : Finset α, B.card = r ∧ B ∉ H

/-- The basis exchange property holds for the `r`-subsets outside any sparse paving family `H`. -/
theorem IsSparsePaving.exchangeProperty {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (hSP : IsSparsePaving r H) :
    Matroid.ExchangeProperty (fun B : Set α => ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) := sorry

/-- The sparse paving matroid on `α` whose bases are the `r`-subsets outside `H`. -/
def sparsePavingMatroid {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (hSP : IsSparsePaving r H) : Matroid α where
  E := Set.univ
  IsBase B := ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H
  Indep I := ∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ I ⊆ B
  indep_iff' _ := Iff.rfl
  exists_isBase :=
    let ⟨B, hcard, hH⟩ := hSP.exists_base
    ⟨(B : Set α), B, rfl, hcard, hH⟩
  isBase_exchange := hSP.exchangeProperty
  maximality X _ I hI hIX :=
    (Set.toFinite {K : Set α | (∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H)
      ∧ K ⊆ B) ∧ K ⊆ X}).exists_le_maximal ⟨hI, hIX⟩
  subset_ground _ _ := Set.subset_univ _

section SparsePavingAPI

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {H : Finset (Finset α)}

/-- The family `H` contains a 4-cycle in its 1-point intersection graph: four members
`a, b, c, d ∈ H` with `a ≠ c`, `b ≠ d`, and `|a ∩ b| = |b ∩ c| = |c ∩ d| = |d ∩ a| = 1`. -/
def HasOnePtFourCycle {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H,
    a ≠ c ∧ b ≠ d ∧
    (a ∩ b).card = 1 ∧ (b ∩ c).card = 1 ∧ (c ∩ d).card = 1 ∧ (d ∩ a).card = 1

/-- Any matroid isomorphism between two sparse paving matroids of the same rank `r`
preserves `HasOnePtFourCycle` of their circuit-hyperplane families. -/
theorem IsSparsePaving.iso_preserves_hasOnePtFourCycle
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (e : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    HasOnePtFourCycle H₁ ↔ HasOnePtFourCycle H₂ := sorry

end SparsePavingAPI

end Defs

section Counterexample

open Set Matroid

/-- Helper constructor for a 4-element subset of `Fin 8`. -/
abbrev quad (a b c d : Fin 8) : Finset (Fin 8) := {a, b, c, d}

/-- The 7 circuit-hyperplanes of `M₁`: `0123, 0145, 0246, 1247, 1356, 3467, 2357`. -/
def H₁ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 2 3 5 7 }

/-- The 7 circuit-hyperplanes of `M₂`: `0123, 0145, 0246, 1247, 1356, 3467, 0357`. -/
def H₂ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 0 3 5 7 }

/-- `H₁` satisfies the sparse paving condition at rank 4. -/
theorem H₁_isSparsePaving : IsSparsePaving 4 H₁ := sorry

/-- `H₂` satisfies the sparse paving condition at rank 4. -/
theorem H₂_isSparsePaving : IsSparsePaving 4 H₂ := sorry

/-- The first 8-element rank-4 sparse paving matroid `M₁`. -/
def M₁ : Matroid (Fin 8) := sparsePavingMatroid H₁_isSparsePaving

/-- The second 8-element rank-4 sparse paving matroid `M₂`. -/
def M₂ : Matroid (Fin 8) := sparsePavingMatroid H₂_isSparsePaving

theorem M₁_eRank : M₁.eRank = 4 := sorry

theorem M₂_eRank : M₂.eRank = 4 := sorry

/-- Build a permutation of `Fin 8` from an explicit forward table `f` and inverse table `g`. -/
def mkPerm8 (f g : Fin 8 → Fin 8)
    (hl : ∀ x : Fin 8, g (f x) = x) (hr : ∀ x : Fin 8, f (g x) = x) : Equiv.Perm (Fin 8) where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr

/-- Table lookup helper for `Fin 8 → Fin 8`. -/
def lut8 (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 8) : Fin 8 → Fin 8
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7

/-- The deck-aligning permutation `s : Fin 8 ≃ Fin 8` for `(M₁, M₂)`:
`0↦5, 1↦1, 2↦0, 3↦4, 4↦3, 5↦7, 6↦6, 7↦2`. -/
def sPerm : Equiv.Perm (Fin 8) :=
  mkPerm8 (lut8 5 1 0 4 3 7 6 2) (lut8 2 1 7 4 3 0 6 5) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

/-- **Headline refutation of Oxley Problem 15.4.3**: two matroids on `Fin 8` with ground set
`Set.univ` whose single-element deletions and contractions are pairwise isomorphic, while the
matroids themselves are not isomorphic. -/
theorem oxley_15_4_3_refuted :
    ∃ (M N : Matroid (Fin 8)),
      M.E = Set.univ ∧ N.E = Set.univ ∧
      (∀ e : Fin 8, Nonempty (MatroidIso (M ＼ {e}) (N ＼ {e})) ∧ Nonempty (MatroidIso (M ／ {e}) (N ／ {e}))) ∧
      ¬ Nonempty (MatroidIso M N) := sorry

end Counterexample

section Rep

open Set Matroid Matrix

/-- A family of vectors `v : α → V` in an `F`-vector space `V` represents a matroid `M : Matroid α`
(with ground set `Set.univ`) if the independent sets of `M` coincide with the `F`-linearly
independent subfamilies of `v`. -/
def IsVectorRep (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {α : Type*} (M : Matroid α) (v : α → V) : Prop :=
  M.E = Set.univ ∧ ∀ I : Set α, M.Indep I ↔ LinearIndependent F (fun x : I => v x.1)

/-- A matroid `M : Matroid α` is representable over a field `F` if it admits a vector
representation in `Fin r → F` for some `r : ℕ`. -/
def IsRepresentableOver (F : Type*) [Field F] {α : Type*} (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (v : α → (Fin r → F)), IsVectorRep F M v

/-- Explicit computable `4 × 4` determinant over any commutative ring `R`, taking 4 column vectors
`c₀ c₁ c₂ c₃ : Fin 4 → R`. -/
def det4 {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : Fin 4 → R) : R :=
  let a := c₀ 0; let b := c₁ 0; let c := c₂ 0; let d := c₃ 0
  let e := c₀ 1; let f := c₁ 1; let g := c₂ 1; let h := c₃ 1
  let i := c₀ 2; let j := c₁ 2; let k := c₂ 2; let l := c₃ 2
  let m := c₀ 3; let n := c₁ 3; let o := c₂ 3; let p := c₃ 3
  a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n))
  - b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m))
  + c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m))
  - d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m))

/-- The 8 integer affine points in `ℤ³` from Table 2 realizing `M₁`:
`(0,0,0), (2,0,0), (0,3,0), (1,2,0), (0,0,2), (1,0,2), (0,2,2), (2,3,-2)`. -/
def m1PointZ : Fin 8 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![2, 0, 0]
  | ⟨2, _⟩ => ![0, 3, 0]
  | ⟨3, _⟩ => ![1, 2, 0]
  | ⟨4, _⟩ => ![0, 0, 2]
  | ⟨5, _⟩ => ![1, 0, 2]
  | ⟨6, _⟩ => ![0, 2, 2]
  | ⟨7, _⟩ => ![2, 3, -2]

/-- Projective lift `(1, x, y, z) ∈ ℤ⁴` of the 8 integer points realizing `M₁`. -/
def m1VecZ : Fin 8 → Fin 4 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0, 0]
  | ⟨1, _⟩ => ![1, 2, 0, 0]
  | ⟨2, _⟩ => ![1, 0, 3, 0]
  | ⟨3, _⟩ => ![1, 1, 2, 0]
  | ⟨4, _⟩ => ![1, 0, 0, 2]
  | ⟨5, _⟩ => ![1, 1, 0, 2]
  | ⟨6, _⟩ => ![1, 0, 2, 2]
  | ⟨7, _⟩ => ![1, 2, 3, -2]

/-- Cast of `m1VecZ` into any field `F`. -/
def m1Vec (F : Type*) [Field F] (e : Fin 8) : Fin 4 → F :=
  fun i => (m1VecZ e i : F)

end Rep

section Greenwell

open Set SimpleGraph

/-- A simple graph has no isolated vertices if every vertex has at least one neighbor. -/
def NoIsolatedVertices {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

/-- Two finite simple graphs have the same **edge-deleted deck** if there is a bijection between
their edges matching their single-edge deletions up to graph isomorphism. -/
def HasSameEdgeDeck {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ β : G.edgeFinset ≃ H.edgeFinset,
    ∀ e : G.edgeFinset, Nonempty ((G.deleteEdges {e.1}) ≃g (H.deleteEdges {(β e).1}))

/-- Two finite simple graphs have the same **vertex-deleted deck** if there is a bijection between
their vertices matching their single-vertex deletions up to graph isomorphism. -/
def HasSameVertexDeck {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ β : V ≃ W,
    ∀ v : V, Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g (H.induce ({β v}ᶜ : Set W)))

end Greenwell

section Struct

open Set Matroid

/-- Two matroids `M : Matroid α` and `N : Matroid β` have the same **ambient-label aligned minor
deck** under an ambient-type bijection `s : α ≃ β` if for every ambient label `e : α`, both
`MatroidIso (M ＼ {e}) (N ＼ {s e})` and `MatroidIso (M ／ {e}) (N ／ {s e})` are inhabited. When
`M.E = Set.univ` and `N.E = Set.univ`, this coincides with the ground-set aligned minor deck of
Oxley Problem 15.4.3; on proper-ground matroids (`M.E ⊂ Set.univ`) it tests deletions/contractions
at ambient labels outside `M.E` as well. -/
def HasAlignedDeck {α β : Type*} (M : Matroid α) (N : Matroid β) (s : α ≃ β) : Prop :=
  ∀ e : α, Nonempty (MatroidIso (M ＼ {e}) (N ＼ {s e})) ∧ Nonempty (MatroidIso (M ／ {e}) (N ／ {s e}))

/-- **General rank recovery**: if `M` and `N` on finite ground sets of size `≥ 2` share an aligned
minor deck under `s`, then `M.eRank = N.eRank`. -/
theorem HasAlignedDeck.eRank_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) : M.eRank = N.eRank := sorry

/-- The independence axioms of the truncation of a matroid `M` of rank at least `1`: the empty
set has size below the rank, and independent sets of size below the rank augment. -/
theorem truncate_indepAxioms {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) :
    (∅ : Set α).encard < M.eRank ∧
    ∀ ⦃I J : Set α⦄, (M.Indep I ∧ I.encard < M.eRank) →
      ¬ Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) I →
      Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) J →
      ∃ e ∈ J \ I, M.Indep (insert e I) ∧ (insert e I).encard < M.eRank := sorry

/-- The truncation of `M` (rank at least `1`): independent sets are the independent sets of `M`
of size strictly below the rank of `M`. -/
def truncate {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) : Matroid α :=
  (IndepMatroid.mk
    (E := M.E)
    (Indep := fun I => M.Indep I ∧ I.encard < M.eRank)
    (indep_empty := ⟨M.empty_indep, (truncate_indepAxioms M hr).1⟩)
    (indep_subset := fun _ _ hI hJI =>
      ⟨hI.1.subset hJI, lt_of_le_of_lt (Set.encard_le_encard hJI) hI.2⟩)
    (indep_aug := (truncate_indepAxioms M hr).2)
    (indep_maximal := fun X _ I hI hIX =>
      (Set.toFinite {K : Set α | (M.Indep K ∧ K.encard < M.eRank) ∧ K ⊆ X}).exists_le_maximal
        ⟨hI, hIX⟩)
    (subset_ground := fun _ hI => hI.1.subset_ground)).matroid

end Struct

section ERC

open Set Matroid SimpleGraph

/-- Statement of Conjecture 7 of the companion paper (Rank-3 Minor Reconstruction): every
rank-3 matroid on a finite ground type `Fin k` is minor-reconstructible. -/
def Rank3MinorReconstructible : Prop :=
  ∀ (k : ℕ) (M N : Matroid (Fin k)),
    M.E = Set.univ → N.E = Set.univ → M.eRank = 3 →
    HasAlignedDeck M N (Equiv.refl (Fin k)) → Nonempty (MatroidIso M N)

end ERC

section Pairs

open Set Matroid

/-- A matroid `M` is **point-transitive** if its automorphism group acts transitively on `M.E`. -/
def IsPointTransitive {α : Type*} (M : Matroid α) : Prop :=
  ∀ x y : M.E, ∃ φ : MatroidIso M M, φ.toEquiv x = y

/-- Circuit-hyperplanes of `matroidA` (8 non-bases, 62 bases). -/
def H_A : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 7,
    quad 1 2 3 7, quad 1 4 5 6, quad 2 5 6 7, quad 3 4 6 7 }

/-- Circuit-hyperplanes of `matroidB` (8 non-bases, 62 bases). -/
def H_B : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 5 6 7,
    quad 1 2 3 7, quad 1 4 5 6, quad 2 4 5 7, quad 3 4 6 7 }

theorem H_A_isSparsePaving : IsSparsePaving 4 H_A := sorry

theorem H_B_isSparsePaving : IsSparsePaving 4 H_B := sorry

/-- The point-transitive rank-4 sparse paving matroid with circuit-hyperplanes `H_A`. -/
def matroidA : Matroid (Fin 8) := sparsePavingMatroid H_A_isSparsePaving
/-- The point-transitive rank-4 sparse paving matroid with circuit-hyperplanes `H_B`. -/
def matroidB : Matroid (Fin 8) := sparsePavingMatroid H_B_isSparsePaving

theorem matroidA_eRank : matroidA.eRank = 4 := sorry
theorem matroidB_eRank : matroidB.eRank = 4 := sorry

/-- Circuit-hyperplanes of `matroidC` (7 non-bases, 63 bases). -/
def H_C : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 6,
    quad 1 2 6 7, quad 1 3 4 7, quad 2 3 5 7 }

/-- Circuit-hyperplanes of `matroidD` (7 non-bases, 63 bases). -/
def H_D : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 6,
    quad 1 3 4 7, quad 1 5 6 7, quad 2 3 5 7 }

theorem H_C_isSparsePaving : IsSparsePaving 4 H_C := sorry

theorem H_D_isSparsePaving : IsSparsePaving 4 H_D := sorry

/-- The rank-4 sparse paving matroid with circuit-hyperplanes `H_C`. -/
def matroidC : Matroid (Fin 8) := sparsePavingMatroid H_C_isSparsePaving
/-- The rank-4 sparse paving matroid with circuit-hyperplanes `H_D`. -/
def matroidD : Matroid (Fin 8) := sparsePavingMatroid H_D_isSparsePaving

theorem matroidC_eRank : matroidC.eRank = 4 := sorry
theorem matroidD_eRank : matroidD.eRank = 4 := sorry

/-- Deck-aligning permutation `sCD : Fin 8 ≃ Fin 8` for `(matroidC, matroidD)`. -/
def sCD : Equiv.Perm (Fin 8) :=
  mkPerm8 (lut8 0 1 3 5 2 4 6 7) (lut8 0 1 4 2 5 3 6 7) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

end Pairs

/-- **Proposition 4 of the companion paper (representability contrast)**:
1. `M₁` is representable over `ℚ` (and every `CharZero` field `F`) via the 8 explicit integer
   points `m1PointZ` in `ℤ³` lifted to `m1Vec F`, whose coplanar quadruples (`det4 = 0`) are
   precisely the 7 non-bases `H₁` lying on the 7 explicit affine planes in the proof
   of Proposition 4 for the points of Table 2.
2. `M₂` is not representable over any field `F` of any characteristic. -/
theorem paper_prop1_representability.{u} :
    IsRepresentableOver ℚ M₁ ∧
    (∀ (F : Type u) [Field F] [CharZero F], IsVectorRep F M₁ (m1Vec F)) ∧
    (∀ i₀ i₁ i₂ i₃ : Fin 8, i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
      (det4 (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃) = 0 ↔ quad i₀ i₁ i₂ i₃ ∈ H₁)) ∧
    ((∀ e ∈ quad 0 1 2 3, m1PointZ e 2 = 0) ∧
     (∀ e ∈ quad 0 1 4 5, m1PointZ e 1 = 0) ∧
     (∀ e ∈ quad 0 2 4 6, m1PointZ e 0 = 0) ∧
     (∀ e ∈ quad 1 2 4 7, 3 * m1PointZ e 0 + 2 * m1PointZ e 1 + 3 * m1PointZ e 2 = 6) ∧
     (∀ e ∈ quad 1 3 5 6, 2 * m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 4) ∧
     (∀ e ∈ quad 2 3 5 7, m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 3) ∧
     (∀ e ∈ quad 3 4 6 7, 2 * m1PointZ e 0 + m1PointZ e 2 = 2)) ∧
    (∀ (F : Type u) [Field F], ¬ IsRepresentableOver F M₂) := sorry

/-- **Proposition 5 of the companion paper (structural boundaries, truncation invariance,
Greenwell's theorem, and ERC reductions)**:
1. Every finite matroid on `n ≥ 2` elements of rank `≤ 2`, corank `≤ 2`, or containing a loop or
   coloop is minor-reconstructible from its aligned minor deck.
2. Truncation preserves aligned minor decks under the same ground bijection `s` (for rank `≥ 2`
   and `n ≥ 2` elements).
3. Greenwell's theorem (1971), proved unconditionally without Conjecture 7: for finite simple
   graphs `G, H` where `G` has no isolated vertices and at least 4 edges, equal edge-deleted decks
   imply that `H` has no isolated vertices and `G, H` have the same vertex-deleted deck.
4. Conditional graph-reconstruction reductions assuming Conjecture 7 (`Rank3MinorReconstructible`):
   any two finite simple graphs `G, H` with at least 2 edges sharing both edge-deleted and
   vertex-deleted decks are isomorphic, and any two finite simple graphs `G, H` where `G` has no
   isolated vertices and at least 4 edges sharing their edge-deleted decks are isomorphic
   (Harary's Edge Reconstruction Conjecture in that range). -/
theorem paper_prop2_rank2_trunc_erc :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M✶.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α →
      HasAlignedDeck M N s → (∃ e : α, M.IsLoop e) → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α →
      HasAlignedDeck M N s → (∃ e : α, M.IsColoop e) → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β} {s : α ≃ β}
      (hM : M.E = Set.univ) (hN : N.E = Set.univ) (h2 : 2 ≤ Fintype.card α)
      (hrM : 2 ≤ M.eRank) (hdeck : HasAlignedDeck M N s),
      HasAlignedDeck
        (truncate M (le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM))
        (truncate N (hdeck.eRank_eq hM hN h2 ▸ le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM)) s) ∧
    (∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj],
      NoIsolatedVertices G → 4 ≤ G.edgeFinset.card →
      HasSameEdgeDeck G H → NoIsolatedVertices H ∧ HasSameVertexDeck G H) ∧
    (Rank3MinorReconstructible →
      ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj],
        2 ≤ G.edgeFinset.card → HasSameEdgeDeck G H → HasSameVertexDeck G H →
        Nonempty (G ≃g H)) ∧
    (Rank3MinorReconstructible →
      ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj],
        NoIsolatedVertices G → 4 ≤ G.edgeFinset.card →
        HasSameEdgeDeck G H → Nonempty (G ≃g H)) := sorry

/-- **Proposition 6 of the companion paper (minimality of `n = 8` and three eight-element failing
pairs)**:
1. Every finite matroid on `2 ≤ n ≤ 7` elements is minor-reconstructible from its aligned minor
   deck, so `n = 8` is the minimum ground-set size of a counterexample to Problem 15.4.3.
2. The rank-4 sparse paving pairs `(M₁, M₂)`, `(matroidA, matroidB)` and `(matroidC, matroidD)`
   on `Fin 8` share aligned minor decks, comprise 6 pairwise non-isomorphic matroids, have
   automorphism-group orders `(1, 4, 32, 8, 3, 3)`, and all truncate to `U_{3,8}`.
3. Matroid duality is an involution on ambient-label aligned-deck failing pairs (`HasAlignedDeck`
   over arbitrary ambient types `α, β : Type` and ambient bijections `s : α ≃ β`, coinciding with
   the ground-set aligned minor deck for full-ground presentations `M.E = Set.univ`, `N.E = Set.univ`). -/
theorem paper_prop3_min_size_and_n8_pairs :
    (∀ n : ℕ, 2 ≤ n → n ≤ 7 →
      ∀ (M N : Matroid (Fin n)), M.E = Set.univ → N.E = Set.univ →
        ∀ s : Fin n ≃ Fin n, HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (M₁.eRank = 4 ∧ M₂.eRank = 4 ∧ matroidA.eRank = 4 ∧ matroidB.eRank = 4 ∧
      matroidC.eRank = 4 ∧ matroidD.eRank = 4) ∧
    (H₁.card = 7 ∧ H₂.card = 7 ∧ H_A.card = 8 ∧ H_B.card = 8 ∧ H_C.card = 7 ∧ H_D.card = 7) ∧
    ((Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₁)).card = 63 ∧
     (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₂)).card = 63 ∧
     (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_A)).card = 62 ∧
     (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_B)).card = 62 ∧
     (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_C)).card = 63 ∧
     (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_D)).card = 63) ∧
    (HasAlignedDeck M₁ M₂ sPerm ∧
     HasAlignedDeck matroidA matroidB (Equiv.refl (Fin 8)) ∧
     HasAlignedDeck matroidC matroidD sCD) ∧
    (¬ Nonempty (MatroidIso M₁ M₂) ∧
     ¬ Nonempty (MatroidIso M₁ matroidA) ∧ ¬ Nonempty (MatroidIso M₁ matroidB) ∧
     ¬ Nonempty (MatroidIso M₁ matroidC) ∧ ¬ Nonempty (MatroidIso M₁ matroidD) ∧
     ¬ Nonempty (MatroidIso M₂ matroidA) ∧ ¬ Nonempty (MatroidIso M₂ matroidB) ∧
     ¬ Nonempty (MatroidIso M₂ matroidC) ∧ ¬ Nonempty (MatroidIso M₂ matroidD) ∧
     ¬ Nonempty (MatroidIso matroidA matroidB) ∧
     ¬ Nonempty (MatroidIso matroidA matroidC) ∧ ¬ Nonempty (MatroidIso matroidA matroidD) ∧
     ¬ Nonempty (MatroidIso matroidB matroidC) ∧ ¬ Nonempty (MatroidIso matroidB matroidD) ∧
     ¬ Nonempty (MatroidIso matroidC matroidD)) ∧
    (Nat.card (MatroidIso M₁ M₁) = 1 ∧ Nat.card (MatroidIso M₂ M₂) = 4 ∧
     Nat.card (MatroidIso matroidA matroidA) = 32 ∧ Nat.card (MatroidIso matroidB matroidB) = 8 ∧
     Nat.card (MatroidIso matroidC matroidC) = 3 ∧ Nat.card (MatroidIso matroidD matroidD) = 3) ∧
    (IsPointTransitive matroidA ∧ IsPointTransitive matroidB) ∧
    (∀ I : Set (Fin 8),
      ((truncate M₁ (by rw [M₁_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate M₂ (by rw [M₂_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidA (by rw [matroidA_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidB (by rw [matroidB_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidC (by rw [matroidC_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidD (by rw [matroidD_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3)) ∧
    (∀ {α β : Type} {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      (HasAlignedDeck M N s ∧ ¬ Nonempty (MatroidIso M N)) ↔
        (HasAlignedDeck M✶ N✶ s ∧ ¬ Nonempty (MatroidIso M✶ N✶))) := sorry

end MatroidReconst
