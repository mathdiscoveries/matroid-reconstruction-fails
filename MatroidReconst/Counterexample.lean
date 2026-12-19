/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# The 8-Element Counterexample to Oxley Problem 15.4.3 (`MatroidReconst.Counterexample`)

Unconditional Lean 4 formalization: two non-isomorphic rank-4
sparse paving matroids `M₁` and `M₂` on `Fin 8` (each with 63 bases and 7 circuit-hyperplanes),
together with the deck-aligning relabeling `N := M₂.mapEquiv sPerm.symm`, proving:

1. Both `M₁` and `M₂` are genuine Mathlib `Matroid (Fin 8)` instances of rank 4 on `Set.univ`,
   with 63 bases, 7 non-bases, and no loops or coloops.
2. `¬ Nonempty (M₁ ≃i M₂)` and `¬ Nonempty (M₁ ≃i N)`, proved cleanly via the 1-point
   intersection 4-cycle invariant on non-bases (`HasOnePtFourCycle`).
3. For every `e : Fin 8`, explicit bijections witness `(M₁ ＼ {e}) ≃i (N ＼ {e})` and
   `(M₁ ／ {e}) ≃i (N ／ {e})`.
4. **Headline Refutation (`oxley_15_4_3_refuted`)**: Oxley *Matroid Theory* Problem 15.4.3
   (Brylawski 1986a / Miller 1997 Minor Reconstruction Conjecture) is FALSE.
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid

/-! ## 1. The Two 7-Element Non-Basis Families on `Fin 8` -/

/-- Helper constructor for a 4-element subset of `Fin 8`. -/
abbrev quad (a b c d : Fin 8) : Finset (Fin 8) := {a, b, c, d}

/-- The 7 circuit-hyperplanes (4-element non-bases) of `M₁`:
`0123, 0145, 0246, 1247, 1356, 3467, 2357`. -/
def H₁ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 2 3 5 7 }

/-- The 7 circuit-hyperplanes (4-element non-bases) of `M₂`:
`0123, 0145, 0246, 1247, 1356, 3467, 0357`. -/
def H₂ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 0 3 5 7 }

theorem H₁_card : H₁.card = 7 := by decide

theorem H₂_card : H₂.card = 7 := by decide

/-- `H₁` satisfies the sparse paving condition at rank 4. -/
theorem H₁_isSparsePaving : IsSparsePaving 4 H₁ where
  card_eq h hh := by
    simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 4, by decide⟩

/-- `H₂` satisfies the sparse paving condition at rank 4. -/
theorem H₂_isSparsePaving : IsSparsePaving 4 H₂ where
  card_eq h hh := by
    simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 4, by decide⟩

/-- The first 8-element rank-4 sparse paving matroid `M₁`. -/
def M₁ : Matroid (Fin 8) := sparsePavingMatroid H₁_isSparsePaving

/-- The second 8-element rank-4 sparse paving matroid `M₂`. -/
def M₂ : Matroid (Fin 8) := sparsePavingMatroid H₂_isSparsePaving

/-! ## 2. Basic Structural Properties of `M₁` and `M₂` -/

theorem M₁_ground : M₁.E = Set.univ := rfl

theorem M₂_ground : M₂.E = Set.univ := rfl

theorem M₁_eRank : M₁.eRank = 4 := sparsePavingMatroid_eRank H₁_isSparsePaving

theorem M₂_eRank : M₂.eRank = 4 := sparsePavingMatroid_eRank H₂_isSparsePaving

/-- Helper: counting 4-element subsets of `Fin 8` outside a 7-element family `H` of 4-subsets
gives `C(8, 4) - 7 = 70 - 7 = 63`. -/
private theorem card_bases_of_seven_quads {H : Finset (Finset (Fin 8))}
    (hcard : ∀ h ∈ H, h.card = 4) (hH : H.card = 7) :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H)).card = 63 := by
  have hEq :
      Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H) =
        Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) \ H := by
    ext B
    simp [Finset.mem_powersetCard, Finset.mem_sdiff]
  have hSub : H ⊆ Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) := by
    intro h hh
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ h, hcard h hh⟩
  rw [hEq, Finset.card_sdiff_of_subset hSub, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hH]
  decide

theorem M₁_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₁)).card = 63 :=
  card_bases_of_seven_quads H₁_isSparsePaving.card_eq H₁_card

theorem M₂_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₂)).card = 63 :=
  card_bases_of_seven_quads H₂_isSparsePaving.card_eq H₂_card

/-- Every element of `Fin 8` is avoided by a basis of `M₁` (and of `M₂`). -/
theorem H₁_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₁ ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩

theorem H₂_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₂ ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩

/-- Every element of `Fin 8` lies in a basis of `M₁` (and of `M₂`). -/
theorem H₁_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₁ ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

theorem H₂_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₂ ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

theorem M₁_no_loops (e : Fin 8) : ¬ M₁.IsLoop e :=
  sparsePavingMatroid_not_isLoop H₁_isSparsePaving (H₁_exists_base_containing e)

theorem M₂_no_loops (e : Fin 8) : ¬ M₂.IsLoop e :=
  sparsePavingMatroid_not_isLoop H₂_isSparsePaving (H₂_exists_base_containing e)

theorem M₁_no_coloops (e : Fin 8) : ¬ M₁.IsColoop e :=
  sparsePavingMatroid_not_isColoop H₁_isSparsePaving (H₁_exists_base_avoiding e)

theorem M₂_no_coloops (e : Fin 8) : ¬ M₂.IsColoop e :=
  sparsePavingMatroid_not_isColoop H₂_isSparsePaving (H₂_exists_base_avoiding e)

/-! ## 3. Deck-Aligning Relabeling Permutation `sPerm` and Matroid `N` -/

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

/-- The deck-aligning permutation `s : Fin 8 ≃ Fin 8`:
`0↦5, 1↦1, 2↦0, 3↦4, 4↦3, 5↦7, 6↦6, 7↦2`. -/
def sPerm : Equiv.Perm (Fin 8) :=
  mkPerm8 (lut8 5 1 0 4 3 7 6 2) (lut8 2 1 7 4 3 0 6 5) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

/-- The relabeled copy `N := M₂.mapEquiv sPerm.symm`, aligning the cards of every element
`e : Fin 8` of `M₁` with the cards of the same element `e` of `N`. -/
def N : Matroid (Fin 8) := M₂.mapEquiv sPerm.symm

theorem N_ground : N.E = Set.univ := by
  simp [N, M₂_ground]

/-- `N` is isomorphic to `M₂`. -/
def N_iso_M₂ : N ≃i M₂ := (MatroidIso.mapEquiv M₂ sPerm.symm).symm

theorem N_eRank : N.eRank = 4 := by
  obtain ⟨B, hB⟩ := M₂.exists_isBase
  have hB' : N.IsBase (sPerm.symm '' B) := by
    rw [N, Matroid.mapEquiv_isBase_iff]
    simpa [Set.image_image] using hB
  rw [← hB'.encard_eq_eRank, sPerm.symm.injective.encard_image, hB.encard_eq_eRank, M₂_eRank]

/-! ## 4. Non-Isomorphism via the 1-Point Intersection 4-Cycle Invariant -/

/-- `H₂` contains the 1-point intersection 4-cycle `0246 - 1356 - 1247 - 0357 - 0246`. -/
theorem hasOnePtFourCycle_H₂ : HasOnePtFourCycle H₂ :=
  ⟨quad 0 2 4 6, by decide,
   quad 1 3 5 6, by decide,
   quad 1 2 4 7, by decide,
   quad 0 3 5 7, by decide,
   by decide⟩

/-- Indexing the 7 circuit-hyperplanes of `M₁` by `Fin 7`. -/
def h1Row : Fin 7 → Finset (Fin 8)
  | ⟨0, _⟩ => quad 0 1 2 3
  | ⟨1, _⟩ => quad 0 1 4 5
  | ⟨2, _⟩ => quad 0 2 4 6
  | ⟨3, _⟩ => quad 1 2 4 7
  | ⟨4, _⟩ => quad 1 3 5 6
  | ⟨5, _⟩ => quad 3 4 6 7
  | ⟨6, _⟩ => quad 2 3 5 7

/-- Explicit 1-point intersection adjacency relation on the 7 circuit-hyperplanes of `M₁`:
the path `0 — 5 — 1 — 6 — 2 — 4 — 3` (indices in `h1Row`). -/
def h1Adj (i j : Fin 7) : Bool :=
  (i == 0 && j == 5) || (i == 5 && j == 0) ||
  (i == 5 && j == 1) || (i == 1 && j == 5) ||
  (i == 1 && j == 6) || (i == 6 && j == 1) ||
  (i == 6 && j == 2) || (i == 2 && j == 6) ||
  (i == 2 && j == 4) || (i == 4 && j == 2) ||
  (i == 4 && j == 3) || (i == 3 && j == 4)

theorem mem_H₁_exists_h1Row {h : Finset (Fin 8)} (hh : h ∈ H₁) : ∃ i : Fin 7, h = h1Row i := by
  simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

theorem h1Row_inter_eq_one_imp_h1Adj (i j : Fin 7)
    (h : (h1Row i ∩ h1Row j).card = 1) : h1Adj i j = true := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- `H₁` has NO 1-point intersection 4-cycle (its 1-point intersection graph is a path of length 6). -/
theorem not_hasOnePtFourCycle_H₁ : ¬ HasOnePtFourCycle H₁ := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hac, hbd, hab, hbc, hcd, hda⟩
  obtain ⟨ia, rfl⟩ := mem_H₁_exists_h1Row ha
  obtain ⟨ib, rfl⟩ := mem_H₁_exists_h1Row hb
  obtain ⟨ic, rfl⟩ := mem_H₁_exists_h1Row hc
  obtain ⟨id, rfl⟩ := mem_H₁_exists_h1Row hd
  have hne_ac : ia ≠ ic := fun h => hac (h ▸ rfl)
  have hne_bd : ib ≠ id := fun h => hbd (h ▸ rfl)
  have h1 : h1Adj ia ib = true := h1Row_inter_eq_one_imp_h1Adj ia ib hab
  have h2 : h1Adj ib ic = true := h1Row_inter_eq_one_imp_h1Adj ib ic hbc
  have h3 : h1Adj ic id = true := h1Row_inter_eq_one_imp_h1Adj ic id hcd
  have h4 : h1Adj id ia = true := h1Row_inter_eq_one_imp_h1Adj id ia hda
  have hno : ∀ i j k l : Fin 7,
      i ≠ k → j ≠ l → h1Adj i j = true → h1Adj j k = true →
      h1Adj k l = true → h1Adj l i = true → False := by decide
  exact hno ia ib ic id hne_ac hne_bd h1 h2 h3 h4

/-- `M₁` and `M₂` are NOT isomorphic. -/
theorem M₁_not_iso_M₂ : ¬ Nonempty (M₁ ≃i M₂) := by
  rintro ⟨e⟩
  have hiff := H₁_isSparsePaving.iso_preserves_hasOnePtFourCycle H₂_isSparsePaving e
  exact not_hasOnePtFourCycle_H₁ (hiff.mpr hasOnePtFourCycle_H₂)

/-- `M₁` and `N` are NOT isomorphic. -/
theorem M₁_not_iso_N : ¬ Nonempty (M₁ ≃i N) := by
  rintro ⟨e⟩
  exact M₁_not_iso_M₂ ⟨e.trans N_iso_M₂⟩

/-! ## 5. Card-for-Card Minor Deck Agreement (All 16 Cards) -/

/-- Explicit permutation witnessing `(M₁ ＼ {e}) ≃i (M₂ ＼ {sPerm e})` for each `e : Fin 8`. -/
def delPerm : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 5 3 0 4 1 6 7 2) (lut8 2 4 7 1 3 0 5 6) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 2 1 0 3 4 5 6 7) (lut8 2 1 0 3 4 5 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 2 4 0 3 1 7 6 5) (lut8 2 4 0 3 1 7 6 5) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 0 1 5 4 3 2 7 6) (lut8 0 1 5 4 3 2 7 6) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 5 0 1 4 3 2 6 7) (lut8 1 2 5 4 3 0 6 7) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 2 4 0 6 1 7 3 5) (lut8 2 4 0 6 1 7 3 5) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 2 1 0 3 4 7 6 5) (lut8 2 1 0 3 4 7 6 5) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 3 5 6 1 7 0 4 2) (lut8 5 3 7 0 6 1 2 4) (by decide) (by decide)

/-- Explicit permutation witnessing `(M₁ ／ {e}) ≃i (M₂ ／ {sPerm e})` for each `e : Fin 8`. -/
def conPerm : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 5 0 1 4 3 7 6 2) (lut8 1 2 7 4 3 0 6 5) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 2 1 0 3 4 7 6 5) (lut8 2 1 0 3 4 7 6 5) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 3 6 7 4 5 2 0 1) (lut8 6 7 5 0 3 4 1 2) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 0 1 5 4 3 2 7 6) (lut8 0 1 5 4 3 2 7 6) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 0 3 1 4 5 7 6 2) (lut8 0 2 7 1 3 4 6 5) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 5 3 0 4 1 6 7 2) (lut8 2 4 7 1 3 0 5 6) (by decide) (by decide)

theorem delPerm_apply_self (e : Fin 8) : delPerm e e = sPerm e := by
  fin_cases e <;> decide

theorem conPerm_apply_self (e : Fin 8) : conPerm e e = sPerm e := by
  fin_cases e <;> decide

theorem delPerm_maps_nonbases (e : Fin 8) :
    (H₁.filter (fun h => e ∉ h)).image (Finset.image (delPerm e)) =
      H₂.filter (fun h => sPerm e ∉ h) := by
  fin_cases e <;> decide

theorem conPerm_maps_nonbases (e : Fin 8) :
    (H₁.filter (fun h => e ∈ h)).image (Finset.image (conPerm e)) =
      H₂.filter (fun h => sPerm e ∈ h) := by
  fin_cases e <;> decide

/-- For every `e : Fin 8`, the deletion card `M₁ ＼ {e}` is isomorphic to `M₂ ＼ {sPerm e}`. -/
def deck_deletions_iso_M₂ (e : Fin 8) : (M₁ ＼ {e}) ≃i (M₂ ＼ {sPerm e}) :=
  sparsePaving_deleteElem_iso H₁_isSparsePaving H₂_isSparsePaving
    (H₁_exists_base_avoiding e) (H₂_exists_base_avoiding (sPerm e))
    (delPerm e) (delPerm_apply_self e) (delPerm_maps_nonbases e)

/-- For every `e : Fin 8`, the contraction card `M₁ ／ {e}` is isomorphic to `M₂ ／ {sPerm e}`. -/
def deck_contractions_iso_M₂ (e : Fin 8) : (M₁ ／ {e}) ≃i (M₂ ／ {sPerm e}) :=
  sparsePaving_contractElem_iso H₁_isSparsePaving H₂_isSparsePaving
    (H₁_exists_base_containing e) (H₂_exists_base_containing (sPerm e))
    (conPerm e) (conPerm_apply_self e) (conPerm_maps_nonbases e)

theorem N_deleteElem_eq_mapEquiv (e : Fin 8) :
    (M₂ ＼ {sPerm e}).mapEquiv sPerm.symm = N ＼ {e} := by
  rw [N, ← mapEquiv_deleteElem M₂ sPerm.symm (sPerm e)]
  simp

theorem N_contractElem_eq_mapEquiv (e : Fin 8) :
    (M₂ ／ {sPerm e}).mapEquiv sPerm.symm = N ／ {e} := by
  rw [N, ← mapEquiv_contractElem M₂ sPerm.symm (sPerm e)]
  simp

/-- For every `e : Fin 8`, `N ＼ {e}` is isomorphic to `M₂ ＼ {sPerm e}`. -/
def N_deleteElem_iso_M₂ (e : Fin 8) : (M₂ ＼ {sPerm e}) ≃i (N ＼ {e}) :=
  MatroidIso.ofMapEquiv (N_deleteElem_eq_mapEquiv e)

/-- For every `e : Fin 8`, `N ／ {e}` is isomorphic to `M₂ ／ {sPerm e}`. -/
def N_contractElem_iso_M₂ (e : Fin 8) : (M₂ ／ {sPerm e}) ≃i (N ／ {e}) :=
  MatroidIso.ofMapEquiv (N_contractElem_eq_mapEquiv e)

/-- For every `e : Fin 8`, the deletion card `M₁ ＼ {e}` is isomorphic to `N ＼ {e}`. -/
def deck_deletions_iso (e : Fin 8) : (M₁ ＼ {e}) ≃i (N ＼ {e}) :=
  (deck_deletions_iso_M₂ e).trans (N_deleteElem_iso_M₂ e)

/-- For every `e : Fin 8`, the contraction card `M₁ ／ {e}` is isomorphic to `N ／ {e}`. -/
def deck_contractions_iso (e : Fin 8) : (M₁ ／ {e}) ≃i (N ／ {e}) :=
  (deck_contractions_iso_M₂ e).trans (N_contractElem_iso_M₂ e)

/-! ## 6. Headline Theorem: Refutation of Oxley Problem 15.4.3 -/

/-- **Refutation of Oxley *Matroid Theory* Problem 15.4.3 (Brylawski 1986a / Miller 1997
Minor Reconstruction Conjecture)**: there exist two non-isomorphic matroids `M` and `N`
on the same 8-element ground set `Set.univ : Set (Fin 8)` such that for every element
`e : Fin 8`, both the single-element deletions `M ＼ {e} ≃i N ＼ {e}` and the
single-element contractions `M ／ {e} ≃i N ／ {e}` are isomorphic. -/
theorem oxley_15_4_3_refuted :
    ∃ (M N : Matroid (Fin 8)),
      M.E = Set.univ ∧ N.E = Set.univ ∧
      (∀ e : Fin 8, Nonempty (MatroidIso (M ＼ {e}) (N ＼ {e})) ∧ Nonempty (MatroidIso (M ／ {e}) (N ／ {e}))) ∧
      ¬ Nonempty (MatroidIso M N) :=
  ⟨M₁, N, M₁_ground, N_ground,
    fun e => ⟨⟨deck_deletions_iso e⟩, ⟨deck_contractions_iso e⟩⟩,
    M₁_not_iso_N⟩

/-! ## 7. Shared Fixed Data for the Later Modules

The circuit-hyperplane families of the four `n = 8` pair matroids, the deck-aligning
permutation `sCD`, and the integer realization of `M₁` live here, beside `quad`,
`lut8` and `mkPerm8`, so that every module elaborates them with the same auxiliary
numeral proofs and matchers as a one-file statement of the results. -/

/-- Circuit-hyperplanes of `matroidA` (8 non-bases, 62 bases). -/
def H_A : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 7,
    quad 1 2 3 7, quad 1 4 5 6, quad 2 5 6 7, quad 3 4 6 7 }

/-- Circuit-hyperplanes of `matroidB` (8 non-bases, 62 bases). -/
def H_B : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 5 6 7,
    quad 1 2 3 7, quad 1 4 5 6, quad 2 4 5 7, quad 3 4 6 7 }

/-- Circuit-hyperplanes of `matroidC` (7 non-bases, 63 bases). -/
def H_C : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 6,
    quad 1 2 6 7, quad 1 3 4 7, quad 2 3 5 7 }

/-- Circuit-hyperplanes of `matroidD` (7 non-bases, 63 bases). -/
def H_D : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 4, quad 0 1 3 5, quad 0 2 3 6, quad 0 4 5 6,
    quad 1 3 4 7, quad 1 5 6 7, quad 2 3 5 7 }

/-- Deck-aligning permutation `sCD : Fin 8 ≃ Fin 8` for `(matroidC, matroidD)`. -/
def sCD : Equiv.Perm (Fin 8) :=
  mkPerm8 (lut8 0 1 3 5 2 4 6 7) (lut8 0 1 4 2 5 3 6 7) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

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

end MatroidReconst
