/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Affirmative / Negative Definition Tests

Supplies an exact `∃ …, True` hypothesis-satisfiability witness for every theorem of `Challenge.lean` with
leading binders, and exercises the public definitions of `Challenge.lean` with affirmative and
negative kernel-checked tests (excluding the open conjecture `Rank3MinorReconstructible`, for
which neither a proof nor a refutation is claimed).
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid

section NonVacuityWitnesses

theorem exchangeProperty_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (r : ℕ) (H : Finset (Finset α))
      (_ : IsSparsePaving r H), True :=
  ⟨Fin 8, inferInstance, inferInstance, 4, H₁, H₁_isSparsePaving, trivial⟩

theorem iso_preserves_hasOnePtFourCycle_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (r : ℕ) (H₁ : Finset (Finset α))
      (H₂ : Finset (Finset α)) (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
      (_ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)), True :=
  ⟨Fin 8, inferInstance, inferInstance, 4, H₁, H₁, H₁_isSparsePaving, H₁_isSparsePaving,
    MatroidIso.refl _, trivial⟩

theorem eRank_eq_nonvacuous :
    ∃ (α : Type) (β : Type) (_ : Fintype α) (_ : Fintype β) (M : Matroid α) (N : Matroid β)
      (s : α ≃ β) (_ : M.E = Set.univ) (_ : N.E = Set.univ) (_ : 2 ≤ Fintype.card α)
      (_ : HasAlignedDeck M N s), True :=
  ⟨Fin 8, Fin 8, inferInstance, inferInstance, M₁, M₂, sPerm, M₁_ground, M₂_ground,
    by simp, M₁_M₂_hasAlignedDeck, trivial⟩

theorem truncate_indepAxioms_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (M : Matroid α) (_ : 1 ≤ M.eRank), True :=
  ⟨Fin 8, inferInstance, M₁, by rw [M₁_eRank]; norm_num, trivial⟩

end NonVacuityWitnesses

section DefinitionTests

/-! ### Sparse paving families and their matroids -/

theorem sanity_isSparsePaving_pos : IsSparsePaving 4 H₁ := H₁_isSparsePaving

/-- Two 4-sets meeting in 3 points violate the sparse paving intersection bound. -/
theorem sanity_isSparsePaving_neg :
    ¬ IsSparsePaving 4 ({quad 0 1 2 3, quad 0 1 2 4} : Finset (Finset (Fin 8))) := fun h => by
  have := h.inter_le (quad 0 1 2 3) (by decide) (quad 0 1 2 4) (by decide) (by decide)
  revert this
  decide

/-- At rank 1, two distinct singletons cannot both belong to a sparse paving family
(the additive bound `|h₁ ∩ h₂| + 2 ≤ 1` prevents `ℕ`-subtraction truncation). -/
theorem sanity_isSparsePaving_rank1_neg :
    ¬ IsSparsePaving 1 ({{(0 : Fin 3)}, {(1 : Fin 3)}} : Finset (Finset (Fin 3))) := fun h => by
  have := h.inter_le ({(0 : Fin 3)}) (by decide) ({(1 : Fin 3)}) (by decide) (by decide)
  revert this
  decide

theorem sanity_hasOnePtFourCycle_pos : HasOnePtFourCycle H₂ := hasOnePtFourCycle_H₂

theorem sanity_hasOnePtFourCycle_neg : ¬ HasOnePtFourCycle H₁ := not_hasOnePtFourCycle_H₁

theorem sanity_sparsePavingMatroid_pos :
    (sparsePavingMatroid H₁_isSparsePaving).IsBase ((quad 0 1 2 4 : Finset (Fin 8)) : Set (Fin 8)) :=
  (sparsePavingMatroid_isBase_coe H₁_isSparsePaving _).mpr (by decide)

theorem sanity_sparsePavingMatroid_neg :
    ¬ (sparsePavingMatroid H₁_isSparsePaving).IsBase
      ((quad 0 1 2 3 : Finset (Fin 8)) : Set (Fin 8)) := fun h =>
  absurd ((sparsePavingMatroid_isBase_coe H₁_isSparsePaving _).mp h) (by decide)

theorem sanity_quad_pos : (quad 0 1 2 3).card = 4 := by decide

theorem sanity_quad_neg : (quad 0 0 1 2).card ≠ 4 := by decide

theorem sanity_H₁_pos : quad 2 3 5 7 ∈ H₁ := by decide

theorem sanity_H₁_neg : quad 0 3 5 7 ∉ H₁ := by decide

theorem sanity_H₂_pos : quad 0 3 5 7 ∈ H₂ := by decide

theorem sanity_H₂_neg : quad 2 3 5 7 ∉ H₂ := by decide

theorem sanity_H_A_pos : quad 0 4 5 7 ∈ H_A := by decide

theorem sanity_H_A_neg : quad 0 5 6 7 ∉ H_A := by decide

theorem sanity_H_B_pos : quad 0 5 6 7 ∈ H_B := by decide

theorem sanity_H_B_neg : quad 0 4 5 7 ∉ H_B := by decide

theorem sanity_H_C_pos : quad 1 2 6 7 ∈ H_C := by decide

theorem sanity_H_C_neg : quad 1 5 6 7 ∉ H_C := by decide

theorem sanity_H_D_pos : quad 1 5 6 7 ∈ H_D := by decide

theorem sanity_H_D_neg : quad 1 2 6 7 ∉ H_D := by decide

/-! ### The six rank-4 matroids on `Fin 8` -/

theorem sanity_M₁_pos : M₁.eRank = 4 := M₁_eRank

theorem sanity_M₁_neg : ¬ M₁.IsLoop 0 := M₁_no_loops 0

theorem sanity_M₂_pos : M₂.eRank = 4 := M₂_eRank

theorem sanity_M₂_neg : ¬ Nonempty (M₁ ≃i M₂) := M₁_not_iso_M₂

theorem sanity_matroidA_pos : matroidA.eRank = 4 := matroidA_eRank

theorem sanity_matroidB_pos : matroidB.eRank = 4 := matroidB_eRank

theorem sanity_matroidA_matroidB_neg : ¬ Nonempty (matroidA ≃i matroidB) :=
  matroidA_not_iso_matroidB

theorem sanity_matroidC_pos : matroidC.eRank = 4 := matroidC_eRank

theorem sanity_matroidD_pos : matroidD.eRank = 4 := matroidD_eRank

theorem sanity_matroidC_matroidD_neg : ¬ Nonempty (matroidC ≃i matroidD) :=
  matroidC_not_iso_matroidD

/-! ### Isomorphisms, aligned decks and point-transitivity -/

theorem sanity_matroidIso_pos : Nonempty (M₁ ≃i M₁) := ⟨MatroidIso.refl M₁⟩

theorem sanity_matroidIso_neg : ¬ Nonempty (M₁ ≃i M₂) := M₁_not_iso_M₂

theorem sanity_hasAlignedDeck_pos : HasAlignedDeck M₁ M₂ sPerm := M₁_M₂_hasAlignedDeck

/-- Full-ground matroids on finite ground sets of size `≥ 2` with different ranks never share an
aligned deck (witnessed here on `Fin 2`, where `freeOn Set.univ` has rank 2 and `loopyOn Set.univ`
has rank 0; on a singleton `Fin 1`, both the rank-1 free matroid and rank-0 loop matroid have the
empty matroid as their deletion and contraction cards). -/
theorem sanity_hasAlignedDeck_neg :
    ¬ HasAlignedDeck (freeOn (Set.univ : Set (Fin 2))) (loopyOn (Set.univ : Set (Fin 2)))
      (Equiv.refl _) := fun h => by
  have := h.eRank_eq rfl rfl (by simp)
  rw [eRank_freeOn, eRank_loopyOn] at this
  simp at this

theorem sanity_isPointTransitive_pos : IsPointTransitive matroidA := matroidA_pointTransitive

/-- `M₁` has only the trivial automorphism, so no automorphism moves `0` to `1`. -/
theorem sanity_isPointTransitive_neg : ¬ IsPointTransitive M₁ := fun h => by
  obtain ⟨φ, hφ⟩ := h ⟨0, by simp [M₁_ground]⟩ ⟨1, by simp [M₁_ground]⟩
  have : Subsingleton (M₁ ≃i M₁) := (Nat.card_eq_one_iff_unique.mp M₁_aut_card).1
  rw [Subsingleton.elim φ (MatroidIso.refl M₁)] at hφ
  have h01 := congrArg Subtype.val hφ
  exact absurd h01 (by decide)

/-! ### Permutation tables -/

theorem sanity_lut8_pos : lut8 5 1 0 4 3 7 6 2 0 = 5 := by decide

theorem sanity_lut8_neg : lut8 5 1 0 4 3 7 6 2 0 ≠ 0 := by decide

theorem sanity_mkPerm8_pos :
    mkPerm8 (lut8 1 0 2 3 4 5 6 7) (lut8 1 0 2 3 4 5 6 7) (by decide) (by decide) 0 = 1 := by
  decide

theorem sanity_mkPerm8_neg :
    mkPerm8 (lut8 1 0 2 3 4 5 6 7) (lut8 1 0 2 3 4 5 6 7) (by decide) (by decide) 0 ≠ 0 := by
  decide

theorem sanity_sPerm_pos : sPerm 0 = 5 := by decide

theorem sanity_sPerm_neg : sPerm 0 ≠ 0 := by decide

theorem sanity_sCD_pos : sCD 2 = 3 := by decide

theorem sanity_sCD_neg : sCD 2 ≠ 2 := by decide

/-! ### Representability -/

theorem sanity_det4_pos :
    det4 (R := ℤ) ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] = 1 := by decide

theorem sanity_det4_neg :
    det4 (R := ℤ) ![1, 0, 0, 0] ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] ≠ 1 := by decide

theorem sanity_m1PointZ_pos : m1PointZ 7 = ![2, 3, -2] := rfl

theorem sanity_m1PointZ_neg : m1PointZ 1 0 ≠ 0 := by decide

theorem sanity_m1VecZ_pos : m1VecZ 7 3 = -2 := by decide

theorem sanity_m1VecZ_neg : m1VecZ 0 0 ≠ 0 := by decide

theorem sanity_m1Vec_pos : m1Vec ℚ 1 1 = 2 := by simp [m1Vec, m1VecZ]

theorem sanity_m1Vec_neg : m1Vec ℚ 0 1 ≠ 1 := by simp [m1Vec, m1VecZ]

theorem sanity_isVectorRep_pos : IsVectorRep ℚ M₁ (m1Vec ℚ) := M₁_isVectorRep_charZero ℚ

theorem sanity_isVectorRep_neg : ¬ IsVectorRep ℚ M₂ (m1Vec ℚ) :=
  M₂_not_isVectorRep ℚ (Fin 4 → ℚ) (m1Vec ℚ)

theorem sanity_isRepresentableOver_pos : IsRepresentableOver ℚ M₁ := M₁_representable_over_rat

theorem sanity_isRepresentableOver_neg : ¬ IsRepresentableOver ℚ M₂ :=
  M₂_not_representable_over_any_field ℚ

/-! ### Truncation -/

theorem sanity_truncate_pos :
    (truncate M₁ (by rw [M₁_eRank]; norm_num)).Indep (({0, 1, 2} : Finset (Fin 8)) : Set (Fin 8))
      := by
  rw [truncate_indep_iff, M₁_eRank]
  have hcard : ((({0, 1, 2} : Finset (Fin 8)) : Set (Fin 8))).encard = 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    rfl
  exact ⟨sparsePaving_fin8_rank4_indep_of_card_le_three H₁_isSparsePaving _ hcard.le,
    by rw [hcard]; norm_num⟩

theorem sanity_truncate_neg :
    ¬ (truncate M₁ (by rw [M₁_eRank]; norm_num)).Indep
      ((quad 0 1 2 4 : Finset (Fin 8)) : Set (Fin 8)) := by
  rw [truncate_indep_iff, M₁_eRank]
  rintro ⟨-, h⟩
  have hcard : (quad 0 1 2 4).card = 4 := by decide
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at h
  exact lt_irrefl _ h

/-! ### Graphs and decks -/

theorem sanity_noIsolatedVertices_pos : NoIsolatedVertices (⊤ : SimpleGraph (Fin 2)) := fun v => by
  fin_cases v
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem sanity_noIsolatedVertices_neg : ¬ NoIsolatedVertices (⊥ : SimpleGraph (Fin 1)) := fun h => by
  obtain ⟨u, hu⟩ := h 0
  simp at hu

theorem sanity_hasSameVertexDeck_pos :
    HasSameVertexDeck (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) :=
  ⟨Equiv.refl _, fun _ => ⟨RelIso.refl _⟩⟩

theorem sanity_hasSameVertexDeck_neg :
    ¬ HasSameVertexDeck (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 3)) := fun ⟨β, _⟩ => by
  have := Fintype.card_congr β
  simp at this

theorem sanity_hasSameEdgeDeck_pos :
    HasSameEdgeDeck (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
  ⟨Equiv.refl _, fun _ => ⟨RelIso.refl _⟩⟩

theorem sanity_hasSameEdgeDeck_neg :
    ¬ HasSameEdgeDeck (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) := fun ⟨β, _⟩ => by
  obtain ⟨e, he⟩ := β ⟨s(0, 1), by simp⟩
  simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, SimpleGraph.edgeSet_bot] at he
  exact he

end DefinitionTests

end MatroidReconst
