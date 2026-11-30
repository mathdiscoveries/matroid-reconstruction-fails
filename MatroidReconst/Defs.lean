/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic

/-!
# Matroid Isomorphism and Sparse Paving Matroids (`MatroidReconst.Defs`)

Faithful foundations on top of Mathlib's genuine `Matroid` type:
1. Bundled matroid isomorphism `MatroidIso M N` (`M ≃i N`), proved equivalent to
   Mathlib's `Matroid.mapSetEquiv` and to ground-set bijections preserving bases,
   with functoriality for `Matroid.mapEquiv`, deletion `M ＼ D`, and contraction `M ／ C`.
2. The general **Sparse Paving Matroid Theorem** (`sparsePavingMatroid`): for any finite
   ground type `α`, rank `r`, and family `H : Finset (Finset α)` of `r`-subsets whose
   distinct members intersect in at most `r - 2` elements and which omits at least one
   `r`-subset, the family `{B : Finset α | B.card = r ∧ B ∉ H}` satisfies the full
   matroid basis exchange axiom and defines a genuine `Matroid α` of rank `r` with
   ground set `Set.univ`.
3. Clean basis characterizations and isomorphism criteria for single-element deletions
   `M ＼ {e}` and contractions `M ／ {e}` of sparse paving matroids.
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid

/-! ## 1. Bundled Matroid Isomorphisms -/

/-- A bundled matroid isomorphism `M ≃i N` between two Mathlib matroids `M : Matroid α`
and `N : Matroid β`: a bijection `toEquiv : M.E ≃ N.E` between their ground sets
preserving independence of subsets of the ground set. -/
structure MatroidIso {α β : Type*} (M : Matroid α) (N : Matroid β) where
  toEquiv : M.E ≃ N.E
  indep_iff' : ∀ I : Set M.E, M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (toEquiv '' I))

/-- Infix notation for matroid isomorphism `M ≃i N`. -/
scoped infixl:25 " ≃i " => MatroidIso

namespace MatroidIso

variable {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}

/-- Reflexivity of matroid isomorphism. -/
def refl (M : Matroid α) : M ≃i M where
  toEquiv := Equiv.refl M.E
  indep_iff' I := by simp

/-- Symmetry (inverse) of a matroid isomorphism. -/
def symm (e : M ≃i N) : N ≃i M where
  toEquiv := e.toEquiv.symm
  indep_iff' J := by
    have h := e.indep_iff' (e.toEquiv.symm '' J)
    simpa [Set.image_image] using h.symm

/-- Transitivity (composition) of matroid isomorphisms. -/
def trans (e₁ : M ≃i N) (e₂ : N ≃i P) : M ≃i P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  indep_iff' I := by
    rw [e₁.indep_iff' I, e₂.indep_iff' (e₁.toEquiv '' I)]
    simp [Set.image_image]

/-- A matroid isomorphism `e : M ≃i N` is equivalent to `M.mapSetEquiv e.toEquiv = N`. -/
theorem mapSetEquiv_eq (e : MatroidIso M N) : M.mapSetEquiv e.toEquiv = N := by
  refine Matroid.ext_indep (by simp) fun I hI => ?_
  rw [Matroid.mapSetEquiv.ground] at hI
  rw [Matroid.mapSetEquiv_indep_iff, and_iff_left hI]
  have h := e.indep_iff' (e.toEquiv.symm '' ((Subtype.val : N.E → β) ⁻¹' I))
  have hImg : (↑) '' (e.toEquiv '' (e.toEquiv.symm '' ((Subtype.val : N.E → β) ⁻¹' I))) = I := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      refine ⟨⟨x, hI hx⟩, ⟨e.toEquiv.symm ⟨x, hI hx⟩, ⟨⟨x, hI hx⟩, hx, rfl⟩, ?_⟩, rfl⟩
      simp
  rw [hImg] at h
  exact h

/-- Conversely, `M.mapSetEquiv e = N` induces a matroid isomorphism `M ≃i N`. -/
def ofMapSetEquiv (M : Matroid α) {N : Matroid β} (e : M.E ≃ N.E)
    (h : M.mapSetEquiv e = N) : M ≃i N where
  toEquiv := e
  indep_iff' I := by
    have hind : (M.mapSetEquiv e).Indep ((↑) '' (e '' I)) ↔ N.Indep ((↑) '' (e '' I)) := by
      rw [h]
    rw [← hind, Matroid.mapSetEquiv_indep_iff]
    have hsub : ((↑) '' (e '' I) : Set β) ⊆ N.E := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    rw [and_iff_left hsub]
    have hpre : e.symm '' ((Subtype.val : N.E → β) ⁻¹' ((↑) '' (e '' I))) = I := by
      ext x
      simp
    rw [hpre]

/-- Forward implication of `isBase_iff`: a matroid isomorphism maps bases to bases. -/
private theorem isBase_mp (e : M ≃i N) (B : Set M.E)
    (hB : M.IsBase ((↑) '' B)) : N.IsBase ((↑) '' (e.toEquiv '' B)) := by
  rw [Matroid.isBase_iff_maximal_indep] at hB ⊢
  refine ⟨(e.indep_iff' B).mp hB.1, fun J hJ hsub => ?_⟩
  have hJE : J ⊆ N.E := hJ.subset_ground
  let J₀ : Set M.E := e.toEquiv.symm '' ((Subtype.val : N.E → β) ⁻¹' J)
  have hJimg : ((↑) '' (e.toEquiv '' J₀) : Set β) = J := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      refine ⟨⟨x, hJE hx⟩, ⟨e.toEquiv.symm ⟨x, hJE hx⟩, ⟨⟨x, hJE hx⟩, hx, rfl⟩, ?_⟩, rfl⟩
      simp
  have hJ₀_indep : M.Indep ((↑) '' J₀) := (e.indep_iff' J₀).mpr (by rwa [hJimg])
  have hBJ₀ : ((↑) '' B : Set α) ⊆ (↑) '' J₀ := by
    rintro _ ⟨x, hxB, rfl⟩
    have hxJ : (e.toEquiv x : β) ∈ J := hsub ⟨e.toEquiv x, ⟨x, hxB, rfl⟩, rfl⟩
    refine ⟨x, ⟨e.toEquiv x, hxJ, by simp⟩, rfl⟩
  have hJ₀B : ((↑) '' J₀ : Set α) ⊆ (↑) '' B := hB.2 hJ₀_indep hBJ₀
  intro y hyJ
  have hyMem : (e.toEquiv.symm ⟨y, hJE hyJ⟩ : α) ∈ (↑) '' J₀ :=
    ⟨e.toEquiv.symm ⟨y, hJE hyJ⟩, ⟨⟨y, hJE hyJ⟩, hyJ, rfl⟩, rfl⟩
  rcases hJ₀B hyMem with ⟨x, hxB, hxEq⟩
  have hxEq' : x = e.toEquiv.symm ⟨y, hJE hyJ⟩ := Subtype.ext hxEq
  refine ⟨e.toEquiv x, ⟨x, hxB, rfl⟩, ?_⟩
  rw [hxEq']
  simp

/-- A matroid isomorphism preserves bases. -/
theorem isBase_iff (e : MatroidIso M N) (B : Set M.E) :
    M.IsBase ((↑) '' B) ↔ N.IsBase ((↑) '' (e.toEquiv '' B)) := by
  refine ⟨isBase_mp e B, fun h => ?_⟩
  have hrev := isBase_mp e.symm (e.toEquiv '' B) h
  have heq : e.symm.toEquiv '' (e.toEquiv '' B) = B := by
    ext x
    simp [symm]
  rwa [heq] at hrev

/-- Construct a matroid isomorphism from a ground-set bijection preserving bases. -/
def ofIsBase (e : M.E ≃ N.E)
    (hB : ∀ B : Set M.E, M.IsBase ((↑) '' B) ↔ N.IsBase ((↑) '' (e '' B))) : M ≃i N where
  toEquiv := e
  indep_iff' I := by
    rw [Matroid.indep_iff, Matroid.indep_iff]
    constructor
    · rintro ⟨B, hBbase, hIB⟩
      have hBE : B ⊆ M.E := hBbase.subset_ground
      let B₀ : Set M.E := (Subtype.val : M.E → α) ⁻¹' B
      have hB₀img : ((↑) '' B₀ : Set α) = B := by
        ext x
        exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hBE hx⟩, hx, rfl⟩⟩
      refine ⟨(↑) '' (e '' B₀), (hB B₀).mp (by rwa [hB₀img]), ?_⟩
      rintro _ ⟨y, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hIB ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨B, hBbase, hIB⟩
      have hBE : B ⊆ N.E := hBbase.subset_ground
      let B₀ : Set M.E := e.symm '' ((Subtype.val : N.E → β) ⁻¹' B)
      have hB₀img : ((↑) '' (e '' B₀) : Set β) = B := by
        ext y
        constructor
        · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          refine ⟨⟨y, hBE hy⟩, ⟨e.symm ⟨y, hBE hy⟩, ⟨⟨y, hBE hy⟩, hy, rfl⟩, ?_⟩, rfl⟩
          simp
      refine ⟨(↑) '' B₀, (hB B₀).mpr (by rwa [hB₀img]), ?_⟩
      rintro _ ⟨x, hxI, rfl⟩
      have hxB : (e x : β) ∈ B := hIB ⟨e x, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨x, ⟨e x, hxB, by simp⟩, rfl⟩

/-- Construct `M ≃i N` from an ambient equivalence `f : α ≃ β` mapping `M.E` onto `N.E`
and carrying bases of `M` onto bases of `N`. -/
def ofEquivIsBase (f : α ≃ β) (hE : f '' M.E = N.E)
    (hB : ∀ B : Set α, M.IsBase B ↔ N.IsBase (f '' B)) : M ≃i N :=
  let e : M.E ≃ N.E :=
    { toFun := fun x => ⟨f x.1, hE ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨f.symm y.1, by
        have hy : y.1 ∈ f '' M.E := hE.symm ▸ y.2
        rcases hy with ⟨x, hx, hfx⟩
        simpa [← hfx] using hx⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1) }
  ofIsBase e fun B => by
    have hImg : ((↑) '' (e '' B) : Set β) = f '' ((↑) '' B) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
        exact ⟨x.1, ⟨x, hxB, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hxB, rfl⟩, rfl⟩
    rw [hImg]
    exact hB ((↑) '' B)

/-- Any ambient type equivalence `f : α ≃ β` induces a matroid isomorphism
`M ≃i M.mapEquiv f`. -/
def mapEquiv (M : Matroid α) (f : α ≃ β) : M ≃i M.mapEquiv f :=
  ofEquivIsBase f (Matroid.mapEquiv_ground_eq M f).symm fun B => by
    rw [Matroid.mapEquiv_isBase_iff]
    simp [Set.image_image]

/-- Construct `M ≃i N` from an ambient equivalence `f : α ≃ β` satisfying `M.mapEquiv f = N`. -/
def ofMapEquiv {f : α ≃ β} (h : M.mapEquiv f = N) : M ≃i N :=
  ofEquivIsBase f (by rw [← h, Matroid.mapEquiv_ground_eq]) fun B => by
    rw [← h, Matroid.mapEquiv_isBase_iff]
    simp [Set.image_image]

/-- Extract an ambient bijection `α ≃ β` from `M ≃i N` when both ground sets are `Set.univ`. -/
def toEquivUniv (e : M ≃i N) (hM : M.E = Set.univ) (hN : N.E = Set.univ) : α ≃ β where
  toFun a := (e.toEquiv ⟨a, hM.symm ▸ Set.mem_univ a⟩).1
  invFun b := (e.toEquiv.symm ⟨b, hN.symm ▸ Set.mem_univ b⟩).1
  left_inv a := by
    change (e.toEquiv.symm (e.toEquiv ⟨a, hM.symm ▸ Set.mem_univ a⟩)).1 = a
    simp
  right_inv b := by
    change (e.toEquiv (e.toEquiv.symm ⟨b, hN.symm ▸ Set.mem_univ b⟩)).1 = b
    simp

theorem toEquivUniv_isBase_iff (e : MatroidIso M N) (hM : M.E = Set.univ) (hN : N.E = Set.univ)
    (B : Set α) :
    M.IsBase B ↔ N.IsBase ((e.toEquivUniv hM hN) '' B) := by
  let B₀ : Set M.E := (Subtype.val : M.E → α) ⁻¹' B
  have hB₀ : ((↑) '' B₀ : Set α) = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hM.symm ▸ Set.mem_univ x⟩, hx, rfl⟩
  have hImg : ((↑) '' (e.toEquiv '' B₀) : Set β) = (e.toEquivUniv hM hN) '' B := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
      exact ⟨x.1, hxB, rfl⟩
    · rintro ⟨x, hxB, rfl⟩
      exact ⟨e.toEquiv ⟨x, hM.symm ▸ Set.mem_univ x⟩, ⟨⟨x, hM.symm ▸ Set.mem_univ x⟩, hxB, rfl⟩, rfl⟩
  nth_rw 1 [← hB₀]
  rw [e.isBase_iff B₀, hImg]

end MatroidIso

/-! ## 2. Functoriality of `Matroid.mapEquiv` with Deletion and Contraction -/

/-- `Matroid.mapEquiv` commutes with deletion:
`(M.mapEquiv f) ＼ (f '' D) = (M ＼ D).mapEquiv f`. -/
theorem mapEquiv_delete {α β : Type*} (M : Matroid α) (f : α ≃ β) (D : Set α) :
    (M.mapEquiv f) ＼ (f '' D) = (M ＼ D).mapEquiv f := by
  refine Matroid.ext_indep ?_ fun I _ => ?_
  · simp [Matroid.delete_ground, Matroid.mapEquiv_ground_eq, Set.image_sdiff f.injective]
  · simp only [Matroid.delete_indep_iff, Matroid.mapEquiv_indep_iff]
    constructor
    · rintro ⟨hI, hdisj⟩
      refine ⟨hI, Set.disjoint_left.mpr fun x hxI hxD => ?_⟩
      rcases hxI with ⟨y, hyI, rfl⟩
      exact Set.disjoint_left.mp hdisj hyI ⟨f.symm y, hxD, by simp⟩
    · rintro ⟨hI, hdisj⟩
      refine ⟨hI, Set.disjoint_left.mpr fun y hyI hyfD => ?_⟩
      rcases hyfD with ⟨x, hxD, rfl⟩
      exact Set.disjoint_left.mp hdisj ⟨f x, hyI, by simp⟩ hxD

/-- `Matroid.mapEquiv` commutes with duality:
`(M.mapEquiv f)✶ = M✶.mapEquiv f`. -/
theorem mapEquiv_dual {α β : Type*} (M : Matroid α) (f : α ≃ β) :
    (M.mapEquiv f)✶ = M✶.mapEquiv f := by
  refine Matroid.ext_isBase (by simp [Matroid.dual_ground, Matroid.mapEquiv_ground_eq])
    fun B hB => ?_
  rw [Matroid.dual_ground, Matroid.mapEquiv_ground_eq] at hB
  have hBpre : f.symm '' B ⊆ M.E := by
    rintro _ ⟨y, hyB, rfl⟩
    rcases hB hyB with ⟨x, hxE, rfl⟩
    simpa using hxE
  rw [Matroid.dual_isBase_iff hB, Matroid.mapEquiv_isBase_iff,
    Matroid.mapEquiv_isBase_iff, Matroid.dual_isBase_iff hBpre, Matroid.mapEquiv_ground_eq]
  have hdiff : f.symm '' (f '' M.E \ B) = M.E \ (f.symm '' B) := by
    ext x
    constructor
    · rintro ⟨y, ⟨⟨z, hzE, rfl⟩, hyB⟩, rfl⟩
      refine ⟨by simpa using hzE, ?_⟩
      rintro ⟨w, hwB, hwf⟩
      have hwz : w = f z := f.symm_apply_eq.mp (by simpa using hwf)
      exact hyB (hwz ▸ hwB)
    · rintro ⟨hxE, hxB⟩
      refine ⟨f x, ⟨⟨x, hxE, rfl⟩, fun hfxB => hxB ⟨f x, hfxB, by simp⟩⟩, by simp⟩
  rw [hdiff]

/-- `Matroid.mapEquiv` commutes with contraction:
`(M.mapEquiv f) ／ (f '' C) = (M ／ C).mapEquiv f`. -/
theorem mapEquiv_contract {α β : Type*} (M : Matroid α) (f : α ≃ β) (C : Set α) :
    (M.mapEquiv f) ／ (f '' C) = (M ／ C).mapEquiv f := by
  rw [Matroid.contract, Matroid.contract, mapEquiv_dual, mapEquiv_delete, ← mapEquiv_dual]

/-- Single-element specialization of `mapEquiv_delete`. -/
theorem mapEquiv_deleteElem {α β : Type*} (M : Matroid α) (f : α ≃ β) (e : α) :
    (M.mapEquiv f) ＼ {f e} = (M ＼ {e}).mapEquiv f := by
  simpa [Set.image_singleton] using mapEquiv_delete M f {e}

/-- Single-element specialization of `mapEquiv_contract`. -/
theorem mapEquiv_contractElem {α β : Type*} (M : Matroid α) (f : α ≃ β) (e : α) :
    (M.mapEquiv f) ／ {f e} = (M ／ {e}).mapEquiv f := by
  simpa [Set.image_singleton] using mapEquiv_contract M f {e}

/-! ## 3. General Sparse Paving Matroid Theorem -/

/-- A family `H` of `r`-subsets of a finite ground type `α` satisfies the **sparse paving**
condition if every member of `H` has cardinality `r`, any two distinct members of `H`
intersect in at most `r - 2` elements, and at least one `r`-subset of `α` lies outside `H`. -/
structure IsSparsePaving {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (H : Finset (Finset α)) : Prop where
  card_eq : ∀ h ∈ H, h.card = r
  inter_le : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → (h₁ ∩ h₂).card ≤ r - 2
  exists_base : ∃ B : Finset α, B.card = r ∧ B ∉ H

namespace IsSparsePaving
/-- The basis exchange property holds for the `r`-subsets outside any sparse paving family `H`. -/
theorem exchangeProperty {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (hSP : IsSparsePaving r H) :
    Matroid.ExchangeProperty (fun B : Set α => ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) := by
  rintro X Y ⟨B₁, rfl, hB₁card, hB₁H⟩ ⟨B₂, rfl, hB₂card, hB₂H⟩ x ⟨hxB₁, hxB₂⟩
  have hx1 : x ∈ B₁ := hxB₁
  have hx2 : x ∉ B₂ := hxB₂
  have hdiff_eq : (B₁ \ B₂).card = (B₂ \ B₁).card := by
    have h1 := Finset.card_sdiff_add_card_inter B₁ B₂
    have h2 := Finset.card_sdiff_add_card_inter B₂ B₁
    rw [Finset.inter_comm] at h2
    omega
  have hx_mem : x ∈ B₁ \ B₂ := Finset.mem_sdiff.mpr ⟨hx1, hx2⟩
  have hpos : 0 < (B₂ \ B₁).card := by
    rw [← hdiff_eq]
    exact Finset.card_pos.mpr ⟨x, hx_mem⟩
  by_cases hcard1 : (B₂ \ B₁).card = 1
  · obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hcard1
    have hyMem : y ∈ B₂ \ B₁ := by rw [hyEq]; exact Finset.mem_singleton_self y
    have hyB₂ : y ∈ B₂ := (Finset.mem_sdiff.mp hyMem).1
    have hyB₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hyMem).2
    have hxEq : B₁ \ B₂ = {x} := by
      have hcardx : (B₁ \ B₂).card = 1 := by omega
      obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hcardx
      have hzx : x = z := Finset.mem_singleton.mp (hzEq ▸ hx_mem)
      rw [hzx, hzEq]
    have hswap : insert y (B₁.erase x) = B₂ := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hzB₁⟩)
        · exact hyB₂
        · by_contra hzB₂
          have hzDiff : z ∈ B₁ \ B₂ := Finset.mem_sdiff.mpr ⟨hzB₁, hzB₂⟩
          rw [hxEq, Finset.mem_singleton] at hzDiff
          exact hzx hzDiff
      · intro hzB₂
        by_cases hzB₁ : z ∈ B₁
        · right
          exact ⟨fun hzx => hx2 (hzx ▸ hzB₂), hzB₁⟩
        · left
          have hzDiff : z ∈ B₂ \ B₁ := Finset.mem_sdiff.mpr ⟨hzB₂, hzB₁⟩
          rw [hyEq, Finset.mem_singleton] at hzDiff
          exact hzDiff
    refine ⟨y, ⟨hyB₂, hyB₁⟩, B₂, ?_, hB₂card, hB₂H⟩
    rw [← hswap]
    simp [Finset.coe_insert, Finset.coe_erase]
  · have hge2 : 1 < (B₂ \ B₁).card := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hge2
    have hy₁B₂ : y₁ ∈ B₂ := (Finset.mem_sdiff.mp hy₁).1
    have hy₁B₁ : y₁ ∉ B₁ := (Finset.mem_sdiff.mp hy₁).2
    have hy₂B₂ : y₂ ∈ B₂ := (Finset.mem_sdiff.mp hy₂).1
    have hy₂B₁ : y₂ ∉ B₁ := (Finset.mem_sdiff.mp hy₂).2
    let C₁ : Finset α := insert y₁ (B₁.erase x)
    let C₂ : Finset α := insert y₂ (B₁.erase x)
    have hr2 : 2 ≤ r := by
      have : (B₂ \ B₁).card ≤ B₂.card := Finset.card_le_card Finset.sdiff_subset
      omega
    have hC₁card : C₁.card = r := by
      have hy₁not : y₁ ∉ B₁.erase x := fun h => hy₁B₁ (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy₁not, Finset.card_erase_of_mem hx1]
      omega
    have hC₂card : C₂.card = r := by
      have hy₂not : y₂ ∉ B₁.erase x := fun h => hy₂B₁ (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy₂not, Finset.card_erase_of_mem hx1]
      omega
    by_cases hC₁H : C₁ ∉ H
    · refine ⟨y₁, ⟨hy₁B₂, hy₁B₁⟩, C₁, ?_, hC₁card, hC₁H⟩
      simp [C₁, Finset.coe_insert, Finset.coe_erase]
    · push Not at hC₁H
      have hC₂H : C₂ ∉ H := by
        intro hC₂in
        have hCne : C₁ ≠ C₂ := by
          intro hEq
          have hy₁C₂ : y₁ ∈ C₂ := hEq ▸ Finset.mem_insert_self y₁ _
          rcases Finset.mem_insert.mp hy₁C₂ with h | h
          · exact hne h
          · exact hy₁B₁ (Finset.mem_of_mem_erase h)
        have hinter_sub : B₁.erase x ⊆ C₁ ∩ C₂ :=
          Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
        have hcard_ge : r - 1 ≤ (C₁ ∩ C₂).card := by
          have := Finset.card_le_card hinter_sub
          rw [Finset.card_erase_of_mem hx1, hB₁card] at this
          exact this
        have hcard_le : (C₁ ∩ C₂).card ≤ r - 2 := hSP.inter_le C₁ hC₁H C₂ hC₂in hCne
        omega
      refine ⟨y₂, ⟨hy₂B₂, hy₂B₁⟩, C₂, ?_, hC₂card, hC₂H⟩
      simp [C₂, Finset.coe_insert, Finset.coe_erase]
end IsSparsePaving

/-- Maximality for finite-ground sparse paving matroids. -/
theorem sparsePavingMatroid_maximality {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (X : Set α)
    (I : Set α) (hI : ∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ I ⊆ B)
    (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun K => (∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ K ⊆ B) ∧ K ⊆ X) J := by
  have hfin : {K : Set α | (∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ K ⊆ B) ∧ K ⊆ X}.Finite :=
    Set.toFinite _
  exact hfin.exists_le_maximal ⟨hI, hIX⟩

/-- The **Sparse Paving Matroid** `sparsePavingMatroid hSP : Matroid α` associated to a
sparse paving family `H` of `r`-subsets on a finite type `α`. Its ground set is `Set.univ`
and its bases are precisely the `r`-element subsets not in `H`. -/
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
  maximality X _ I hI hIX := sparsePavingMatroid_maximality (r := r) (H := H) X I hI hIX
  subset_ground _ _ := Set.subset_univ _

section SparsePavingAPI

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {H : Finset (Finset α)}

@[simp]
theorem sparsePavingMatroid_ground (hSP : IsSparsePaving r H) :
    (sparsePavingMatroid hSP).E = Set.univ := rfl

/-- Basis characterization for finsets in `sparsePavingMatroid`. -/
theorem sparsePavingMatroid_isBase_coe (hSP : IsSparsePaving r H) (F : Finset α) :
    (sparsePavingMatroid hSP).IsBase (F : Set α) ↔ F.card = r ∧ F ∉ H := by
  change (∃ F' : Finset α, (F' : Set α) = (F : Set α) ∧ F'.card = r ∧ F' ∉ H) ↔ _
  constructor
  · rintro ⟨F', hEq, hcard, hH⟩
    have hF : F' = F := Finset.coe_injective hEq
    subst hF
    exact ⟨hcard, hH⟩
  · rintro ⟨hcard, hH⟩
    exact ⟨F, rfl, hcard, hH⟩

/-- General basis characterization for sets in `sparsePavingMatroid`. -/
theorem sparsePavingMatroid_isBase_iff (hSP : IsSparsePaving r H) (B : Set α) :
    (sparsePavingMatroid hSP).IsBase B ↔ ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H :=
  Iff.rfl

/-- The rank (`Matroid.eRank`) of `sparsePavingMatroid hSP` is `r`. -/
theorem sparsePavingMatroid_eRank (hSP : IsSparsePaving r H) :
    (sparsePavingMatroid hSP).eRank = r := by
  obtain ⟨B, hcard, hH⟩ := hSP.exists_base
  have hB : (sparsePavingMatroid hSP).IsBase (B : Set α) :=
    (sparsePavingMatroid_isBase_coe hSP B).mpr ⟨hcard, hH⟩
  rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard, hcard]

/-- If `e` is avoided by at least one basis of `sparsePavingMatroid hSP`, then `e` is not
a coloop, and the bases of `(sparsePavingMatroid hSP) ＼ {e}` are the bases of
`sparsePavingMatroid hSP` avoiding `e`. -/
theorem sparsePavingMatroid_not_isColoop (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) :
    ¬ (sparsePavingMatroid hSP).IsColoop e := by
  rw [Matroid.isColoop_iff_forall_mem_isBase]
  push Not
  obtain ⟨B, hcard, hH, heB⟩ := he
  exact ⟨(B : Set α), (sparsePavingMatroid_isBase_coe hSP B).mpr ⟨hcard, hH⟩, by simpa using heB⟩

theorem sparsePavingMatroid_coindep_singleton (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) :
    (sparsePavingMatroid hSP).Coindep {e} := by
  rw [Matroid.coindep_iff_subset_compl_isBase]
  obtain ⟨B, hcard, hH, heB⟩ := he
  refine ⟨(B : Set α), (sparsePavingMatroid_isBase_coe hSP B).mpr ⟨hcard, hH⟩, ?_⟩
  simp [heB]

theorem sparsePavingMatroid_deleteElem_isBase_coe (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) (F : Finset α) :
    ((sparsePavingMatroid hSP) ＼ {e}).IsBase (F : Set α) ↔ F.card = r ∧ F ∉ H ∧ e ∉ F := by
  rw [(sparsePavingMatroid_coindep_singleton hSP he).delete_isBase_iff,
    sparsePavingMatroid_isBase_coe, Set.disjoint_singleton_right, Finset.mem_coe, and_assoc]

/-- If `e` belongs to at least one basis of `sparsePavingMatroid hSP`, then `e` is not
a loop, and the bases of `(sparsePavingMatroid hSP) ／ {e}` are the finsets `F` avoiding `e`
such that `insert e F` is a basis of `sparsePavingMatroid hSP`. -/
theorem sparsePavingMatroid_not_isLoop (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) :
    ¬ (sparsePavingMatroid hSP).IsLoop e := by
  rw [Matroid.isLoop_iff_forall_notMem_isBase (by simp)]
  push Not
  obtain ⟨B, hcard, hH, heB⟩ := he
  exact ⟨(B : Set α), (sparsePavingMatroid_isBase_coe hSP B).mpr ⟨hcard, hH⟩, by simpa using heB⟩

theorem sparsePavingMatroid_indep_singleton (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) :
    (sparsePavingMatroid hSP).Indep {e} := by
  rw [Matroid.indep_iff]
  obtain ⟨B, hcard, hH, heB⟩ := he
  exact ⟨(B : Set α), (sparsePavingMatroid_isBase_coe hSP B).mpr ⟨hcard, hH⟩, by simpa using heB⟩

theorem sparsePavingMatroid_contractElem_isBase_coe (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) (F : Finset α) :
    ((sparsePavingMatroid hSP) ／ {e}).IsBase (F : Set α) ↔
      e ∉ F ∧ (insert e F).card = r ∧ insert e F ∉ H := by
  rw [(sparsePavingMatroid_indep_singleton hSP he).contract_isBase_iff,
    Set.union_singleton, ← Finset.coe_insert, sparsePavingMatroid_isBase_coe,
    Set.disjoint_singleton_right, Finset.mem_coe]
  tauto

/-! ## 4. Isomorphism Criteria for Single-Element Minors of Sparse Paving Matroids -/

theorem sparsePaving_deleteElem_ground_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α} (p : Equiv.Perm α) (hpe : p e₁ = e₂) :
    p '' ((sparsePavingMatroid h₁) ＼ {e₁}).E = ((sparsePavingMatroid h₂) ＼ {e₂}).E := by
  ext y
  simp only [Matroid.delete_ground, sparsePavingMatroid_ground, Set.mem_image, Set.mem_sdiff,
    Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩ hpx
    exact hx (p.injective (hpx.trans hpe.symm))
  · intro hy
    refine ⟨p.symm y, fun h => hy (by rw [← hpe, ← h]; simp), p.apply_symm_apply y⟩

theorem sparsePaving_deleteElem_isBase_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∉ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∉ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∉ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∉ h))
    (B : Set α) :
    ((sparsePavingMatroid h₁) ＼ {e₁}).IsBase B ↔
      ((sparsePavingMatroid h₂) ＼ {e₂}).IsBase (p '' B) := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset α, (F : Set α) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
  rw [← Finset.coe_image,
    sparsePavingMatroid_deleteElem_isBase_coe h₁ he₁ F,
    sparsePavingMatroid_deleteElem_isBase_coe h₂ he₂ (F.image p)]
  have hcard : (F.image p).card = F.card := Finset.card_image_of_injective F p.injective
  have hmem_e : e₂ ∉ F.image p ↔ e₁ ∉ F := by
    simp only [Finset.mem_image, not_exists, not_and]
    constructor
    · intro h he1F
      exact h e₁ he1F hpe
    · intro h x hxF hpx
      exact h (p.injective (hpx.trans hpe.symm) ▸ hxF)
  rw [hcard, hmem_e]
  constructor
  · rintro ⟨hFcard, hFH₁, he1F⟩
    refine ⟨hFcard, ?_, he1F⟩
    intro hFpH₂
    have hFpFilt : F.image p ∈ H₂.filter (fun h => e₂ ∉ h) :=
      Finset.mem_filter.mpr ⟨hFpH₂, hmem_e.mpr he1F⟩
    rw [← himg, Finset.mem_image] at hFpFilt
    rcases hFpFilt with ⟨h, hhFilt, hhEq⟩
    have hEq : h = F := Finset.image_injective p.injective hhEq
    exact hFH₁ (hEq ▸ (Finset.mem_filter.mp hhFilt).1)
  · rintro ⟨hFcard, hFpH₂, he1F⟩
    refine ⟨hFcard, ?_, he1F⟩
    intro hFH₁
    have hFFilt : F ∈ H₁.filter (fun h => e₁ ∉ h) := Finset.mem_filter.mpr ⟨hFH₁, he1F⟩
    have hFpFilt : F.image p ∈ H₂.filter (fun h => e₂ ∉ h) :=
      himg ▸ Finset.mem_image_of_mem (Finset.image p) hFFilt
    exact hFpH₂ (Finset.mem_filter.mp hFpFilt).1

/-- Sufficient criterion for `(M₁ ＼ {e₁}) ≃i (M₂ ＼ {e₂})` between two rank-`r` sparse paving
matroids: a permutation `p : Equiv.Perm α` sending `e₁ ↦ e₂` that carries the non-bases of `M₁`
avoiding `e₁` onto the non-bases of `M₂` avoiding `e₂`. -/
def sparsePaving_deleteElem_iso
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∉ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∉ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∉ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∉ h)) :
    ((sparsePavingMatroid h₁) ＼ {e₁}) ≃i ((sparsePavingMatroid h₂) ＼ {e₂}) :=
  MatroidIso.ofEquivIsBase p
    (sparsePaving_deleteElem_ground_image h₁ h₂ p hpe)
    (sparsePaving_deleteElem_isBase_image h₁ h₂ he₁ he₂ p hpe himg)

theorem sparsePaving_contractElem_ground_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α} (p : Equiv.Perm α) (hpe : p e₁ = e₂) :
    p '' ((sparsePavingMatroid h₁) ／ {e₁}).E = ((sparsePavingMatroid h₂) ／ {e₂}).E := by
  ext y
  simp only [Matroid.contract_ground, sparsePavingMatroid_ground, Set.mem_image, Set.mem_sdiff,
    Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩ hpx
    exact hx (p.injective (hpx.trans hpe.symm))
  · intro hy
    refine ⟨p.symm y, fun h => hy (by rw [← hpe, ← h]; simp), p.apply_symm_apply y⟩

theorem sparsePaving_contractElem_isBase_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∈ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∈ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∈ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∈ h))
    (B : Set α) :
    ((sparsePavingMatroid h₁) ／ {e₁}).IsBase B ↔
      ((sparsePavingMatroid h₂) ／ {e₂}).IsBase (p '' B) := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset α, (F : Set α) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
  rw [← Finset.coe_image,
    sparsePavingMatroid_contractElem_isBase_coe h₁ he₁ F,
    sparsePavingMatroid_contractElem_isBase_coe h₂ he₂ (F.image p)]
  have hmem_e : e₂ ∉ F.image p ↔ e₁ ∉ F := by
    simp only [Finset.mem_image, not_exists, not_and]
    constructor
    · intro h he1F
      exact h e₁ he1F hpe
    · intro h x hxF hpx
      exact h (p.injective (hpx.trans hpe.symm) ▸ hxF)
  have hins : insert e₂ (F.image p) = (insert e₁ F).image p := by
    rw [Finset.image_insert, hpe]
  have hcard : (insert e₂ (F.image p)).card = (insert e₁ F).card := by
    rw [hins, Finset.card_image_of_injective _ p.injective]
  rw [hmem_e, hcard, hins]
  constructor
  · rintro ⟨he1F, hFcard, hFH₁⟩
    refine ⟨he1F, hFcard, ?_⟩
    intro hFpH₂
    have hFpFilt : (insert e₁ F).image p ∈ H₂.filter (fun h => e₂ ∈ h) :=
      Finset.mem_filter.mpr ⟨hFpH₂, hpe ▸ Finset.mem_image_of_mem p (Finset.mem_insert_self e₁ F)⟩
    rw [← himg, Finset.mem_image] at hFpFilt
    rcases hFpFilt with ⟨h, hhFilt, hhEq⟩
    have hEq : h = insert e₁ F := Finset.image_injective p.injective hhEq
    exact hFH₁ (hEq ▸ (Finset.mem_filter.mp hhFilt).1)
  · rintro ⟨he1F, hFcard, hFpH₂⟩
    refine ⟨he1F, hFcard, ?_⟩
    intro hFH₁
    have hFFilt : insert e₁ F ∈ H₁.filter (fun h => e₁ ∈ h) :=
      Finset.mem_filter.mpr ⟨hFH₁, Finset.mem_insert_self e₁ F⟩
    have hFpFilt : (insert e₁ F).image p ∈ H₂.filter (fun h => e₂ ∈ h) :=
      himg ▸ Finset.mem_image_of_mem (Finset.image p) hFFilt
    exact hFpH₂ (Finset.mem_filter.mp hFpFilt).1

/-- Sufficient criterion for `(M₁ ／ {e₁}) ≃i (M₂ ／ {e₂})` between two rank-`r` sparse paving
matroids: a permutation `p : Equiv.Perm α` sending `e₁ ↦ e₂` that carries the non-bases of `M₁`
containing `e₁` onto the non-bases of `M₂` containing `e₂`. -/
def sparsePaving_contractElem_iso
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∈ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∈ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∈ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∈ h)) :
    ((sparsePavingMatroid h₁) ／ {e₁}) ≃i ((sparsePavingMatroid h₂) ／ {e₂}) :=
  MatroidIso.ofEquivIsBase p
    (sparsePaving_contractElem_ground_image h₁ h₂ p hpe)
    (sparsePaving_contractElem_isBase_image h₁ h₂ he₁ he₂ p hpe himg)

/-! ## 5. Non-Basis Isomorphism Invariant (1-Point Intersection 4-Cycle) -/

/-- The family `H` contains a 4-cycle in its 1-point intersection graph: four members
`a, b, c, d ∈ H` with `a ≠ c`, `b ≠ d`, and `|a ∩ b| = |b ∩ c| = |c ∩ d| = |d ∩ a| = 1`. -/
def HasOnePtFourCycle {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H,
    a ≠ c ∧ b ≠ d ∧
    (a ∩ b).card = 1 ∧ (b ∩ c).card = 1 ∧ (c ∩ d).card = 1 ∧ (d ∩ a).card = 1

instance instDecidableHasOnePtFourCycle {α : Type*} [DecidableEq α] (H : Finset (Finset α)) :
    Decidable (HasOnePtFourCycle H) := by
  unfold HasOnePtFourCycle
  infer_instance

namespace IsSparsePaving
/-- Any matroid isomorphism between two sparse paving matroids of the same rank `r`
carries `H₁` onto `H₂` via an ambient bijection `f : α ≃ α` and hence preserves
`HasOnePtFourCycle`. -/
theorem iso_preserves_hasOnePtFourCycle
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (e : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    HasOnePtFourCycle H₁ ↔ HasOnePtFourCycle H₂ := by
  let f : α ≃ α := e.toEquivUniv rfl rfl
  have hfH : ∀ F : Finset α, F ∈ H₁ ↔ F.image f ∈ H₂ := by
    intro F
    constructor
    · intro hF
      have hcard : F.card = r := h₁.card_eq F hF
      have hnotBase : ¬ (sparsePavingMatroid h₁).IsBase (F : Set α) := by
        rw [sparsePavingMatroid_isBase_coe]
        exact fun h => h.2 hF
      have hnotBase2 : ¬ (sparsePavingMatroid h₂).IsBase ((F.image f : Finset α) : Set α) := by
        rw [Finset.coe_image, ← e.toEquivUniv_isBase_iff rfl rfl (F : Set α)]
        exact hnotBase
      rw [sparsePavingMatroid_isBase_coe, Finset.card_image_of_injective F f.injective, hcard] at hnotBase2
      push Not at hnotBase2
      exact hnotBase2 rfl
    · intro hFf
      have hcard : F.card = r := by
        have := h₂.card_eq (F.image f) hFf
        rwa [Finset.card_image_of_injective F f.injective] at this
      have hnotBase2 : ¬ (sparsePavingMatroid h₂).IsBase ((F.image f : Finset α) : Set α) := by
        rw [sparsePavingMatroid_isBase_coe]
        exact fun h => h.2 hFf
      have hnotBase : ¬ (sparsePavingMatroid h₁).IsBase (F : Set α) := by
        rwa [e.toEquivUniv_isBase_iff rfl rfl (F : Set α), ← Finset.coe_image]
      rw [sparsePavingMatroid_isBase_coe, hcard] at hnotBase
      push Not at hnotBase
      exact hnotBase rfl
  have hinter : ∀ X Y : Finset α, (X.image f ∩ Y.image f).card = (X ∩ Y).card := by
    intro X Y
    rw [← Finset.image_inter _ _ f.injective, Finset.card_image_of_injective _ f.injective]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hac, hbd, hab, hbc, hcd, hda⟩
    refine ⟨a.image f, (hfH a).mp ha, b.image f, (hfH b).mp hb,
      c.image f, (hfH c).mp hc, d.image f, (hfH d).mp hd,
      fun h => hac (Finset.image_injective f.injective h),
      fun h => hbd (Finset.image_injective f.injective h),
      by rw [hinter]; exact hab, by rw [hinter]; exact hbc,
      by rw [hinter]; exact hcd, by rw [hinter]; exact hda⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hac, hbd, hab, hbc, hcd, hda⟩
    have hpre : ∀ X : Finset α, (X.image f.symm).image f = X := fun X => by
      ext x
      simp
    refine ⟨a.image f.symm, (hfH _).mpr (by simpa [hpre] using ha),
      b.image f.symm, (hfH _).mpr (by simpa [hpre] using hb),
      c.image f.symm, (hfH _).mpr (by simpa [hpre] using hc),
      d.image f.symm, (hfH _).mpr (by simpa [hpre] using hd),
      fun h => hac (Finset.image_injective f.symm.injective h),
      fun h => hbd (Finset.image_injective f.symm.injective h),
      ?_, ?_, ?_, ?_⟩ <;>
      rwa [← Finset.image_inter _ _ f.symm.injective,
        Finset.card_image_of_injective _ f.symm.injective]
end IsSparsePaving

end SparsePavingAPI

end MatroidReconst
