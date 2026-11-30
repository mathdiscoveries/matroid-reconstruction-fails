/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace MatroidReconst

open Set Matroid Matrix SimpleGraph

/-! ## 1. Core Matroid Isomorphism & Sparse Paving Foundations -/

structure MatroidIso {α β : Type*} (M : Matroid α) (N : Matroid β) where
  toEquiv : M.E ≃ N.E
  indep_iff' : ∀ I : Set M.E, M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (toEquiv '' I))


namespace MatroidIso

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

theorem mapSetEquiv_eq (e : MatroidIso M N) : M.mapSetEquiv e.toEquiv = N := by sorry

theorem isBase_iff (e : MatroidIso M N) (B : Set M.E) :
    M.IsBase ((↑) '' B) ↔ N.IsBase ((↑) '' (e.toEquiv '' B)) := by sorry

theorem eRank_eq (e : MatroidIso M N) : M.eRank = N.eRank := by sorry

theorem isLoop_iff (e : MatroidIso M N) (x : M.E) : M.IsLoop x.1 ↔ N.IsLoop (e.toEquiv x).1 := by sorry

theorem loops_encard_eq (e : MatroidIso M N) : M.loops.encard = N.loops.encard := by sorry

end MatroidIso

namespace MatroidIso
theorem ext {α β : Type*} {M : Matroid α} {N : Matroid β}
    {φ₁ φ₂ : MatroidIso M N} (h : φ₁.toEquiv = φ₂.toEquiv) : φ₁ = φ₂ := by sorry
end MatroidIso

theorem mapEquiv_delete {α β : Type*} (M : Matroid α) (f : α ≃ β) (D : Set α) :
    (M.mapEquiv f) ＼ (f '' D) = (M ＼ D).mapEquiv f := by sorry

theorem mapEquiv_dual {α β : Type*} (M : Matroid α) (f : α ≃ β) :
    (M.mapEquiv f)✶ = M✶.mapEquiv f := by sorry

theorem mapEquiv_contract {α β : Type*} (M : Matroid α) (f : α ≃ β) (C : Set α) :
    (M.mapEquiv f) ／ (f '' C) = (M ／ C).mapEquiv f := by sorry

theorem mapEquiv_deleteElem {α β : Type*} (M : Matroid α) (f : α ≃ β) (e : α) :
    (M.mapEquiv f) ＼ {f e} = (M ＼ {e}).mapEquiv f := by sorry

theorem mapEquiv_contractElem {α β : Type*} (M : Matroid α) (f : α ≃ β) (e : α) :
    (M.mapEquiv f) ／ {f e} = (M ／ {e}).mapEquiv f := by sorry

structure IsSparsePaving {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (H : Finset (Finset α)) : Prop where
  card_eq : ∀ h ∈ H, h.card = r
  inter_le : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → (h₁ ∩ h₂).card ≤ r - 2
  exists_base : ∃ B : Finset α, B.card = r ∧ B ∉ H

namespace IsSparsePaving
theorem exchangeProperty {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (hSP : IsSparsePaving r H) :
    Matroid.ExchangeProperty (fun B : Set α => ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) := by sorry
end IsSparsePaving

theorem sparsePavingMatroid_maximality {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {H : Finset (Finset α)} (X : Set α)
    (I : Set α) (hI : ∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ I ⊆ B)
    (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun K => (∃ B, (∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H) ∧ K ⊆ B) ∧ K ⊆ X) J := by sorry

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

theorem sparsePavingMatroid_ground (hSP : IsSparsePaving r H) :
    (sparsePavingMatroid hSP).E = Set.univ := by sorry

theorem sparsePavingMatroid_isBase_coe (hSP : IsSparsePaving r H) (F : Finset α) :
    (sparsePavingMatroid hSP).IsBase (F : Set α) ↔ F.card = r ∧ F ∉ H := by sorry

theorem sparsePavingMatroid_isBase_iff (hSP : IsSparsePaving r H) (B : Set α) :
    (sparsePavingMatroid hSP).IsBase B ↔ ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ F ∉ H := by sorry

theorem sparsePavingMatroid_eRank (hSP : IsSparsePaving r H) :
    (sparsePavingMatroid hSP).eRank = r := by sorry

theorem sparsePavingMatroid_not_isColoop (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) :
    ¬ (sparsePavingMatroid hSP).IsColoop e := by sorry

theorem sparsePavingMatroid_coindep_singleton (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) :
    (sparsePavingMatroid hSP).Coindep {e} := by sorry

theorem sparsePavingMatroid_deleteElem_isBase_coe (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∉ B) (F : Finset α) :
    ((sparsePavingMatroid hSP) ＼ {e}).IsBase (F : Set α) ↔ F.card = r ∧ F ∉ H ∧ e ∉ F := by sorry

theorem sparsePavingMatroid_not_isLoop (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) :
    ¬ (sparsePavingMatroid hSP).IsLoop e := by sorry

theorem sparsePavingMatroid_indep_singleton (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) :
    (sparsePavingMatroid hSP).Indep {e} := by sorry

theorem sparsePavingMatroid_contractElem_isBase_coe (hSP : IsSparsePaving r H) {e : α}
    (he : ∃ B : Finset α, B.card = r ∧ B ∉ H ∧ e ∈ B) (F : Finset α) :
    ((sparsePavingMatroid hSP) ／ {e}).IsBase (F : Set α) ↔
      e ∉ F ∧ (insert e F).card = r ∧ insert e F ∉ H := by sorry

theorem sparsePaving_deleteElem_ground_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α} (p : Equiv.Perm α) (hpe : p e₁ = e₂) :
    p '' ((sparsePavingMatroid h₁) ＼ {e₁}).E = ((sparsePavingMatroid h₂) ＼ {e₂}).E := by sorry

theorem sparsePaving_deleteElem_isBase_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∉ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∉ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∉ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∉ h))
    (B : Set α) :
    ((sparsePavingMatroid h₁) ＼ {e₁}).IsBase B ↔
      ((sparsePavingMatroid h₂) ＼ {e₂}).IsBase (p '' B) := by sorry

theorem sparsePaving_contractElem_ground_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α} (p : Equiv.Perm α) (hpe : p e₁ = e₂) :
    p '' ((sparsePavingMatroid h₁) ／ {e₁}).E = ((sparsePavingMatroid h₂) ／ {e₂}).E := by sorry

theorem sparsePaving_contractElem_isBase_image
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ e₂ : α}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∈ B)
    (he₂ : ∃ B : Finset α, B.card = r ∧ B ∉ H₂ ∧ e₂ ∈ B)
    (p : Equiv.Perm α) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∈ h)).image (Finset.image p) = H₂.filter (fun h => e₂ ∈ h))
    (B : Set α) :
    ((sparsePavingMatroid h₁) ／ {e₁}).IsBase B ↔
      ((sparsePavingMatroid h₂) ／ {e₂}).IsBase (p '' B) := by sorry

def HasOnePtFourCycle {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H,
    a ≠ c ∧ b ≠ d ∧
    (a ∩ b).card = 1 ∧ (b ∩ c).card = 1 ∧ (c ∩ d).card = 1 ∧ (d ∩ a).card = 1

namespace IsSparsePaving
theorem iso_preserves_hasOnePtFourCycle
    {H₁ H₂ : Finset (Finset α)} (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (e : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    HasOnePtFourCycle H₁ ↔ HasOnePtFourCycle H₂ := by sorry
end IsSparsePaving

end SparsePavingAPI

/-! ## 2. Explicit 8-Element Counterexample Pair `(M₁, M₂, N)` & Oxley 15.4.3 Refutation -/

def f8 (k : ℕ) : Fin 8 := ⟨k % 8, Nat.mod_lt k (Nat.zero_lt_succ 7)⟩

abbrev quad (a b c d : Fin 8) : Finset (Fin 8) := {a, b, c, d}

def H₁ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 2 3 5 7 }

def H₂ : Finset (Finset (Fin 8)) :=
  { quad 0 1 2 3, quad 0 1 4 5, quad 0 2 4 6, quad 1 2 4 7,
    quad 1 3 5 6, quad 3 4 6 7, quad 0 3 5 7 }

theorem H₁_card : H₁.card = 7 := by sorry
theorem H₂_card : H₂.card = 7 := by sorry
theorem H₁_isSparsePaving : IsSparsePaving 4 H₁ := by sorry
theorem H₂_isSparsePaving : IsSparsePaving 4 H₂ := by sorry

def M₁ : Matroid (Fin 8) := sparsePavingMatroid H₁_isSparsePaving
def M₂ : Matroid (Fin 8) := sparsePavingMatroid H₂_isSparsePaving

theorem M₁_ground : M₁.E = Set.univ := by sorry
theorem M₂_ground : M₂.E = Set.univ := by sorry
theorem M₁_eRank : M₁.eRank = 4 := by sorry
theorem M₂_eRank : M₂.eRank = 4 := by sorry
theorem M₁_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₁)).card = 63 := by sorry
theorem M₂_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H₂)).card = 63 := by sorry
theorem H₁_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₁ ∧ e ∉ B := by sorry
theorem H₂_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₂ ∧ e ∉ B := by sorry
theorem H₁_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₁ ∧ e ∈ B := by sorry
theorem H₂_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H₂ ∧ e ∈ B := by sorry
theorem M₁_no_loops (e : Fin 8) : ¬ M₁.IsLoop e := by sorry
theorem M₂_no_loops (e : Fin 8) : ¬ M₂.IsLoop e := by sorry
theorem M₁_no_coloops (e : Fin 8) : ¬ M₁.IsColoop e := by sorry
theorem M₂_no_coloops (e : Fin 8) : ¬ M₂.IsColoop e := by sorry

def mkPerm8 (f g : Fin 8 → Fin 8)
    (hl : ∀ x : Fin 8, g (f x) = x) (hr : ∀ x : Fin 8, f (g x) = x) : Equiv.Perm (Fin 8) where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr

def lut8 (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 8) : Fin 8 → Fin 8
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7

theorem sPerm_left : ∀ x : Fin 8, lut8 2 1 7 4 3 0 6 5 (lut8 5 1 0 4 3 7 6 2 x) = x := by sorry
theorem sPerm_right : ∀ x : Fin 8, lut8 5 1 0 4 3 7 6 2 (lut8 2 1 7 4 3 0 6 5 x) = x := by sorry

def sPerm : Equiv.Perm (Fin 8) :=
  mkPerm8 (lut8 5 1 0 4 3 7 6 2) (lut8 2 1 7 4 3 0 6 5) sPerm_left sPerm_right

def N : Matroid (Fin 8) := M₂.mapEquiv sPerm.symm

theorem N_ground : N.E = Set.univ := by sorry
theorem N_eRank : N.eRank = 4 := by sorry
theorem hasOnePtFourCycle_H₂ : HasOnePtFourCycle H₂ := by sorry
theorem not_hasOnePtFourCycle_H₁ : ¬ HasOnePtFourCycle H₁ := by sorry
theorem M₁_not_iso_M₂ : ¬ Nonempty (MatroidIso M₁ M₂) := by sorry
theorem M₁_not_iso_N : ¬ Nonempty (MatroidIso M₁ N) := by sorry
theorem N_deleteElem_eq_mapEquiv (e : Fin 8) : (M₂ ＼ {sPerm e}).mapEquiv sPerm.symm = N ＼ {e} := by sorry
theorem N_contractElem_eq_mapEquiv (e : Fin 8) : (M₂ ／ {sPerm e}).mapEquiv sPerm.symm = N ／ {e} := by sorry

theorem oxley_15_4_3_refuted :
    ∃ (M N : Matroid (Fin 8)),
      M.E = Set.univ ∧ N.E = Set.univ ∧
      (∀ e : Fin 8, Nonempty (MatroidIso (M ＼ {e}) (N ＼ {e})) ∧ Nonempty (MatroidIso (M ／ {e}) (N ／ {e}))) ∧
      ¬ Nonempty (MatroidIso M N) := by sorry

/-! ## 3. Proposition 1: Geometric Representability Contrast -/

def IsVectorRep (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {α : Type*} (M : Matroid α) (v : α → V) : Prop :=
  M.E = Set.univ ∧ ∀ I : Set α, M.Indep I ↔ LinearIndependent F (fun x : I => v x.1)

def IsRepresentableOver (F : Type*) [Field F] {α : Type*} (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (v : α → (Fin r → F)), IsVectorRep F M v

def det4 {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : Fin 4 → R) : R :=
  let a := c₀ 0; let b := c₁ 0; let c := c₂ 0; let d := c₃ 0
  let e := c₀ 1; let f := c₁ 1; let g := c₂ 1; let h := c₃ 1
  let i := c₀ 2; let j := c₁ 2; let k := c₂ 2; let l := c₃ 2
  let m := c₀ 3; let n := c₁ 3; let o := c₂ 3; let p := c₃ 3
  a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n))
  - b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m))
  + c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m))
  - d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m))

def m1PointZ : Fin 8 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![2, 0, 0], ![0, 3, 0], ![1, 2, 0],
    ![0, 0, 2], ![1, 0, 2], ![0, 2, 2], ![2, 3, -2]]

def m1VecZ : Fin 8 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 3, 0], ![1, 1, 2, 0],
    ![1, 0, 0, 2], ![1, 1, 0, 2], ![1, 0, 2, 2], ![1, 2, 3, -2]]

def m1Vec (F : Type*) [Field F] (e : Fin 8) : Fin 4 → F :=
  fun i => (m1VecZ e i : F)

theorem det4_eq_matrix_det {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : Fin 4 → R) :
    det4 c₀ c₁ c₂ c₃ = (Matrix.of (fun r c : Fin 4 => ![c₀, c₁, c₂, c₃] c r)).det := by sorry

theorem map_det4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c₀ c₁ c₂ c₃ : Fin 4 → R) :
    f (det4 c₀ c₁ c₂ c₃) = det4 (f ∘ c₀) (f ∘ c₁) (f ∘ c₂) (f ∘ c₃) := by sorry

theorem linearIndependent_fin4_iff_det4_ne_zero {F : Type*} [Field F]
    (c₀ c₁ c₂ c₃ : Fin 4 → F) :
    LinearIndependent F ![c₀, c₁, c₂, c₃] ↔ det4 c₀ c₁ c₂ c₃ ≠ 0 := by sorry

theorem m1VecZ_det4_zero_iff (i₀ i₁ i₂ i₃ : Fin 8)
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    det4 (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃) = 0 ↔ quad i₀ i₁ i₂ i₃ ∈ H₁ := by sorry

theorem m1PointZ_seven_planes :
    (∀ e ∈ quad 0 1 2 3, m1PointZ e 2 = 0) ∧
    (∀ e ∈ quad 0 1 4 5, m1PointZ e 1 = 0) ∧
    (∀ e ∈ quad 0 2 4 6, m1PointZ e 0 = 0) ∧
    (∀ e ∈ quad 1 2 4 7, 3 * m1PointZ e 0 + 2 * m1PointZ e 1 + 3 * m1PointZ e 2 = 6) ∧
    (∀ e ∈ quad 1 3 5 6, 2 * m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 4) ∧
    (∀ e ∈ quad 2 3 5 7, m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 3) ∧
    (∀ e ∈ quad 3 4 6 7, 2 * m1PointZ e 0 + m1PointZ e 2 = 2) := by sorry

theorem exists_base_of_card_le_three_M₁ (F : Finset (Fin 8)) (hF : F.card ≤ 3) :
    ∃ B : Finset (Fin 8), F ⊆ B ∧ B.card = 4 ∧ B ∉ H₁ := by sorry

theorem m1Vec_linearIndependent_quad_iff {F : Type*} [Field F] [CharZero F]
    (B : Finset (Fin 8)) (hB : B.card = 4) :
    LinearIndependent F (fun x : (B : Set (Fin 8)) => m1Vec F x.1) ↔ B ∉ H₁ := by sorry

theorem M₁_isVectorRep_charZero (F : Type*) [Field F] [CharZero F] :
    IsVectorRep F M₁ (m1Vec F) := by sorry

theorem M₁_representable_over_rat : IsRepresentableOver ℚ M₁ := by sorry

theorem M₂_not_isVectorRep (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    (v : Fin 8 → V) : ¬ IsVectorRep F M₂ v := by sorry

theorem M₂_not_representable_over_any_field (F : Type*) [Field F] :
    ¬ IsRepresentableOver F M₂ := by sorry

theorem prop_representability_complete :
    IsRepresentableOver ℚ M₁ ∧ ∀ (F : Type*) [Field F], ¬ IsRepresentableOver F M₂ := by sorry

/-! ## 4. Proposition 2: Structural Bounds, Truncation, Greenwell (1971), & ERC -/

def HasAlignedDeck {α β : Type*} (M : Matroid α) (N : Matroid β) (s : α ≃ β) : Prop :=
  ∀ e : α, Nonempty (MatroidIso (M ＼ {e}) (N ＼ {s e})) ∧ Nonempty (MatroidIso (M ／ {e}) (N ／ {s e}))

namespace HasAlignedDeck
theorem dual {α β : Type*} {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (h : HasAlignedDeck M N s) : HasAlignedDeck M✶ N✶ s := by sorry
end HasAlignedDeck

section SingleElemRanks

variable {α : Type*} {M : Matroid α}

theorem deleteElem_eRank_of_not_isColoop {e : α} (he : ¬ M.IsColoop e) :
    (M ＼ {e}).eRank = M.eRank := by sorry

theorem contractElem_eRank_add_one_of_not_isLoop {e : α} (heE : e ∈ M.E) (he : ¬ M.IsLoop e) :
    (M ／ {e}).eRank + 1 = M.eRank := by sorry

theorem deleteElem_eRank_add_one_of_isColoop {e : α} (he : M.IsColoop e) :
    (M ＼ {e}).eRank + 1 = M.eRank := by sorry

theorem contractElem_eRank_add_one_of_isColoop {e : α} (he : M.IsColoop e) :
    (M ／ {e}).eRank + 1 = M.eRank := by sorry

theorem deleteElem_eRank_of_isLoop {e : α} (he : M.IsLoop e) :
    (M ＼ {e}).eRank = M.eRank := by sorry

theorem contractElem_eRank_of_isLoop {e : α} (he : M.IsLoop e) :
    (M ／ {e}).eRank = M.eRank := by sorry

theorem eRank_eq_coe_toNat [Fintype α] (M : Matroid α) :
    M.eRank = (M.eRank.toNat : ℕ∞) := by sorry

theorem card_rank_cases [Fintype α] (M : Matroid α) (hM : M.E = Set.univ) (e : α) :
    (M.IsLoop e ∧ (M ＼ {e}).eRank.toNat = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat = M.eRank.toNat) ∨
    (M.IsColoop e ∧ (M ＼ {e}).eRank.toNat + 1 = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat) ∨
    (¬ M.IsLoop e ∧ ¬ M.IsColoop e ∧ (M ＼ {e}).eRank.toNat = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat) := by sorry

theorem eRank_eq_zero_of_forall_isLoop [Fintype α] (M : Matroid α)
    (h : ∀ e : α, M.IsLoop e) : M.eRank = 0 := by sorry

theorem eRank_eq_card_of_forall_isColoop [Fintype α] (M : Matroid α)
    (h : ∀ e : α, M.IsColoop e) : M.eRank = (Fintype.card α : ℕ∞) := by sorry

end SingleElemRanks

namespace HasAlignedDeck
theorem eRank_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) : M.eRank = N.eRank := by sorry
end HasAlignedDeck

namespace HasAlignedDeck
theorem isLoop_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (e : α) : M.IsLoop e ↔ N.IsLoop (s e) := by sorry
end HasAlignedDeck

namespace HasAlignedDeck
theorem isColoop_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (e : α) : M.IsColoop e ↔ N.IsColoop (s e) := by sorry
end HasAlignedDeck

theorem minor_reconstructible_of_exists_isLoop {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (hloop : ∃ e : α, M.IsLoop e) :
    Nonempty (MatroidIso M N) := by sorry

theorem minor_reconstructible_of_exists_isColoop {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (hcol : ∃ e : α, M.IsColoop e) :
    Nonempty (MatroidIso M N) := by sorry

theorem parallelClass_encard_add_loops {α : Type*} [Fintype α] {M : Matroid α}
    (hM : M.E = Set.univ) (e : α) :
    ({x : α | M.IsNonloop x ∧ M.closure {x} = M.closure {e}} : Set α).encard + M.loops.encard =
      (M ／ {e}).loops.encard + 1 := by sorry

theorem minor_reconstructible_of_eRank_le_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hr : M.eRank ≤ 2) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by sorry

theorem minor_reconstructible_of_corank_le_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hcr : M✶.eRank ≤ 2) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by sorry

theorem one_le_two_enat : (1 : ℕ∞) ≤ 2 := by sorry

theorem truncate_indep_empty {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) :
    M.Indep ∅ ∧ (∅ : Set α).encard < M.eRank := by sorry

theorem truncate_indep_aug {α : Type*} [Fintype α] (M : Matroid α)
    (I J : Set α) (hI : M.Indep I ∧ I.encard < M.eRank)
    (hInotMax : ¬ Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) I)
    (hJmax : Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) J) :
    ∃ e ∈ J \ I, M.Indep (insert e I) ∧ (insert e I).encard < M.eRank := by sorry

theorem truncate_indep_maximal {α : Type*} [Fintype α] (M : Matroid α)
    (X : Set α) (I : Set α) (hI : M.Indep I ∧ I.encard < M.eRank) (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun K => (M.Indep K ∧ K.encard < M.eRank) ∧ K ⊆ X) J := by sorry

def truncate {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) : Matroid α :=
  (IndepMatroid.mk
    (E := M.E)
    (Indep := fun I => M.Indep I ∧ I.encard < M.eRank)
    (indep_empty := truncate_indep_empty M hr)
    (indep_subset := fun _ _ hI hJI =>
      ⟨hI.1.subset hJI, lt_of_le_of_lt (Set.encard_le_encard hJI) hI.2⟩)
    (indep_aug := truncate_indep_aug M)
    (indep_maximal := fun X _ I hI hIX => truncate_indep_maximal M X I hI hIX)
    (subset_ground := fun _ hI => hI.1.subset_ground)).matroid

theorem truncate_ground {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) :
    (truncate M hr).E = M.E := by sorry

theorem truncate_indep_iff {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) (I : Set α) :
    (truncate M hr).Indep I ↔ M.Indep I ∧ I.encard < M.eRank := by sorry

theorem truncate_deleteElem_of_isColoop {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 1 ≤ M.eRank) {e : α} (he : M.IsColoop e) :
    (truncate M hr) ＼ {e} = M ＼ {e} := by sorry

theorem one_le_contractElem_eRank {α : Type*} [Fintype α]
    {M : Matroid α} (hr : 2 ≤ M.eRank) {e : α} (heE : e ∈ M.E) (he : ¬ M.IsLoop e) :
    1 ≤ (M ／ {e}).eRank := by sorry

namespace HasAlignedDeck
theorem truncate {α β : Type*} [Fintype α] [Fintype β]
    {M₁ : Matroid α} {M₂ : Matroid β} {s : α ≃ β}
    (hM₁ : M₁.E = Set.univ) (hM₂ : M₂.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hr : 2 ≤ M₁.eRank) (hdeck : HasAlignedDeck M₁ M₂ s) :
    HasAlignedDeck
      (MatroidReconst.truncate M₁ (le_trans one_le_two_enat hr))
      (MatroidReconst.truncate M₂ (hdeck.eRank_eq hM₁ hM₂ hn ▸
        le_trans one_le_two_enat hr)) s := by sorry
end HasAlignedDeck

def NoIsolatedVertices {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

def HasSameEdgeDeck {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ β : G.edgeFinset ≃ H.edgeFinset,
    ∀ e : G.edgeFinset, Nonempty ((G.deleteEdges {e.1}) ≃g (H.deleteEdges {(β e).1}))

def HasSameVertexDeck {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ β : V ≃ W,
    ∀ v : V, Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g (H.induce ({β v}ᶜ : Set W)))

noncomputable def spanSubCount {U V : Type*} [Fintype V]
    (K : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun S : SimpleGraph V => S ≤ G ∧ Nonempty (S ≃g K)) := Classical.decPred _
  (Finset.univ.filter (fun S : SimpleGraph V => S ≤ G ∧ Nonempty (S ≃g K))).card

noncomputable def vertexSubCount {U V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  ∑ v : V, spanSubCount K (G.induce ({v}ᶜ : Set V))

theorem card_edgeFinset_induce_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by sorry

theorem spanSubCount_iso_eq {U V W : Type*} [Fintype V] [Fintype W]
    (K : SimpleGraph U) {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    spanSubCount K G = spanSubCount K G' := by sorry

theorem kelly_spanSubCount {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K G =
      ∑ e ∈ G.edgeFinset, spanSubCount K (G.deleteEdges {e}) := by sorry

theorem spanSubCount_eq_of_edgeDeck {U V W : Type*}
    [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeck : HasSameEdgeDeck G H) (hlt : K.edgeFinset.card < G.edgeFinset.card) :
    spanSubCount K G = spanSubCount K H := by sorry

theorem vertexSubCount_iso_eq {U V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (K : SimpleGraph U) {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    vertexSubCount K G = vertexSubCount K G' := by sorry

theorem kelly_vertexSubCount {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card - K.edgeFinset.card) * vertexSubCount K G =
      ∑ e ∈ G.edgeFinset, vertexSubCount K (G.deleteEdges {e}) := by sorry

theorem greenwell_vertexDeck_of_noIsolated {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hH_noIso : NoIsolatedVertices H)
    (hE_pos : 1 ≤ G.edgeFinset.card) (hdeck : HasSameEdgeDeck G H) :
    HasSameVertexDeck G H := by sorry

theorem greenwell_noIsolated_of_edgeDeck {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hdeck : HasSameEdgeDeck G H) : NoIsolatedVertices H := by sorry

theorem greenwell_1971_vertexDeck_of_edgeDeck {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hdeck : HasSameEdgeDeck G H) :
    NoIsolatedVertices H ∧ HasSameVertexDeck G H := by sorry

def lineOfEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) :
    Finset (V ⊕ G.edgeFinset) :=
  insert (Sum.inr e) (e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)

def graphLines {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (V ⊕ G.edgeFinset)) :=
  Finset.univ.image (lineOfEdge G)

theorem lineOfEdge_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) :
    (lineOfEdge G e).card = 3 := by sorry

theorem lineOfEdge_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (lineOfEdge G) := by sorry

theorem graphLines_isSparsePaving {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    IsSparsePaving 3 (graphLines G) := by sorry

def graphMatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    Matroid (V ⊕ G.edgeFinset) :=
  sparsePavingMatroid (graphLines_isSparsePaving G hE2)

theorem graphMatroid_ground {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    (graphMatroid G hE2).E = Set.univ := by sorry

theorem graphMatroid_eRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    (graphMatroid G hE2).eRank = 3 := by sorry

theorem graphIso_of_graphMatroidIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (φ : MatroidIso (graphMatroid G hG) (graphMatroid H hH)) :
    Nonempty (G ≃g H) := by sorry

theorem graphMatroid_alignedDeck {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) (hVertDeck : HasSameVertexDeck G H) :
    ∃ s : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset),
      HasAlignedDeck (graphMatroid G hG) (graphMatroid H hH) s := by sorry

def Rank3MinorReconstructible : Prop :=
  ∀ (k : ℕ) (M N : Matroid (Fin k)),
    M.E = Set.univ → N.E = Set.univ → M.eRank = 3 →
    HasAlignedDeck M N (Equiv.refl (Fin k)) → Nonempty (MatroidIso M N)

namespace Rank3MinorReconstructible
theorem of_equiv
    (hR3 : Rank3MinorReconstructible)
    {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hr : M.eRank = 3)
    (hdeck : HasAlignedDeck M N s) : Nonempty (MatroidIso M N) := by sorry
end Rank3MinorReconstructible

theorem rank3_reconstructible_implies_vertex_edge_reconstructible
    (hR3 : Rank3MinorReconstructible)
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hE2 : 2 ≤ G.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) (hVertDeck : HasSameVertexDeck G H) :
    Nonempty (G ≃g H) := by sorry

theorem rank3_reconstructible_implies_ERC
    (hR3 : Rank3MinorReconstructible)
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) :
    Nonempty (G ≃g H) := by sorry

/-! ## 5. Proposition 3: Exact Minimality `n = 8`, All Three `n = 8` Pairs, `|Aut|`, `U_{3,8}`, & Duality -/

theorem sparsePaving_iso_card_nonBases_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    H₁.card = H₂.card := by sorry

def HasIsolatedOnePtVertex {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ h ∈ H, ∀ h' ∈ H, h' ≠ h → (h ∩ h').card ≠ 1

namespace IsSparsePaving
theorem iso_preserves_hasIsolatedOnePtVertex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂))
    (hIso : HasIsolatedOnePtVertex H₁) : HasIsolatedOnePtVertex H₂ := by sorry
end IsSparsePaving

def HasOnePtDegGeThree {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ h ∈ H, 3 ≤ (H.filter (fun h' => h' ≠ h ∧ (h ∩ h').card = 1)).card

namespace IsSparsePaving
theorem iso_preserves_hasOnePtDegGeThree {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂))
    (hDeg : HasOnePtDegGeThree H₁) : HasOnePtDegGeThree H₂ := by sorry
end IsSparsePaving

def IsPointTransitive {α : Type*} (M : Matroid α) : Prop :=
  ∀ x y : M.E, ∃ φ : MatroidIso M M, φ.toEquiv x = y

theorem M₁_M₂_hasAlignedDeck : HasAlignedDeck M₁ M₂ sPerm := by sorry
theorem M₁_aut_card : Nat.card (MatroidIso M₁ M₁) = 1 := by sorry
theorem M₂_aut_card : Nat.card (MatroidIso M₂ M₂) = 4 := by sorry

def H_A : Finset (Finset (Fin 8)) :=
  { quad (f8 0) (f8 1) (f8 2) (f8 4), quad (f8 0) (f8 1) (f8 3) (f8 5),
    quad (f8 0) (f8 2) (f8 3) (f8 6), quad (f8 0) (f8 4) (f8 5) (f8 7),
    quad (f8 1) (f8 2) (f8 3) (f8 7), quad (f8 1) (f8 4) (f8 5) (f8 6),
    quad (f8 2) (f8 5) (f8 6) (f8 7), quad (f8 3) (f8 4) (f8 6) (f8 7) }

def H_B : Finset (Finset (Fin 8)) :=
  { quad (f8 0) (f8 1) (f8 2) (f8 4), quad (f8 0) (f8 1) (f8 3) (f8 5),
    quad (f8 0) (f8 2) (f8 3) (f8 6), quad (f8 0) (f8 5) (f8 6) (f8 7),
    quad (f8 1) (f8 2) (f8 3) (f8 7), quad (f8 1) (f8 4) (f8 5) (f8 6),
    quad (f8 2) (f8 4) (f8 5) (f8 7), quad (f8 3) (f8 4) (f8 6) (f8 7) }

theorem H_A_card : H_A.card = 8 := by sorry
theorem H_B_card : H_B.card = 8 := by sorry
theorem H_A_isSparsePaving : IsSparsePaving 4 H_A := by sorry
theorem H_B_isSparsePaving : IsSparsePaving 4 H_B := by sorry

def matroidA : Matroid (Fin 8) := sparsePavingMatroid H_A_isSparsePaving
def matroidB : Matroid (Fin 8) := sparsePavingMatroid H_B_isSparsePaving

theorem matroidA_eRank : matroidA.eRank = 4 := by sorry
theorem matroidB_eRank : matroidB.eRank = 4 := by sorry
theorem matroidA_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_A)).card = 62 := by sorry
theorem matroidB_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_B)).card = 62 := by sorry
theorem H_A_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_A ∧ e ∉ B := by sorry
theorem H_B_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_B ∧ e ∉ B := by sorry
theorem H_A_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_A ∧ e ∈ B := by sorry
theorem H_B_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_B ∧ e ∈ B := by sorry
theorem matroidA_matroidB_hasAlignedDeck : HasAlignedDeck matroidA matroidB (Equiv.refl (Fin 8)) := by sorry
theorem hasOnePtFourCycle_H_A : HasOnePtFourCycle H_A := by sorry
theorem not_hasOnePtFourCycle_H_B : ¬ HasOnePtFourCycle H_B := by sorry
theorem matroidA_not_iso_matroidB : ¬ Nonempty (MatroidIso matroidA matroidB) := by sorry
theorem matroidA_pointTransitive : IsPointTransitive matroidA := by sorry
theorem matroidB_pointTransitive : IsPointTransitive matroidB := by sorry
theorem matroidA_aut_card : Nat.card (MatroidIso matroidA matroidA) = 32 := by sorry
theorem matroidB_aut_card : Nat.card (MatroidIso matroidB matroidB) = 8 := by sorry

def H_C : Finset (Finset (Fin 8)) :=
  { quad (f8 0) (f8 1) (f8 2) (f8 4), quad (f8 0) (f8 1) (f8 3) (f8 5),
    quad (f8 0) (f8 2) (f8 3) (f8 6), quad (f8 0) (f8 4) (f8 5) (f8 6),
    quad (f8 1) (f8 2) (f8 6) (f8 7), quad (f8 1) (f8 3) (f8 4) (f8 7),
    quad (f8 2) (f8 3) (f8 5) (f8 7) }

def H_D : Finset (Finset (Fin 8)) :=
  { quad (f8 0) (f8 1) (f8 2) (f8 4), quad (f8 0) (f8 1) (f8 3) (f8 5),
    quad (f8 0) (f8 2) (f8 3) (f8 6), quad (f8 0) (f8 4) (f8 5) (f8 6),
    quad (f8 1) (f8 3) (f8 4) (f8 7), quad (f8 1) (f8 5) (f8 6) (f8 7),
    quad (f8 2) (f8 3) (f8 5) (f8 7) }

theorem H_C_card : H_C.card = 7 := by sorry
theorem H_D_card : H_D.card = 7 := by sorry
theorem H_C_isSparsePaving : IsSparsePaving 4 H_C := by sorry
theorem H_D_isSparsePaving : IsSparsePaving 4 H_D := by sorry

def matroidC : Matroid (Fin 8) := sparsePavingMatroid H_C_isSparsePaving
def matroidD : Matroid (Fin 8) := sparsePavingMatroid H_D_isSparsePaving

theorem matroidC_eRank : matroidC.eRank = 4 := by sorry
theorem matroidD_eRank : matroidD.eRank = 4 := by sorry
theorem matroidC_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_C)).card = 63 := by sorry
theorem matroidD_bases_card : (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_D)).card = 63 := by sorry
theorem H_C_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_C ∧ e ∉ B := by sorry
theorem H_D_exists_base_avoiding (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_D ∧ e ∉ B := by sorry
theorem H_C_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_C ∧ e ∈ B := by sorry
theorem H_D_exists_base_containing (e : Fin 8) : ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_D ∧ e ∈ B := by sorry

theorem sCD_left : ∀ x : Fin 8, lut8 0 1 4 2 5 3 6 7 (lut8 0 1 3 5 2 4 6 7 x) = x := by sorry
theorem sCD_right : ∀ x : Fin 8, lut8 0 1 3 5 2 4 6 7 (lut8 0 1 4 2 5 3 6 7 x) = x := by sorry

def sCD : Equiv.Perm (Fin 8) :=
  mkPerm8
    (lut8 (f8 0) (f8 1) (f8 3) (f8 5) (f8 2) (f8 4) (f8 6) (f8 7))
    (lut8 (f8 0) (f8 1) (f8 4) (f8 2) (f8 5) (f8 3) (f8 6) (f8 7))
    sCD_left sCD_right

theorem matroidC_matroidD_hasAlignedDeck : HasAlignedDeck matroidC matroidD sCD := by sorry
theorem matroidC_aut_card : Nat.card (MatroidIso matroidC matroidC) = 3 := by sorry
theorem matroidD_aut_card : Nat.card (MatroidIso matroidD matroidD) = 3 := by sorry
theorem hasIsolatedOnePtVertex_H_D : HasIsolatedOnePtVertex H_D := by sorry
theorem not_hasIsolatedOnePtVertex_H_C : ¬ HasIsolatedOnePtVertex H_C := by sorry
theorem not_hasIsolatedOnePtVertex_H₁ : ¬ HasIsolatedOnePtVertex H₁ := by sorry
theorem not_hasIsolatedOnePtVertex_H₂ : ¬ HasIsolatedOnePtVertex H₂ := by sorry
theorem hasOnePtDegGeThree_H_C : HasOnePtDegGeThree H_C := by sorry
theorem not_hasOnePtDegGeThree_H₁ : ¬ HasOnePtDegGeThree H₁ := by sorry
theorem not_hasOnePtDegGeThree_H₂ : ¬ HasOnePtDegGeThree H₂ := by sorry
theorem matroidC_not_iso_matroidD : ¬ Nonempty (MatroidIso matroidC matroidD) := by sorry

theorem six_n8_matroids_pairwise_nonIso :
    ¬ Nonempty (MatroidIso M₁ M₂) ∧
    ¬ Nonempty (MatroidIso M₁ matroidA) ∧ ¬ Nonempty (MatroidIso M₁ matroidB) ∧
    ¬ Nonempty (MatroidIso M₁ matroidC) ∧ ¬ Nonempty (MatroidIso M₁ matroidD) ∧
    ¬ Nonempty (MatroidIso M₂ matroidA) ∧ ¬ Nonempty (MatroidIso M₂ matroidB) ∧
    ¬ Nonempty (MatroidIso M₂ matroidC) ∧ ¬ Nonempty (MatroidIso M₂ matroidD) ∧
    ¬ Nonempty (MatroidIso matroidA matroidB) ∧
    ¬ Nonempty (MatroidIso matroidA matroidC) ∧ ¬ Nonempty (MatroidIso matroidA matroidD) ∧
    ¬ Nonempty (MatroidIso matroidB matroidC) ∧ ¬ Nonempty (MatroidIso matroidB matroidD) ∧
    ¬ Nonempty (MatroidIso matroidC matroidD) := by sorry

theorem sparsePaving_fin8_rank4_indep_of_card_le_three
    {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H)
    (I : Set (Fin 8)) (hI : I.encard ≤ 3) :
    (sparsePavingMatroid h).Indep I := by sorry

theorem sparsePaving_fin8_rank4_one_le_eRank {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H) :
    1 ≤ (sparsePavingMatroid h).eRank := by sorry

theorem sparsePaving_fin8_rank4_truncate_uniform
    {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H)
    (I : Set (Fin 8)) :
    (truncate (sparsePavingMatroid h) (sparsePaving_fin8_rank4_one_le_eRank h)).Indep I ↔
      I.encard ≤ 3 := by sorry

theorem M₁_one_le_eRank : 1 ≤ M₁.eRank := by sorry
theorem M₂_one_le_eRank : 1 ≤ M₂.eRank := by sorry
theorem matroidA_one_le_eRank : 1 ≤ matroidA.eRank := by sorry
theorem matroidB_one_le_eRank : 1 ≤ matroidB.eRank := by sorry
theorem matroidC_one_le_eRank : 1 ≤ matroidC.eRank := by sorry
theorem matroidD_one_le_eRank : 1 ≤ matroidD.eRank := by sorry

theorem six_n8_matroids_truncate_eq_U38 (I : Set (Fin 8)) :
    ((truncate M₁ M₁_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate M₂ M₂_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidA matroidA_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidB matroidB_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidC matroidC_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidD matroidD_one_le_eRank).Indep I ↔ I.encard ≤ 3) := by sorry

theorem failingPair_dual_iff {α β : Type*}
    {M : Matroid α} {N : Matroid β} {s : α ≃ β} :
    (HasAlignedDeck M N s ∧ ¬ Nonempty (MatroidIso M N)) ↔
      (HasAlignedDeck M✶ N✶ s ∧ ¬ Nonempty (MatroidIso M✶ N✶)) := by sorry

theorem dual_eRank_add_eRank {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E = Set.univ) :
    M✶.eRank + M.eRank = (Fintype.card α : ℕ∞) := by sorry

theorem all_matroids_le_7_minor_reconstructible (n : ℕ) (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (M N : Matroid (Fin n)) (hM : M.E = Set.univ) (hN : N.E = Set.univ)
    (s : Fin n ≃ Fin n) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by sorry

theorem oxley_15_4_3_min_ground_size_eq_8 :
    (∀ n : ℕ, 2 ≤ n → n < 8 →
      ∀ (M N : Matroid (Fin n)), M.E = Set.univ → N.E = Set.univ →
        ∀ s : Fin n ≃ Fin n, HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∃ (M N : Matroid (Fin 8)), M.E = Set.univ ∧ N.E = Set.univ ∧
      (∃ s : Fin 8 ≃ Fin 8, HasAlignedDeck M N s) ∧ ¬ Nonempty (MatroidIso M N)) := by sorry

/-! ## 6. Headline Proposition Bundles -/

theorem prop_rank2_trunc_erc_complete :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M✶.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β} {s : α ≃ β}
      (hM : M.E = Set.univ) (hN : N.E = Set.univ) (h2 : 2 ≤ Fintype.card α)
      (hrM : 2 ≤ M.eRank) (hdeck : HasAlignedDeck M N s),
      HasAlignedDeck
        (truncate M (le_trans one_le_two_enat hrM))
        (truncate N (hdeck.eRank_eq hM hN h2 ▸ le_trans one_le_two_enat hrM)) s) ∧
    (Rank3MinorReconstructible →
      ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj],
        NoIsolatedVertices G → 4 ≤ G.edgeFinset.card →
        HasSameEdgeDeck G H → Nonempty (G ≃g H)) := by sorry

theorem prop_census_min_size_and_n8_pairs :
    (∀ n : ℕ, 2 ≤ n → n ≤ 7 →
      ∀ (M N : Matroid (Fin n)), M.E = Set.univ → N.E = Set.univ →
        ∀ s : Fin n ≃ Fin n, HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    HasAlignedDeck M₁ M₂ sPerm ∧
    HasAlignedDeck matroidA matroidB (Equiv.refl (Fin 8)) ∧
    HasAlignedDeck matroidC matroidD sCD ∧
    (Nat.card (MatroidIso M₁ M₁) = 1 ∧ Nat.card (MatroidIso M₂ M₂) = 4 ∧
     Nat.card (MatroidIso matroidA matroidA) = 32 ∧ Nat.card (MatroidIso matroidB matroidB) = 8 ∧
     Nat.card (MatroidIso matroidC matroidC) = 3 ∧ Nat.card (MatroidIso matroidD matroidD) = 3) ∧
    (IsPointTransitive matroidA ∧ IsPointTransitive matroidB) := by sorry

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
    (∀ (F : Type u) [Field F], ¬ IsRepresentableOver F M₂) := by sorry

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
        (truncate M (le_trans one_le_two_enat hrM))
        (truncate N (hdeck.eRank_eq hM hN h2 ▸ le_trans one_le_two_enat hrM)) s) ∧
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
        HasSameEdgeDeck G H → Nonempty (G ≃g H)) := by sorry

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
      ((truncate M₁ M₁_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate M₂ M₂_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidA matroidA_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidB matroidB_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidC matroidC_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidD matroidD_one_le_eRank).Indep I ↔ I.encard ≤ 3)) ∧
    (∀ {α β : Type} {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      (HasAlignedDeck M N s ∧ ¬ Nonempty (MatroidIso M N)) ↔
        (HasAlignedDeck M✶ N✶ s ∧ ¬ Nonempty (MatroidIso M✶ N✶))) := by sorry

end MatroidReconst
