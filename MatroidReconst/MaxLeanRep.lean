/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.Counterexample
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# Geometric Representability Contrast for `(M₁, M₂)` (`MatroidReconst.MaxLeanRep`)

Unconditional pure-kernel Lean 4 formalization of Proposition 1 (`prop:representability`):

1. **Vector and matrix representability (`IsVectorRep`, `IsRepresentableOver`)**:
   A matroid `M` on `Set.univ` is represented by `v : α → V` over a field `F` iff
   `∀ I : Set α, M.Indep I ↔ LinearIndependent F (fun x : I => v x.1)`.
2. **`M₁` is representable over `ℚ` (and every characteristic-zero field `F`)**:
   Explicit integer coordinates in `ℤ³` lifted to `4`-vectors `(1, x, y, z)` realize `M₁`
   exactly across all `C(8, 4) = 70` quadruples (7 coplanar non-bases on the 7 affine
   planes of Table 2, and 63 non-coplanar bases).
3. **`M₂` is NOT representable over ANY field `F` (in ANY `F`-vector space `V`)**:
   Pure characteristic-free algebraic proof via standard form on the basis `{0, 1, 2, 4}`
   and a 3-term polynomial determinant syzygy showing `a₂ · det(v₂, v₅, v₆, v₇) = 0`,
   contradicting that both `{0, 1, 3, 4}` and `{2, 5, 6, 7}` are bases of `M₂`.
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid Matrix

/-! ## 1. Representability Definitions -/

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

/-! ## 2. Explicit 4×4 Determinant Helper -/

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

/-- `det4 c₀ c₁ c₂ c₃` equals the Mathlib `Matrix.det` of the `4 × 4` matrix with columns
`c₀, c₁, c₂, c₃`. -/
theorem det4_eq_matrix_det {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : Fin 4 → R) :
    det4 c₀ c₁ c₂ c₃ = (Matrix.of (fun r c : Fin 4 => ![c₀, c₁, c₂, c₃] c r)).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, det4]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  ring

/-- `det4` commutes with ring homomorphisms `f : R →+* S`. -/
theorem map_det4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c₀ c₁ c₂ c₃ : Fin 4 → R) :
    f (det4 c₀ c₁ c₂ c₃) = det4 (f ∘ c₀) (f ∘ c₁) (f ∘ c₂) (f ∘ c₃) := by
  simp only [det4, map_add, map_sub, map_mul, Function.comp_apply]

/-- Four vectors in `Fin 4 → F` over a field `F` are linearly independent iff `det4 ≠ 0`. -/
theorem linearIndependent_fin4_iff_det4_ne_zero {F : Type*} [Field F]
    (c₀ c₁ c₂ c₃ : Fin 4 → F) :
    LinearIndependent F ![c₀, c₁, c₂, c₃] ↔ det4 c₀ c₁ c₂ c₃ ≠ 0 := by
  let A : Matrix (Fin 4) (Fin 4) F := Matrix.of (fun r c : Fin 4 => ![c₀, c₁, c₂, c₃] c r)
  have hdet : det4 c₀ c₁ c₂ c₃ = A.det := det4_eq_matrix_det c₀ c₁ c₂ c₃
  have hT : A.transpose = Matrix.of ![c₀, c₁, c₂, c₃] := by
    ext r c; rfl
  rw [hdet, ← isUnit_iff_ne_zero, ← Matrix.det_transpose, hT,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

/-! ## 3. Explicit `ℤ³` / `ℚ` Realization of `M₁` -/

/-- The 8 integer affine points in `ℤ³` from Table 2 realizing `M₁`:
`(0,0,0), (2,0,0), (0,3,0), (1,2,0), (0,0,2), (1,0,2), (0,2,2), (2,3,-2)`. -/
def m1PointZ : Fin 8 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![2, 0, 0], ![0, 3, 0], ![1, 2, 0],
    ![0, 0, 2], ![1, 0, 2], ![0, 2, 2], ![2, 3, -2]]

/-- Projective lift `(1, x, y, z) ∈ ℤ⁴` of the 8 integer points realizing `M₁`. -/
def m1VecZ : Fin 8 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 3, 0], ![1, 1, 2, 0],
    ![1, 0, 0, 2], ![1, 1, 0, 2], ![1, 0, 2, 2], ![1, 2, 3, -2]]

/-- Cast of `m1VecZ` into any field `F`. -/
def m1Vec (F : Type*) [Field F] (e : Fin 8) : Fin 4 → F :=
  fun i => (m1VecZ e i : F)

/-- Computable boolean test for membership in `H₁` on sorted quadruples `i₀ < i₁ < i₂ < i₃`. -/
private def inH1Sorted (i₀ i₁ i₂ i₃ : Fin 8) : Bool :=
  (i₀ == 0 && i₁ == 1 && i₂ == 2 && i₃ == 3) ||
  (i₀ == 0 && i₁ == 1 && i₂ == 4 && i₃ == 5) ||
  (i₀ == 0 && i₁ == 2 && i₂ == 4 && i₃ == 6) ||
  (i₀ == 1 && i₁ == 2 && i₂ == 4 && i₃ == 7) ||
  (i₀ == 1 && i₁ == 3 && i₂ == 5 && i₃ == 6) ||
  (i₀ == 3 && i₁ == 4 && i₂ == 6 && i₃ == 7) ||
  (i₀ == 2 && i₁ == 3 && i₂ == 5 && i₃ == 7)

private theorem inH1Sorted_iff (i₀ i₁ i₂ i₃ : Fin 8)
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    inH1Sorted i₀ i₁ i₂ i₃ = true ↔ quad i₀ i₁ i₂ i₃ ∈ H₁ := by
  constructor
  · intro h
    simp only [inH1Sorted, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (((((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ <;>
      decide
  · intro hmem
    simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hsorted : ∀ a b c d : Fin 8, a < b → b < c → c < d →
        quad i₀ i₁ i₂ i₃ = quad a b c d → i₀ = a ∧ i₁ = b ∧ i₂ = c ∧ i₃ = d := by
      intro a b c d hab hbc hcd hEq
      have hcard1 : (quad i₀ i₁ i₂ i₃).card = 4 := by
        have h02 : i₀ < i₂ := lt_trans h01 h12
        have h03 : i₀ < i₃ := lt_trans h02 h23
        have h13 : i₁ < i₃ := lt_trans h12 h23
        rw [quad, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [ne_of_lt, h01, h02, h03, h12, h13, h23]
      have hcard2 : (quad a b c d).card = 4 := hEq ▸ hcard1
      have hle : ∀ x ∈ quad a b c d, a ≤ x := by
        intro x hx; simp only [quad, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hle' : ∀ x ∈ quad i₀ i₁ i₂ i₃, i₀ ≤ x := by
        intro x hx; simp only [quad, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      have ha_eq : i₀ = a := le_antisymm
        (hle' a (hEq ▸ by simp [quad])) (hle i₀ (hEq ▸ by simp [quad]))
      subst ha_eq
      have hEq1 : ({i₁, i₂, i₃} : Finset (Fin 8)) = {b, c, d} := by
        have h1 : (quad i₀ i₁ i₂ i₃).erase i₀ = {i₁, i₂, i₃} := by
          rw [quad, Finset.erase_insert]
          simp [ne_of_lt, h01, lt_trans h01 h12, lt_trans (lt_trans h01 h12) h23]
        have h2 : (quad i₀ b c d).erase i₀ = {b, c, d} := by
          rw [quad, Finset.erase_insert]
          simp [ne_of_lt, hab, lt_trans hab hbc, lt_trans (lt_trans hab hbc) hcd]
        rw [← h1, ← h2, hEq]
      have hle2 : ∀ x ∈ ({b, c, d} : Finset (Fin 8)), b ≤ x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      have hle2' : ∀ x ∈ ({i₁, i₂, i₃} : Finset (Fin 8)), i₁ ≤ x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      have hb_eq : i₁ = b := le_antisymm
        (hle2' b (hEq1 ▸ by simp)) (hle2 i₁ (hEq1 ▸ by simp))
      subst hb_eq
      have hEq2 : ({i₂, i₃} : Finset (Fin 8)) = {c, d} := by
        have h1 : ({i₁, i₂, i₃} : Finset (Fin 8)).erase i₁ = {i₂, i₃} := by
          rw [Finset.erase_insert]; simp [ne_of_lt, h12, lt_trans h12 h23]
        have h2 : ({i₁, c, d} : Finset (Fin 8)).erase i₁ = {c, d} := by
          rw [Finset.erase_insert]; simp [ne_of_lt, hbc, lt_trans hbc hcd]
        rw [← h1, ← h2, hEq1]
      have hc_eq : i₂ = c := by
        have h1 : i₂ ∈ ({c, d} : Finset (Fin 8)) := hEq2 ▸ by simp
        have h2 : c ∈ ({i₂, i₃} : Finset (Fin 8)) := hEq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        omega
      subst hc_eq
      have hd_eq : i₃ = d := by
        have h1 : i₃ ∈ ({i₂, d} : Finset (Fin 8)) := hEq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        omega
      exact ⟨rfl, rfl, rfl, hd_eq⟩
    rcases hmem with h | h | h | h | h | h | h
    · rcases hsorted 0 1 2 3 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 0 1 4 5 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 0 2 4 6 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 1 2 4 7 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 1 3 5 6 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 3 4 6 7 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases hsorted 2 3 5 7 (by decide) (by decide) (by decide) h with ⟨rfl, rfl, rfl, rfl⟩; decide

/-- Exact check of all `C(8, 4) = 70` sorted quadruples in `ℤ`: `det4 = 0` iff in `H₁`. -/
private theorem m1VecZ_det4_zero_iff_bool :
    ∀ i₀ : Fin 8, ∀ i₁ : Fin 8, ∀ i₂ : Fin 8, ∀ i₃ : Fin 8,
      i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
      (decide (det4 (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃) = 0) =
        inH1Sorted i₀ i₁ i₂ i₃) := by
  decide

/-- Exact check of all `C(8, 4) = 70` quadruples in `ℤ`: `det4 = 0` iff the quadruple lies in `H₁`. -/
theorem m1VecZ_det4_zero_iff (i₀ i₁ i₂ i₃ : Fin 8)
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    det4 (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃) = 0 ↔ quad i₀ i₁ i₂ i₃ ∈ H₁ := by
  rw [← inH1Sorted_iff i₀ i₁ i₂ i₃ h01 h12 h23,
    ← m1VecZ_det4_zero_iff_bool i₀ i₁ i₂ i₃ h01 h12 h23, decide_eq_true_eq]

/-- Verification of all 7 affine plane equations from Table 2 on `m1PointZ`. -/
theorem m1PointZ_seven_planes :
    (∀ e ∈ quad 0 1 2 3, m1PointZ e 2 = 0) ∧
    (∀ e ∈ quad 0 1 4 5, m1PointZ e 1 = 0) ∧
    (∀ e ∈ quad 0 2 4 6, m1PointZ e 0 = 0) ∧
    (∀ e ∈ quad 1 2 4 7, 3 * m1PointZ e 0 + 2 * m1PointZ e 1 + 3 * m1PointZ e 2 = 6) ∧
    (∀ e ∈ quad 1 3 5 6, 2 * m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 4) ∧
    (∀ e ∈ quad 2 3 5 7, m1PointZ e 0 + m1PointZ e 1 + m1PointZ e 2 = 3) ∧
    (∀ e ∈ quad 3 4 6 7, 2 * m1PointZ e 0 + m1PointZ e 2 = 2) := by
  decide

/-- Every 3-element subset of `Fin 8` is contained in a basis of `M₁` (and hence independent). -/
theorem exists_base_of_card_le_three_M₁ (F : Finset (Fin 8)) (hF : F.card ≤ 3) :
    ∃ B : Finset (Fin 8), F ⊆ B ∧ B.card = 4 ∧ B ∉ H₁ := by
  have haux : ∀ T : Finset (Fin 8), T.card = 3 → ∃ e : Fin 8, e ∉ T ∧ insert e T ∉ H₁ := by
    intro T hT
    by_contra h
    push Not at h
    have hcompl : (Finset.univ \ T).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
    have h1 : 1 < (Finset.univ \ T).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1
    have he₁T : e₁ ∉ T := (Finset.mem_sdiff.mp he₁).2
    have he₂T : e₂ ∉ T := (Finset.mem_sdiff.mp he₂).2
    have h₁ : insert e₁ T ∈ H₁ := h e₁ he₁T
    have h₂ : insert e₂ T ∈ H₁ := h e₂ he₂T
    have hneSet : insert e₁ T ≠ insert e₂ T := by
      intro hEq
      have : e₁ ∈ insert e₂ T := hEq ▸ Finset.mem_insert_self e₁ T
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hne h'
      · exact he₁T h'
    have hinter : T ⊆ insert e₁ T ∩ insert e₂ T :=
      Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have hge : 3 ≤ (insert e₁ T ∩ insert e₂ T).card := hT ▸ Finset.card_le_card hinter
    have hle : (insert e₁ T ∩ insert e₂ T).card ≤ 2 :=
      H₁_isSparsePaving.inter_le _ h₁ _ h₂ hneSet
    omega
  obtain ⟨T, hFT, hTcard⟩ : ∃ T : Finset (Fin 8), F ⊆ T ∧ T.card = 3 :=
    Finset.exists_superset_card_eq hF (by decide : 3 ≤ Fintype.card (Fin 8))
  obtain ⟨e, heT, hnotH⟩ := haux T hTcard
  exact ⟨insert e T, hFT.trans (Finset.subset_insert e T),
    by rw [Finset.card_insert_of_notMem heT, hTcard], hnotH⟩

/-- For any 4-element `Finset (Fin 8)`, `B ∉ H₁` iff the 4 columns `m1Vec F` on `B` are
linearly independent over any characteristic-zero field `F`. -/
theorem m1Vec_linearIndependent_quad_iff {F : Type*} [Field F] [CharZero F]
    (B : Finset (Fin 8)) (hB : B.card = 4) :
    LinearIndependent F (fun x : (B : Set (Fin 8)) => m1Vec F x.1) ↔ B ∉ H₁ := by
  let emb : Fin 4 ↪o Fin 8 := B.orderEmbOfFin hB
  let i₀ := emb 0; let i₁ := emb 1; let i₂ := emb 2; let i₃ := emb 3
  have h01 : i₀ < i₁ := emb.strictMono (by decide)
  have h12 : i₁ < i₂ := emb.strictMono (by decide)
  have h23 : i₂ < i₃ := emb.strictMono (by decide)
  have hB_eq : B = quad i₀ i₁ i₂ i₃ := by
    ext x
    simp only [quad, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hx' : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hx' with ⟨k, rfl⟩
      fin_cases k <;> simp [i₀, i₁, i₂, i₃]
    · rintro (rfl | rfl | rfl | rfl) <;> exact B.orderEmbOfFin_mem hB _
  let eEquiv : Fin 4 ≃ (B : Set (Fin 8)) :=
    { toFun := fun k => ⟨emb k, B.orderEmbOfFin_mem hB k⟩
      invFun := fun x =>
        (Finset.orderIsoOfFin B hB).symm ⟨x.1, x.2⟩
      left_inv := fun k => by
        change (Finset.orderIsoOfFin B hB).symm (Finset.orderIsoOfFin B hB k) = k
        simp
      right_inv := fun x => by
        apply Subtype.ext
        change (Finset.orderIsoOfFin B hB ((Finset.orderIsoOfFin B hB).symm ⟨x.1, x.2⟩)).1 = x.1
        simp }
  have hfun : (fun x : (B : Set (Fin 8)) => m1Vec F x.1) ∘ eEquiv =
      ![m1Vec F i₀, m1Vec F i₁, m1Vec F i₂, m1Vec F i₃] := by
    funext k
    fin_cases k <;> rfl
  rw [← linearIndependent_equiv eEquiv, hfun, linearIndependent_fin4_iff_det4_ne_zero]
  have hcast : det4 (m1Vec F i₀) (m1Vec F i₁) (m1Vec F i₂) (m1Vec F i₃) =
      ((det4 (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃) : ℤ) : F) := by
    have := map_det4 (Int.castRingHom F) (m1VecZ i₀) (m1VecZ i₁) (m1VecZ i₂) (m1VecZ i₃)
    exact this.symm
  rw [hcast, ne_eq, Int.cast_eq_zero, m1VecZ_det4_zero_iff i₀ i₁ i₂ i₃ h01 h12 h23, ← hB_eq]

/-- **`M₁` is representable over every characteristic-zero field `F`** via the integer coordinates
`m1Vec F`. -/
theorem M₁_isVectorRep_charZero (F : Type*) [Field F] [CharZero F] :
    IsVectorRep F M₁ (m1Vec F) := by
  refine ⟨M₁_ground, fun I => ?_⟩
  obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin 8), (S : Set (Fin 8)) = I :=
    ⟨(Set.toFinite I).toFinset, by simp⟩
  constructor
  · intro hI
    rw [Matroid.indep_iff] at hI
    rcases hI with ⟨Bset, hBbase, hSB⟩
    obtain ⟨B, rfl, hBcard, hBH⟩ := hBbase
    have hlinB : LinearIndependent F (fun x : (B : Set (Fin 8)) => m1Vec F x.1) :=
      (m1Vec_linearIndependent_quad_iff B hBcard).mpr hBH
    have hsub : (S : Set (Fin 8)) ⊆ (B : Set (Fin 8)) := hSB
    let incl : ↥(S : Set (Fin 8)) → ↥(B : Set (Fin 8)) := fun x => ⟨x.1, hsub x.2⟩
    have hinj : Function.Injective incl := fun a b hab =>
      Subtype.ext (congrArg (Subtype.val : ↥(B : Set (Fin 8)) → Fin 8) hab)
    exact hlinB.comp incl hinj
  · intro hlin
    have hcard_le : S.card ≤ 4 := by
      have h1 := hlin.fintype_card_le_finrank
      simp only [Module.finrank_fin_fun] at h1
      have hcardEq : Fintype.card ↥(S : Set (Fin 8)) = S.card := by simp
      omega
    by_cases h4 : S.card = 4
    · have hnotH : S ∉ H₁ := (m1Vec_linearIndependent_quad_iff S h4).mp hlin
      exact ((sparsePavingMatroid_isBase_coe H₁_isSparsePaving S).mpr ⟨h4, hnotH⟩).indep
    · have h3 : S.card ≤ 3 := by omega
      obtain ⟨B, hSB, hBcard, hBH⟩ := exists_base_of_card_le_three_M₁ S h3
      have hBbase : M₁.IsBase (B : Set (Fin 8)) :=
        (sparsePavingMatroid_isBase_coe H₁_isSparsePaving B).mpr ⟨hBcard, hBH⟩
      exact hBbase.indep.subset (Finset.coe_subset.mpr hSB)

/-- **`M₁` is representable over `ℚ`** (Proposition 1, Part 1). -/
theorem M₁_representable_over_rat : IsRepresentableOver ℚ M₁ :=
  ⟨4, m1Vec ℚ, M₁_isVectorRep_charZero ℚ⟩

/-! ## 4. `M₂` Is Non-Representable Over EVERY Field `F` -/

/-- Helper: if `v : Fin 8 → V` represents `M₂` over a field `F`, and `u : Fin 8 → (Fin 4 → F)`
are coordinates of `v` in the basis `{v 0, v 1, v 2, v 4}`, then for any 4 distinct indices,
`det4` vanishes iff the quadruple lies in `H₂`. -/
private theorem coord_det4_zero_iff_mem_H₂
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {v : Fin 8 → V} (hv : IsVectorRep F M₂ v)
    (b : Fin 4 → V) (hb_lin : LinearIndependent F b)
    (u : Fin 8 → (Fin 4 → F)) (hu : ∀ k : Fin 8, ∑ i : Fin 4, u k i • b i = v k)
    (p₀ p₁ p₂ p₃ : Fin 8) (hcard : (quad p₀ p₁ p₂ p₃).card = 4) :
    det4 (u p₀) (u p₁) (u p₂) (u p₃) = 0 ↔ quad p₀ p₁ p₂ p₃ ∈ H₂ := by
  let Q : Finset (Fin 8) := quad p₀ p₁ p₂ p₃
  let idx : Fin 4 → Fin 8 := ![p₀, p₁, p₂, p₃]
  have hrange : Finset.univ.image idx = Q := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Q, quad, Finset.mem_insert,
      Finset.mem_singleton, idx]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hinj_idx : Function.Injective idx := by
    have hcardImg : (Finset.univ.image idx).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [hrange, hcard]; decide
    have hon := Finset.card_image_iff.mp hcardImg
    exact fun a b hab => hon (Finset.mem_univ a) (Finset.mem_univ b) hab
  let eQ : Fin 4 ≃ ↥(Q : Set (Fin 8)) :=
    Equiv.ofBijective (fun k => ⟨idx k, by rw [← hrange]; exact Finset.mem_image_of_mem idx (Finset.mem_univ k)⟩)
      ⟨fun a b hab => hinj_idx (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
        rw [Finset.mem_coe, ← hrange, Finset.mem_image] at hx
        rcases hx with ⟨k, -, rfl⟩
        exact ⟨k, rfl⟩⟩
  let φ : (Fin 4 → F) →ₗ[F] V := Fintype.linearCombination F b
  have hφ_ker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.mp hb_lin c hc i
  have hφ_u : ∀ k : Fin 8, φ (u k) = v k := fun k => by
    simp only [φ, Fintype.linearCombination_apply]
    exact hu k
  have hlin_iff : LinearIndependent F (fun x : ↥(Q : Set (Fin 8)) => v x.1) ↔
      det4 (u p₀) (u p₁) (u p₂) (u p₃) ≠ 0 := by
    rw [← linearIndependent_equiv eQ]
    have hcomp : (fun x : ↥(Q : Set (Fin 8)) => v x.1) ∘ eQ = φ ∘ ![u p₀, u p₁, u p₂, u p₃] := by
      funext k
      fin_cases k
      · exact (hφ_u p₀).symm
      · exact (hφ_u p₁).symm
      · exact (hφ_u p₂).symm
      · exact (hφ_u p₃).symm
    rw [hcomp, LinearMap.linearIndependent_iff φ hφ_ker]
    exact linearIndependent_fin4_iff_det4_ne_zero (u p₀) (u p₁) (u p₂) (u p₃)
  have hindep_iff : M₂.Indep (Q : Set (Fin 8)) ↔ Q ∉ H₂ := by
    constructor
    · intro hInd hmem
      rw [Matroid.indep_iff] at hInd
      rcases hInd with ⟨Bset, ⟨B, rfl, hBcard, hBH⟩, hQB⟩
      have hsub : Q ⊆ B := Finset.coe_subset.mp hQB
      have hQcard : Q.card = 4 := hcard
      have hEq : Q = B := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hBH (hEq ▸ hmem)
    · intro hnotH
      exact ((sparsePavingMatroid_isBase_coe H₂_isSparsePaving Q).mpr ⟨hcard, hnotH⟩).indep
  have hmain : det4 (u p₀) (u p₁) (u p₂) (u p₃) ≠ 0 ↔ Q ∉ H₂ := by
    rw [← hlin_iff, ← hv.2 (Q : Set (Fin 8)), hindep_iff]
  exact not_iff_not.mp hmain |> fun h => by simpa [Q] using h

/-- Standard-form coordinate assignment placing `{0, 1, 2, 4}` at the 4 standard basis vectors. -/
private def stdCoord {F : Type*} [Field F] (uRaw : Fin 8 → Fin 4 → F) : Fin 8 → Fin 4 → F
  | ⟨0, _⟩ => ![1, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 1, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 1]
  | k => uRaw k

/-- **`M₂` admits NO vector representation in ANY vector space `V` over ANY field `F`**
(characteristic-free universal non-representability, Proposition 1, Part 2). -/
theorem M₂_not_isVectorRep (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    (v : Fin 8 → V) : ¬ IsVectorRep F M₂ v := by
  intro hv
  -- Step 1: `{0, 1, 2, 4}` is a basis of `M₂`, so `b := ![v 0, v 1, v 2, v 4]` is linearly independent.
  let B0 : Finset (Fin 8) := quad 0 1 2 4
  have hB0_base : M₂.IsBase (B0 : Set (Fin 8)) :=
    (sparsePavingMatroid_isBase_coe H₂_isSparsePaving B0).mpr (by decide)
  have hB0_lin : LinearIndependent F (fun x : ↥(B0 : Set (Fin 8)) => v x.1) :=
    (hv.2 (B0 : Set (Fin 8))).mp hB0_base.indep
  let idxB : Fin 4 → Fin 8 := ![0, 1, 2, 4]
  let b : Fin 4 → V := fun i => v (idxB i)
  have hb_lin : LinearIndependent F b := by
    let incl : Fin 4 → ↥(B0 : Set (Fin 8)) := fun i => ⟨idxB i, by fin_cases i <;> decide⟩
    have hinj : Function.Injective incl := by
      intro i j hij
      have hval : idxB i = idxB j := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp_all [idxB]
    exact hB0_lin.comp incl hinj
  -- Step 2: Every `v k` lies in `span F (range b)` (otherwise `{0, 1, 2, 4, k}` has 5 elements
  -- and would be independent in `M₂`, impossible since `M₂` has rank 4).
  have hspan : ∀ k : Fin 8, v k ∈ Submodule.span F (Set.range b) := by
    intro k
    by_cases hkB : k ∈ B0
    · have hkmem : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by
        fin_cases k <;> simp_all [B0, quad]
      rcases hkmem with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    · by_contra hnotspan
      let S5 : Finset (Fin 8) := insert k B0
      have hS5_card : S5.card = 5 := by
        rw [Finset.card_insert_of_notMem hkB]; decide
      have hS5_not_indep : ¬ M₂.Indep (S5 : Set (Fin 8)) := by
        intro hInd
        rw [Matroid.indep_iff] at hInd
        rcases hInd with ⟨Bset, ⟨B, rfl, hBcard, -⟩, hsub⟩
        have := Finset.card_le_card (Finset.coe_subset.mp hsub)
        omega
      have hS5_lin : LinearIndependent F (fun x : ↥(S5 : Set (Fin 8)) => v x.1) := by
        have hRangeEq : Set.range (fun x : ↥(B0 : Set (Fin 8)) => v x.1) = Set.range b := by
          ext y
          simp only [Set.mem_range, b, idxB]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩
            have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by fin_cases x <;> simp_all [B0, quad]
            rcases this with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i
            · exact ⟨⟨0, by decide⟩, rfl⟩
            · exact ⟨⟨1, by decide⟩, rfl⟩
            · exact ⟨⟨2, by decide⟩, rfl⟩
            · exact ⟨⟨4, by decide⟩, rfl⟩
        let eOpt : Option ↥(B0 : Set (Fin 8)) ≃ ↥(S5 : Set (Fin 8)) :=
          { toFun := fun o => match o with
              | none => ⟨k, Finset.mem_insert_self k B0⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun y =>
              if h : y.1 = k then none
              else some ⟨y.1, by
                have hy := Finset.mem_insert.mp y.2
                exact hy.resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x =>
                have hne : x.1 ≠ k := fun h => hkB (h ▸ x.2)
                simp [hne]
            right_inv := fun y => by
              by_cases h : y.1 = k
              · apply Subtype.ext; simp [h]
              · apply Subtype.ext; simp [h] }
        rw [← linearIndependent_equiv eOpt, Fintype.linearIndependent_iff]
        intro g hsum
        have hg_none : g none = 0 := by
          by_contra hgn
          have hsum_split : g none • v k + ∑ x : ↥(B0 : Set (Fin 8)), g (some x) • v x.1 = 0 := by
            simpa [Fintype.sum_option, eOpt] using hsum
          have heq : g none • v k = - ∑ x : ↥(B0 : Set (Fin 8)), g (some x) • v x.1 :=
            eq_neg_of_add_eq_zero_left hsum_split
          have hvk : v k = (g none)⁻¹ • (- ∑ x : ↥(B0 : Set (Fin 8)), g (some x) • v x.1) := by
            rw [← heq, inv_smul_smul₀ hgn]
          apply hnotspan
          rw [← hRangeEq, hvk]
          exact Submodule.smul_mem _ _ (Submodule.neg_mem _
            (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)))
        have hsum_some : ∑ x : ↥(B0 : Set (Fin 8)), g (some x) • v x.1 = 0 := by
          have hsum_split : g none • v k + ∑ x : ↥(B0 : Set (Fin 8)), g (some x) • v x.1 = 0 := by
            simpa [Fintype.sum_option, eOpt] using hsum
          simpa [hg_none] using hsum_split
        have hg_some : ∀ x : ↥(B0 : Set (Fin 8)), g (some x) = 0 :=
          Fintype.linearIndependent_iff.mp hB0_lin (fun x => g (some x)) hsum_some
        intro o
        cases o with
        | none => exact hg_none
        | some x => exact hg_some x
      exact hS5_not_indep ((hv.2 (S5 : Set (Fin 8))).mpr hS5_lin)
  -- Step 3: Extract coordinates `u : Fin 8 → (Fin 4 → F)` with `u 0 = e₀, u 1 = e₁, u 2 = e₂, u 4 = e₃`.
  have hex : ∀ k : Fin 8, ∃ c : Fin 4 → F, ∑ i : Fin 4, c i • b i = v k := by
    intro k
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan k)
    refine ⟨fun i => c i, ?_⟩
    simpa [Finsupp.sum_fintype] using hc
  choose uRaw huRaw using hex
  let u : Fin 8 → (Fin 4 → F) := stdCoord uRaw
  have hu : ∀ k : Fin 8, ∑ i : Fin 4, u k i • b i = v k := by
    intro k
    fin_cases k
    · change ∑ i : Fin 4, (![1, 0, 0, 0] : Fin 4 → F) i • b i = v 0
      simp [b, idxB, Fin.sum_univ_four]
    · change ∑ i : Fin 4, (![0, 1, 0, 0] : Fin 4 → F) i • b i = v 1
      simp [b, idxB, Fin.sum_univ_four]
    · change ∑ i : Fin 4, (![0, 0, 1, 0] : Fin 4 → F) i • b i = v 2
      simp [b, idxB, Fin.sum_univ_four]
    · exact huRaw 3
    · change ∑ i : Fin 4, (![0, 0, 0, 1] : Fin 4 → F) i • b i = v 4
      simp [b, idxB, Fin.sum_univ_four]
    · exact huRaw 5
    · exact huRaw 6
    · exact huRaw 7
  -- Step 4: Apply `coord_det4_zero_iff_mem_H₂` to the 7 non-bases and 2 bases of `M₂`.
  have h0123 : det4 (u 0) (u 1) (u 2) (u 3) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 0 1 2 3 (by decide)).mpr (by decide)
  have h0145 : det4 (u 0) (u 1) (u 4) (u 5) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 0 1 4 5 (by decide)).mpr (by decide)
  have h0246 : det4 (u 0) (u 2) (u 4) (u 6) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 0 2 4 6 (by decide)).mpr (by decide)
  have h1247 : det4 (u 1) (u 2) (u 4) (u 7) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 1 2 4 7 (by decide)).mpr (by decide)
  have h1356 : det4 (u 1) (u 3) (u 5) (u 6) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 1 3 5 6 (by decide)).mpr (by decide)
  have h3467 : det4 (u 3) (u 4) (u 6) (u 7) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 3 4 6 7 (by decide)).mpr (by decide)
  have h0357 : det4 (u 0) (u 3) (u 5) (u 7) = 0 :=
    (coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 0 3 5 7 (by decide)).mpr (by decide)
  have h0134 : det4 (u 0) (u 1) (u 3) (u 4) ≠ 0 := by
    intro hz
    exact (by decide : quad 0 1 3 4 ∉ H₂)
      ((coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 0 1 3 4 (by decide)).mp hz)
  have h2567 : det4 (u 2) (u 5) (u 6) (u 7) ≠ 0 := by
    intro hz
    exact (by decide : quad 2 5 6 7 ∉ H₂)
      ((coord_det4_zero_iff_mem_H₂ hv b hb_lin u hu 2 5 6 7 (by decide)).mp hz)
  -- Step 5: Evaluate the 4 axis non-bases + basis `0134`, then apply the 3-term syzygy!
  have hu33 : uRaw 3 3 = 0 := by
    change det4 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] (uRaw 3) = 0 at h0123
    simpa [det4] using h0123
  have hu52 : uRaw 5 2 = 0 := by
    change det4 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] (uRaw 5) = 0 at h0145
    have : -uRaw 5 2 = 0 := by simpa [det4] using h0145
    exact neg_eq_zero.mp this
  have hu61 : uRaw 6 1 = 0 := by
    change det4 ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (uRaw 6) = 0 at h0246
    simpa [det4] using h0246
  have hu70 : uRaw 7 0 = 0 := by
    change det4 ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (uRaw 7) = 0 at h1247
    have : -uRaw 7 0 = 0 := by simpa [det4] using h1247
    exact neg_eq_zero.mp this
  have ha2_ne : uRaw 3 2 ≠ 0 := by
    change det4 ![1, 0, 0, 0] ![0, 1, 0, 0] (uRaw 3) ![0, 0, 0, 1] ≠ 0 at h0134
    simpa [det4] using h0134
  change det4 ![0, 1, 0, 0] (uRaw 3) (uRaw 5) (uRaw 6) = 0 at h1356
  change det4 (uRaw 3) ![0, 0, 0, 1] (uRaw 6) (uRaw 7) = 0 at h3467
  change det4 ![1, 0, 0, 0] (uRaw 3) (uRaw 5) (uRaw 7) = 0 at h0357
  change det4 ![0, 0, 1, 0] (uRaw 5) (uRaw 6) (uRaw 7) ≠ 0 at h2567
  simp only [det4, hu33, hu52, hu61, hu70, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add,
    one_mul, mul_one] at h1356 h3467 h0357 h2567
  set a0 := uRaw 3 0; set a1 := uRaw 3 1; set a2 := uRaw 3 2
  set b0 := uRaw 5 0; set b1 := uRaw 5 1; set b4 := uRaw 5 3
  set c0 := uRaw 6 0; set c2 := uRaw 6 2; set c4 := uRaw 6 3
  set d1 := uRaw 7 1; set d2 := uRaw 7 2; set d4 := uRaw 7 3
  have hE1 : a2 * b4 * c0 - a0 * b4 * c2 - a2 * b0 * c4 = 0 := by
    linear_combination -h1356
  have hE2 : a2 * c0 * d1 - a0 * c2 * d1 - a1 * c0 * d2 = 0 := by
    linear_combination h3467
  have hE3 : a2 * b4 * d1 - a1 * b4 * d2 - a2 * b1 * d4 = 0 := by
    linear_combination h0357
  have hD_zero : a2 * (b4 * c0 * d1 - b0 * c4 * d1 - b1 * c0 * d4) = 0 := by
    linear_combination d1 * hE1 - b4 * hE2 + c0 * hE3
  have hD_ne : b4 * c0 * d1 - b0 * c4 * d1 - b1 * c0 * d4 ≠ 0 := by
    intro hz
    apply h2567
    linear_combination hz
  exact mul_ne_zero ha2_ne hD_ne hD_zero

/-- **`M₂` is NOT representable over ANY field `F`** (Proposition 1, Part 2). -/
theorem M₂_not_representable_over_any_field (F : Type*) [Field F] :
    ¬ IsRepresentableOver F M₂ := by
  rintro ⟨r, v, hv⟩
  exact M₂_not_isVectorRep F (Fin r → F) v hv

/-- **Headline Representability Contrast (Proposition 1)**:
`M₁` is representable over `ℚ` (and every characteristic-zero field), whereas `M₂` is
representable over NO field `F` (of any characteristic). -/
theorem prop_representability_complete :
    IsRepresentableOver ℚ M₁ ∧ ∀ (F : Type*) [Field F], ¬ IsRepresentableOver F M₂ :=
  ⟨M₁_representable_over_rat, fun F _ => M₂_not_representable_over_any_field F⟩

end MatroidReconst
