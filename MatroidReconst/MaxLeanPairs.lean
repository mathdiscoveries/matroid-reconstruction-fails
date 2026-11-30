/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.Counterexample
public import MatroidReconst.MaxLeanStruct

import Mathlib.Tactic

/-!
# All Three 8-Element Counterexample Pairs, Automorphism Groups, Truncations, and Duality (`MatroidReconst.MaxLeanPairs`)

Unconditional pure-kernel Lean 4 formalization of the `n = 8` counterexample family and structural
properties in Proposition 3 (`prop:census`):

1. **General sparse-paving invariants and automorphism correspondence**:
   - `sparsePaving_iso_maps_H`, `sparsePaving_iso_of_perm`, `sparsePavingAutEquiv`;
   - `HasIsolatedOnePtVertex` and `HasOnePtDegGeThree` (isomorphism-invariant 1-point graph
     obstructions complementing `HasOnePtFourCycle`);
   - `IsPointTransitive` and a sound-and-complete pure-kernel pruned backtracking counter
     `autCount8` computing exact automorphism group cardinalities on `Fin 8`.
2. **All three 8-element aligned-deck failing pairs**:
   - `(M₁, M₂)` (`|H| = 7`, 63 bases, `|Aut(M₁)| = 1`, `|Aut(M₂)| = 4`);
   - `(matroidA, matroidB)` (`|H| = 8`, 62 bases, identity deck bijection `s = id`, BOTH
     point-transitive with `|Aut(A)| = 32`, `|Aut(B)| = 8`, 1-point graphs `C₄ ⊔ C₄` vs `C₈`);
   - `(matroidC, matroidD)` (`|H| = 7`, 63 bases, `|Aut(C)| = 3`, `|Aut(D)| = 3`, 1-point graphs
     7-vertex tree vs `K₁ ⊔ C₆`).
3. **Pairwise non-isomorphism of all 6 matroids** (`six_n8_matroids_pairwise_nonIso`):
   all 15 pairs among `{M₁, M₂, A, B, C, D}` are pairwise non-isomorphic.
4. **Uniform rank-3 truncations `U_{3,8}`** (`sparsePaving_fin8_rank4_truncate_uniform`,
   `six_n8_matroids_truncate_eq_U38`): every rank-4 sparse paving matroid on `Fin 8` (hence all 6
   counterexample matroids) truncates to the uniform matroid `U_{3,8}`.
5. **Duality involution on failing pairs** (`failingPair_dual_iff`, `dual_eRank_add_eRank`):
   matroid duality pairs rank-`r` and rank-`(n - r)` aligned-deck failures bijectively.
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid

/-! ## 1. General Sparse-Paving Invariants and Automorphisms -/

namespace MatroidIso
/-- Two matroid isomorphisms with the same underlying ground bijection are equal. -/
theorem ext {α β : Type*} {M : Matroid α} {N : Matroid β}
    {φ₁ φ₂ : MatroidIso M N} (h : φ₁.toEquiv = φ₂.toEquiv) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; cases h; rfl
end MatroidIso

/-- Any isomorphism between two rank-`r` sparse paving matroids carries `H₁` onto `H₂`. -/
theorem sparsePaving_iso_maps_H {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    H₁.image (Finset.image (φ.toEquivUniv rfl rfl)) = H₂ := by
  let p : α ≃ β := φ.toEquivUniv rfl rfl
  have hmem : ∀ F : Finset α, F ∈ H₁ ↔ F.image p ∈ H₂ := by
    intro F
    constructor
    · intro hF
      have hcard : F.card = r := h₁.card_eq F hF
      have hnb₁ : ¬ (sparsePavingMatroid h₁).IsBase (F : Set α) := by
        rw [sparsePavingMatroid_isBase_coe]; exact fun h => h.2 hF
      have hnb₂ : ¬ (sparsePavingMatroid h₂).IsBase ((F.image p : Finset β) : Set β) := by
        rw [Finset.coe_image, ← φ.toEquivUniv_isBase_iff rfl rfl (F : Set α)]
        exact hnb₁
      rw [sparsePavingMatroid_isBase_coe, Finset.card_image_of_injective F p.injective, hcard] at hnb₂
      push Not at hnb₂
      exact hnb₂ rfl
    · intro hFp
      have hcard : F.card = r := by
        have := h₂.card_eq (F.image p) hFp
        rwa [Finset.card_image_of_injective F p.injective] at this
      have hnb₂ : ¬ (sparsePavingMatroid h₂).IsBase ((F.image p : Finset β) : Set β) := by
        rw [sparsePavingMatroid_isBase_coe]; exact fun h => h.2 hFp
      have hnb₁ : ¬ (sparsePavingMatroid h₁).IsBase (F : Set α) := by
        rwa [φ.toEquivUniv_isBase_iff rfl rfl (F : Set α), ← Finset.coe_image]
      rw [sparsePavingMatroid_isBase_coe, hcard] at hnb₁
      push Not at hnb₁
      exact hnb₁ rfl
  ext K
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact (hmem F).mp hF
  · intro hK
    refine ⟨K.image p.symm, (hmem _).mpr ?_, ?_⟩
    · rw [Finset.image_image]; simpa [Function.comp_def] using hK
    · rw [Finset.image_image]; change (K.image (p ∘ p.symm)) = K; simp [Function.comp_def]

/-- Conversely, a bijection `p : α ≃ β` sending `H₁` onto `H₂` induces an isomorphism
`sparsePavingMatroid h₁ ≃i sparsePavingMatroid h₂`. -/
def sparsePaving_iso_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (p : α ≃ β) (himg : H₁.image (Finset.image p) = H₂) :
    sparsePavingMatroid h₁ ≃i sparsePavingMatroid h₂ :=
  MatroidIso.ofEquivIsBase p (by simp [sparsePavingMatroid_ground]) fun B => by
    obtain ⟨F, rfl⟩ : ∃ F : Finset α, (F : Set α) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
    rw [← Finset.coe_image, sparsePavingMatroid_isBase_coe, sparsePavingMatroid_isBase_coe,
      Finset.card_image_of_injective F p.injective]
    constructor
    · rintro ⟨hcard, hnot⟩
      refine ⟨hcard, fun hmem => hnot ?_⟩
      rw [← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨F', hF', hEq⟩
      exact (Finset.image_injective p.injective hEq) ▸ hF'
    · rintro ⟨hcard, hnot⟩
      refine ⟨hcard, fun hmem => hnot ?_⟩
      rw [← himg]
      exact Finset.mem_image_of_mem (Finset.image p) hmem

/-- Equivalence between matroid automorphisms of `sparsePavingMatroid h` and permutations of `α`
stabilizing the circuit-hyperplane family `H`. -/
def sparsePavingAutEquiv {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {H : Finset (Finset α)} (h : IsSparsePaving r H) :
    (sparsePavingMatroid h ≃i sparsePavingMatroid h) ≃
      {p : Equiv.Perm α // H.image (Finset.image p) = H} where
  toFun φ := ⟨φ.toEquivUniv rfl rfl, sparsePaving_iso_maps_H h h φ⟩
  invFun p := sparsePaving_iso_of_equiv h h p.1 p.2
  left_inv φ := by
    apply MatroidIso.ext
    ext ⟨x, hx⟩
    rfl
  right_inv p := by
    apply Subtype.ext
    ext x
    rfl

/-- Isomorphic rank-`r` sparse paving matroids have the same number of circuit-hyperplanes. -/
theorem sparsePaving_iso_card_nonBases_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂)) :
    H₁.card = H₂.card := by
  have himg := sparsePaving_iso_maps_H h₁ h₂ φ
  rw [← himg, Finset.card_image_of_injective _
    (Finset.image_injective (φ.toEquivUniv rfl rfl).injective)]

/-- A circuit-hyperplane family `H` has an isolated vertex in its 1-point intersection graph. -/
def HasIsolatedOnePtVertex {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ h ∈ H, ∀ h' ∈ H, h' ≠ h → (h ∩ h').card ≠ 1

private theorem finset_image_inter_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Finset α) :
    (s ∩ t).image f = s.image f ∩ t.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨x, ⟨hxs, hxt⟩, rfl⟩
    exact ⟨⟨x, hxs, rfl⟩, ⟨x, hxt, rfl⟩⟩
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
    exact ⟨x₁, ⟨hx₁, hf hEq ▸ hx₂⟩, rfl⟩

namespace IsSparsePaving
/-- `HasIsolatedOnePtVertex` is preserved by isomorphism of rank-`r` sparse paving matroids. -/
theorem iso_preserves_hasIsolatedOnePtVertex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂))
    (hIso : HasIsolatedOnePtVertex H₁) : HasIsolatedOnePtVertex H₂ := by
  let p : α ≃ β := φ.toEquivUniv rfl rfl
  have himg : H₁.image (Finset.image p) = H₂ := sparsePaving_iso_maps_H h₁ h₂ φ
  rcases hIso with ⟨h, hh, hdeg0⟩
  refine ⟨h.image p, himg ▸ Finset.mem_image_of_mem _ hh, fun h' hh' hne => ?_⟩
  rw [← himg, Finset.mem_image] at hh'
  rcases hh' with ⟨h₀, hh₀, rfl⟩
  have hne₀ : h₀ ≠ h := fun heq => hne (heq ▸ rfl)
  rw [← finset_image_inter_of_injective p.injective h h₀, Finset.card_image_of_injective _ p.injective]
  exact hdeg0 h₀ hh₀ hne₀
end IsSparsePaving

/-- A circuit-hyperplane family `H` has a vertex of degree `≥ 3` in its 1-point intersection graph. -/
def HasOnePtDegGeThree {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∃ h ∈ H, 3 ≤ (H.filter (fun h' => h' ≠ h ∧ (h ∩ h').card = 1)).card

namespace IsSparsePaving
/-- `HasOnePtDegGeThree` is preserved by isomorphism of rank-`r` sparse paving matroids. -/
theorem iso_preserves_hasOnePtDegGeThree {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    (φ : MatroidIso (sparsePavingMatroid h₁) (sparsePavingMatroid h₂))
    (hDeg : HasOnePtDegGeThree H₁) : HasOnePtDegGeThree H₂ := by
  let p : α ≃ β := φ.toEquivUniv rfl rfl
  have himg : H₁.image (Finset.image p) = H₂ := sparsePaving_iso_maps_H h₁ h₂ φ
  rcases hDeg with ⟨h, hh, h3⟩
  refine ⟨h.image p, himg ▸ Finset.mem_image_of_mem _ hh, ?_⟩
  have hcard : (H₁.filter (fun h' => h' ≠ h ∧ (h ∩ h').card = 1)).card =
      (H₂.filter (fun h' => h' ≠ h.image p ∧ (h.image p ∩ h').card = 1)).card := by
    refine Finset.card_bij (fun h' _ => h'.image p) ?_ ?_ ?_
    · intro h' hh'
      rcases Finset.mem_filter.mp hh' with ⟨h'H, h'ne, h'1⟩
      refine Finset.mem_filter.mpr ⟨himg ▸ Finset.mem_image_of_mem _ h'H,
        fun heq => h'ne (Finset.image_injective p.injective heq), ?_⟩
      rw [← finset_image_inter_of_injective p.injective h h', Finset.card_image_of_injective _ p.injective]
      exact h'1
    · intro _ _ _ _ heq; exact Finset.image_injective p.injective heq
    · intro K hK
      rcases Finset.mem_filter.mp hK with ⟨KH, Kne, K1⟩
      rw [← himg, Finset.mem_image] at KH
      rcases KH with ⟨h', h'H, rfl⟩
      refine ⟨h', Finset.mem_filter.mpr ⟨h'H, fun heq => Kne (heq ▸ rfl), ?_⟩, rfl⟩
      rw [← finset_image_inter_of_injective p.injective h h', Finset.card_image_of_injective _ p.injective] at K1
      exact K1
  omega
end IsSparsePaving

/-- A matroid `M` is **point-transitive** if its automorphism group acts transitively on `M.E`. -/
def IsPointTransitive {α : Type*} (M : Matroid α) : Prop :=
  ∀ x y : M.E, ∃ φ : M ≃i M, φ.toEquiv x = y

/-! ## 2. Pure-Kernel Exact Automorphism Group Counter on `Fin 8` -/

/-- Binary encoding `∑ x ∈ S, 2^x` is strictly less than `2^n` for every subset `S ⊆ Fin n`. -/
theorem finset_sum_pow_two_lt : ∀ {n : ℕ} (S : Finset (Fin n)),
    (∑ x ∈ S, 2 ^ x.1) < 2 ^ n
  | 0, S => by
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst this; simp
  | n + 1, S => by
    have hle : ∑ x ∈ S, 2 ^ x.1 ≤ ∑ x : Fin (n + 1), 2 ^ x.1 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hfull : ∑ x : Fin (n + 1), 2 ^ x.1 = 2 ^ (n + 1) - 1 := by
      clear hle S
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Binary encoding `S ↦ ∑ x ∈ S, 2^x` is injective on `Finset (Fin n)`. -/
theorem finset_sum_pow_two_injective : ∀ {n : ℕ} {S T : Finset (Fin n)},
    (∑ x ∈ S, 2 ^ x.1) = (∑ x ∈ T, 2 ^ x.1) → S = T
  | 0, S, T, _ => by
    rw [Finset.eq_empty_of_isEmpty S, Finset.eq_empty_of_isEmpty T]
  | n + 1, S, T, hEq => by
    let last : Fin (n + 1) := Fin.last n
    let S' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
    let T' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ T)
    have hsplit : ∀ U : Finset (Fin (n + 1)),
        ∑ x ∈ U, 2 ^ x.1 =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc ∈ U), 2 ^ i.1) +
            (if last ∈ U then 2 ^ n else 0) := by
      intro U
      have h1 : ∑ x ∈ U, 2 ^ x.1 = ∑ x : Fin (n + 1), if x ∈ U then 2 ^ x.1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, last]
      congr 1
      rw [← Finset.sum_filter]
    have hS : ∑ x ∈ S, 2 ^ x.1 = (∑ i ∈ S', 2 ^ i.1) + (if last ∈ S then 2 ^ n else 0) := hsplit S
    have hT : ∑ x ∈ T, 2 ^ x.1 = (∑ i ∈ T', 2 ^ i.1) + (if last ∈ T then 2 ^ n else 0) := hsplit T
    have hltS : (∑ i ∈ S', 2 ^ i.1) < 2 ^ n := finset_sum_pow_two_lt S'
    have hltT : (∑ i ∈ T', 2 ^ i.1) < 2 ^ n := finset_sum_pow_two_lt T'
    have hlast : last ∈ S ↔ last ∈ T := by
      have hE := hEq; rw [hS, hT] at hE
      by_cases h1 : last ∈ S <;> by_cases h2 : last ∈ T <;>
        simp only [h1, h2, ↓reduceIte, add_zero] at hE <;> simp only [h1, h2] <;> omega
    have hsubEq : (∑ i ∈ S', 2 ^ i.1) = (∑ i ∈ T', 2 ^ i.1) := by
      by_cases h1 : last ∈ S
      · have h2 : last ∈ T := hlast.mp h1
        simp only [h1, h2, ↓reduceIte] at hS hT; omega
      · have h2 : last ∉ T := fun h => h1 (hlast.mpr h)
        simp only [h1, h2, ↓reduceIte, add_zero] at hS hT; omega
    have hST' : S' = T' := finset_sum_pow_two_injective hsubEq
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · exact hlast
    · have := Finset.ext_iff.mp hST' i
      simpa [S', T'] using this

/-- Binary bitmask of a 4-tuple of distinct elements of `Fin 8`. -/
def quadMask (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : ℕ :=
  2 ^ q.1.1 + 2 ^ q.2.1.1 + 2 ^ q.2.2.1.1 + 2 ^ q.2.2.2.1

/-- Membership test of `x : Fin 8` in a 4-tuple `q`. -/
def memQuad (x : Fin 8) (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Bool :=
  x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2

/-- Degree of `x : Fin 8` in a list of 4-tuples `qs`. -/
def degQs (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (x : Fin 8) : ℕ :=
  (qs.filter (memQuad x)).length

/-- Co-occurrence count of `x, y : Fin 8` in a list of 4-tuples `qs`. -/
def pairQs (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (x y : Fin 8) : ℕ :=
  (qs.filter (fun q => memQuad x q && memQuad y q)).length

/-- Check whether a candidate permutation list `p : List (Fin 8)` maps every quad in `qs` to a
quad whose bitmask lies in `masks`. -/
def checkPermQs (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (masks : List ℕ)
    (p : List (Fin 8)) : Bool :=
  qs.all (fun q =>
    masks.contains (quadMask (p.getD q.1.1 0, p.getD q.2.1.1 0, p.getD q.2.2.1.1 0, p.getD q.2.2.2.1 0)))

/-- Pruned backtracking search for all automorphisms of a 4-subset family `qs` on `Fin 8`, pruning
at each depth `k` by injectivity, element degree `degQs`, and pairwise co-occurrence `pairQs`. -/
def autExt8 (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (masks : List ℕ) :
    (k rem : ℕ) → List (Fin 8) → List (List (Fin 8))
  | _, 0, p => if checkPermQs qs masks p then [p] else []
  | k, rem + 1, p =>
    if hk : k < 8 then
      let kf : Fin 8 := ⟨k, hk⟩
      (List.finRange 8).flatMap fun y =>
        if !p.contains y && degQs qs kf == degQs qs y &&
            (List.finRange k).all (fun j =>
              if hj : j.1 < 8 then
                pairQs qs ⟨j.1, hj⟩ kf == pairQs qs (p.getD j.1 0) y
              else true) then
          autExt8 qs masks (k + 1) rem (p ++ [y])
        else []
    else []

/-- All automorphisms found by `autExt8` for `qs`. -/
def autList8 (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) : List (List (Fin 8)) :=
  autExt8 qs (qs.map quadMask) 0 8 []

private theorem list_contains_iff {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.contains a = true ↔ a ∈ l := by
  simp

private theorem list_getD_eq {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Soundness of `autExt8`: every returned list has length `k + rem`, is `Nodup`, and satisfies
`checkPermQs`. -/
private theorem autExt8_sound (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (masks : List ℕ) :
    ∀ (rem k : ℕ) (p : List (Fin 8)), p.length = k → p.Nodup →
      ∀ l ∈ autExt8 qs masks k rem p,
        l.length = k + rem ∧ l.Nodup ∧ checkPermQs qs masks l = true
  | 0, k, p, hlen, hnd, l, hl => by
    simp only [autExt8] at hl
    split at hl
    · rename_i hchk
      simp only [List.mem_singleton] at hl
      subst hl; exact ⟨hlen, hnd, hchk⟩
    · simp at hl
  | rem + 1, k, p, hlen, hnd, l, hl => by
    simp only [autExt8] at hl
    split at hl
    · rename_i hk
      rw [List.mem_flatMap] at hl
      rcases hl with ⟨y, -, hyl⟩
      split at hyl
      · rename_i hcond
        have hyNot : y ∉ p := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          intro hmem
          have htrue : p.contains y = true := (list_contains_iff p y).mpr hmem
          rw [htrue] at hcond
          exact absurd hcond.1.1 (by decide)
        have hlen' : (p ++ [y]).length = k + 1 := by simp [hlen]
        have hnd' : (p ++ [y]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton y, fun a ha b hb hab => by
            simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hyNot ha⟩
        have hrec := autExt8_sound qs masks rem (k + 1) (p ++ [y]) hlen' hnd' l hyl
        refine ⟨by omega, hrec.2.1, hrec.2.2⟩
      · simp at hyl
    · simp at hl

/-- Completeness of `autExt8`: every permutation `p : Equiv.Perm (Fin 8)` preserving `degQs`,
`pairQs`, and `checkPermQs` appears in `autList8 qs`. -/
private theorem autExt8_complete (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8)) (masks : List ℕ)
    (p : Equiv.Perm (Fin 8))
    (hdeg : ∀ x : Fin 8, degQs qs (p x) = degQs qs x)
    (hpair : ∀ x y : Fin 8, pairQs qs (p x) (p y) = pairQs qs x y)
    (hchk : checkPermQs qs masks (List.ofFn p) = true) :
    ∀ (rem k : ℕ), k + rem = 8 →
      List.ofFn p ∈ autExt8 qs masks k rem ((List.ofFn p).take k)
  | 0, k, hkr => by
    have hk : k = 8 := by omega
    subst hk
    have htake : (List.ofFn p).take 8 = List.ofFn p := by
      rw [List.take_of_length_le]; rw [List.length_ofFn]
    simp only [autExt8, htake, hchk, ↓reduceIte, List.mem_singleton]
  | rem + 1, k, hkr => by
    have hk : k < 8 := by omega
    simp only [autExt8, dite_eq_left hk, List.mem_flatMap]
    let y : Fin 8 := p ⟨k, hk⟩
    refine ⟨y, List.mem_finRange y, ?_⟩
    have hlen_take : ((List.ofFn p).take k).length = k := by
      rw [List.length_take, List.length_ofFn]; omega
    have hnot : ((List.ofFn p).take k).contains y = false := by
      cases hc : ((List.ofFn p).take k).contains y
      · rfl
      · exfalso
        have hmem := (list_contains_iff _ y).mp hc
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨i, hi, hEq⟩
        have hi_lt : i < k := by omega
        rw [List.getElem_take, List.getElem_ofFn] at hEq
        have hinj := p.injective hEq
        have : i = k := congrArg Fin.val hinj
        omega
    have hdeg_k : (degQs qs ⟨k, hk⟩ == degQs qs y) = true := by
      simp [y, hdeg]
    have hpair_k : (List.finRange k).all (fun j =>
        if hj : j.1 < 8 then
          pairQs qs ⟨j.1, hj⟩ ⟨k, hk⟩ == pairQs qs (((List.ofFn p).take k).getD j.1 0) y
        else true) = true := by
      rw [List.all_eq_true]
      intro j _
      have hj8 : j.1 < 8 := by omega
      rw [dite_eq_left hj8]
      have hj_len : j.1 < ((List.ofFn p).take k).length := by omega
      have hget : ((List.ofFn p).take k).getD j.1 0 = p ⟨j.1, hj8⟩ := by
        rw [list_getD_eq _ _ _ hj_len, List.getElem_take, List.getElem_ofFn]
      rw [hget]
      simp [y, hpair]
    have hcond : (!((List.ofFn p).take k).contains y &&
        (degQs qs ⟨k, hk⟩ == degQs qs y) &&
        (List.finRange k).all (fun j =>
          if hj : j.1 < 8 then
            pairQs qs ⟨j.1, hj⟩ ⟨k, hk⟩ == pairQs qs (((List.ofFn p).take k).getD j.1 0) y
          else true)) = true := by
      rw [hnot, hdeg_k, hpair_k]; rfl
    simp only [hcond, ↓reduceIte]
    have htake_succ : (List.ofFn p).take k ++ [y] = (List.ofFn p).take (k + 1) := by
      apply List.ext_getElem
      · rw [List.length_append, hlen_take, List.length_singleton, List.length_take, List.length_ofFn]; omega
      · intro i hi1 hi2
        have hlen_succ : ((List.ofFn p).take (k + 1)).length = k + 1 := by
          rw [List.length_take, List.length_ofFn]; omega
        by_cases hik : i < k
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        · have hi_eq : i = k := by omega
          subst hi_eq
          rw [List.getElem_append_right (by omega)]
          simp only [hlen_take, Nat.sub_self, List.getElem_singleton, List.getElem_take, List.getElem_ofFn, y]
    rw [htake_succ]
    exact autExt8_complete qs masks p hdeg hpair hchk rem (k + 1) (by omega)

/-- Convert a length-8 nodup list `l : List (Fin 8)` into `Equiv.Perm (Fin 8)`. -/
private noncomputable def permOfNodupList8 (l : List (Fin 8)) (hlen : l.length = 8)
    (hnd : l.Nodup) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (fun i : Fin 8 => l[i.1]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => by
        have := (List.Nodup.getElem_inj_iff hnd).mp hij
        exact Fin.ext this, rfl⟩)

private theorem ofFn_permOfNodupList8 (l : List (Fin 8)) (hlen : l.length = 8) (hnd : l.Nodup) :
    List.ofFn (permOfNodupList8 l hlen hnd) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    rfl

/-- Master exact automorphism cardinality theorem for any rank-4 sparse paving matroid on `Fin 8`
whose circuit-hyperplane family `H` is listed by `qs`. -/
theorem sparsePaving_fin8_aut_card
    {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H)
    (qs : List (Fin 8 × Fin 8 × Fin 8 × Fin 8))
    (hqs_H : H = (qs.map (fun q => quad q.1 q.2.1 q.2.2.1 q.2.2.2)).toFinset)
    (hqs_card4_all : qs.all (fun q => (quad q.1 q.2.1 q.2.2.1 q.2.2.2).card == 4) = true)
    (hdeg_eq : ∀ x : Fin 8, degQs qs x = (H.filter (fun F => x ∈ F)).card)
    (hpair_eq : ∀ x y : Fin 8, pairQs qs x y = (H.filter (fun F => x ∈ F ∧ y ∈ F)).card)
    (hnd : (autList8 qs).Nodup) :
    Nat.card (MatroidIso (sparsePavingMatroid h) (sparsePavingMatroid h)) = (autList8 qs).length := by
  classical
  have hqs_card4 : ∀ q ∈ qs, (quad q.1 q.2.1 q.2.2.1 q.2.2.2).card = 4 := by
    intro q hq
    exact beq_iff_eq.mp (List.all_eq_true.mp hqs_card4_all q hq)
  rw [Nat.card_congr (sparsePavingAutEquiv h), Nat.card_eq_fintype_card]
  have hmask_quad : ∀ (q : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      (quad q.1 q.2.1 q.2.2.1 q.2.2.2).card = 4 →
      ∑ x ∈ quad q.1 q.2.1 q.2.2.1 q.2.2.2, 2 ^ x.1 = quadMask q := by
    intro ⟨a, b, c, d⟩ h4
    have hab : a ≠ b := by
      intro heq; subst heq
      have : ({a, a, c, d} : Finset (Fin 8)) = {a, c, d} := by ext x; simp
      have hle : ({a, c, d} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    have hac : a ≠ c := by
      intro heq; subst heq
      have : ({a, b, a, d} : Finset (Fin 8)) = {a, b, d} := by ext x; simp; tauto
      have hle : ({a, b, d} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    have had : a ≠ d := by
      intro heq; subst heq
      have : ({a, b, c, a} : Finset (Fin 8)) = {a, b, c} := by ext x; simp; tauto
      have hle : ({a, b, c} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    have hbc : b ≠ c := by
      intro heq; subst heq
      have : ({a, b, b, d} : Finset (Fin 8)) = {a, b, d} := by ext x; simp
      have hle : ({a, b, d} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    have hbd : b ≠ d := by
      intro heq; subst heq
      have : ({a, b, c, b} : Finset (Fin 8)) = {a, b, c} := by ext x; simp; tauto
      have hle : ({a, b, c} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    have hcd : c ≠ d := by
      intro heq; subst heq
      have : ({a, b, c, c} : Finset (Fin 8)) = {a, b, c} := by ext x; simp
      have hle : ({a, b, c} : Finset (Fin 8)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      rw [quad, this] at h4; omega
    rw [quad, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton, quadMask]
    ring
  have hchk_iff : ∀ p : Equiv.Perm (Fin 8),
      checkPermQs qs (qs.map quadMask) (List.ofFn p) = true ↔
        H.image (Finset.image p) = H := by
    intro p
    have hget : ∀ x : Fin 8, (List.ofFn p).getD x.1 0 = p x := fun x => by
      rw [list_getD_eq _ _ _ (by rw [List.length_ofFn]; exact x.2), List.getElem_ofFn]
    have himg_iff : H.image (Finset.image p) = H ↔ ∀ F ∈ H, F.image p ∈ H := by
      constructor
      · intro heq F hF; rw [← heq]; exact Finset.mem_image_of_mem _ hF
      · intro hsub
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro K hK
          rcases Finset.mem_image.mp hK with ⟨F, hF, rfl⟩
          exact hsub F hF
        · rw [Finset.card_image_of_injective _ (Finset.image_injective p.injective)]
    rw [himg_iff]
    simp only [checkPermQs, List.all_eq_true, list_contains_iff, List.mem_map, hget]
    constructor
    · intro hall F hF
      rw [hqs_H, List.mem_toFinset, List.mem_map] at hF
      rcases hF with ⟨q, hq, rfl⟩
      rcases hall q hq with ⟨q', hq', hmaskEq⟩
      have hcard_img : (quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2)).card = 4 := by
        have h1 : (quad q.1 q.2.1 q.2.2.1 q.2.2.2).image p =
            quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2) := by
          simp [quad, Finset.image_insert]
        rw [← h1, Finset.card_image_of_injective _ p.injective, hqs_card4 q hq]
      have hsumEq : ∑ x ∈ quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2), 2 ^ x.1 =
          ∑ x ∈ quad q'.1 q'.2.1 q'.2.2.1 q'.2.2.2, 2 ^ x.1 := by
        rw [hmask_quad (p q.1, p q.2.1, p q.2.2.1, p q.2.2.2) hcard_img,
          hmask_quad q' (hqs_card4 q' hq'), hmaskEq]
      have hsetEq : quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2) =
          quad q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 := finset_sum_pow_two_injective hsumEq
      have himgQ : (quad q.1 q.2.1 q.2.2.1 q.2.2.2).image p =
          quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2) := by
        simp [quad, Finset.image_insert]
      rw [himgQ, hsetEq, hqs_H, List.mem_toFinset, List.mem_map]
      exact ⟨q', hq', rfl⟩
    · intro hall q hq
      have hmem : (quad q.1 q.2.1 q.2.2.1 q.2.2.2).image p ∈ H := by
        apply hall
        rw [hqs_H, List.mem_toFinset, List.mem_map]
        exact ⟨q, hq, rfl⟩
      rw [hqs_H, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨q', hq', hEq⟩
      have himgQ : (quad q.1 q.2.1 q.2.2.1 q.2.2.2).image p =
          quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2) := by
        simp [quad, Finset.image_insert]
      have hsetEq : quad q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 =
          quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2) := hEq.trans himgQ
      have hcard_img : (quad (p q.1) (p q.2.1) (p q.2.2.1) (p q.2.2.2)).card = 4 := by
        rw [← hsetEq]; exact hqs_card4 q' hq'
      refine ⟨q', hq', ?_⟩
      rw [← hmask_quad q' (hqs_card4 q' hq'),
        ← hmask_quad (p q.1, p q.2.1, p q.2.2.1, p q.2.2.2) hcard_img, hsetEq]
  -- Bijection between `{p : Perm (Fin 8) // H.image (Finset.image p) = H}` and `(autList8 qs).toFinset`!
  have hbij : Fintype.card {p : Equiv.Perm (Fin 8) // H.image (Finset.image p) = H} =
      (autList8 qs).toFinset.card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => List.ofFn p) ?_ ?_ ?_
    · intro p hp
      have hAut : H.image (Finset.image p) = H := (Finset.mem_filter.mp hp).2
      rw [List.mem_toFinset]
      have hdegP : ∀ x : Fin 8, degQs qs (p x) = degQs qs x := fun x => by
        rw [hdeg_eq (p x), hdeg_eq x]
        symm
        refine Finset.card_bij (fun F _ => F.image p) ?_ ?_ ?_
        · intro F hF
          rcases Finset.mem_filter.mp hF with ⟨FH, hxF⟩
          exact Finset.mem_filter.mpr ⟨hAut ▸ Finset.mem_image_of_mem _ FH,
            Finset.mem_image_of_mem p hxF⟩
        · intro _ _ _ _ heq; exact Finset.image_injective p.injective heq
        · intro K hK
          rcases Finset.mem_filter.mp hK with ⟨KH, hpxK⟩
          rw [← hAut, Finset.mem_image] at KH
          rcases KH with ⟨F, FH, rfl⟩
          refine ⟨F, Finset.mem_filter.mpr ⟨FH, ?_⟩, rfl⟩
          rcases Finset.mem_image.mp hpxK with ⟨y, hyF, hyEq⟩
          exact (p.injective hyEq) ▸ hyF
      have hpairP : ∀ x y : Fin 8, pairQs qs (p x) (p y) = pairQs qs x y := fun x y => by
        rw [hpair_eq (p x) (p y), hpair_eq x y]
        symm
        refine Finset.card_bij (fun F _ => F.image p) ?_ ?_ ?_
        · intro F hF
          rcases Finset.mem_filter.mp hF with ⟨FH, hxF, hyF⟩
          exact Finset.mem_filter.mpr ⟨hAut ▸ Finset.mem_image_of_mem _ FH,
            Finset.mem_image_of_mem p hxF, Finset.mem_image_of_mem p hyF⟩
        · intro _ _ _ _ heq; exact Finset.image_injective p.injective heq
        · intro K hK
          rcases Finset.mem_filter.mp hK with ⟨KH, hpxK, hpyK⟩
          rw [← hAut, Finset.mem_image] at KH
          rcases KH with ⟨F, FH, rfl⟩
          refine ⟨F, Finset.mem_filter.mpr ⟨FH, ?_, ?_⟩, rfl⟩
          · rcases Finset.mem_image.mp hpxK with ⟨z, hzF, hzEq⟩
            exact (p.injective hzEq) ▸ hzF
          · rcases Finset.mem_image.mp hpyK with ⟨z, hzF, hzEq⟩
            exact (p.injective hzEq) ▸ hzF
      exact autExt8_complete qs (qs.map quadMask) p hdegP hpairP ((hchk_iff p).mpr hAut) 8 0 rfl
    · intro p₁ _ p₂ _ hEq
      ext x
      have h1 := congrArg (fun l : List (Fin 8) => l.getD x.1 0) hEq
      rw [list_getD_eq _ _ _ (by rw [List.length_ofFn]; exact x.2),
        list_getD_eq _ _ _ (by rw [List.length_ofFn]; exact x.2),
        List.getElem_ofFn, List.getElem_ofFn] at h1
      exact congrArg Fin.val h1
    · intro l hl
      rw [List.mem_toFinset] at hl
      have ⟨hlen, hndL, hchkL⟩ := autExt8_sound qs (qs.map quadMask) 8 0 [] rfl List.nodup_nil l hl
      let p : Equiv.Perm (Fin 8) := permOfNodupList8 l (by omega) hndL
      have hof : List.ofFn p = l := ofFn_permOfNodupList8 l (by omega) hndL
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (hchk_iff p).mp (hof.symm ▸ hchkL)⟩, hof⟩
  rw [hbij, List.toFinset_card_of_nodup hnd]

/-! ## 3. Exact Automorphism Groups and Aligned Deck for `(M₁, M₂)` -/

/-- `(M₁, M₂)` share an aligned minor deck under `sPerm`. -/
theorem M₁_M₂_hasAlignedDeck : HasAlignedDeck M₁ M₂ sPerm := fun e =>
  ⟨⟨deck_deletions_iso_M₂ e⟩, ⟨deck_contractions_iso_M₂ e⟩⟩

/-- Explicit quad lists for `H₁` and `H₂`. -/
def qsM₁ : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,3),(0,1,4,5),(0,2,4,6),(1,2,4,7),(1,3,5,6),(3,4,6,7),(2,3,5,7)]

def qsM₂ : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,3),(0,1,4,5),(0,2,4,6),(1,2,4,7),(1,3,5,6),(3,4,6,7),(0,3,5,7)]

theorem M₁_aut_card : Nat.card (MatroidIso M₁ M₁) = 1 :=
  (sparsePaving_fin8_aut_card H₁_isSparsePaving qsM₁
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

theorem M₂_aut_card : Nat.card (MatroidIso M₂ M₂) = 4 :=
  (sparsePaving_fin8_aut_card H₂_isSparsePaving qsM₂
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

/-! ## 4. Pair 2: Point-Transitive Identity-Deck Pair `(matroidA, matroidB)` -/

/-- Circuit-hyperplane family of `A` (8 non-bases, 62 bases, 1-point graph `C₄ ⊔ C₄`). -/
def qsA : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,4,5,7),(1,2,3,7),(1,4,5,6),(2,5,6,7),(3,4,6,7)]

/-- Circuit-hyperplane family of `B` (8 non-bases, 62 bases, 1-point graph `C₈`). -/
def qsB : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,5,6,7),(1,2,3,7),(1,4,5,6),(2,4,5,7),(3,4,6,7)]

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

theorem H_A_card : H_A.card = 8 := by decide
theorem H_B_card : H_B.card = 8 := by decide

theorem H_A_isSparsePaving : IsSparsePaving 4 H_A where
  card_eq h hh := by
    simp only [H_A, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H_A, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 3, by decide⟩

theorem H_B_isSparsePaving : IsSparsePaving 4 H_B where
  card_eq h hh := by
    simp only [H_B, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H_B, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 3, by decide⟩

def matroidA : Matroid (Fin 8) := sparsePavingMatroid H_A_isSparsePaving
def matroidB : Matroid (Fin 8) := sparsePavingMatroid H_B_isSparsePaving

theorem matroidA_eRank : matroidA.eRank = 4 := sparsePavingMatroid_eRank H_A_isSparsePaving
theorem matroidB_eRank : matroidB.eRank = 4 := sparsePavingMatroid_eRank H_B_isSparsePaving

theorem H_A_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_A ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩

theorem H_B_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_B ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩

theorem H_A_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_A ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

theorem H_B_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_B ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

/-- Explicit deletion-card witnesses for `(matroidA, matroidB)` under the identity bijection. -/
def delPermAB : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 1 2 3 6 5 4 7) (lut8 0 1 2 3 6 5 4 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 2 1 0 3 4 5 6 7) (lut8 2 1 0 3 4 5 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 0 1 2 3 6 5 4 7) (lut8 0 1 2 3 6 5 4 7) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 1 2 0 3 4 5 7 6) (lut8 2 0 1 3 4 5 7 6) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 1 2 0 3 4 7 5 6) (lut8 2 0 1 3 4 6 7 5) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 1 2 4 7 0 3 6 5) (lut8 4 0 1 5 2 7 6 3) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)

/-- Explicit contraction-card witnesses for `(matroidA, matroidB)` under the identity bijection. -/
def conPermAB : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 3 1 2 5 6 4 7) (lut8 0 2 3 1 6 4 5 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 0 3 2 1 6 5 4 7) (lut8 0 3 2 1 6 5 4 7) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 1 2 0 3 4 5 7 6) (lut8 2 0 1 3 4 5 7 6) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 0 1 2 3 6 5 4 7) (lut8 0 1 2 3 6 5 4 7) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 1 2 4 5 0 3 6 7) (lut8 4 0 1 5 2 3 6 7) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 0 1 2 3 6 5 4 7) (lut8 0 1 2 3 6 5 4 7) (by decide) (by decide)

/-- `matroidA` and `matroidB` share identical single-element deletion and contraction decks under
the identity bijection `Equiv.refl (Fin 8)`. -/
theorem matroidA_matroidB_hasAlignedDeck :
    HasAlignedDeck matroidA matroidB (Equiv.refl (Fin 8)) := by
  intro e
  constructor
  · exact ⟨sparsePaving_deleteElem_iso H_A_isSparsePaving H_B_isSparsePaving
      (H_A_exists_base_avoiding e) (H_B_exists_base_avoiding e) (delPermAB e)
      (by fin_cases e <;> decide) (by fin_cases e <;> decide)⟩
  · exact ⟨sparsePaving_contractElem_iso H_A_isSparsePaving H_B_isSparsePaving
      (H_A_exists_base_containing e) (H_B_exists_base_containing e) (conPermAB e)
      (by fin_cases e <;> decide) (by fin_cases e <;> decide)⟩

/-- `H_A` has a 1-point intersection 4-cycle (`0124 - 0457 - 1456 - 0135`? No: `0124 - 3467 - 0135 - 2567`!). -/
theorem hasOnePtFourCycle_H_A : HasOnePtFourCycle H_A :=
  ⟨quad 0 1 2 4, by decide,
   quad 3 4 6 7, by decide,
   quad 0 1 3 5, by decide,
   quad 2 5 6 7, by decide,
   by decide⟩

/-- Indexing the 8 circuit-hyperplanes of `H_B` by `Fin 8` to certify `¬ HasOnePtFourCycle H_B`
(its 1-point intersection graph is the 8-cycle `C₈`). -/
def hbRow : Fin 8 → Finset (Fin 8)
  | ⟨0, _⟩ => quad 0 1 2 4
  | ⟨1, _⟩ => quad 0 1 3 5
  | ⟨2, _⟩ => quad 0 2 3 6
  | ⟨3, _⟩ => quad 0 5 6 7
  | ⟨4, _⟩ => quad 1 2 3 7
  | ⟨5, _⟩ => quad 1 4 5 6
  | ⟨6, _⟩ => quad 2 4 5 7
  | ⟨7, _⟩ => quad 3 4 6 7

private theorem mem_H_B_iff_exists_hbRow (h : Finset (Fin 8)) :
    h ∈ H_B ↔ ∃ i : Fin 8, h = hbRow i := by
  simp only [H_B, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [hbRow, f8]

theorem not_hasOnePtFourCycle_H_B : ¬ HasOnePtFourCycle H_B := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hprop⟩
  obtain ⟨ia, rfl⟩ := (mem_H_B_iff_exists_hbRow a).mp ha
  obtain ⟨ib, rfl⟩ := (mem_H_B_iff_exists_hbRow b).mp hb
  obtain ⟨ic, rfl⟩ := (mem_H_B_iff_exists_hbRow c).mp hc
  obtain ⟨id_, rfl⟩ := (mem_H_B_iff_exists_hbRow d).mp hd
  have hCheck : ∀ i j k l : Fin 8,
      ¬ (hbRow i ≠ hbRow k ∧ hbRow j ≠ hbRow l ∧
         (hbRow i ∩ hbRow j).card = 1 ∧ (hbRow j ∩ hbRow k).card = 1 ∧
         (hbRow k ∩ hbRow l).card = 1 ∧ (hbRow l ∩ hbRow i).card = 1) := by decide
  exact hCheck ia ib ic id_ hprop

/-- `matroidA` and `matroidB` are non-isomorphic. -/
theorem matroidA_not_iso_matroidB : ¬ Nonempty (MatroidIso matroidA matroidB) := fun ⟨φ⟩ =>
  not_hasOnePtFourCycle_H_B
    ((H_A_isSparsePaving.iso_preserves_hasOnePtFourCycle H_B_isSparsePaving φ).mp hasOnePtFourCycle_H_A)

/-- Transitivity witnesses for `matroidA` (sending `0 ↦ i`). -/
def autA_to : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 1 0 2 3 4 5 7 6) (lut8 1 0 2 3 4 5 7 6) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 2 3 0 1 6 7 4 5) (lut8 2 3 0 1 6 7 4 5) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 3 2 0 1 6 7 5 4) (lut8 2 3 1 0 7 6 4 5) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 4 5 0 1 7 6 2 3) (lut8 2 3 6 7 0 1 5 4) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 5 4 0 1 7 6 3 2) (lut8 2 3 7 6 1 0 5 4) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 6 7 2 3 5 4 0 1) (lut8 6 7 2 3 5 4 0 1) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 7 6 2 3 5 4 1 0) (lut8 7 6 2 3 5 4 1 0) (by decide) (by decide)

/-- Transitivity witnesses for `matroidB` (sending `0 ↦ i`). -/
def autB_to : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 1 2 3 0 7 4 5 6) (lut8 3 0 1 2 5 6 7 4) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 2 3 0 1 6 7 4 5) (lut8 2 3 0 1 6 7 4 5) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 3 0 1 2 5 6 7 4) (lut8 1 2 3 0 7 4 5 6) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 4 7 6 5 3 2 1 0) (lut8 7 6 5 4 0 3 2 1) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 5 4 7 6 2 1 0 3) (lut8 6 5 4 7 1 0 3 2) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 6 5 4 7 1 0 3 2) (lut8 5 4 7 6 2 1 0 3) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 7 6 5 4 0 3 2 1) (lut8 4 7 6 5 3 2 1 0) (by decide) (by decide)

theorem matroidA_pointTransitive : IsPointTransitive matroidA := by
  rintro ⟨x, _⟩ ⟨y, _⟩
  have hAut : ∀ i : Fin 8, H_A.image (Finset.image (autA_to i)) = H_A := by
    intro i; fin_cases i <;> decide
  have h0 : ∀ i : Fin 8, autA_to i 0 = i := by intro i; fin_cases i <;> decide
  let φx : matroidA ≃i matroidA := sparsePaving_iso_of_equiv H_A_isSparsePaving H_A_isSparsePaving
    (autA_to x) (hAut x)
  let φy : matroidA ≃i matroidA := sparsePaving_iso_of_equiv H_A_isSparsePaving H_A_isSparsePaving
    (autA_to y) (hAut y)
  refine ⟨φx.symm.trans φy, ?_⟩
  apply Subtype.ext
  change autA_to y ((autA_to x).symm x) = y
  have hx0 : (autA_to x).symm x = 0 := (autA_to x).symm_apply_eq.mpr (h0 x).symm
  rw [hx0, h0 y]

theorem matroidB_pointTransitive : IsPointTransitive matroidB := by
  rintro ⟨x, _⟩ ⟨y, _⟩
  have hAut : ∀ i : Fin 8, H_B.image (Finset.image (autB_to i)) = H_B := by
    intro i; fin_cases i <;> decide
  have h0 : ∀ i : Fin 8, autB_to i 0 = i := by intro i; fin_cases i <;> decide
  let φx : matroidB ≃i matroidB := sparsePaving_iso_of_equiv H_B_isSparsePaving H_B_isSparsePaving
    (autB_to x) (hAut x)
  let φy : matroidB ≃i matroidB := sparsePaving_iso_of_equiv H_B_isSparsePaving H_B_isSparsePaving
    (autB_to y) (hAut y)
  refine ⟨φx.symm.trans φy, ?_⟩
  apply Subtype.ext
  change autB_to y ((autB_to x).symm x) = y
  have hx0 : (autB_to x).symm x = 0 := (autB_to x).symm_apply_eq.mpr (h0 x).symm
  rw [hx0, h0 y]

theorem matroidA_aut_card : Nat.card (MatroidIso matroidA matroidA) = 32 :=
  (sparsePaving_fin8_aut_card H_A_isSparsePaving qsA
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

theorem matroidB_aut_card : Nat.card (MatroidIso matroidB matroidB) = 8 :=
  (sparsePaving_fin8_aut_card H_B_isSparsePaving qsB
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

/-! ## 5. Pair 3: `(matroidC, matroidD)` (Tree vs `K₁ ⊔ C₆`) -/

def qsC : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,4,5,6),(1,2,6,7),(1,3,4,7),(2,3,5,7)]

def qsD : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,4,5,6),(1,3,4,7),(1,5,6,7),(2,3,5,7)]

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

theorem H_C_card : H_C.card = 7 := by decide
theorem H_D_card : H_D.card = 7 := by decide

theorem H_C_isSparsePaving : IsSparsePaving 4 H_C where
  card_eq h hh := by
    simp only [H_C, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H_C, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 3, by decide⟩

theorem H_D_isSparsePaving : IsSparsePaving 4 H_D where
  card_eq h hh := by
    simp only [H_D, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    simp only [H_D, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
    rcases hh₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hh₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exists_base := ⟨quad 0 1 2 3, by decide⟩

def matroidC : Matroid (Fin 8) := sparsePavingMatroid H_C_isSparsePaving
def matroidD : Matroid (Fin 8) := sparsePavingMatroid H_D_isSparsePaving

theorem matroidC_eRank : matroidC.eRank = 4 := sparsePavingMatroid_eRank H_C_isSparsePaving
theorem matroidD_eRank : matroidD.eRank = 4 := sparsePavingMatroid_eRank H_D_isSparsePaving

theorem H_C_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_C ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩

theorem H_D_exists_base_avoiding (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_D ∧ e ∉ B := by
  fin_cases e
  · exact ⟨quad 1 2 3 4, by decide⟩
  · exact ⟨quad 0 2 3 4, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩

theorem H_C_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_C ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

theorem H_D_exists_base_containing (e : Fin 8) :
    ∃ B : Finset (Fin 8), B.card = 4 ∧ B ∉ H_D ∧ e ∈ B := by
  fin_cases e
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 2 3, by decide⟩
  · exact ⟨quad 0 1 3 4, by decide⟩
  · exact ⟨quad 0 1 2 5, by decide⟩
  · exact ⟨quad 0 1 2 6, by decide⟩
  · exact ⟨quad 0 1 2 7, by decide⟩

theorem sCD_left : ∀ x : Fin 8, lut8 0 1 4 2 5 3 6 7 (lut8 0 1 3 5 2 4 6 7 x) = x := by decide
theorem sCD_right : ∀ x : Fin 8, lut8 0 1 3 5 2 4 6 7 (lut8 0 1 4 2 5 3 6 7 x) = x := by decide

/-- Deck-aligning permutation `sCD : Fin 8 ≃ Fin 8` for `(matroidC, matroidD)`. -/
def sCD : Equiv.Perm (Fin 8) :=
  mkPerm8
    (lut8 (f8 0) (f8 1) (f8 3) (f8 5) (f8 2) (f8 4) (f8 6) (f8 7))
    (lut8 (f8 0) (f8 1) (f8 4) (f8 2) (f8 5) (f8 3) (f8 6) (f8 7))
    sCD_left sCD_right

def delPermCD : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 1 3 5 6 2 4 7) (lut8 0 1 5 2 6 3 4 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 0 5 3 6 1 4 2 7) (lut8 0 4 6 2 5 1 3 7) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 0 1 4 5 2 6 3 7) (lut8 0 1 4 6 2 3 5 7) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 0 4 1 5 2 6 3 7) (lut8 0 2 4 6 1 3 5 7) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 0 5 3 6 1 4 2 7) (lut8 0 4 6 2 5 1 3 7) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)

def conPermCD : Fin 8 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8 (lut8 0 1 2 3 4 5 6 7) (lut8 0 1 2 3 4 5 6 7) (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm8 (lut8 0 1 5 4 3 2 6 7) (lut8 0 1 5 4 3 2 6 7) (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm8 (lut8 0 2 3 1 6 4 5 7) (lut8 0 3 1 2 5 6 4 7) (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm8 (lut8 0 3 6 5 2 1 4 7) (lut8 0 5 4 1 6 3 2 7) (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm8 (lut8 0 3 6 5 2 1 4 7) (lut8 0 5 4 1 6 3 2 7) (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm8 (lut8 0 2 3 1 5 4 6 7) (lut8 0 3 1 2 5 4 6 7) (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm8 (lut8 0 1 5 4 2 3 6 7) (lut8 0 1 4 5 3 2 6 7) (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm8 (lut8 0 1 3 5 6 2 4 7) (lut8 0 1 5 2 6 3 4 7) (by decide) (by decide)

theorem matroidC_matroidD_hasAlignedDeck :
    HasAlignedDeck matroidC matroidD sCD := by
  intro e
  constructor
  · exact ⟨sparsePaving_deleteElem_iso H_C_isSparsePaving H_D_isSparsePaving
      (H_C_exists_base_avoiding e) (H_D_exists_base_avoiding (sCD e)) (delPermCD e)
      (by fin_cases e <;> decide) (by fin_cases e <;> decide)⟩
  · exact ⟨sparsePaving_contractElem_iso H_C_isSparsePaving H_D_isSparsePaving
      (H_C_exists_base_containing e) (H_D_exists_base_containing (sCD e)) (conPermCD e)
      (by fin_cases e <;> decide) (by fin_cases e <;> decide)⟩

theorem matroidC_aut_card : Nat.card (MatroidIso matroidC matroidC) = 3 :=
  (sparsePaving_fin8_aut_card H_C_isSparsePaving qsC
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

theorem matroidD_aut_card : Nat.card (MatroidIso matroidD matroidD) = 3 :=
  (sparsePaving_fin8_aut_card H_D_isSparsePaving qsD
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

/-- Invariant separations among `{M₁, M₂, C, D}`:
- `D` has an isolated 1-point vertex (`quad 0 1 3 5`), whereas `M₁, M₂, C` do not.
- `C` has a 1-point vertex of degree 3 (`quad 0 4 5 6`), whereas `M₁, M₂, D` do not.
- `M₂` has a 1-point 4-cycle, whereas `M₁` does not (already proved in `Counterexample.lean`). -/
theorem hasIsolatedOnePtVertex_H_D : HasIsolatedOnePtVertex H_D :=
  ⟨quad 0 1 3 5, by decide, by
    intro h' hh' hne
    simp only [H_D, Finset.mem_insert, Finset.mem_singleton] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · decide
    · decide⟩

theorem not_hasIsolatedOnePtVertex_H_C : ¬ HasIsolatedOnePtVertex H_C := by
  rintro ⟨h, hh, hdeg0⟩
  simp only [H_C, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdeg0 (quad 2 3 5 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 2 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 3 4 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 2 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 1 3 5) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 2 3 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 1 2 4) (by decide) (by decide) (by decide)

theorem not_hasIsolatedOnePtVertex_H₁ : ¬ HasIsolatedOnePtVertex H₁ := by
  rintro ⟨h, hh, hdeg0⟩
  simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdeg0 (quad 3 4 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 3 4 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 3 5 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 3 5 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 2 4 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 1 2 3) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 2 4 6) (by decide) (by decide) (by decide)

theorem not_hasIsolatedOnePtVertex_H₂ : ¬ HasIsolatedOnePtVertex H₂ := by
  rintro ⟨h, hh, hdeg0⟩
  simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdeg0 (quad 3 4 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 3 4 6 7) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 3 5 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 1 3 5 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 2 4 6) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 1 2 3) (by decide) (by decide) (by decide)
  · exact hdeg0 (quad 0 2 4 6) (by decide) (by decide) (by decide)

theorem hasOnePtDegGeThree_H_C : HasOnePtDegGeThree H_C :=
  ⟨quad 0 4 5 6, by decide, by decide⟩

theorem not_hasOnePtDegGeThree_H₁ : ¬ HasOnePtDegGeThree H₁ := by
  rintro ⟨h, hh, h3⟩
  simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem not_hasOnePtDegGeThree_H₂ : ¬ HasOnePtDegGeThree H₂ := by
  rintro ⟨h, hh, h3⟩
  simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem matroidC_not_iso_matroidD : ¬ Nonempty (MatroidIso matroidC matroidD) := fun ⟨φ⟩ =>
  not_hasIsolatedOnePtVertex_H_C
    (H_D_isSparsePaving.iso_preserves_hasIsolatedOnePtVertex H_C_isSparsePaving φ.symm
      hasIsolatedOnePtVertex_H_D)

/-! ## 6. All 6 Counterexample Matroids on `Fin 8` Are Pairwise Non-Isomorphic -/

/-- All 15 pairs among `{M₁, M₂, matroidA, matroidB, matroidC, matroidD}` are non-isomorphic. -/
theorem six_n8_matroids_pairwise_nonIso :
    ¬ Nonempty (MatroidIso M₁ M₂) ∧
    ¬ Nonempty (MatroidIso M₁ matroidA) ∧ ¬ Nonempty (MatroidIso M₁ matroidB) ∧
    ¬ Nonempty (MatroidIso M₁ matroidC) ∧ ¬ Nonempty (MatroidIso M₁ matroidD) ∧
    ¬ Nonempty (MatroidIso M₂ matroidA) ∧ ¬ Nonempty (MatroidIso M₂ matroidB) ∧
    ¬ Nonempty (MatroidIso M₂ matroidC) ∧ ¬ Nonempty (MatroidIso M₂ matroidD) ∧
    ¬ Nonempty (MatroidIso matroidA matroidB) ∧
    ¬ Nonempty (MatroidIso matroidA matroidC) ∧ ¬ Nonempty (MatroidIso matroidA matroidD) ∧
    ¬ Nonempty (MatroidIso matroidB matroidC) ∧ ¬ Nonempty (MatroidIso matroidB matroidD) ∧
    ¬ Nonempty (MatroidIso matroidC matroidD) := by
  refine ⟨M₁_not_iso_M₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    matroidA_not_iso_matroidB, ?_, ?_, ?_, ?_, matroidC_not_iso_matroidD⟩
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H₁_isSparsePaving H_A_isSparsePaving φ; rw [H₁_card, H_A_card] at this; omega
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H₁_isSparsePaving H_B_isSparsePaving φ; rw [H₁_card, H_B_card] at this; omega
  · rintro ⟨φ⟩; exact not_hasOnePtDegGeThree_H₁ (H_C_isSparsePaving.iso_preserves_hasOnePtDegGeThree H₁_isSparsePaving φ.symm hasOnePtDegGeThree_H_C)
  · rintro ⟨φ⟩; exact not_hasIsolatedOnePtVertex_H₁ (H_D_isSparsePaving.iso_preserves_hasIsolatedOnePtVertex H₁_isSparsePaving φ.symm hasIsolatedOnePtVertex_H_D)
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H₂_isSparsePaving H_A_isSparsePaving φ; rw [H₂_card, H_A_card] at this; omega
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H₂_isSparsePaving H_B_isSparsePaving φ; rw [H₂_card, H_B_card] at this; omega
  · rintro ⟨φ⟩; exact not_hasOnePtDegGeThree_H₂ (H_C_isSparsePaving.iso_preserves_hasOnePtDegGeThree H₂_isSparsePaving φ.symm hasOnePtDegGeThree_H_C)
  · rintro ⟨φ⟩; exact not_hasIsolatedOnePtVertex_H₂ (H_D_isSparsePaving.iso_preserves_hasIsolatedOnePtVertex H₂_isSparsePaving φ.symm hasIsolatedOnePtVertex_H_D)
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H_A_isSparsePaving H_C_isSparsePaving φ; rw [H_A_card, H_C_card] at this; omega
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H_A_isSparsePaving H_D_isSparsePaving φ; rw [H_A_card, H_D_card] at this; omega
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H_B_isSparsePaving H_C_isSparsePaving φ; rw [H_B_card, H_C_card] at this; omega
  · rintro ⟨φ⟩; have := sparsePaving_iso_card_nonBases_eq H_B_isSparsePaving H_D_isSparsePaving φ; rw [H_B_card, H_D_card] at this; omega

/-! ## 7. Uniform Rank-3 Truncation `U_{3,8}` of Every Rank-4 Sparse Paving Matroid on `Fin 8` -/

/-- Every subset `I` of size `≤ 3` in a rank-4 sparse paving matroid on `Fin 8` is independent
(since every 3-subset lies in 5 quadruples, at most one of which can belong to `H`). -/
theorem sparsePaving_fin8_rank4_indep_of_card_le_three
    {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H)
    (I : Set (Fin 8)) (hI : I.encard ≤ 3) :
    (sparsePavingMatroid h).Indep I := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 8), (F : Set (Fin 8)) = I :=
    ⟨(Set.toFinite I).toFinset, by simp⟩
  have hFcard : F.card ≤ 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hI
    exact_mod_cast hI
  -- Extend `F` to a 3-subset `T ⊇ F`.
  obtain ⟨T, hFT, hTcard⟩ : ∃ T : Finset (Fin 8), F ⊆ T ∧ T.card = 3 :=
    Finset.exists_superset_card_eq hFcard (by simp)
  -- `Tᶜ` has `8 - 3 = 5` elements; at most 1 gives `insert x T ∈ H`.
  have hcomp_card : (Finset.univ \ T).card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Finset.univ \ T, ∃ y ∈ Finset.univ \ T, x ≠ y :=
    Finset.one_lt_card.mp (by omega)
  have hxNot : x ∉ T := (Finset.mem_sdiff.mp hx).2
  have hyNot : y ∉ T := (Finset.mem_sdiff.mp hy).2
  have hB : ∃ z ∈ ({x, y} : Finset (Fin 8)), z ∉ T ∧ insert z T ∉ H := by
    by_cases hxH : insert x T ∈ H
    · refine ⟨y, by simp, hyNot, fun hyH => ?_⟩
      have hne : insert x T ≠ insert y T := fun heq => by
        have hxIn : x ∈ insert y T := heq ▸ Finset.mem_insert_self x T
        rcases Finset.mem_insert.mp hxIn with rfl | hxT
        · exact hxy rfl
        · exact hxNot hxT
      have hinter_le := h.inter_le _ hxH _ hyH hne
      have hTsub : T ⊆ insert x T ∩ insert y T :=
        Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      have := Finset.card_le_card hTsub
      omega
    · exact ⟨x, by simp, hxNot, hxH⟩
  rcases hB with ⟨z, -, hzNot, hzH⟩
  have hBase : (sparsePavingMatroid h).IsBase ((insert z T : Finset (Fin 8)) : Set (Fin 8)) := by
    rw [sparsePavingMatroid_isBase_coe]
    exact ⟨by rw [Finset.card_insert_of_notMem hzNot, hTcard], hzH⟩
  exact hBase.indep.subset (Finset.coe_subset.mpr (hFT.trans (Finset.subset_insert z T)))

theorem sparsePaving_fin8_rank4_one_le_eRank {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H) :
    1 ≤ (sparsePavingMatroid h).eRank := by
  rw [sparsePavingMatroid_eRank]; norm_num

/-- The rank-3 truncation of ANY rank-4 sparse paving matroid on `Fin 8` is literally the uniform
matroid `U_{3,8}`: `I` is independent iff `I.encard ≤ 3`. -/
theorem sparsePaving_fin8_rank4_truncate_uniform
    {H : Finset (Finset (Fin 8))} (h : IsSparsePaving 4 H)
    (I : Set (Fin 8)) :
    (truncate (sparsePavingMatroid h) (sparsePaving_fin8_rank4_one_le_eRank h)).Indep I ↔
      I.encard ≤ 3 := by
  rw [truncate_indep_iff, sparsePavingMatroid_eRank]
  have hlt_iff : I.encard < ((4 : ℕ) : ℕ∞) ↔ I.encard ≤ 3 := by
    cases hI : I.encard with
    | top => simp
    | coe k => norm_cast; omega
  rw [hlt_iff]
  exact ⟨fun hI => hI.2, fun hle => ⟨sparsePaving_fin8_rank4_indep_of_card_le_three h I hle, hle⟩⟩

theorem M₁_one_le_eRank : 1 ≤ M₁.eRank := sparsePaving_fin8_rank4_one_le_eRank H₁_isSparsePaving
theorem M₂_one_le_eRank : 1 ≤ M₂.eRank := sparsePaving_fin8_rank4_one_le_eRank H₂_isSparsePaving
theorem matroidA_one_le_eRank : 1 ≤ matroidA.eRank := sparsePaving_fin8_rank4_one_le_eRank H_A_isSparsePaving
theorem matroidB_one_le_eRank : 1 ≤ matroidB.eRank := sparsePaving_fin8_rank4_one_le_eRank H_B_isSparsePaving
theorem matroidC_one_le_eRank : 1 ≤ matroidC.eRank := sparsePaving_fin8_rank4_one_le_eRank H_C_isSparsePaving
theorem matroidD_one_le_eRank : 1 ≤ matroidD.eRank := sparsePaving_fin8_rank4_one_le_eRank H_D_isSparsePaving

/-- All 6 counterexample matroids on `Fin 8` have the exact same rank-3 truncation `U_{3,8}`. -/
theorem six_n8_matroids_truncate_eq_U38 (I : Set (Fin 8)) :
    ((truncate M₁ M₁_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate M₂ M₂_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidA matroidA_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidB matroidB_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidC matroidC_one_le_eRank).Indep I ↔ I.encard ≤ 3) ∧
    ((truncate matroidD matroidD_one_le_eRank).Indep I ↔ I.encard ≤ 3) :=
  ⟨sparsePaving_fin8_rank4_truncate_uniform H₁_isSparsePaving I,
   sparsePaving_fin8_rank4_truncate_uniform H₂_isSparsePaving I,
   sparsePaving_fin8_rank4_truncate_uniform H_A_isSparsePaving I,
   sparsePaving_fin8_rank4_truncate_uniform H_B_isSparsePaving I,
   sparsePaving_fin8_rank4_truncate_uniform H_C_isSparsePaving I,
   sparsePaving_fin8_rank4_truncate_uniform H_D_isSparsePaving I⟩

/-! ## 8. Duality Involution on Aligned-Deck Failing Pairs -/

/-- Matroid duality is an involution on aligned-deck counterexample pairs:
`(M, N)` is a failing pair under `s` if and only if `(M✶, N✶)` is a failing pair under `s`. -/
theorem failingPair_dual_iff {α β : Type*}
    {M : Matroid α} {N : Matroid β} {s : α ≃ β} :
    (HasAlignedDeck M N s ∧ ¬ Nonempty (MatroidIso M N)) ↔
      (HasAlignedDeck M✶ N✶ s ∧ ¬ Nonempty (MatroidIso M✶ N✶)) := by
  constructor
  · rintro ⟨hdeck, hnot⟩
    refine ⟨hdeck.dual, fun ⟨φ⟩ => hnot ⟨?_⟩⟩
    simpa only [Matroid.dual_dual] using φ.dual
  · rintro ⟨hdeck, hnot⟩
    refine ⟨?_, fun ⟨φ⟩ => hnot ⟨φ.dual⟩⟩
    simpa only [Matroid.dual_dual] using hdeck.dual

/-- For any finite matroid `M` on `α` with `M.E = Set.univ`, `M✶.eRank + M.eRank = Fintype.card α`. -/
theorem dual_eRank_add_eRank {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E = Set.univ) :
    M✶.eRank + M.eRank = (Fintype.card α : ℕ∞) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBdual : M✶.IsBase (M.E \ B) := hB.compl_isBase_dual
  rw [← hB.encard_eq_eRank, ← hBdual.encard_eq_eRank, ← Set.encard_union_eq disjoint_sdiff_left,
    Set.sdiff_union_of_subset hB.subset_ground, hM, Set.encard_univ, ENat.card_eq_coe_fintype_card]

end MatroidReconst
