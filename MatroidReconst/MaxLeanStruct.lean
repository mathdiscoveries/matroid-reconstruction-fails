/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.Defs
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Rank.Finite

import Mathlib.Tactic

/-!
# Structural Reconstruction Theorems & Truncation Invariance (`MatroidReconst.MaxLeanStruct`)

Unconditional pure-kernel Lean 4 formalization of Proposition 2, Parts 1 and 2
(`prop:rank2-trunc`), plus general loop/coloop minor-reconstructibility:

1. **Matroid isomorphism invariants & duality (`MatroidIso.eRank_eq`, `MatroidIso.dual`,
   `MatroidIso.isLoop_iff`, `MatroidIso.loops_encard_eq`)**.
2. **Aligned minor deck (`HasAlignedDeck`)** and general **rank, loop, and coloop recovery**
   from aligned minor decks for any finite matroid on `n ≥ 2` elements.
3. **Loop and coloop minor-reconstructibility**: any finite matroid on `n ≥ 2` elements with a
   loop or a coloop is minor-reconstructible.
4. **Rank ≤ 2 and Corank ≤ 2 minor-reconstructibility (Proposition 2, Part 1)**:
   every finite matroid on `n ≥ 2` elements of rank `≤ 2` or corank `≤ 2` is
   minor-reconstructible.
5. **Truncation and Truncation Invariance of Aligned Decks (Proposition 2, Part 2)**:
   `truncate M hr` defines the truncation of any finite-ground matroid of rank `≥ 1`, commutes
   canonically with deletion/contraction (depending only on loop/coloop status), and preserves
   aligned minor decks under the same bijection `s`.
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid

/-! ## 1. Matroid Isomorphism Invariants and Duality -/

namespace MatroidIso

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- Matroid isomorphisms preserve `eRank`. -/
theorem eRank_eq (e : MatroidIso M N) : M.eRank = N.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBE : B ⊆ M.E := hB.subset_ground
  let B₀ : Set M.E := (Subtype.val : M.E → α) ⁻¹' B
  have hB₀ : ((↑) '' B₀ : Set α) = B := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hBE hx⟩, hx, rfl⟩⟩
  have hB' : N.IsBase ((↑) '' (e.toEquiv '' B₀)) := (e.isBase_iff B₀).mp (by rwa [hB₀])
  rw [← hB.encard_eq_eRank, ← hB'.encard_eq_eRank, ← hB₀,
    Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
    e.toEquiv.injective.encard_image]

/-- Matroid isomorphisms commute with duality: `M ≃i N` induces `M✶ ≃i N✶`. -/
def dual (e : M ≃i N) : M✶ ≃i N✶ :=
  let eD : M✶.E ≃ N✶.E :=
    { toFun := fun x => ⟨(e.toEquiv ⟨x.1, x.2⟩).1, (e.toEquiv ⟨x.1, x.2⟩).2⟩
      invFun := fun y => ⟨(e.toEquiv.symm ⟨y.1, y.2⟩).1, (e.toEquiv.symm ⟨y.1, y.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun y => Subtype.ext (congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1, y.2⟩)) }
  MatroidIso.ofIsBase eD fun B => by
    have hsubM : ((↑) '' B : Set α) ⊆ M.E := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    have hsubN : ((↑) '' (eD '' B) : Set β) ⊆ N.E := by
      rintro _ ⟨y, -, rfl⟩; exact y.2
    rw [Matroid.dual_isBase_iff hsubM, Matroid.dual_isBase_iff hsubN]
    let B' : Set M.E := {x : M.E | ⟨x.1, x.2⟩ ∈ B}
    have hcomplM : M.E \ ((↑) '' B : Set α) = (↑) '' (B'ᶜ : Set M.E) := by
      ext x
      constructor
      · rintro ⟨hxE, hxB⟩
        exact ⟨⟨x, hxE⟩, fun h => hxB ⟨⟨x, hxE⟩, h, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, fun ⟨z, hz, hzy⟩ => hy (by
          have : (⟨y.1, y.2⟩ : M✶.E) = z := Subtype.ext hzy.symm
          change (⟨y.1, y.2⟩ : M✶.E) ∈ B
          rwa [this])⟩
    have hcomplN : N.E \ ((↑) '' (eD '' B) : Set β) =
        (↑) '' (e.toEquiv '' (B'ᶜ : Set M.E)) := by
      ext y
      constructor
      · rintro ⟨hyE, hyB⟩
        refine ⟨⟨y, hyE⟩, ⟨e.toEquiv.symm ⟨y, hyE⟩, ?_, by simp⟩, rfl⟩
        intro hmem
        apply hyB
        refine ⟨eD ⟨(e.toEquiv.symm ⟨y, hyE⟩).1, (e.toEquiv.symm ⟨y, hyE⟩).2⟩,
          ⟨_, hmem, rfl⟩, ?_⟩
        change (e.toEquiv (e.toEquiv.symm ⟨y, hyE⟩)).1 = y
        simp
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨(e.toEquiv x).2, ?_⟩
        rintro ⟨w, ⟨x', hx', rfl⟩, hweq⟩
        have hEq : e.toEquiv ⟨x'.1, x'.2⟩ = e.toEquiv x := Subtype.ext hweq
        have hxEq : (⟨x'.1, x'.2⟩ : M.E) = x := e.toEquiv.injective hEq
        have hx'Eq : (⟨x.1, x.2⟩ : M✶.E) = x' := Subtype.ext (congrArg Subtype.val hxEq.symm)
        apply hx
        change (⟨x.1, x.2⟩ : M✶.E) ∈ B
        rwa [hx'Eq]
    rw [hcomplM, hcomplN]
    exact e.isBase_iff B'ᶜ

/-- Matroid isomorphisms preserve loops. -/
theorem isLoop_iff (e : MatroidIso M N) (x : M.E) : M.IsLoop x.1 ↔ N.IsLoop (e.toEquiv x).1 := by
  have h1 : M.IsLoop x.1 ↔ ¬ M.Indep ((↑) '' ({x} : Set M.E)) := by
    rw [Set.image_singleton, Matroid.singleton_not_indep x.2]
  have h2 : N.IsLoop (e.toEquiv x).1 ↔ ¬ N.Indep ((↑) '' (e.toEquiv '' ({x} : Set M.E))) := by
    rw [Set.image_singleton, Set.image_singleton, Matroid.singleton_not_indep (e.toEquiv x).2]
  rw [h1, h2, e.indep_iff' {x}]

/-- Matroid isomorphisms preserve the `encard` of the set of loops. -/
theorem loops_encard_eq (e : MatroidIso M N) : M.loops.encard = N.loops.encard := by
  let L₁ : Set M.E := {x : M.E | M.IsLoop x.1}
  let L₂ : Set N.E := {y : N.E | N.IsLoop y.1}
  have hM : ((↑) '' L₁ : Set α) = M.loops := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hx' : M.IsLoop x := hx
      exact ⟨⟨x, hx'.mem_ground⟩, hx', rfl⟩
  have hN : ((↑) '' L₂ : Set β) = N.loops := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      have hy' : N.IsLoop y := hy
      exact ⟨⟨y, hy'.mem_ground⟩, hy', rfl⟩
  have himg : e.toEquiv '' L₁ = L₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (e.isLoop_iff x).mp hx
    · intro hy
      have hy' : N.IsLoop y.1 := hy
      refine ⟨e.toEquiv.symm y, (e.isLoop_iff _).mpr ?_, by simp⟩
      simpa using hy'
  rw [← hM, ← hN, Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
    ← himg, e.toEquiv.injective.encard_image]

end MatroidIso

/-! ## 2. Aligned Minor Decks and Rank / Loop / Coloop Recovery -/

/-- Two matroids `M : Matroid α` and `N : Matroid β` have the same **aligned minor deck** under a
bijection `s : α ≃ β` (Oxley Problem 15.4.3) if for every `e : α`, both `M ＼ {e} ≃i N ＼ {s e}`
and `M ／ {e} ≃i N ／ {s e}` hold. -/
def HasAlignedDeck {α β : Type*} (M : Matroid α) (N : Matroid β) (s : α ≃ β) : Prop :=
  ∀ e : α, Nonempty ((M ＼ {e}) ≃i (N ＼ {s e})) ∧ Nonempty ((M ／ {e}) ≃i (N ／ {s e}))

namespace HasAlignedDeck
/-- Aligned minor decks are preserved under matroid duality (with the same bijection `s`). -/
theorem dual {α β : Type*} {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (h : HasAlignedDeck M N s) : HasAlignedDeck M✶ N✶ s := by
  intro e
  obtain ⟨⟨hd⟩, ⟨hc⟩⟩ := h e
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rw [← Matroid.dual_contract, ← Matroid.dual_contract]
    exact hc.dual
  · rw [← Matroid.dual_delete, ← Matroid.dual_delete]
    exact hd.dual
end HasAlignedDeck

section SingleElemRanks

variable {α : Type*} {M : Matroid α}

/-- Deleting a non-coloop preserves `eRank`. -/
theorem deleteElem_eRank_of_not_isColoop {e : α} (he : ¬ M.IsColoop e) :
    (M ＼ {e}).eRank = M.eRank := by
  by_cases heE : e ∈ M.E
  · rw [Matroid.isColoop_iff_forall_mem_isBase] at he
    push Not at he
    obtain ⟨B, hB, heB⟩ := he
    have hcoind : M.Coindep {e} := by
      rw [Matroid.coindep_iff_subset_compl_isBase]
      exact ⟨B, hB, Set.singleton_subset_iff.mpr ⟨heE, heB⟩⟩
    have hBdel : (M ＼ {e}).IsBase B := by
      rw [hcoind.delete_isBase_iff]
      exact ⟨hB, Set.disjoint_singleton_right.mpr heB⟩
    rw [← hBdel.encard_eq_eRank, ← hB.encard_eq_eRank]
  · rw [Matroid.deleteElem_eq_self heE]

/-- Contracting a non-loop drops `eRank` by 1. -/
theorem contractElem_eRank_add_one_of_not_isLoop {e : α} (heE : e ∈ M.E) (he : ¬ M.IsLoop e) :
    (M ／ {e}).eRank + 1 = M.eRank := by
  have hnl : M.IsNonloop e := (Matroid.not_isLoop_iff heE).mp he
  have hind : M.Indep {e} := hnl.indep
  obtain ⟨B, hB, heB⟩ := hind.exists_isBase_superset
  have hBcon : (M ／ {e}).IsBase (B \ {e}) := by
    rw [hind.contract_isBase_iff]
    refine ⟨?_, Set.disjoint_sdiff_left⟩
    rw [Set.sdiff_union_of_subset heB]
    exact hB
  rw [← hBcon.encard_eq_eRank, ← hB.encard_eq_eRank, ← Set.encard_singleton e,
    ← Set.encard_union_eq Set.disjoint_sdiff_left, Set.sdiff_union_of_subset heB]

/-- Deleting a coloop drops `eRank` by 1. -/
theorem deleteElem_eRank_add_one_of_isColoop {e : α} (he : M.IsColoop e) :
    (M ＼ {e}).eRank + 1 = M.eRank := by
  have hEq : M ／ {e} = M ＼ {e} :=
    Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)
  have hnl : ¬ M.IsLoop e := by
    intro hloop
    obtain ⟨B, hB⟩ := M.exists_isBase
    have heB : e ∈ B := (Matroid.isColoop_iff_forall_mem_isBase.mp he) hB
    exact hloop.notMem_of_indep hB.indep heB
  rw [← hEq]
  exact contractElem_eRank_add_one_of_not_isLoop he.mem_ground hnl

/-- Contracting a coloop drops `eRank` by 1. -/
theorem contractElem_eRank_add_one_of_isColoop {e : α} (he : M.IsColoop e) :
    (M ／ {e}).eRank + 1 = M.eRank := by
  have hEq : M ／ {e} = M ＼ {e} :=
    Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)
  rw [hEq]
  exact deleteElem_eRank_add_one_of_isColoop he

/-- Deleting a loop preserves `eRank`. -/
theorem deleteElem_eRank_of_isLoop {e : α} (he : M.IsLoop e) :
    (M ＼ {e}).eRank = M.eRank := by
  apply deleteElem_eRank_of_not_isColoop
  intro hcol
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact he.notMem_of_indep hB.indep ((Matroid.isColoop_iff_forall_mem_isBase.mp hcol) hB)

/-- Contracting a loop preserves `eRank`. -/
theorem contractElem_eRank_of_isLoop {e : α} (he : M.IsLoop e) :
    (M ／ {e}).eRank = M.eRank := by
  have hEq : M ／ {e} = M ＼ {e} :=
    Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr he)
  rw [hEq]
  exact deleteElem_eRank_of_isLoop he

/-- Every matroid on a finite ground type has finite `eRank` (`M.eRank = (M.eRank.toNat : ℕ∞)`). -/
theorem eRank_eq_coe_toNat [Fintype α] (M : Matroid α) :
    M.eRank = (M.eRank.toNat : ℕ∞) := by
  have hle : M.eRank ≤ M.E.encard := M.eRank_le_encard_ground
  have hlt : M.eRank < ⊤ := lt_of_le_of_lt hle (Set.toFinite M.E).encard_lt_top
  exact (ENat.natCast_toNat (ne_of_lt hlt)).symm

/-- On a finite ground set `Set.univ`, `M.eRank.toNat` characterization of deletion/contraction ranks. -/
theorem card_rank_cases [Fintype α] (M : Matroid α) (hM : M.E = Set.univ) (e : α) :
    (M.IsLoop e ∧ (M ＼ {e}).eRank.toNat = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat = M.eRank.toNat) ∨
    (M.IsColoop e ∧ (M ＼ {e}).eRank.toNat + 1 = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat) ∨
    (¬ M.IsLoop e ∧ ¬ M.IsColoop e ∧ (M ＼ {e}).eRank.toNat = M.eRank.toNat ∧
      (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat) := by
  have hR := eRank_eq_coe_toNat M
  have hD := eRank_eq_coe_toNat (M ＼ {e})
  have hC := eRank_eq_coe_toNat (M ／ {e})
  by_cases hL : M.IsLoop e
  · left
    have h1 := deleteElem_eRank_of_isLoop hL
    have h2 := contractElem_eRank_of_isLoop hL
    exact ⟨hL, congrArg ENat.toNat h1, congrArg ENat.toNat h2⟩
  · by_cases hCo : M.IsColoop e
    · right; left
      have h1 := deleteElem_eRank_add_one_of_isColoop hCo
      have h2 := contractElem_eRank_add_one_of_isColoop hCo
      rw [hD, hR] at h1; rw [hC, hR] at h2
      exact ⟨hCo, by exact_mod_cast h1, by exact_mod_cast h2⟩
    · right; right
      have h1 := deleteElem_eRank_of_not_isColoop hCo
      have h2 := contractElem_eRank_add_one_of_not_isLoop (hM ▸ Set.mem_univ e) hL
      rw [hC, hR] at h2
      exact ⟨hL, hCo, congrArg ENat.toNat h1, by exact_mod_cast h2⟩

/-- If every element of `M` is a loop, then `M.eRank = 0`. -/
theorem eRank_eq_zero_of_forall_isLoop [Fintype α] (M : Matroid α)
    (h : ∀ e : α, M.IsLoop e) : M.eRank = 0 := by
  rw [Matroid.eRank_def, Matroid.eRk_eq_zero_iff]
  intro x _
  exact h x

/-- If every element of `M` is a coloop, then `M.eRank = Fintype.card α`. -/
theorem eRank_eq_card_of_forall_isColoop [Fintype α] (M : Matroid α)
    (h : ∀ e : α, M.IsColoop e) : M.eRank = (Fintype.card α : ℕ∞) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBuniv : B = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact (Matroid.isColoop_iff_forall_mem_isBase.mp (h x)) hB
  rw [← hB.encard_eq_eRank, hBuniv, Set.encard_univ, ENat.card_eq_coe_fintype_card]

end SingleElemRanks

namespace HasAlignedDeck
/-- **General Rank Recovery**: if `M` and `N` on finite ground sets of size `≥ 2` share an aligned
minor deck under `s`, then `M.eRank = N.eRank`. -/
theorem eRank_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) : M.eRank = N.eRank := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr s
  have hD_eq : ∀ e : α, (M ＼ {e}).eRank.toNat = (N ＼ {s e}).eRank.toNat := fun e =>
    congrArg ENat.toNat (hdeck e).1.some.eRank_eq
  have hC_eq : ∀ e : α, (M ／ {e}).eRank.toNat = (N ／ {s e}).eRank.toNat := fun e =>
    congrArg ENat.toNat (hdeck e).2.some.eRank_eq
  suffices hnat : M.eRank.toNat = N.eRank.toNat by
    rw [eRank_eq_coe_toNat M, eRank_eq_coe_toNat N, hnat]
  by_cases hdiff : ∃ e : α, (M ＼ {e}).eRank.toNat ≠ (M ／ {e}).eRank.toNat
  · rcases hdiff with ⟨e, he⟩
    have h1 := card_rank_cases M hM e
    have h2 := card_rank_cases N hN (s e)
    have hde := hD_eq e
    have hce := hC_eq e
    rcases h1 with ⟨-, h1d, h1c⟩ | ⟨-, h1d, h1c⟩ | ⟨-, -, h1d, h1c⟩ <;>
      rcases h2 with ⟨-, h2d, h2c⟩ | ⟨-, h2d, h2c⟩ | ⟨-, -, h2d, h2c⟩ <;> omega
  · push Not at hdiff
    by_cases htwo : ∃ e₁ e₂ : α, (M ＼ {e₁}).eRank.toNat ≠ (M ＼ {e₂}).eRank.toNat
    · rcases htwo with ⟨e₁, e₂, hne⟩
      have hM1 := card_rank_cases M hM e₁
      have hM2 := card_rank_cases M hM e₂
      have hN1 := card_rank_cases N hN (s e₁)
      have hN2 := card_rank_cases N hN (s e₂)
      have hd1 := hD_eq e₁; have hc1 := hC_eq e₁; have heq1 := hdiff e₁
      have hd2 := hD_eq e₂; have hc2 := hC_eq e₂; have heq2 := hdiff e₂
      rcases hM1 with ⟨-, h1d, h1c⟩ | ⟨-, h1d, h1c⟩ | ⟨-, -, h1d, h1c⟩ <;>
        rcases hM2 with ⟨-, h2d, h2c⟩ | ⟨-, h2d, h2c⟩ | ⟨-, -, h2d, h2c⟩ <;>
        rcases hN1 with ⟨-, h3d, h3c⟩ | ⟨-, h3d, h3c⟩ | ⟨-, -, h3d, h3c⟩ <;>
        rcases hN2 with ⟨-, h4d, h4c⟩ | ⟨-, h4d, h4c⟩ | ⟨-, -, h4d, h4c⟩ <;> omega
    · push Not at htwo
      have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨e₀⟩ := hnonempty
      have hM_all : (∀ e : α, M.IsLoop e) ∨ (∀ e : α, M.IsColoop e) := by
        rcases card_rank_cases M hM e₀ with ⟨hL0, h0d, h0c⟩ | ⟨hC0, h0d, h0c⟩ | ⟨-, -, h0d, h0c⟩
        · left; intro e
          have heq := htwo e₀ e; have hd := hdiff e
          rcases card_rank_cases M hM e with ⟨hL, -, -⟩ | ⟨hC, hed, hec⟩ | ⟨-, -, hed, hec⟩
          · exact hL
          · omega
          · omega
        · right; intro e
          have heq := htwo e₀ e; have hd := hdiff e
          rcases card_rank_cases M hM e with ⟨hL, hed, hec⟩ | ⟨hC, -, -⟩ | ⟨-, -, hed, hec⟩
          · omega
          · exact hC
          · omega
        · have := hdiff e₀; omega
      have hN_all : (∀ f : β, N.IsLoop f) ∨ (∀ f : β, N.IsColoop f) := by
        rcases card_rank_cases N hN (s e₀) with ⟨hL0, h0d, h0c⟩ | ⟨hC0, h0d, h0c⟩ | ⟨-, -, h0d, h0c⟩
        · left; intro f
          have heq := htwo e₀ (s.symm f)
          have hde0 := hD_eq e₀; have hde1 := hD_eq (s.symm f)
          have hce1 := hC_eq (s.symm f); have hd := hdiff (s.symm f)
          simp only [Equiv.apply_symm_apply] at hde1 hce1
          rcases card_rank_cases N hN f with ⟨hL, -, -⟩ | ⟨hC, hed, hec⟩ | ⟨-, -, hed, hec⟩
          · exact hL
          · omega
          · omega
        · right; intro f
          have heq := htwo e₀ (s.symm f)
          have hde0 := hD_eq e₀; have hde1 := hD_eq (s.symm f)
          have hce1 := hC_eq (s.symm f); have hd := hdiff (s.symm f)
          simp only [Equiv.apply_symm_apply] at hde1 hce1
          rcases card_rank_cases N hN f with ⟨hL, hed, hec⟩ | ⟨hC, -, -⟩ | ⟨-, -, hed, hec⟩
          · omega
          · exact hC
          · omega
        · have := hdiff e₀; have := hD_eq e₀; have := hC_eq e₀; omega
      have hM_val : (M.eRank.toNat = 0 ∧ (M ＼ {e₀}).eRank.toNat = 0) ∨
          (M.eRank.toNat = Fintype.card α ∧ (M ＼ {e₀}).eRank.toNat + 1 = Fintype.card α) := by
        rcases hM_all with hL | hC
        · left
          have h0 : M.eRank = 0 := eRank_eq_zero_of_forall_isLoop M hL
          have hd : (M ＼ {e₀}).eRank = M.eRank := deleteElem_eRank_of_isLoop (hL e₀)
          exact ⟨by simp [h0], by simp [hd, h0]⟩
        · right
          have hc : M.eRank = (Fintype.card α : ℕ∞) := eRank_eq_card_of_forall_isColoop M hC
          have hd : (M ＼ {e₀}).eRank + 1 = M.eRank := deleteElem_eRank_add_one_of_isColoop (hC e₀)
          rw [eRank_eq_coe_toNat (M ＼ {e₀}), hc] at hd
          exact ⟨by simp [hc], by exact_mod_cast hd⟩
      have hN_val : (N.eRank.toNat = 0 ∧ (N ＼ {s e₀}).eRank.toNat = 0) ∨
          (N.eRank.toNat = Fintype.card β ∧ (N ＼ {s e₀}).eRank.toNat + 1 = Fintype.card β) := by
        rcases hN_all with hL | hC
        · left
          have h0 : N.eRank = 0 := eRank_eq_zero_of_forall_isLoop N hL
          have hd : (N ＼ {s e₀}).eRank = N.eRank := deleteElem_eRank_of_isLoop (hL (s e₀))
          exact ⟨by simp [h0], by simp [hd, h0]⟩
        · right
          have hc : N.eRank = (Fintype.card β : ℕ∞) := eRank_eq_card_of_forall_isColoop N hC
          have hd : (N ＼ {s e₀}).eRank + 1 = N.eRank := deleteElem_eRank_add_one_of_isColoop (hC (s e₀))
          rw [eRank_eq_coe_toNat (N ＼ {s e₀}), hc] at hd
          exact ⟨by simp [hc], by exact_mod_cast hd⟩
      have hde0 := hD_eq e₀
      rcases hM_val with ⟨hMr, hMd⟩ | ⟨hMr, hMd⟩ <;>
        rcases hN_val with ⟨hNr, hNd⟩ | ⟨hNr, hNd⟩ <;> omega
end HasAlignedDeck

namespace HasAlignedDeck
/-- **Loop Recovery**: under an aligned minor deck on `n ≥ 2` elements, `s` preserves loops. -/
theorem isLoop_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (e : α) : M.IsLoop e ↔ N.IsLoop (s e) := by
  have hR : M.eRank.toNat = N.eRank.toNat := congrArg ENat.toNat (hdeck.eRank_eq hM hN hn)
  have hD : (M ＼ {e}).eRank.toNat = (N ＼ {s e}).eRank.toNat :=
    congrArg ENat.toNat (hdeck e).1.some.eRank_eq
  have hC : (M ／ {e}).eRank.toNat = (N ／ {s e}).eRank.toNat :=
    congrArg ENat.toNat (hdeck e).2.some.eRank_eq
  have h1 := card_rank_cases M hM e
  have h2 := card_rank_cases N hN (s e)
  constructor
  · intro hL
    rcases h1 with ⟨-, h1d, h1c⟩ | ⟨hCo, h1d, h1c⟩ | ⟨hnotL, -, -, -⟩
    · rcases h2 with ⟨hL2, -, -⟩ | ⟨-, h2d, h2c⟩ | ⟨-, -, h2d, h2c⟩
      · exact hL2
      · omega
      · omega
    · obtain ⟨B, hB⟩ := M.exists_isBase
      exact absurd ((Matroid.isColoop_iff_forall_mem_isBase.mp hCo) hB) (hL.notMem_of_indep hB.indep)
    · exact absurd hL hnotL
  · intro hL2
    rcases h2 with ⟨-, h2d, h2c⟩ | ⟨hCo2, h2d, h2c⟩ | ⟨hnotL2, -, -, -⟩
    · rcases h1 with ⟨hL, -, -⟩ | ⟨-, h1d, h1c⟩ | ⟨-, -, h1d, h1c⟩
      · exact hL
      · omega
      · omega
    · obtain ⟨B, hB⟩ := N.exists_isBase
      exact absurd ((Matroid.isColoop_iff_forall_mem_isBase.mp hCo2) hB) (hL2.notMem_of_indep hB.indep)
    · exact absurd hL2 hnotL2
end HasAlignedDeck

namespace HasAlignedDeck
/-- **Coloop Recovery**: under an aligned minor deck on `n ≥ 2` elements, `s` preserves coloops. -/
theorem isColoop_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (e : α) : M.IsColoop e ↔ N.IsColoop (s e) := by
  rw [← Matroid.dual_isLoop_iff_isColoop, ← Matroid.dual_isLoop_iff_isColoop]
  exact hdeck.dual.isLoop_iff (by simp [hM]) (by simp [hN]) hn e
end HasAlignedDeck

/-! ## 3. Loop and Coloop Minor-Reconstructibility -/

/-- Any finite matroid on `n ≥ 2` elements with a loop is minor-reconstructible. -/
theorem minor_reconstructible_of_exists_isLoop {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (hloop : ∃ e : α, M.IsLoop e) :
    Nonempty (MatroidIso M N) := by
  rcases hloop with ⟨e₀, he₀⟩
  have hse₀ : N.IsLoop (s e₀) := (hdeck.isLoop_iff hM hN hn e₀).mp he₀
  obtain ⟨φ⟩ := (hdeck e₀).1
  let f : α ≃ β :=
    { toFun := fun x =>
        if h : x = e₀ then s e₀
        else (φ.toEquiv ⟨x, by simp [Matroid.delete_ground, hM, h]⟩).1
      invFun := fun y =>
        if h : y = s e₀ then e₀
        else (φ.toEquiv.symm ⟨y, by simp [Matroid.delete_ground, hN, h]⟩).1
      left_inv := fun x => by
        by_cases h : x = e₀
        · simp [h]
        · have hxmem : x ∈ (M ＼ {e₀}).E := by simp [Matroid.delete_ground, hM, h]
          have hne : (φ.toEquiv ⟨x, hxmem⟩).1 ≠ s e₀ := by
            have hmem := (φ.toEquiv ⟨x, hxmem⟩).2
            simp [Matroid.delete_ground, hN] at hmem
            exact hmem
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          have hEq : (⟨(φ.toEquiv ⟨x, hxmem⟩).1, by simp [Matroid.delete_ground, hN]; exact hne⟩ :
              (N ＼ {s e₀}).E) = φ.toEquiv ⟨x, hxmem⟩ := Subtype.ext rfl
          rw [hEq, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases h : y = s e₀
        · simp [h]
        · have hymem : y ∈ (N ＼ {s e₀}).E := by simp [Matroid.delete_ground, hN, h]
          have hne : (φ.toEquiv.symm ⟨y, hymem⟩).1 ≠ e₀ := by
            have hmem := (φ.toEquiv.symm ⟨y, hymem⟩).2
            simp [Matroid.delete_ground, hM] at hmem
            exact hmem
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          have hEq : (⟨(φ.toEquiv.symm ⟨y, hymem⟩).1, by simp [Matroid.delete_ground, hM]; exact hne⟩ :
              (M ＼ {e₀}).E) = φ.toEquiv.symm ⟨y, hymem⟩ := Subtype.ext rfl
          rw [hEq, Equiv.apply_symm_apply] }
  refine ⟨{
    toEquiv :=
      { toFun := fun x => ⟨f x.1, hN ▸ Set.mem_univ _⟩
        invFun := fun y => ⟨f.symm y.1, hM ▸ Set.mem_univ _⟩
        left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1) }
    indep_iff' := fun I => by
      let S : Set α := (↑) '' I
      have himg : ((↑) '' ((Equiv.mk (fun x : M.E => (⟨f x.1, hN ▸ Set.mem_univ _⟩ : N.E))
          (fun y : N.E => ⟨f.symm y.1, hM ▸ Set.mem_univ _⟩)
          (fun x => Subtype.ext (f.symm_apply_apply x.1))
          (fun y => Subtype.ext (f.apply_symm_apply y.1))) '' I) : Set β) = f '' S := by
        ext y
        simp only [Set.mem_image, S]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨f x.1, hN ▸ Set.mem_univ _⟩, ⟨x, hx, rfl⟩, rfl⟩
      rw [himg]
      change M.Indep S ↔ N.Indep (f '' S)
      by_cases heS : e₀ ∈ S
      · have h1 : ¬ M.Indep S := fun h => he₀.notMem_of_indep h heS
        have h2 : ¬ N.Indep (f '' S) := fun h =>
          hse₀.notMem_of_indep h ⟨e₀, heS, by simp [f]⟩
        exact iff_of_false h1 h2
      · have hseS : s e₀ ∉ f '' S := by
          rintro ⟨x, hxS, hfx⟩
          have hxe : x = e₀ := f.injective (hfx.trans (by simp [f]))
          exact heS (hxe ▸ hxS)
        have hMdel : M.Indep S ↔ (M ＼ {e₀}).Indep S := by
          rw [Matroid.deleteElem_indep_iff, and_iff_left heS]
        have hNdel : N.Indep (f '' S) ↔ (N ＼ {s e₀}).Indep (f '' S) := by
          rw [Matroid.deleteElem_indep_iff, and_iff_left hseS]
        rw [hMdel, hNdel]
        let S₀ : Set (M ＼ {e₀}).E := (Subtype.val : (M ＼ {e₀}).E → α) ⁻¹' S
        have hS₀ : ((↑) '' S₀ : Set α) = S := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx
            have hne : x ≠ e₀ := fun h => heS (h ▸ hx)
            exact ⟨⟨x, by simp [Matroid.delete_ground, hM, hne]⟩, hx, rfl⟩
        have hS₀_img : ((↑) '' (φ.toEquiv '' S₀) : Set β) = f '' S := by
          ext y
          constructor
          · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
            have hne : x.1 ≠ e₀ := by
              have hxE := x.2; simp [Matroid.delete_ground, hM] at hxE; exact hxE
            refine ⟨x.1, hxS, ?_⟩
            change (if h : x.1 = e₀ then s e₀ else
              (φ.toEquiv ⟨x.1, by simp [Matroid.delete_ground, hM, h]⟩).1) = (φ.toEquiv x).1
            rw [dite_eq_right_of_eq_false (eq_false hne)]
          · rintro ⟨x, hxS, rfl⟩
            have hne : x ≠ e₀ := fun h => heS (h ▸ hxS)
            refine ⟨φ.toEquiv ⟨x, by simp [Matroid.delete_ground, hM, hne]⟩,
              ⟨⟨x, by simp [Matroid.delete_ground, hM, hne]⟩, hxS, rfl⟩, ?_⟩
            change (φ.toEquiv ⟨x, _⟩).1 =
              if h : x = e₀ then s e₀ else (φ.toEquiv ⟨x, _⟩).1
            rw [dite_eq_right_of_eq_false (eq_false hne)]
        have hφ := φ.indep_iff' S₀
        rwa [hS₀, hS₀_img] at hφ }⟩

/-- Any finite matroid on `n ≥ 2` elements with a coloop is minor-reconstructible. -/
theorem minor_reconstructible_of_exists_isColoop {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hdeck : HasAlignedDeck M N s) (hcol : ∃ e : α, M.IsColoop e) :
    Nonempty (MatroidIso M N) := by
  have hloop : ∃ e : α, M✶.IsLoop e := by
    rcases hcol with ⟨e, he⟩; exact ⟨e, he.dual_isLoop⟩
  obtain ⟨φ⟩ := minor_reconstructible_of_exists_isLoop (by simp [hM]) (by simp [hN]) hn
    hdeck.dual hloop
  exact ⟨by rw [← Matroid.dual_dual M, ← Matroid.dual_dual N]; exact φ.dual⟩

/-! ## 4. Rank ≤ 2 and Corank ≤ 2 Minor-Reconstructibility (Proposition 2, Part 1) -/

/-- Helper: in a rank-2 matroid `M` on `Set.univ`, a set `B` is a basis iff `B = {x, y}` for two
non-loops `x, y` with `M.closure {x} ≠ M.closure {y}`. -/
private theorem rank_two_isBase_iff {α : Type*} [Fintype α] {M : Matroid α}
    (hr : M.eRank = 2) (B : Set α) :
    M.IsBase B ↔ ∃ x y : α, B = {x, y} ∧ M.IsNonloop x ∧ M.IsNonloop y ∧
      M.closure {x} ≠ M.closure {y} := by
  constructor
  · intro hB
    have hcard : B.encard = 2 := by rw [hB.encard_eq_eRank, hr]
    obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp hcard
    have hInd : M.Indep {x, y} := hB.indep
    have hx : M.IsNonloop x :=
      Matroid.indep_singleton.mp (hInd.subset (by simp))
    have hy : M.IsNonloop y :=
      Matroid.indep_singleton.mp (hInd.subset (by simp))
    have hcl : M.closure {x} ≠ M.closure {y} := by
      intro hEq
      have hdep := (hx.closure_eq_closure_iff_eq_or_dep hy).mp hEq
      rcases hdep with rfl | hdep
      · exact hxy rfl
      · exact hdep hInd
    exact ⟨x, y, rfl, hx, hy, hcl⟩
  · rintro ⟨x, y, rfl, hx, hy, hcl⟩
    have hxy : x ≠ y := fun h => hcl (h ▸ rfl)
    have hInd : M.Indep {x, y} := by
      by_contra hnot
      exact hcl ((hx.closure_eq_closure_iff_eq_or_dep hy).mpr (Or.inr hnot))
    have hfin : ({x, y} : Set α).Finite := Set.toFinite _
    apply hInd.isBase_of_eRk_ge hfin
    rw [hInd.eRk_eq_encard, Set.encard_pair hxy, hr]

/-- Helper: for any non-loop `e` of `M`, the non-loop parallel class
`P_M(e) = {x : α | M.IsNonloop x ∧ M.closure {x} = M.closure {e}}` satisfies
`P_M(e).encard + M.loops.encard = (M ／ {e}).loops.encard + 1`. -/
theorem parallelClass_encard_add_loops {α : Type*} [Fintype α] {M : Matroid α}
    (hM : M.E = Set.univ) (e : α) :
    ({x : α | M.IsNonloop x ∧ M.closure {x} = M.closure {e}} : Set α).encard + M.loops.encard =
      (M ／ {e}).loops.encard + 1 := by
  let P : Set α := {x : α | M.IsNonloop x ∧ M.closure {x} = M.closure {e}}
  have hcl_eq : M.closure {e} = P ∪ M.loops := by
    ext x
    constructor
    · intro hx
      by_cases hL : M.IsLoop x
      · exact Or.inr hL
      · have hnl : M.IsNonloop x := (Matroid.not_isLoop_iff (hM ▸ Set.mem_univ x)).mp hL
        exact Or.inl ⟨hnl, hnl.closure_eq_of_mem_closure hx⟩
    · rintro (⟨_, hEq⟩ | hL)
      · rw [← hEq]; exact M.mem_closure_self x (hM ▸ Set.mem_univ x)
      · exact M.closure_subset_closure (Set.empty_subset {e}) hL
  have hdisj : Disjoint P M.loops := by
    rw [Set.disjoint_left]
    intro x hxP hxL
    have hxL' : M.IsLoop x := hxL
    exact hxL'.not_isNonloop hxP.1
  have heIn : e ∈ M.closure {e} := M.mem_closure_self e (hM ▸ Set.mem_univ e)
  have hcon : (M ／ {e}).loops = M.closure {e} \ {e} := Matroid.contract_loops_eq M {e}
  rw [← Set.encard_union_eq hdisj, ← hcl_eq, hcon,
    ← Set.encard_singleton e, ← Set.encard_union_eq Set.disjoint_sdiff_left,
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr heIn)]

/-- Dependent-sigma extensionality helper for subtypes of finsets. -/
private theorem sigma_finset_ext {α : Type*} {S : Finset (Finset α)}
    {C₁ C₂ : ↥S} (hC : C₁ = C₂) {x₁ : ↥C₁.1} {x₂ : ↥C₂.1} (hx : x₁.1 = x₂.1) :
    (⟨C₁, x₁⟩ : Σ C : ↥S, ↥C.1) = ⟨C₂, x₂⟩ := by
  subst hC
  congr 1
  exact Subtype.ext hx

/-- Helper: given two equivalence relations on finite types `A` and `B` such that there is a
bijection `σ : A ≃ B` preserving equivalence-class sizes, there exists a bijection `f : A ≃ B`
preserving the equivalence relations. -/
private theorem exists_equiv_preserving_setoid {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (R : A → A → Prop) (S : B → B → Prop)
    [DecidableRel R] [DecidableRel S]
    (hR : Equivalence R) (hS : Equivalence S)
    (σ : A ≃ B)
    (hsize : ∀ a : A, (Finset.univ.filter (R a)).card = (Finset.univ.filter (S (σ a))).card) :
    ∃ f : A ≃ B, ∀ a₁ a₂ : A, R a₁ a₂ ↔ S (f a₁) (f a₂) := by
  classical
  let clsA (a : A) : Finset A := Finset.univ.filter (R a)
  let clsB (b : B) : Finset B := Finset.univ.filter (S b)
  let allA : Finset (Finset A) := Finset.univ.image clsA
  let allB : Finset (Finset B) := Finset.univ.image clsB
  have hclsA_eq : ∀ a₁ a₂ : A, clsA a₁ = clsA a₂ ↔ R a₁ a₂ := fun a₁ a₂ => by
    constructor
    · intro h
      have hmem : a₂ ∈ clsA a₁ := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, hR.refl a₂⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      ext x; simp only [clsA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => hR.trans (hR.symm h) hx, fun hx => hR.trans h hx⟩
  have hclsB_eq : ∀ b₁ b₂ : B, clsB b₁ = clsB b₂ ↔ S b₁ b₂ := fun b₁ b₂ => by
    constructor
    · intro h
      have hmem : b₂ ∈ clsB b₁ := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, hS.refl b₂⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      ext x; simp only [clsB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => hS.trans (hS.symm h) hx, fun hx => hS.trans h hx⟩
  have hdisjA : ∀ C₁ ∈ allA, ∀ C₂ ∈ allA, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨a₁, -, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨a₂, -, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hr1 : R a₁ x := (Finset.mem_filter.mp hx₁).2
    have hr2 : R a₂ x := (Finset.mem_filter.mp hx₂).2
    exact hne ((hclsA_eq a₁ a₂).mpr (hR.trans hr1 (hR.symm hr2)))
  have hdisjB : ∀ C₁ ∈ allB, ∀ C₂ ∈ allB, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨b₁, -, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨b₂, -, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hs1 : S b₁ x := (Finset.mem_filter.mp hx₁).2
    have hs2 : S b₂ x := (Finset.mem_filter.mp hx₂).2
    exact hne ((hclsB_eq b₁ b₂).mpr (hS.trans hs1 (hS.symm hs2)))
  have hcard_k : ∀ k : ℕ,
      (allA.filter (fun C => C.card = k)).card = (allB.filter (fun C => C.card = k)).card := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h1 : allA.filter (fun C => C.card = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨a, -, rfl⟩
        have hpos : 0 < (clsA a).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hR.refl a⟩⟩
        omega
      have h2 : allB.filter (fun C => C.card = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨b, -, rfl⟩
        have hpos : 0 < (clsB b).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hS.refl b⟩⟩
        omega
      rw [h1, h2]
      rfl
    · have hsumA : (allA.filter (fun C => C.card = k)).card * k =
          (Finset.univ.filter (fun a : A => (clsA a).card = k)).card := by
        have hbiU : (allA.filter (fun C => C.card = k)).biUnion (fun C => C) =
            Finset.univ.filter (fun a : A => (clsA a).card = k) := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨C, ⟨hC, hCk⟩, haC⟩
            rcases Finset.mem_image.mp hC with ⟨a₀, -, rfl⟩
            have hEq : clsA a₀ = clsA a := (hclsA_eq a₀ a).mpr (Finset.mem_filter.mp haC).2
            rwa [← hEq]
          · intro hak
            exact ⟨clsA a, ⟨Finset.mem_image_of_mem clsA (Finset.mem_univ a), hak⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, hR.refl a⟩⟩
        rw [← hbiU, Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne =>
          hdisjA C₁ (Finset.mem_filter.mp h₁).1 C₂ (Finset.mem_filter.mp h₂).1 hne)]
        rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2)]
        simp
      have hsumB : (allB.filter (fun C => C.card = k)).card * k =
          (Finset.univ.filter (fun b : B => (clsB b).card = k)).card := by
        have hbiU : (allB.filter (fun C => C.card = k)).biUnion (fun C => C) =
            Finset.univ.filter (fun b : B => (clsB b).card = k) := by
          ext b
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨C, ⟨hC, hCk⟩, hbC⟩
            rcases Finset.mem_image.mp hC with ⟨b₀, -, rfl⟩
            have hEq : clsB b₀ = clsB b := (hclsB_eq b₀ b).mpr (Finset.mem_filter.mp hbC).2
            rwa [← hEq]
          · intro hbk
            exact ⟨clsB b, ⟨Finset.mem_image_of_mem clsB (Finset.mem_univ b), hbk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hS.refl b⟩⟩
        rw [← hbiU, Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne =>
          hdisjB C₁ (Finset.mem_filter.mp h₁).1 C₂ (Finset.mem_filter.mp h₂).1 hne)]
        rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2)]
        simp
      have hfilt : (Finset.univ.filter (fun a : A => (clsA a).card = k)).card =
          (Finset.univ.filter (fun b : B => (clsB b).card = k)).card := by
        refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [← hsize a]; exact ha
        · intro a₁ _ a₂ _ h; exact σ.injective h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨σ.symm b, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsize (σ.symm b)]; simpa using hb
      have hmul : (allA.filter (fun C => C.card = k)).card * k =
          (allB.filter (fun C => C.card = k)).card * k := by
        rw [hsumA, hsumB, hfilt]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) hmul
  have hPhi : ∃ Φ : ↥allA ≃ ↥allB, ∀ C : ↥allA, (Φ C).1.card = C.1.card := by
    let eK (k : ℕ) : ↥(allA.filter (fun C => C.card = k)) ≃
        ↥(allB.filter (fun C => C.card = k)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_k k])
    let toF (C : ↥allA) : ↥allB :=
      let img := eK C.1.card ⟨C.1, Finset.mem_filter.mpr ⟨C.2, rfl⟩⟩
      ⟨img.1, (Finset.mem_filter.mp img.2).1⟩
    let invF (D : ↥allB) : ↥allA :=
      let img := (eK D.1.card).symm ⟨D.1, Finset.mem_filter.mpr ⟨D.2, rfl⟩⟩
      ⟨img.1, (Finset.mem_filter.mp img.2).1⟩
    have htoCard : ∀ C : ↥allA, (toF C).1.card = C.1.card := fun C =>
      (Finset.mem_filter.mp (eK C.1.card ⟨C.1, Finset.mem_filter.mpr ⟨C.2, rfl⟩⟩).2).2
    have hinvCard : ∀ D : ↥allB, (invF D).1.card = D.1.card := fun D =>
      (Finset.mem_filter.mp ((eK D.1.card).symm ⟨D.1, Finset.mem_filter.mpr ⟨D.2, rfl⟩⟩).2).2
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun C => by
        apply Subtype.ext
        have hEq := htoCard C
        change ((eK (toF C).1.card).symm ⟨(toF C).1, _⟩).1 = C.1
        have hsym := (eK C.1.card).symm_apply_apply ⟨C.1, Finset.mem_filter.mpr ⟨C.2, rfl⟩⟩
        have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (x : ↥(allB.filter (fun D => D.card = k₁))),
            ((eK k₁).symm x).1 =
              ((eK k₂).symm ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp x.2).1,
                hk ▸ (Finset.mem_filter.mp x.2).2⟩⟩).1 := by
          intro k₁ k₂ hk x; subst hk; rfl
        rw [hcast (toF C).1.card C.1.card hEq _]
        exact congrArg Subtype.val hsym
      right_inv := fun D => by
        apply Subtype.ext
        have hEq := hinvCard D
        change (eK (invF D).1.card ⟨(invF D).1, _⟩).1 = D.1
        have hsym := (eK D.1.card).apply_symm_apply ⟨D.1, Finset.mem_filter.mpr ⟨D.2, rfl⟩⟩
        have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (x : ↥(allA.filter (fun C => C.card = k₁))),
            (eK k₁ x).1 =
              (eK k₂ ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp x.2).1,
                hk ▸ (Finset.mem_filter.mp x.2).2⟩⟩).1 := by
          intro k₁ k₂ hk x; subst hk; rfl
        rw [hcast (invF D).1.card D.1.card hEq _]
        exact congrArg Subtype.val hsym }, htoCard⟩
  obtain ⟨Φ, hΦcard⟩ := hPhi
  let ψ (C : ↥allA) : ↥C.1 ≃ ↥(Φ C).1 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hΦcard C])
  let eA : A ≃ Σ C : ↥allA, ↥C.1 :=
    { toFun := fun a => ⟨⟨clsA a, Finset.mem_image_of_mem clsA (Finset.mem_univ a)⟩,
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hR.refl a⟩⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨C, hC⟩, ⟨a, ha⟩⟩ => by
        rcases Finset.mem_image.mp hC with ⟨a₀, -, rfl⟩
        have hEq : clsA a = clsA a₀ := (hclsA_eq a a₀).mpr (hR.symm (Finset.mem_filter.mp ha).2)
        exact sigma_finset_ext (Subtype.ext hEq) rfl }
  let eB : B ≃ Σ D : ↥allB, ↥D.1 :=
    { toFun := fun b => ⟨⟨clsB b, Finset.mem_image_of_mem clsB (Finset.mem_univ b)⟩,
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hS.refl b⟩⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨D, hD⟩, ⟨b, hb⟩⟩ => by
        rcases Finset.mem_image.mp hD with ⟨b₀, -, rfl⟩
        have hEq : clsB b = clsB b₀ := (hclsB_eq b b₀).mpr (hS.symm (Finset.mem_filter.mp hb).2)
        exact sigma_finset_ext (Subtype.ext hEq) rfl }
  let f : A ≃ B := (eA.trans (Equiv.sigmaCongr Φ ψ)).trans eB.symm
  refine ⟨f, fun a₁ a₂ => ?_⟩
  have hf_mem : ∀ a : A, f a ∈ (Φ ⟨clsA a, Finset.mem_image_of_mem clsA (Finset.mem_univ a)⟩).1 :=
    fun a => (ψ ⟨clsA a, Finset.mem_image_of_mem clsA (Finset.mem_univ a)⟩
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hR.refl a⟩⟩).2
  have hf_cls : ∀ a : A, clsB (f a) =
      (Φ ⟨clsA a, Finset.mem_image_of_mem clsA (Finset.mem_univ a)⟩).1 := by
    intro a
    set D := Φ ⟨clsA a, Finset.mem_image_of_mem clsA (Finset.mem_univ a)⟩
    rcases Finset.mem_image.mp D.2 with ⟨b₀, -, hD⟩
    have hmem : f a ∈ clsB b₀ := hD ▸ hf_mem a
    rw [← hD]
    exact (hclsB_eq (f a) b₀).mpr (hS.symm (Finset.mem_filter.mp hmem).2)
  rw [← hclsA_eq, ← hclsB_eq, hf_cls a₁, hf_cls a₂]
  constructor
  · intro h; simp [h]
  · intro h
    exact congrArg Subtype.val (Φ.injective (Subtype.ext h))

/-- Helper: in a loopless rank-1 matroid on `Set.univ`, bases are precisely singletons. -/
private theorem rank_one_loopless_isBase_iff {γ : Type*} [Fintype γ] {P : Matroid γ}
    (hP1 : P.eRank = 1) (hPnl : ∀ x : γ, P.IsNonloop x) (S : Set γ) :
    P.IsBase S ↔ S.encard = 1 := by
  constructor
  · intro hS; rw [hS.encard_eq_eRank, hP1]
  · intro hcard
    obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hcard
    have hInd : P.Indep {x} := (hPnl x).indep
    apply hInd.isBase_of_eRk_ge (Set.finite_singleton x)
    rw [hInd.eRk_eq_encard, Set.encard_singleton, hP1]

/-- **Rank ≤ 2 Minor-Reconstructibility (Proposition 2, Part 1)**:
Every finite matroid on `n ≥ 2` elements of rank `≤ 2` is minor-reconstructible. -/
theorem minor_reconstructible_of_eRank_le_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hr : M.eRank ≤ 2) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by
  classical
  have hReq : M.eRank = N.eRank := hdeck.eRank_eq hM hN hn
  have hrNat : M.eRank.toNat ≤ 2 := by
    have h1 := eRank_eq_coe_toNat M
    rw [h1] at hr
    exact_mod_cast hr
  have hRcoe : M.eRank = (M.eRank.toNat : ℕ∞) := eRank_eq_coe_toNat M
  by_cases hloop : ∃ e : α, M.IsLoop e
  · exact minor_reconstructible_of_exists_isLoop hM hN hn hdeck hloop
  · push Not at hloop
    have hloopN : ∀ f : β, ¬ N.IsLoop f := fun f hf =>
      hloop (s.symm f) ((hdeck.isLoop_iff hM hN hn (s.symm f)).mpr (by simpa using hf))
    have hnlM : ∀ e : α, M.IsNonloop e := fun e =>
      (Matroid.not_isLoop_iff (hM ▸ Set.mem_univ e)).mp (hloop e)
    have hnlN : ∀ f : β, N.IsNonloop f := fun f =>
      (Matroid.not_isLoop_iff (hN ▸ Set.mem_univ f)).mp (hloopN f)
    have hr0 : M.eRank.toNat ≠ 0 := by
      intro h0
      have hM0 : M.eRank = 0 := by rw [hRcoe, h0]; rfl
      have hloopy : M = loopyOn M.E := Matroid.eRank_eq_zero_iff.mp hM0
      have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨e₀⟩ := hnonempty
      apply hloop e₀
      rw [hloopy, Matroid.loopyOn_isLoop_iff, hM]
      exact Set.mem_univ e₀
    by_cases hr1 : M.eRank.toNat = 1
    · have hM1 : M.eRank = 1 := by rw [hRcoe, hr1]; rfl
      have hN1 : N.eRank = 1 := hReq ▸ hM1
      refine ⟨MatroidIso.ofEquivIsBase s (by simp [hM, hN]) fun B => ?_⟩
      rw [rank_one_loopless_isBase_iff hM1 hnlM B, rank_one_loopless_isBase_iff hN1 hnlN (s '' B),
        s.injective.encard_image]
    · have hM2 : M.eRank = 2 := by
        have : M.eRank.toNat = 2 := by omega
        rw [hRcoe, this]; rfl
      have hN2 : N.eRank = 2 := hReq ▸ hM2
      let R : α → α → Prop := fun x y => M.closure {x} = M.closure {y}
      let S : β → β → Prop := fun x y => N.closure {x} = N.closure {y}
      have hR_eq : Equivalence R := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      have hS_eq : Equivalence S := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      have hloopsM : M.loops = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        exact hloop x
      have hloopsN : N.loops = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        exact hloopN y
      have hsize : ∀ e : α,
          (Finset.univ.filter (R e)).card = (Finset.univ.filter (S (s e))).card := by
        intro e
        have hPM := parallelClass_encard_add_loops hM e
        have hPN := parallelClass_encard_add_loops hN (s e)
        rw [hloopsM, Set.encard_empty, add_zero] at hPM
        rw [hloopsN, Set.encard_empty, add_zero] at hPN
        have hcon : (M ／ {e}).loops.encard = (N ／ {s e}).loops.encard :=
          (hdeck e).2.some.loops_encard_eq
        have hsetM : ({x : α | M.IsNonloop x ∧ M.closure {x} = M.closure {e}} : Set α) =
            ((Finset.univ.filter (R e) : Finset α) : Set α) := by
          ext x; simp [R, hnlM x, eq_comm]
        have hsetN : ({y : β | N.IsNonloop y ∧ N.closure {y} = N.closure {s e}} : Set β) =
            ((Finset.univ.filter (S (s e)) : Finset β) : Set β) := by
          ext y; simp [S, hnlN y, eq_comm]
        rw [hsetM, Set.encard_coe_eq_coe_finsetCard] at hPM
        rw [hsetN, Set.encard_coe_eq_coe_finsetCard] at hPN
        have hEq : ((Finset.univ.filter (R e)).card : ℕ∞) =
            ((Finset.univ.filter (S (s e))).card : ℕ∞) := by
          rw [hPM, hPN, hcon]
        exact_mod_cast hEq
      obtain ⟨f, hf⟩ := exists_equiv_preserving_setoid R S hR_eq hS_eq s hsize
      refine ⟨MatroidIso.ofEquivIsBase f (by simp [hM, hN]) fun B => ?_⟩
      rw [rank_two_isBase_iff hM2 B, rank_two_isBase_iff hN2 (f '' B)]
      constructor
      · rintro ⟨x, y, rfl, -, -, hcl⟩
        exact ⟨f x, f y, by simp, hnlN (f x), hnlN (f y),
          fun h => hcl ((hf x y).mpr h)⟩
      · rintro ⟨u, v, hEq, -, -, hcl⟩
        refine ⟨f.symm u, f.symm v, ?_, hnlM _, hnlM _, fun h => hcl (by
          have := (hf (f.symm u) (f.symm v)).mp h
          simpa using this)⟩
        have hpre : B = f.symm '' (f '' B) := by simp [Set.image_image]
        rw [hpre, hEq, Set.image_pair]

/-- **Corank ≤ 2 Minor-Reconstructibility (Proposition 2, Part 1, dual half)**:
Every finite matroid on `n ≥ 2` elements of corank `≤ 2` (`M✶.eRank ≤ 2`) is
minor-reconstructible. -/
theorem minor_reconstructible_of_corank_le_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hcr : M✶.eRank ≤ 2) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by
  obtain ⟨φ⟩ := minor_reconstructible_of_eRank_le_two (by simp [hM]) (by simp [hN]) hn hcr
    hdeck.dual
  exact ⟨by rw [← Matroid.dual_dual M, ← Matroid.dual_dual N]; exact φ.dual⟩

/-! ## 5. Truncation and Truncation Invariance of Aligned Decks (Proposition 2, Part 2) -/

theorem one_le_two_enat : (1 : ℕ∞) ≤ 2 := by decide

theorem truncate_indep_empty {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) :
    M.Indep ∅ ∧ (∅ : Set α).encard < M.eRank :=
  ⟨M.empty_indep, by
    rw [Set.encard_empty]
    exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr⟩

theorem truncate_indep_aug {α : Type*} [Fintype α] (M : Matroid α)
    (I J : Set α) (hI : M.Indep I ∧ I.encard < M.eRank)
    (hInotMax : ¬ Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) I)
    (hJmax : Maximal (fun K => M.Indep K ∧ K.encard < M.eRank) J) :
    ∃ e ∈ J \ I, M.Indep (insert e I) ∧ (insert e I).encard < M.eRank := by
      have hcard_lt : I.encard < J.encard := by
        have hJ_rank : J.encard + 1 = M.eRank := by
          obtain ⟨B, hB, hJB⟩ := hJmax.1.1.exists_isBase_superset
          have hJlt : J.encard < B.encard := by
            rw [hB.encard_eq_eRank]; exact hJmax.1.2
          have hJ_le : J.encard + 1 ≤ B.encard := Order.add_one_le_of_lt hJlt
          by_contra hne
          have hlt2 : J.encard + 1 < B.encard := lt_of_le_of_ne hJ_le (by rwa [hB.encard_eq_eRank])
          obtain ⟨e, heB, heJ⟩ : ∃ e, e ∈ B ∧ e ∉ J := by
            by_contra h
            push Not at h
            exact not_lt_of_ge (Set.encard_le_encard h) hJlt
          have hins_ind : M.Indep (insert e J) :=
            hB.indep.subset (Set.insert_subset heB hJB)
          have hins_card : (insert e J).encard < M.eRank := by
            rw [Set.encard_insert_of_notMem heJ, ← hB.encard_eq_eRank]
            exact hlt2
          have hsub : insert e J ⊆ J := hJmax.2 ⟨hins_ind, hins_card⟩ (Set.subset_insert e J)
          exact heJ (hsub (Set.mem_insert e J))
        have hI_lt_max : I.encard + 1 < M.eRank := by
          by_contra hge
          apply hInotMax
          refine ⟨hI, fun K hK hIK => ?_⟩
          have hI_le : M.eRank ≤ I.encard + 1 := not_lt.mp hge
          have hK_le : K.encard ≤ I.encard := by
            have hK1 : K.encard + 1 ≤ M.eRank := Order.add_one_le_of_lt hK.2
            have hK2 : K.encard + 1 ≤ I.encard + 1 := le_trans hK1 hI_le
            have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
            have hKfin : K.encard ≠ ⊤ := (Set.toFinite K).encard_lt_top.ne
            rw [← ENat.natCast_toNat hKfin, ← ENat.natCast_toNat hIfin] at hK2 ⊢
            exact_mod_cast (show K.encard.toNat ≤ I.encard.toNat by
              have : K.encard.toNat + 1 ≤ I.encard.toNat + 1 := by exact_mod_cast hK2
              omega)
          have hEq : I = K := by
            have hIf : I.Finite := Set.toFinite I
            have hKf : K.Finite := Set.toFinite K
            have hsubF : hIf.toFinset ⊆ hKf.toFinset := by
              intro x hx; exact hKf.mem_toFinset.mpr (hIK (hIf.mem_toFinset.mp hx))
            have hcardF : hKf.toFinset.card ≤ hIf.toFinset.card := by
              have h1 : (hIf.toFinset : Set α) = I := hIf.coe_toFinset
              have h2 : (hKf.toFinset : Set α) = K := hKf.coe_toFinset
              have hle' : ((hKf.toFinset.card : ℕ) : ℕ∞) ≤ ((hIf.toFinset.card : ℕ) : ℕ∞) := by
                rw [← Set.encard_coe_eq_coe_finsetCard, ← Set.encard_coe_eq_coe_finsetCard, h1, h2]
                exact hK_le
              exact_mod_cast hle'
            have hFinEq : hIf.toFinset = hKf.toFinset :=
              Finset.eq_of_subset_of_card_le hsubF hcardF
            rw [← hIf.coe_toFinset, ← hKf.coe_toFinset, hFinEq]
          exact hEq.symm.subset
        have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
        have hJfin : J.encard ≠ ⊤ := (Set.toFinite J).encard_lt_top.ne
        rw [← hJ_rank] at hI_lt_max
        rw [← ENat.natCast_toNat hIfin, ← ENat.natCast_toNat hJfin] at hI_lt_max ⊢
        exact_mod_cast (show I.encard.toNat < J.encard.toNat by
          have : I.encard.toNat + 1 < J.encard.toNat + 1 := by exact_mod_cast hI_lt_max
          omega)
      obtain ⟨e, heJI, hins⟩ := hI.1.exists_insert_of_encard_lt hJmax.1.1 hcard_lt
      refine ⟨e, heJI, hins, ?_⟩
      rw [Set.encard_insert_of_notMem heJI.2]
      exact lt_of_le_of_lt (Order.add_one_le_of_lt hcard_lt) hJmax.1.2

theorem truncate_indep_maximal {α : Type*} [Fintype α] (M : Matroid α)
    (X : Set α) (I : Set α) (hI : M.Indep I ∧ I.encard < M.eRank) (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun K => (M.Indep K ∧ K.encard < M.eRank) ∧ K ⊆ X) J := by
  have hfin : {K : Set α | (M.Indep K ∧ K.encard < M.eRank) ∧ K ⊆ X}.Finite := Set.toFinite _
  exact hfin.exists_le_maximal ⟨hI, hIX⟩

/-- The **truncation** `truncate M hr : Matroid α` of a matroid `M` on a finite type `α` with
`1 ≤ M.eRank`: its ground set is `M.E` and its independent sets are the independent sets of `M`
of cardinality strictly less than `M.eRank`. -/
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

@[simp]
theorem truncate_ground {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) :
    (truncate M hr).E = M.E := rfl

theorem truncate_indep_iff {α : Type*} [Fintype α] (M : Matroid α) (hr : 1 ≤ M.eRank) (I : Set α) :
    (truncate M hr).Indep I ↔ M.Indep I ∧ I.encard < M.eRank :=
  IndepMatroid.matroid_indep_iff

/-- Functoriality of truncation under matroid isomorphism. -/
def MatroidIso.truncate {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : M ≃i N) (hrM : 1 ≤ M.eRank) :
    MatroidReconst.truncate M hrM ≃i MatroidReconst.truncate N (e.eRank_eq ▸ hrM) where
  toEquiv :=
    { toFun := fun x => ⟨(e.toEquiv ⟨x.1, x.2⟩).1, (e.toEquiv ⟨x.1, x.2⟩).2⟩
      invFun := fun y => ⟨(e.toEquiv.symm ⟨y.1, y.2⟩).1, (e.toEquiv.symm ⟨y.1, y.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun y => Subtype.ext (congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1, y.2⟩)) }
  indep_iff' I := by
    let I' : Set M.E := {x : M.E | ⟨x.1, x.2⟩ ∈ I}
    have hI : ((↑) '' I : Set α) = (↑) '' I' := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.1, y.2⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.1, y.2⟩, hy, rfl⟩
    have hImg : ((↑) '' ((Equiv.mk
        (fun x : (MatroidReconst.truncate M hrM).E =>
          (⟨(e.toEquiv ⟨x.1, x.2⟩).1, (e.toEquiv ⟨x.1, x.2⟩).2⟩ :
            (MatroidReconst.truncate N (e.eRank_eq ▸ hrM)).E))
        (fun y => ⟨(e.toEquiv.symm ⟨y.1, y.2⟩).1, (e.toEquiv.symm ⟨y.1, y.2⟩).2⟩)
        (fun x => Subtype.ext (congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1, x.2⟩)))
        (fun y => Subtype.ext (congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1, y.2⟩)))) '' I) :
        Set β) = (↑) '' (e.toEquiv '' I') := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e.toEquiv ⟨x.1, x.2⟩, ⟨⟨x.1, x.2⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨⟨(e.toEquiv x).1, (e.toEquiv x).2⟩, ⟨⟨x.1, x.2⟩, hx, rfl⟩, rfl⟩
    rw [truncate_indep_iff, truncate_indep_iff, hI, hImg, e.indep_iff' I', e.eRank_eq,
      Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
      e.toEquiv.injective.encard_image]

/-- Deleting a non-coloop commutes with truncation: `T(M) ＼ {e} = T(M ＼ {e})`. -/
theorem truncate_deleteElem_of_not_isColoop {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 1 ≤ M.eRank) {e : α} (he : ¬ M.IsColoop e) :
    (truncate M hr) ＼ {e} =
      truncate (M ＼ {e}) (by rwa [deleteElem_eRank_of_not_isColoop he]) := by
  refine Matroid.ext_indep (by simp [Matroid.delete_ground]) fun I _ => ?_
  rw [Matroid.deleteElem_indep_iff, truncate_indep_iff, truncate_indep_iff,
    Matroid.deleteElem_indep_iff, deleteElem_eRank_of_not_isColoop he]
  tauto

/-- Deleting a coloop absorbs truncation: `T(M) ＼ {e} = M ＼ {e}`. -/
theorem truncate_deleteElem_of_isColoop {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 1 ≤ M.eRank) {e : α} (he : M.IsColoop e) :
    (truncate M hr) ＼ {e} = M ＼ {e} := by
  refine Matroid.ext_indep (by simp [Matroid.delete_ground]) fun I _ => ?_
  rw [Matroid.deleteElem_indep_iff, truncate_indep_iff, Matroid.deleteElem_indep_iff]
  constructor
  · rintro ⟨⟨hI, -⟩, heI⟩; exact ⟨hI, heI⟩
  · rintro ⟨hI, heI⟩
    refine ⟨⟨hI, ?_⟩, heI⟩
    have hdel : (M ＼ {e}).Indep I := Matroid.deleteElem_indep_iff.mpr ⟨hI, heI⟩
    have hle : I.encard ≤ (M ＼ {e}).eRank := hdel.encard_le_eRank
    have hrank : (M ＼ {e}).eRank + 1 = M.eRank := deleteElem_eRank_add_one_of_isColoop he
    have hlt : (M ＼ {e}).eRank < (M ＼ {e}).eRank + 1 := by
      rw [eRank_eq_coe_toNat (M ＼ {e})]
      exact_mod_cast Nat.lt_succ_self (M ＼ {e}).eRank.toNat
    rw [← hrank]
    exact lt_of_le_of_lt hle hlt

/-- Helper: contracting a non-loop in a matroid of rank `≥ 2` leaves rank `≥ 1`. -/
theorem one_le_contractElem_eRank {α : Type*} [Fintype α]
    {M : Matroid α} (hr : 2 ≤ M.eRank) {e : α} (heE : e ∈ M.E) (he : ¬ M.IsLoop e) :
    1 ≤ (M ／ {e}).eRank := by
  have h1 := contractElem_eRank_add_one_of_not_isLoop heE he
  rw [eRank_eq_coe_toNat M] at h1 hr
  rw [eRank_eq_coe_toNat (M ／ {e})] at h1 ⊢
  have h1' : (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat := by exact_mod_cast h1
  have hr' : 2 ≤ M.eRank.toNat := by exact_mod_cast hr
  exact_mod_cast (show 1 ≤ (M ／ {e}).eRank.toNat by omega)

/-- Contracting a non-loop commutes with truncation (for `2 ≤ M.eRank`): `T(M) ／ {e} = T(M ／ {e})`. -/
theorem truncate_contractElem_of_not_isLoop {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 2 ≤ M.eRank) {e : α} (heE : e ∈ M.E) (he : ¬ M.IsLoop e) :
    (truncate M (le_trans (by decide : (1 : ℕ∞) ≤ 2) hr)) ／ {e} =
      truncate (M ／ {e}) (one_le_contractElem_eRank hr heE he) := by
  have hr1 : 1 ≤ M.eRank := le_trans (by decide : (1 : ℕ∞) ≤ 2) hr
  have hnlM : M.IsNonloop e := (Matroid.not_isLoop_iff heE).mp he
  have hnlT : (truncate M hr1).IsNonloop e := by
    rw [← Matroid.indep_singleton, truncate_indep_iff]
    refine ⟨hnlM.indep, ?_⟩
    rw [Set.encard_singleton]
    exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hr
  have hRcon : (M ／ {e}).eRank + 1 = M.eRank := contractElem_eRank_add_one_of_not_isLoop heE he
  refine Matroid.ext_indep (by simp [Matroid.contract_ground]) fun I _ => ?_
  rw [hnlT.contractElem_indep_iff, truncate_indep_iff, truncate_indep_iff,
    hnlM.contractElem_indep_iff]
  constructor
  · rintro ⟨heI, hins, hcard⟩
    refine ⟨⟨heI, hins⟩, ?_⟩
    rw [Set.encard_insert_of_notMem heI, ← hRcon] at hcard
    have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
    have hCfin : (M ／ {e}).eRank ≠ ⊤ := by
      rw [eRank_eq_coe_toNat]; exact ENat.natCast_ne_top _
    rw [← ENat.natCast_toNat hIfin, ← ENat.natCast_toNat hCfin] at hcard ⊢
    exact_mod_cast (show I.encard.toNat < (M ／ {e}).eRank.toNat by
      have : I.encard.toNat + 1 < (M ／ {e}).eRank.toNat + 1 := by exact_mod_cast hcard
      omega)
  · rintro ⟨⟨heI, hins⟩, hcard⟩
    refine ⟨heI, hins, ?_⟩
    rw [Set.encard_insert_of_notMem heI, ← hRcon]
    have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
    have hCfin : (M ／ {e}).eRank ≠ ⊤ := by
      rw [eRank_eq_coe_toNat]; exact ENat.natCast_ne_top _
    rw [← ENat.natCast_toNat hIfin, ← ENat.natCast_toNat hCfin] at hcard ⊢
    exact_mod_cast (show I.encard.toNat + 1 < (M ／ {e}).eRank.toNat + 1 by
      have : I.encard.toNat < (M ／ {e}).eRank.toNat := by exact_mod_cast hcard
      omega)

/-- Contracting a loop in a truncated matroid equals truncating its deletion:
`T(M) ／ {e} = T(M ＼ {e})`. -/
theorem truncate_contractElem_of_isLoop {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 1 ≤ M.eRank) {e : α} (he : M.IsLoop e) :
    (truncate M hr) ／ {e} =
      truncate (M ＼ {e}) (by rwa [deleteElem_eRank_of_isLoop he]) := by
  have hnotCol : ¬ M.IsColoop e := by
    intro hcol
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact he.notMem_of_indep hB.indep ((Matroid.isColoop_iff_forall_mem_isBase.mp hcol) hB)
  have hloopT : (truncate M hr).IsLoop e := by
    rw [← Matroid.not_isNonloop_iff (by simp [he.mem_ground]),
      ← Matroid.indep_singleton, truncate_indep_iff]
    intro h
    exact he.not_isNonloop (Matroid.indep_singleton.mp h.1)
  have hEq : (truncate M hr) ／ {e} = (truncate M hr) ＼ {e} :=
    Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hloopT)
  rw [hEq]
  exact truncate_deleteElem_of_not_isColoop M hr hnotCol

namespace HasAlignedDeck
/-- **Truncation Invariance of Aligned Minor Decks (Proposition 2, Part 2)**:
If `M₁` and `M₂` on finite ground sets of size `≥ 2` and rank `≥ 2` have aligned minor decks under
`s`, then their truncations `truncate M₁` and `truncate M₂` have aligned minor decks under the
**same** bijection `s`. -/
theorem truncate {α β : Type*} [Fintype α] [Fintype β]
    {M₁ : Matroid α} {M₂ : Matroid β} {s : α ≃ β}
    (hM₁ : M₁.E = Set.univ) (hM₂ : M₂.E = Set.univ) (hn : 2 ≤ Fintype.card α)
    (hr : 2 ≤ M₁.eRank) (hdeck : HasAlignedDeck M₁ M₂ s) :
    HasAlignedDeck
      (MatroidReconst.truncate M₁ (le_trans one_le_two_enat hr))
      (MatroidReconst.truncate M₂ (hdeck.eRank_eq hM₁ hM₂ hn ▸
        le_trans one_le_two_enat hr)) s := by
  intro e
  have hr1 : 1 ≤ M₁.eRank := le_trans one_le_two_enat hr
  have hReq : M₁.eRank = M₂.eRank := hdeck.eRank_eq hM₁ hM₂ hn
  have hrM₂ : 2 ≤ M₂.eRank := hReq ▸ hr
  have hr2 : 1 ≤ M₂.eRank := hReq ▸ hr1
  obtain ⟨⟨hd⟩, ⟨hc⟩⟩ := hdeck e
  constructor
  · by_cases hcol : M₁.IsColoop e
    · have hcol2 : M₂.IsColoop (s e) := (hdeck.isColoop_iff hM₁ hM₂ hn e).mp hcol
      have h1 := truncate_deleteElem_of_isColoop M₁ hr1 hcol
      have h2 := truncate_deleteElem_of_isColoop M₂ hr2 hcol2
      rw [h1, h2]
      exact ⟨hd⟩
    · have hcol2 : ¬ M₂.IsColoop (s e) := fun h => hcol ((hdeck.isColoop_iff hM₁ hM₂ hn e).mpr h)
      have h1 := truncate_deleteElem_of_not_isColoop M₁ hr1 hcol
      have h2 := truncate_deleteElem_of_not_isColoop M₂ hr2 hcol2
      rw [h1, h2]
      exact ⟨hd.truncate _⟩
  · by_cases hloop : M₁.IsLoop e
    · have hloop2 : M₂.IsLoop (s e) := (hdeck.isLoop_iff hM₁ hM₂ hn e).mp hloop
      have h1 := truncate_contractElem_of_isLoop M₁ hr1 hloop
      have h2 := truncate_contractElem_of_isLoop M₂ hr2 hloop2
      rw [h1, h2]
      exact ⟨hd.truncate _⟩
    · have hloop2 : ¬ M₂.IsLoop (s e) := fun h => hloop ((hdeck.isLoop_iff hM₁ hM₂ hn e).mpr h)
      have h1 := truncate_contractElem_of_not_isLoop M₁ hr (hM₁ ▸ Set.mem_univ e) hloop
      have h2 := truncate_contractElem_of_not_isLoop M₂ hrM₂ (hM₂ ▸ Set.mem_univ (s e)) hloop2
      rw [h1, h2]
      exact ⟨hc.truncate _⟩
end HasAlignedDeck

end MatroidReconst
