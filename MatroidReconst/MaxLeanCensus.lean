/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.MaxLeanStruct
public import MatroidReconst.MaxLeanPairs
public import MatroidReconst.MaxLeanCensusModels

import Mathlib.Tactic

/-!
# Complete Exhaustive Minor-Reconstructibility Census for All Matroids on `2 ≤ n ≤ 7` Elements

Unconditional pure-kernel Lean 4 formalization establishing the `n ≤ 7` portion of Proposition 3
(`prop:census`) and the exact minimality threshold `n = 8` for Oxley's Problem 15.4.3:

1. **Isomorphism-invariant rank-2 contraction signature (`rank2Sig`)** recording `(loops, classSizes)`.
2. **Weighted Line-System Extraction (`exists_matroidWLS`)**: every loopless, coloopless rank-3
   matroid `M` on `Fin n` determines a coloopless weighted line system `IsColooplessWLS n m w L`
   whose bases and contraction deck match `M` identically.
3. **All-rank minor-reconstructibility for `2 ≤ n ≤ 7` (`all_matroids_le_7_minor_reconstructible`)**:
   combining `MaxLeanStruct` (rank/corank `≤ 2`, loops, coloops, duality) with
   `MaxLeanCensusModels` (`wls_cdeck_determines_iso_6`, `wls_cdeck_determines_iso_7`).
4. **Exact minimality theorem (`oxley_15_4_3_min_ground_size_eq_8`)**: `n = 8` is the smallest
   ground-set cardinality admitting non-isomorphic matroids with an aligned minor deck.
-/

namespace MatroidReconst

open Set Matroid

@[expose] public section

/-! ### Section 1: Rank-2 Contraction Signature and Isomorphism Invariance -/

/-- The rank-2 signature `(number of loops, multiset of non-loop parallel-class sizes)` of a
finite matroid `K`. -/
noncomputable def rank2Sig {α : Type*} [Fintype α] (K : Matroid α) : ℕ × Multiset ℕ :=
  letI := Classical.decEq α
  letI := Classical.decPred (fun x : α => x ∈ K.E ∧ K.IsNonloop x)
  letI := Classical.decPred (fun p : α × α => K.closure {p.1} = K.closure {p.2})
  let nonloops : Finset α := Finset.univ.filter (fun x => x ∈ K.E ∧ K.IsNonloop x)
  let classes : Finset (Finset α) :=
    nonloops.image (fun x => nonloops.filter (fun y => K.closure {y} = K.closure {x}))
  (K.loops.encard.toNat, classes.val.map Finset.card)

private theorem MatroidIso.isNonloop_iff {α β : Type*} {K₁ : Matroid α} {K₂ : Matroid β}
    (e : K₁ ≃i K₂) (x : K₁.E) : K₁.IsNonloop x.1 ↔ K₂.IsNonloop (e.toEquiv x).1 := by
  rw [← Matroid.indep_singleton, ← Matroid.indep_singleton]
  have h := e.indep_iff' ({x} : Set K₁.E)
  simpa only [Set.image_singleton] using h

private theorem MatroidIso.closure_singleton_eq_iff {α β : Type*} {K₁ : Matroid α} {K₂ : Matroid β}
    (e : K₁ ≃i K₂) {x y : K₁.E} (hx : K₁.IsNonloop x.1) (hy : K₁.IsNonloop y.1) :
    K₁.closure {y.1} = K₁.closure {x.1} ↔
      K₂.closure {(e.toEquiv y).1} = K₂.closure {(e.toEquiv x).1} := by
  have hx' : K₂.IsNonloop (e.toEquiv x).1 := (e.isNonloop_iff x).mp hx
  have hy' : K₂.IsNonloop (e.toEquiv y).1 := (e.isNonloop_iff y).mp hy
  rw [hy.closure_eq_closure_iff_eq_or_dep hx, hy'.closure_eq_closure_iff_eq_or_dep hx']
  have hEq : y.1 = x.1 ↔ (e.toEquiv y).1 = (e.toEquiv x).1 := by
    constructor
    · intro h; exact congrArg (fun z : K₁.E => (e.toEquiv z).1) (Subtype.ext h)
    · intro h; exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext h))
  have hind := e.indep_iff' ({y, x} : Set K₁.E)
  simp only [Set.image_pair] at hind
  rw [hEq, hind]

theorem MatroidIso.rank2Sig_eq {α β : Type*} [Fintype α] [Fintype β]
    {K₁ : Matroid α} {K₂ : Matroid β} (e : MatroidIso K₁ K₂) :
    rank2Sig K₁ = rank2Sig K₂ := by
  classical
  unfold rank2Sig
  refine Prod.ext (congrArg ENat.toNat e.loops_encard_eq) ?_
  let nl₁ : Finset α := Finset.univ.filter (fun x => x ∈ K₁.E ∧ K₁.IsNonloop x)
  let nl₂ : Finset β := Finset.univ.filter (fun x => x ∈ K₂.E ∧ K₂.IsNonloop x)
  let cls₁ : Finset (Finset α) := nl₁.image (fun x => nl₁.filter (fun y => K₁.closure {y} = K₁.closure {x}))
  let cls₂ : Finset (Finset β) := nl₂.image (fun x => nl₂.filter (fun y => K₂.closure {y} = K₂.closure {x}))
  let push (C : Finset α) : Finset β :=
    Finset.univ.filter (fun y : β => ∃ hy : y ∈ K₂.E, (e.toEquiv.symm ⟨y, hy⟩).1 ∈ C)
  have hpush_card : ∀ C : Finset α, (∀ x ∈ C, x ∈ K₁.E) → (push C).card = C.card := fun C hCE => by
    refine Finset.card_bij (fun y hy => (e.toEquiv.symm ⟨y, (Finset.mem_filter.mp hy).2.choose⟩).1) ?_ ?_ ?_
    · intro y hy; exact (Finset.mem_filter.mp hy).2.choose_spec
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h1 := (Finset.mem_filter.mp hy₁).2.choose
      have h2 := (Finset.mem_filter.mp hy₂).2.choose
      exact congrArg Subtype.val (e.toEquiv.symm.injective (Subtype.ext hEq))
    · intro x hx
      let y := e.toEquiv ⟨x, hCE x hx⟩
      refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, by simp [y, hx]⟩, by simp [y]⟩
  have hpush_inj : Set.InjOn push (cls₁ : Set (Finset α)) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    have hE1 : ∀ x ∈ C₁, x ∈ K₁.E := by
      rcases Finset.mem_image.mp hC₁ with ⟨_, _, rfl⟩
      intro x hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    have hE2 : ∀ x ∈ C₂, x ∈ K₁.E := by
      rcases Finset.mem_image.mp hC₂ with ⟨_, _, rfl⟩
      intro x hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    ext x
    constructor
    · intro hx
      let y := e.toEquiv ⟨x, hE1 x hx⟩
      have hy1 : y.1 ∈ push C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, by simp [y, hx]⟩
      rw [hEq] at hy1
      rcases (Finset.mem_filter.mp hy1).2 with ⟨hy2, hmem⟩
      simpa [y] using hmem
    · intro hx
      let y := e.toEquiv ⟨x, hE2 x hx⟩
      have hy2 : y.1 ∈ push C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, by simp [y, hx]⟩
      rw [← hEq] at hy2
      rcases (Finset.mem_filter.mp hy2).2 with ⟨hy1, hmem⟩
      simpa [y] using hmem
  have hpush_cls : cls₁.image push = cls₂ := by
    ext D
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxE, hxNL⟩
      let x' := e.toEquiv ⟨x, hxE⟩
      have hx'NL : K₂.IsNonloop x'.1 := (e.isNonloop_iff ⟨x, hxE⟩).mp hxNL
      refine Finset.mem_image.mpr ⟨x'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x'.2, hx'NL⟩, ?_⟩
      ext y; simp only [push, Finset.mem_filter, Finset.mem_univ, true_and, nl₁, nl₂]
      constructor
      · rintro ⟨⟨hyE, hyNL⟩, hcl⟩
        refine ⟨hyE, ⟨⟨(e.toEquiv.symm ⟨y, hyE⟩).2, ?_⟩, ?_⟩⟩
        · have := (e.isNonloop_iff (e.toEquiv.symm ⟨y, hyE⟩)).mpr (by simpa using hyNL)
          exact this
        · have hyNL1 : K₁.IsNonloop (e.toEquiv.symm ⟨y, hyE⟩).1 :=
            (e.isNonloop_iff (e.toEquiv.symm ⟨y, hyE⟩)).mpr (by simpa using hyNL)
          exact (e.closure_singleton_eq_iff hxNL hyNL1).mpr (by simpa [x'] using hcl)
      · rintro ⟨hyE, ⟨_, hyNL1⟩, hcl⟩
        have hyNL2 : K₂.IsNonloop y := by
          have := (e.isNonloop_iff (e.toEquiv.symm ⟨y, hyE⟩)).mp hyNL1
          simpa using this
        refine ⟨⟨hyE, hyNL2⟩, ?_⟩
        have := (e.closure_singleton_eq_iff (x := ⟨x, hxE⟩)
          (y := e.toEquiv.symm ⟨y, hyE⟩) hxNL hyNL1).mp hcl
        simpa [x'] using this
    · intro hD
      rcases Finset.mem_image.mp hD with ⟨y, hy, rfl⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyE, hyNL⟩
      let x := e.toEquiv.symm ⟨y, hyE⟩
      have hxNL : K₁.IsNonloop x.1 := (e.isNonloop_iff x).mpr (by simpa [x] using hyNL)
      refine ⟨nl₁.filter (fun z => K₁.closure {z} = K₁.closure {x.1}),
        Finset.mem_image.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hxNL⟩, rfl⟩, ?_⟩
      ext z; simp only [push, Finset.mem_filter, Finset.mem_univ, true_and, nl₁, nl₂]
      constructor
      · rintro ⟨hzE, ⟨_, hzNL1⟩, hcl⟩
        have hzNL2 : K₂.IsNonloop z := by
          have := (e.isNonloop_iff (e.toEquiv.symm ⟨z, hzE⟩)).mp hzNL1
          simpa using this
        refine ⟨⟨hzE, hzNL2⟩, ?_⟩
        have := (e.closure_singleton_eq_iff hxNL hzNL1).mp hcl
        simpa [x] using this
      · rintro ⟨⟨hzE, hzNL2⟩, hcl⟩
        have hzNL1 : K₁.IsNonloop (e.toEquiv.symm ⟨z, hzE⟩).1 :=
          (e.isNonloop_iff (e.toEquiv.symm ⟨z, hzE⟩)).mpr (by simpa using hzNL2)
        refine ⟨hzE, ⟨(e.toEquiv.symm ⟨z, hzE⟩).2, hzNL1⟩, ?_⟩
        exact (e.closure_singleton_eq_iff hxNL hzNL1).mpr (by simpa [x] using hcl)
  have hvalEq : cls₂.val.map Finset.card = cls₁.val.map Finset.card := by
    rw [← hpush_cls, Finset.image_val_of_injOn hpush_inj, Multiset.map_map]
    refine Multiset.map_congr rfl fun C hC => ?_
    simp only [Function.comp_apply]
    have hCE : ∀ x ∈ C, x ∈ K₁.E := by
      rcases Finset.mem_image.mp hC with ⟨_, _, rfl⟩
      intro x hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    exact hpush_card C hCE
  convert hvalEq.symm

/-! ### Section 2: Weighted Line-System Extraction for Loopless Coloopless Rank-3 Matroids -/

/-- Bundled weighted line system extracted from a loopless, coloopless rank-3 matroid `M` on `Fin n`. -/
structure MatroidWLS (n : ℕ) (M : Matroid (Fin n)) where
  m : ℕ
  cls : Fin n → Fin m
  w : Fin m → ℕ
  L : Finset (Finset (Fin m))
  hwls : IsColooplessWLS n m w L
  w_eq_card : ∀ i : Fin m, w i = (Finset.univ.filter (fun x : Fin n => cls x = i)).card
  cls_eq_iff : ∀ x y : Fin n, cls x = cls y ↔ M.closure {x} = M.closure {y}
  isBase_iff : ∀ B : Set (Fin n), M.IsBase B ↔
    ∃ x y z : Fin n, B = {x, y, z} ∧ cls x ≠ cls y ∧ cls x ≠ cls z ∧ cls y ≠ cls z ∧
      ∀ ℓ ∈ L, ¬ (cls x ∈ ℓ ∧ cls y ∈ ℓ ∧ cls z ∈ ℓ)
  rank2Sig_contract : ∀ e : Fin n, rank2Sig (M ／ {e}) = wlsPointCard m w L (cls e)

private theorem eRk_pair_eq_two {n : ℕ} {M : Matroid (Fin n)} (hM : M.E = Set.univ)
    (hnoL : ∀ x : Fin n, ¬ M.IsLoop x) {x y : Fin n} (hne : M.closure {x} ≠ M.closure {y}) :
    M.Indep {x, y} ∧ M.eRk {x, y} = 2 := by
  have hx : M.IsNonloop x := (Matroid.not_isLoop_iff (hM ▸ Set.mem_univ x)).mp (hnoL x)
  have hy : M.IsNonloop y := (Matroid.not_isLoop_iff (hM ▸ Set.mem_univ y)).mp (hnoL y)
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have hind : M.Indep {x, y} := by
    by_contra hnot
    exact hne ((hx.closure_eq_closure_iff_eq_or_dep hy).mpr (Or.inr hnot))
  refine ⟨hind, ?_⟩
  rw [hind.eRk_eq_encard, Set.encard_pair hxy]

private theorem closure_pair_eq_of_mem {n : ℕ} {M : Matroid (Fin n)} (hM : M.E = Set.univ)
    (hnoL : ∀ x : Fin n, ¬ M.IsLoop x) {x y a b : Fin n}
    (hxy : M.closure {x} ≠ M.closure {y}) (hab : M.closure {a} ≠ M.closure {b})
    (ha : a ∈ M.closure {x, y}) (hb : b ∈ M.closure {x, y}) :
    M.closure {a, b} = M.closure {x, y} := by
  have h1 := eRk_pair_eq_two hM hnoL hxy
  have h2 := eRk_pair_eq_two hM hnoL hab
  have hsub : ({a, b} : Set (Fin n)) ⊆ M.closure {x, y} := by
    rintro z (rfl | rfl); exact ha; exact hb
  have hbas : M.IsBasis {a, b} (M.closure {x, y}) := by
    refine h2.1.isBasis_of_eRk_ge (Set.toFinite _) hsub ?_
    rw [M.eRk_closure_eq, h1.2, h2.2]
  rw [hbas.closure_eq_closure, M.closure_closure]

private theorem mem_closure_of_parallel {n : ℕ} {M : Matroid (Fin n)} (hM : M.E = Set.univ)
    {x y : Fin n} {S : Set (Fin n)} (hpar : M.closure {x} = M.closure {y})
    (hy : y ∈ M.closure S) : x ∈ M.closure S := by
  have hx : x ∈ M.closure {y} := by
    rw [← hpar]; exact M.mem_closure_self x (hM ▸ Set.mem_univ x)
  have hsub : M.closure {y} ⊆ M.closure S := by
    rw [← M.closure_closure S]
    exact M.closure_subset_closure (Set.singleton_subset_iff.mpr hy)
  exact hsub hx

private theorem exists_matroidWLS {n : ℕ} (M : Matroid (Fin n))
    (hM : M.E = Set.univ) (hr : M.eRank = 3)
    (hnoL : ∀ x : Fin n, ¬ M.IsLoop x) (hnoC : ∀ x : Fin n, ¬ M.IsColoop x) :
    Nonempty (MatroidWLS n M) := by
  classical
  have hNL : ∀ x : Fin n, M.IsNonloop x := fun x =>
    (Matroid.not_isLoop_iff (hM ▸ Set.mem_univ x)).mp (hnoL x)
  let parClass (x : Fin n) : Finset (Fin n) := Finset.univ.filter (fun y => M.closure {y} = M.closure {x})
  let allClasses : Finset (Finset (Fin n)) := Finset.univ.image parClass
  let m := allClasses.card
  let enumC : ↥allClasses ≃ Fin m :=
    (Fintype.equivFin ↥allClasses).trans (finCongr (Fintype.card_coe allClasses))
  let cls (x : Fin n) : Fin m := enumC ⟨parClass x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let fiber (i : Fin m) : Finset (Fin n) := (enumC.symm i).1
  let w (i : Fin m) : ℕ := (fiber i).card
  have hpar_eq : ∀ x y : Fin n, parClass x = parClass y ↔ M.closure {x} = M.closure {y} := fun x y => by
    constructor
    · intro h
      have hmem : x ∈ parClass y := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      ext z; simp only [parClass, Finset.mem_filter, Finset.mem_univ, true_and, h]
  have hcls_eq : ∀ x y : Fin n, cls x = cls y ↔ M.closure {x} = M.closure {y} := fun x y => by
    constructor
    · intro h
      have h1 : parClass x = parClass y := congrArg Subtype.val (enumC.injective h)
      exact (hpar_eq x y).mp h1
    · intro h
      have h1 : parClass x = parClass y := (hpar_eq x y).mpr h
      exact congrArg enumC (Subtype.ext h1)
  have hfiber_iff : ∀ (i : Fin m) (x : Fin n), x ∈ fiber i ↔ cls x = i := fun i x => by
    constructor
    · intro hx
      have hC : fiber i ∈ allClasses := (enumC.symm i).2
      rcases Finset.mem_image.mp hC with ⟨y, -, hyEq⟩
      have hxy : M.closure {x} = M.closure {y} := by
        rw [← hyEq] at hx; exact (Finset.mem_filter.mp hx).2
      have hp : parClass x = fiber i := ((hpar_eq x y).mpr hxy).trans hyEq
      change enumC ⟨parClass x, _⟩ = i
      have hsub : (⟨parClass x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : ↥allClasses) =
          enumC.symm i := Subtype.ext hp
      rw [hsub, Equiv.apply_symm_apply]
    · intro h
      have hsub : (⟨parClass x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : ↥allClasses) =
          enumC.symm i := by rw [← h, Equiv.symm_apply_apply]
      have hp : parClass x = fiber i := congrArg Subtype.val hsub
      rw [← hp]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  have hfiber_nonempty : ∀ i : Fin m, (fiber i).Nonempty := fun i => by
    rcases Finset.mem_image.mp (enumC.symm i).2 with ⟨x, -, hxEq⟩
    have hx_mem : x ∈ parClass x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    exact ⟨x, show x ∈ (enumC.symm i).1 from hxEq ▸ hx_mem⟩
  let rep (i : Fin m) : Fin n := (hfiber_nonempty i).choose
  have hcls_rep : ∀ i : Fin m, cls (rep i) = i := fun i =>
    (hfiber_iff i (rep i)).mp (hfiber_nonempty i).choose_spec
  have hw_eq : ∀ i : Fin m, w i = (Finset.univ.filter (fun x : Fin n => cls x = i)).card := fun i => by
    change (fiber i).card = _
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfiber_iff]
  have hw_pos : ∀ i : Fin m, 1 ≤ w i := fun i => Finset.card_pos.mpr (hfiber_nonempty i)
  have hsum_w : (∑ i : Fin m, w i) = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]; exact Finset.sum_congr rfl fun i _ => hw_eq i
  -- Non-trivial rank-2 flats (lines)
  let pairLine (i j : Fin m) : Finset (Fin m) :=
    Finset.univ.filter (fun k => rep k ∈ M.closure {rep i, rep j})
  let L : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun ℓ : Finset (Fin m) => 3 ≤ ℓ.card ∧ ∃ i j : Fin m, i ≠ j ∧ ℓ = pairLine i j)
  have hpairLine_symm_eq : ∀ {i j a b : Fin m}, i ≠ j → a ≠ b →
      a ∈ pairLine i j → b ∈ pairLine i j → pairLine a b = pairLine i j := fun {i j a b} hij hab ha hb => by
    have hcl_ij : M.closure {rep i} ≠ M.closure {rep j} := fun h => hij (by
      rw [← hcls_rep i, ← hcls_rep j]; exact (hcls_eq _ _).mpr h)
    have hcl_ab : M.closure {rep a} ≠ M.closure {rep b} := fun h => hab (by
      rw [← hcls_rep a, ← hcls_rep b]; exact (hcls_eq _ _).mpr h)
    have hclEq := closure_pair_eq_of_mem hM hnoL hcl_ij hcl_ab
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    ext k; simp only [pairLine, Finset.mem_filter, Finset.mem_univ, true_and, hclEq]
  have hpairLine_mem_left : ∀ i j : Fin m, i ∈ pairLine i j := fun i j =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _)⟩
  have hpairLine_mem_right : ∀ i j : Fin m, j ∈ pairLine i j := fun i j =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _)⟩
  have hclosure_pair_cls : ∀ {x y z : Fin n},
      z ∈ M.closure {x, y} ↔ rep (cls z) ∈ M.closure {rep (cls x), rep (cls y)} := fun {x y z} => by
    have hpx : M.closure {x} = M.closure {rep (cls x)} := (hcls_eq _ _).mp (hcls_rep (cls x)).symm
    have hpy : M.closure {y} = M.closure {rep (cls y)} := (hcls_eq _ _).mp (hcls_rep (cls y)).symm
    have hpz : M.closure {z} = M.closure {rep (cls z)} := (hcls_eq _ _).mp (hcls_rep (cls z)).symm
    have hclEq : M.closure {x, y} = M.closure {rep (cls x), rep (cls y)} := by
      have h1 : M.closure ({x} ∪ {y}) = M.closure (M.closure {x} ∪ M.closure {y}) := by
        rw [Matroid.closure_union_closure_left_eq, Matroid.closure_union_closure_right_eq]
      have h2 : M.closure ({rep (cls x)} ∪ {rep (cls y)}) =
          M.closure (M.closure {rep (cls x)} ∪ M.closure {rep (cls y)}) := by
        rw [Matroid.closure_union_closure_left_eq, Matroid.closure_union_closure_right_eq]
      have hset1 : ({x, y} : Set (Fin n)) = {x} ∪ {y} := rfl
      have hset2 : ({rep (cls x), rep (cls y)} : Set (Fin n)) = {rep (cls x)} ∪ {rep (cls y)} := rfl
      rw [hset1, hset2, h1, h2, hpx, hpy]
    rw [hclEq]
    exact ⟨fun hz => mem_closure_of_parallel hM hpz.symm hz, fun hz => mem_closure_of_parallel hM hpz hz⟩
  have hpairLine_proper : ∀ {i j : Fin m}, i ≠ j → (pairLine i j).card < m := fun {i j} hij => by
    by_contra hge
    have huniv : pairLine i j = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hge)
    have hsub : M.E ⊆ M.closure {rep i, rep j} := by
      intro x _
      have hk : cls x ∈ pairLine i j := huniv ▸ Finset.mem_univ _
      have hmem : rep (cls x) ∈ M.closure {rep i, rep j} := (Finset.mem_filter.mp hk).2
      exact mem_closure_of_parallel hM ((hcls_eq _ _).mp (hcls_rep (cls x)).symm) hmem
    have hcl_ij : M.closure {rep i} ≠ M.closure {rep j} := fun h => hij (by
      rw [← hcls_rep i, ← hcls_rep j]; exact (hcls_eq _ _).mpr h)
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc (3 : ℕ∞) = M.eRank := hr.symm
        _ = M.eRk M.E := M.eRank_def
        _ ≤ M.eRk (M.closure {rep i, rep j}) := M.eRk_mono hsub
        _ = M.eRk {rep i, rep j} := M.eRk_closure_eq _
        _ = 2 := (eRk_pair_eq_two hM hnoL hcl_ij).2
    norm_num at h3
  have hm3 : 3 ≤ m := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBcard : B.encard = 3 := by rw [hB.encard_eq_eRank, hr]
    have hBfin : B.Finite := Set.toFinite B
    have hBfcard : hBfin.toFinset.card = 3 := by
      have := hBfin.encard_eq_coe_toFinset_card
      rw [hBcard] at this
      exact_mod_cast this.symm
    have hinj : Set.InjOn cls (hBfin.toFinset : Set (Fin n)) := fun a ha b hb hab => by
      by_contra hne
      have haB : a ∈ B := hBfin.mem_toFinset.mp ha
      have hbB : b ∈ B := hBfin.mem_toFinset.mp hb
      have hind : M.Indep {a, b} := hB.indep.subset (by rintro z (rfl | rfl); exact haB; exact hbB)
      have hpar : M.closure {a} = M.closure {b} := (hcls_eq a b).mp hab
      have hcl := ((hNL a).closure_eq_closure_iff_eq_or_dep (hNL b)).mp hpar
      rcases hcl with rfl | hdep
      · exact hne rfl
      · exact hdep hind
    have h3 : 3 = (hBfin.toFinset.image cls).card := by
      rw [Finset.card_image_of_injOn hinj, hBfcard]
    calc 3 = (hBfin.toFinset.image cls).card := h3
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hlineSys : IsRank3LineSys m L := {
    line_card := fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.1
    line_proper := fun ℓ hℓ => by
      rcases (Finset.mem_filter.mp hℓ).2.2 with ⟨i, j, hij, rfl⟩
      exact hpairLine_proper hij
    line_inter := fun ℓ₁ h₁ ℓ₂ h₂ hne => by
      by_contra hgt
      have h2 : 1 < (ℓ₁ ∩ ℓ₂).card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_inter.mp ha with ⟨ha₁, ha₂⟩
      rcases Finset.mem_inter.mp hb with ⟨hb₁, hb₂⟩
      rcases (Finset.mem_filter.mp h₁).2.2 with ⟨i₁, j₁, hij₁, rfl⟩
      rcases (Finset.mem_filter.mp h₂).2.2 with ⟨i₂, j₂, hij₂, rfl⟩
      exact hne ((hpairLine_symm_eq hij₁ hab ha₁ hb₁).symm.trans (hpairLine_symm_eq hij₂ hab ha₂ hb₂)) }
  have hno_coloop_3 : m = 3 → ∀ i : Fin m, 2 ≤ w i := fun hmEq i => by
    by_contra hlt
    have hw1 : w i = 1 := by have := hw_pos i; omega
    let x := rep i
    have hx_uniq : ∀ y : Fin n, cls y = i → y = x := fun y hy => by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ fiber i := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (hfiber_iff i x).mpr (hcls_rep i)
        · exact (hfiber_iff i z).mpr hy
      by_contra hyx
      have h2 : 2 ≤ (fiber i).card := by
        calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hyx)).symm
          _ ≤ (fiber i).card := Finset.card_le_card hsub
      exact absurd h2 (by omega)
    have her2 : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hmEq]
    rcases Finset.card_eq_two.mp her2 with ⟨a, b, hab, hErEq⟩
    have hsub : (Set.univ \ {x} : Set (Fin n)) ⊆ M.closure {rep a, rep b} := by
      intro y hy
      have hyne : y ≠ x := by simpa using hy
      have hclne : cls y ≠ i := fun h => hyne (hx_uniq y h)
      have hmem : cls y ∈ ({a, b} : Finset (Fin m)) := by
        rw [← hErEq]; exact Finset.mem_erase.mpr ⟨hclne, Finset.mem_univ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hya | hyb
      · exact mem_closure_of_parallel hM ((hcls_eq y (rep a)).mp (hya.trans (hcls_rep a).symm))
          (M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _))
      · exact mem_closure_of_parallel hM ((hcls_eq y (rep b)).mp (hyb.trans (hcls_rep b).symm))
          (M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _))
    have hcl_ab : M.closure {rep a} ≠ M.closure {rep b} := fun h => hab (by
      rw [← hcls_rep a, ← hcls_rep b]; exact (hcls_eq _ _).mpr h)
    have hxnc := hnoC x
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hxnc
    push Not at hxnc
    obtain ⟨B, hB, hxB⟩ := hxnc
    have hBsub : B ⊆ M.closure {rep a, rep b} :=
      fun z hz => hsub ⟨Set.mem_univ z, fun hzx => hxB (hzx ▸ hz)⟩
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc (3 : ℕ∞) = M.eRank := hr.symm
        _ = M.eRk B := by rw [hB.indep.eRk_eq_encard, hB.encard_eq_eRank]
        _ ≤ M.eRk (M.closure {rep a, rep b}) := M.eRk_mono hBsub
        _ = M.eRk {rep a, rep b} := M.eRk_closure_eq _
        _ = 2 := (eRk_pair_eq_two hM hnoL hcl_ab).2
    norm_num at h3
  have hno_coloop_erase : ∀ i : Fin m, Finset.univ.erase i ∈ L → 2 ≤ w i := fun i hEr => by
    by_contra hlt
    have hw1 : w i = 1 := by have := hw_pos i; omega
    let x := rep i
    have hx_uniq : ∀ y : Fin n, cls y = i → y = x := fun y hy => by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ fiber i := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (hfiber_iff i x).mpr (hcls_rep i)
        · exact (hfiber_iff i z).mpr hy
      by_contra hyx
      have h2 : 2 ≤ (fiber i).card := by
        calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hyx)).symm
          _ ≤ (fiber i).card := Finset.card_le_card hsub
      exact absurd h2 (by omega)
    rcases (Finset.mem_filter.mp hEr).2.2 with ⟨a, b, hab, hErEq⟩
    have hsub : (Set.univ \ {x} : Set (Fin n)) ⊆ M.closure {rep a, rep b} := by
      intro y hy
      have hyne : y ≠ x := by simpa using hy
      have hclne : cls y ≠ i := fun h => hyne (hx_uniq y h)
      have hmem : cls y ∈ pairLine a b := hErEq ▸ Finset.mem_erase.mpr ⟨hclne, Finset.mem_univ _⟩
      exact mem_closure_of_parallel hM ((hcls_eq y (rep (cls y))).mp (hcls_rep (cls y)).symm)
        (Finset.mem_filter.mp hmem).2
    have hcl_ab : M.closure {rep a} ≠ M.closure {rep b} := fun h => hab (by
      rw [← hcls_rep a, ← hcls_rep b]; exact (hcls_eq _ _).mpr h)
    have hxnc := hnoC x
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hxnc
    push Not at hxnc
    obtain ⟨B, hB, hxB⟩ := hxnc
    have hBsub : B ⊆ M.closure {rep a, rep b} :=
      fun z hz => hsub ⟨Set.mem_univ z, fun hzx => hxB (hzx ▸ hz)⟩
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc (3 : ℕ∞) = M.eRank := hr.symm
        _ = M.eRk B := by rw [hB.indep.eRk_eq_encard, hB.encard_eq_eRank]
        _ ≤ M.eRk (M.closure {rep a, rep b}) := M.eRk_mono hBsub
        _ = M.eRk {rep a, rep b} := M.eRk_closure_eq _
        _ = 2 := (eRk_pair_eq_two hM hnoL hcl_ab).2
    norm_num at h3
  have hwls : IsColooplessWLS n m w L := ⟨hm3, hw_pos, hsum_w, hlineSys, hno_coloop_3, hno_coloop_erase⟩
  -- Basis characterization
  have hisBase : ∀ B : Set (Fin n), M.IsBase B ↔
      ∃ x y z : Fin n, B = {x, y, z} ∧ cls x ≠ cls y ∧ cls x ≠ cls z ∧ cls y ≠ cls z ∧
        ∀ ℓ ∈ L, ¬ (cls x ∈ ℓ ∧ cls y ∈ ℓ ∧ cls z ∈ ℓ) := fun B => by
    constructor
    · intro hB
      have hBfin : B.Finite := Set.toFinite B
      have hBcard : hBfin.toFinset.card = 3 := by
        have h1 := hB.encard_eq_eRank
        rw [hr, hBfin.encard_eq_coe_toFinset_card] at h1
        exact_mod_cast h1
      rcases Finset.card_eq_three.mp hBcard with ⟨x, y, z, hxy, hxz, hyz, hEq⟩
      have hBeq : B = {x, y, z} := by
        ext u; rw [← hBfin.mem_toFinset, hEq]; simp
      have hne_cls : ∀ {u v : Fin n}, u ∈ B → v ∈ B → u ≠ v → cls u ≠ cls v := fun {u v} hu hv huv hcl => by
        have hind : M.Indep {u, v} := hB.indep.subset (by rintro t (rfl | rfl); exact hu; exact hv)
        have hcl' := ((hNL u).closure_eq_closure_iff_eq_or_dep (hNL v)).mp ((hcls_eq u v).mp hcl)
        rcases hcl' with rfl | hdep
        · exact huv rfl
        · exact hdep hind
      refine ⟨x, y, z, hBeq,
        hne_cls (by rw [hBeq]; simp) (by rw [hBeq]; simp) hxy,
        hne_cls (by rw [hBeq]; simp) (by rw [hBeq]; simp) hxz,
        hne_cls (by rw [hBeq]; simp) (by rw [hBeq]; simp) hyz, ?_⟩
      rintro ℓ hℓ ⟨hxℓ, hyℓ, hzℓ⟩
      rcases (Finset.mem_filter.mp hℓ).2.2 with ⟨a, b, hab, rfl⟩
      have hsub : B ⊆ M.closure {rep a, rep b} := by
        rw [hBeq]; rintro u (hu | hu | hu)
        · rw [hu]; exact mem_closure_of_parallel hM ((hcls_eq _ _).mp (hcls_rep (cls x)).symm) (Finset.mem_filter.mp hxℓ).2
        · rw [hu]; exact mem_closure_of_parallel hM ((hcls_eq _ _).mp (hcls_rep (cls y)).symm) (Finset.mem_filter.mp hyℓ).2
        · rw [hu]; exact mem_closure_of_parallel hM ((hcls_eq _ _).mp (hcls_rep (cls z)).symm) (Finset.mem_filter.mp hzℓ).2
      have hcl_ab : M.closure {rep a} ≠ M.closure {rep b} := fun h => hab (by
        rw [← hcls_rep a, ← hcls_rep b]; exact (hcls_eq _ _).mpr h)
      have h3 : (3 : ℕ∞) ≤ 2 := by
        calc (3 : ℕ∞) = M.eRank := hr.symm
          _ = M.eRk B := by rw [hB.indep.eRk_eq_encard, hB.encard_eq_eRank]
          _ ≤ M.eRk (M.closure {rep a, rep b}) := M.eRk_mono hsub
          _ = M.eRk {rep a, rep b} := M.eRk_closure_eq _
          _ = 2 := (eRk_pair_eq_two hM hnoL hcl_ab).2
      norm_num at h3
    · rintro ⟨x, y, z, rfl, hxy, hxz, hyz, hnoL3⟩
      have hxyE : x ≠ y := fun h => hxy (congrArg cls h)
      have hxzE : x ≠ z := fun h => hxz (congrArg cls h)
      have hyzE : y ≠ z := fun h => hyz (congrArg cls h)
      have hcl_xy : M.closure {x} ≠ M.closure {y} := fun h => hxy ((hcls_eq x y).mpr h)
      have hind2 : M.Indep {x, y} := (eRk_pair_eq_two hM hnoL hcl_xy).1
      have hznot : z ∉ M.closure {x, y} := by
        intro hz
        have hmem : rep (cls z) ∈ M.closure {rep (cls x), rep (cls y)} := hclosure_pair_cls.mp hz
        let ℓ := pairLine (cls x) (cls y)
        have hxℓ : cls x ∈ ℓ := hpairLine_mem_left _ _
        have hyℓ : cls y ∈ ℓ := hpairLine_mem_right _ _
        have hzℓ : cls z ∈ ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        have hcard3 : 3 ≤ ℓ.card := by
          have hsub : ({cls x, cls y, cls z} : Finset (Fin m)) ⊆ ℓ := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl; exact hxℓ; exact hyℓ; exact hzℓ
          calc 3 = ({cls x, cls y, cls z} : Finset (Fin m)).card := by
                rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
                  Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
            _ ≤ ℓ.card := Finset.card_le_card hsub
        have hℓL : ℓ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard3, cls x, cls y, hxy, rfl⟩
        exact hnoL3 ℓ hℓL ⟨hxℓ, hyℓ, hzℓ⟩
      have hind3 : M.Indep {x, y, z} := by
        have hset : ({x, y, z} : Set (Fin n)) = insert z {x, y} := by ext t; simp; tauto
        rw [hset]
        exact hind2.insert_indep_iff_of_notMem (by simp [hxzE.symm, hyzE.symm]) |>.mpr
          ⟨hM ▸ Set.mem_univ z, hznot⟩
      apply hind3.isBase_of_eRk_ge (Set.toFinite _)
      rw [hind3.eRk_eq_encard, hr]
      have hcard : ({x, y, z} : Set (Fin n)).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [hxyE, hxzE]), Set.encard_pair hyzE]
        norm_num
      rw [hcard]
  -- Contraction deck signature bridge
  have hsig : ∀ e : Fin n, rank2Sig (M ／ {e}) = wlsPointCard m w L (cls e) := fun e => by
    unfold rank2Sig wlsPointCard
    dsimp only
    have hloops_eq : (M ／ {e}).loops = ((fiber (cls e)).erase e : Set (Fin n)) := by
      rw [Matroid.contract_loops_eq]
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase, hfiber_iff]
      constructor
      · rintro ⟨hycl, hyne⟩
        have hEq : M.closure {y} = M.closure {e} := (hNL y).closure_eq_of_mem_closure hycl
        exact ⟨hyne, (hcls_eq y e).mpr hEq⟩
      · rintro ⟨hyne, hclsEq⟩
        have hEq : M.closure {y} = M.closure {e} := (hcls_eq y e).mp hclsEq
        exact ⟨hEq ▸ M.mem_closure_self y (hM ▸ Set.mem_univ y), hyne⟩
    have hloops_card : (M ／ {e}).loops.encard.toNat = w (cls e) - 1 := by
      rw [hloops_eq, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast,
        Finset.card_erase_of_mem ((hfiber_iff _ e).mpr rfl)]
    refine Prod.ext hloops_card ?_
    let nl : Finset (Fin n) := Finset.univ.filter (fun x => x ∈ (M ／ {e}).E ∧ (M ／ {e}).IsNonloop x)
    let clsC : Finset (Finset (Fin n)) :=
      nl.image (fun x => nl.filter (fun y => (M ／ {e}).closure {y} = (M ／ {e}).closure {x}))
    have hnl_iff : ∀ x : Fin n, x ∈ nl ↔ cls x ≠ cls e := fun x => by
      simp only [nl, Finset.mem_filter, Finset.mem_univ, true_and, Matroid.contract_ground,
        hM, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hne, hnlx⟩ hcl
        have hmem : x ∈ (M ／ {e}).loops := by
          rw [hloops_eq]; exact Finset.mem_erase.mpr ⟨hne, (hfiber_iff _ x).mpr hcl⟩
        exact hnlx.not_isLoop hmem
      · intro hcl
        have hne : x ≠ e := fun h => hcl (congrArg cls h)
        refine ⟨hne, (Matroid.not_isLoop_iff ?_).mp ?_⟩
        · rw [Matroid.contract_ground, hM]; exact ⟨Set.mem_univ _, hne⟩
        · intro hL
          have hL' : x ∈ (M ／ {e}).loops := hL
          rw [hloops_eq] at hL'
          exact hcl ((hfiber_iff _ x).mp (Finset.mem_erase.mp hL').2)
    have hparC_iff : ∀ {x y : Fin n}, cls x ≠ cls e → cls y ≠ cls e →
        ((M ／ {e}).closure {y} = (M ／ {e}).closure {x} ↔ cls y ∈ pairLine (cls e) (cls x)) :=
      fun {x y} hx hy => by
      rw [Matroid.contract_closure_eq, Matroid.contract_closure_eq]
      have hset : ∀ z : Fin n, ({z} ∪ {e} : Set (Fin n)) = {z, e} := fun _ => rfl
      rw [hset y, hset x]
      have he_y : e ∈ M.closure {y, e} :=
        M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _)
      have he_x : e ∈ M.closure {x, e} :=
        M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _)
      have hsdiff : (M.closure {y, e} \ {e} = M.closure {x, e} \ {e}) ↔ M.closure {y, e} = M.closure {x, e} := by
        constructor
        · intro h; ext t; by_cases ht : t = e
          · subst ht; exact ⟨fun _ => he_x, fun _ => he_y⟩
          · have := Set.ext_iff.mp h t; simp [ht] at this; exact this
        · intro h; rw [h]
      rw [hsdiff]
      have hswap : ∀ z : Fin n, ({z, e} : Set (Fin n)) = {e, z} := fun _ => Set.pair_comm _ _
      rw [hswap y, hswap x]
      have hcl_ex : M.closure {e} ≠ M.closure {x} := fun h => hx ((hcls_eq x e).mpr h.symm)
      have hcl_ey : M.closure {e} ≠ M.closure {y} := fun h => hy ((hcls_eq y e).mpr h.symm)
      constructor
      · intro hEq
        have hyIn : y ∈ M.closure {e, x} :=
          hEq ▸ M.mem_closure_of_mem (by simp) (by rw [hM]; exact Set.subset_univ _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosure_pair_cls.mp hyIn⟩
      · intro hyP
        have hyIn : y ∈ M.closure {e, x} := hclosure_pair_cls.mpr (Finset.mem_filter.mp hyP).2
        exact closure_pair_eq_of_mem hM hnoL hcl_ex hcl_ey (hswap x ▸ he_x) hyIn
    -- Map each incident line ℓ to the union of fibers over ℓ.erase (cls e),
    -- and each isolated point k to fiber k
    let incLines := L.filter (fun ℓ => cls e ∈ ℓ)
    let isoPts := Finset.univ.filter (fun k : Fin m => k ≠ cls e ∧ ∀ ℓ ∈ L, cls e ∈ ℓ → k ∉ ℓ)
    let mapLine (ℓ : Finset (Fin m)) : Finset (Fin n) :=
      Finset.univ.filter (fun y : Fin n => cls y ∈ ℓ.erase (cls e))
    let mapIso (k : Fin m) : Finset (Fin n) := fiber k
    have hmapLine_card : ∀ ℓ : Finset (Fin m), (mapLine ℓ).card = ∑ j ∈ ℓ.erase (cls e), w j := fun ℓ => by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := cls) (s := mapLine ℓ) (t := ℓ.erase (cls e))
        (fun x hx => (Finset.mem_filter.mp hx).2)
      rw [h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hw_eq j]; congr 1; ext x
      simp only [mapLine, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
    have hmapLine_img : ∀ ℓ ∈ incLines, (mapLine ℓ).image cls = ℓ.erase (cls e) := fun ℓ _ => by
      ext k; simp only [Finset.mem_image, mapLine, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hx, fun hk => ⟨rep k, by rw [hcls_rep]; exact hk, hcls_rep k⟩⟩
    have hmapIso_img : ∀ k ∈ isoPts, (mapIso k).image cls = {k} := fun k _ => by
      ext j; simp only [Finset.mem_image, mapIso, hfiber_iff, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hx, fun h => by subst h; exact ⟨rep j, hcls_rep j, hcls_rep j⟩⟩
    have hclsC_eq : clsC = incLines.image mapLine ∪ isoPts.image mapIso := by
      ext C
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hC
        rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
        have hxe : cls x ≠ cls e := (hnl_iff x).mp hx
        let ℓ := pairLine (cls e) (cls x)
        have hC_char : nl.filter (fun y => (M ／ {e}).closure {y} = (M ／ {e}).closure {x}) =
            Finset.univ.filter (fun y : Fin n => cls y ∈ ℓ.erase (cls e)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnl_iff, Finset.mem_erase]
          constructor
          · rintro ⟨hye, hpar⟩
            exact ⟨hye, (hparC_iff hxe hye).mp hpar⟩
          · rintro ⟨hye, hmem⟩
            exact ⟨hye, (hparC_iff hxe hye).mpr hmem⟩
        rw [hC_char]
        by_cases h3 : 3 ≤ ℓ.card
        · left
          refine ⟨ℓ, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, cls e, cls x, hxe.symm, rfl⟩,
             hpairLine_mem_left _ _⟩, rfl⟩
        · right
          have hℓ2 : ℓ = {cls e, cls x} := by
            have hsub : ({cls e, cls x} : Finset (Fin m)) ⊆ ℓ := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl; exact hpairLine_mem_left _ _; exact hpairLine_mem_right _ _
            have h2 : ({cls e, cls x} : Finset (Fin m)).card = 2 := Finset.card_pair hxe.symm
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          refine ⟨cls x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe, ?_⟩, ?_⟩
          · intro ℓ' hℓ' heℓ' hxℓ'
            rcases (Finset.mem_filter.mp hℓ').2.2 with ⟨a, b, hab, rfl⟩
            have hEq := hpairLine_symm_eq hab hxe.symm heℓ' hxℓ'
            have h3' := (Finset.mem_filter.mp hℓ').2.1
            rw [← hEq] at h3'; exact h3 h3'
          · ext y; simp only [mapIso, hfiber_iff, Finset.mem_filter, Finset.mem_univ, true_and,
              hℓ2, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => ⟨h ▸ hxe, Or.inr h⟩, fun ⟨hne, h⟩ => h.resolve_left hne⟩
      · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨k, hk, rfl⟩)
        · rcases Finset.mem_filter.mp hℓ with ⟨hℓL, heℓ⟩
          have h3 := (Finset.mem_filter.mp hℓL).2.1
          rcases (Finset.mem_filter.mp hℓL).2.2 with ⟨a, b, hab, hℓEq⟩
          have hpos : 0 < (ℓ.erase (cls e)).card := by rw [Finset.card_erase_of_mem heℓ]; omega
          rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
          rcases Finset.mem_erase.mp hk with ⟨hke, hkℓ⟩
          have hℓ_pair : pairLine (cls e) k = ℓ := by
            rw [hℓEq]; exact hpairLine_symm_eq hab hke.symm (hℓEq ▸ heℓ) (hℓEq ▸ hkℓ)
          refine Finset.mem_image.mpr ⟨rep k, (hnl_iff _).mpr (by rw [hcls_rep]; exact hke), ?_⟩
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapLine, hnl_iff, Finset.mem_erase]
          constructor
          · rintro ⟨hye, hpar⟩
            have := (hparC_iff (by rw [hcls_rep]; exact hke) hye).mp hpar
            rw [hcls_rep, hℓ_pair] at this; exact ⟨hye, this⟩
          · rintro ⟨hye, hyℓ⟩
            refine ⟨hye, (hparC_iff (by rw [hcls_rep]; exact hke) hye).mpr ?_⟩
            rw [hcls_rep, hℓ_pair]; exact hyℓ
        · rcases (Finset.mem_filter.mp hk).2 with ⟨hke, hnoℓ⟩
          refine Finset.mem_image.mpr ⟨rep k, (hnl_iff _).mpr (by rw [hcls_rep]; exact hke), ?_⟩
          have hpair_eq : pairLine (cls e) k = {cls e, k} := by
            have hsub : ({cls e, k} : Finset (Fin m)) ⊆ pairLine (cls e) k := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl; exact hpairLine_mem_left _ _; exact hpairLine_mem_right _ _
            have hlt3 : (pairLine (cls e) k).card < 3 := by
              by_contra hge
              have hmemL : pairLine (cls e) k ∈ L :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, cls e, k, hke.symm, rfl⟩
              exact hnoℓ _ hmemL (hpairLine_mem_left _ _) (hpairLine_mem_right _ _)
            have h2 : ({cls e, k} : Finset (Fin m)).card = 2 := Finset.card_pair hke.symm
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          ext y; simp only [Finset.mem_filter, mapIso, hfiber_iff, hnl_iff]
          constructor
          · rintro ⟨hye, hpar⟩
            have hm := (hparC_iff (by rw [hcls_rep]; exact hke) hye).mp hpar
            rw [hcls_rep, hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.resolve_left hye
          · intro hyk
            refine ⟨hyk ▸ hke, (hparC_iff (by rw [hcls_rep]; exact hke) (hyk ▸ hke)).mpr ?_⟩
            rw [hcls_rep, hpair_eq, hyk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    have hdisj : Disjoint (incLines.image mapLine) (isoPts.image mapIso) :=
      Finset.disjoint_left.mpr fun C h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨ℓ, hℓ, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, hk, hEq⟩
        have himg := congrArg (Finset.image cls) hEq
        rw [hmapLine_img ℓ hℓ, hmapIso_img k hk] at himg
        have hc := congrArg Finset.card himg
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.1
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).2, Finset.card_singleton] at hc
        omega
    have hinjLine : Set.InjOn mapLine (incLines : Set (Finset (Fin m))) := fun ℓ₁ h₁ ℓ₂ h₂ hEq => by
      have himg := congrArg (Finset.image cls) hEq
      rw [hmapLine_img ℓ₁ h₁, hmapLine_img ℓ₂ h₂] at himg
      have h1e := (Finset.mem_filter.mp h₁).2
      have h2e := (Finset.mem_filter.mp h₂).2
      rw [← Finset.insert_erase h1e, ← Finset.insert_erase h2e, himg]
    have hinjIso : Set.InjOn mapIso (isoPts : Set (Fin m)) := fun k₁ h₁ k₂ h₂ hEq => by
      have himg := congrArg (Finset.image cls) hEq
      rw [hmapIso_img k₁ h₁, hmapIso_img k₂ h₂] at himg
      exact Finset.singleton_injective himg
    have hunionVal : (incLines.image mapLine ∪ isoPts.image mapIso).val =
        (incLines.image mapLine).val + (isoPts.image mapIso).val := by
      ext C
      rw [Multiset.count_add]
      by_cases h1 : C ∈ incLines.image mapLine <;> by_cases h2 : C ∈ isoPts.image mapIso
      · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_union_left _ h1),
          Multiset.count_eq_one_of_mem (Finset.nodup _) h1,
          Multiset.count_eq_zero.mpr (show C ∉ (isoPts.image mapIso).val from h2)]
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_union_right _ h2),
          Multiset.count_eq_zero.mpr (show C ∉ (incLines.image mapLine).val from h1),
          Multiset.count_eq_one_of_mem (Finset.nodup _) h2]
      · rw [Multiset.count_eq_zero.mpr (show C ∉ (incLines.image mapLine ∪ isoPts.image mapIso).val by
              rw [Finset.mem_val, Finset.mem_union]; tauto),
          Multiset.count_eq_zero.mpr (show C ∉ (incLines.image mapLine).val from h1),
          Multiset.count_eq_zero.mpr (show C ∉ (isoPts.image mapIso).val from h2)]
    have hmain : clsC.val.map Finset.card =
        incLines.val.map (fun ℓ => ∑ j ∈ ℓ.erase (cls e), w j) + isoPts.val.map w := by
      rw [hclsC_eq, hunionVal, Multiset.map_add,
        Finset.image_val_of_injOn hinjLine, Finset.image_val_of_injOn hinjIso,
        Multiset.map_map, Multiset.map_map]
      exact congrArg (· + isoPts.val.map w) (Multiset.map_congr rfl fun ℓ _ => hmapLine_card ℓ)
    dsimp only
    refine Eq.trans (congrArg (fun S : Finset (Finset (Fin n)) => S.val.map Finset.card) ?_)
      (hmain.trans (congrArg₂ (· + ·)
        (congrArg (fun S : Finset (Finset (Fin m)) => S.val.map (fun ℓ => ∑ j ∈ ℓ.erase (cls e), w j)) ?_)
        (congrArg (fun S : Finset (Fin m) => S.val.map w) ?_)))
    · ext C
      simp only [clsC, nl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, by ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, by ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
    · ext ℓ; simp only [incLines, Finset.mem_filter]
    · ext k; simp only [isoPts, Finset.mem_filter]
  exact ⟨⟨m, cls, w, L, hwls, hw_eq, hcls_eq, hisBase, hsig⟩⟩

private theorem MatroidWLS.cdeckMultiset_eq {n : ℕ} {M : Matroid (Fin n)} (D : MatroidWLS n M) :
    wlsCDeckMultiset D.m D.w D.L = (Finset.univ : Finset (Fin n)).val.map (fun e => rank2Sig (M ／ {e})) := by
  classical
  have huniv_bind : (Finset.univ : Finset (Fin n)).val =
      (Finset.univ : Finset (Fin D.m)).val.bind
        (fun i => (Finset.univ.filter (fun e : Fin n => D.cls e = i)).val) := by
    ext e
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ e), Multiset.count_bind]
    have hsum : (((Finset.univ : Finset (Fin D.m)).val.map
        (fun i => Multiset.count e (Finset.univ.filter (fun x : Fin n => D.cls x = i)).val)).sum) =
        ∑ i : Fin D.m, (if D.cls e = i then 1 else 0) := by
      change ∑ i : Fin D.m, Multiset.count e (Finset.univ.filter (fun x : Fin n => D.cls x = i)).val = _
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.cls e = i
      · simp only [hi, ↓reduceIte]
        exact Multiset.count_eq_one_of_mem (Finset.nodup _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hi⟩)
      · simp only [hi, ↓reduceIte]
        exact Multiset.count_eq_zero.mpr (fun hm => hi (Finset.mem_filter.mp (Finset.mem_val.mp hm)).2)
    rw [hsum, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [huniv_bind, Multiset.map_bind]
  unfold wlsCDeckMultiset
  refine Multiset.bind_congr fun i _ => ?_
  have hmap : ((Finset.univ.filter (fun e : Fin n => D.cls e = i)).val.map (fun e => rank2Sig (M ／ {e}))) =
      ((Finset.univ.filter (fun e : Fin n => D.cls e = i)).val.map
        (fun _ => wlsPointCard D.m D.w D.L i)) := by
    refine Multiset.map_congr rfl fun e he => ?_
    have hcl : D.cls e = i := (Finset.mem_filter.mp (Finset.mem_val.mp he)).2
    rw [D.rank2Sig_contract e, hcl]
  rw [hmap, Multiset.map_const', ← Finset.card_def, ← D.w_eq_card i]

private theorem MatroidWLS.iso_of_wlsIso {n : ℕ} {M N : Matroid (Fin n)}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ)
    (D₁ : MatroidWLS n M) (D₂ : MatroidWLS n N)
    (hiso : WLSIsomorphic D₁.w D₁.L D₂.w D₂.L) : Nonempty (M ≃i N) := by
  classical
  rcases hiso with ⟨e, hw, hL⟩
  let fib₁ (i : Fin D₁.m) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => D₁.cls x = i)
  let fib₂ (j : Fin D₂.m) : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => D₂.cls y = j)
  let fFib (i : Fin D₁.m) : ↥(fib₁ i) ≃ ↥(fib₂ (e i)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, ← D₁.w_eq_card i, ← D₂.w_eq_card (e i), hw i])
  let toN (x : Fin n) : Fin n :=
    (fFib (D₁.cls x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩).1
  let toM (y : Fin n) : Fin n :=
    ((fFib (e.symm (D₂.cls y))).symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp⟩⟩).1
  have hcls_toN : ∀ x : Fin n, D₂.cls (toN x) = e (D₁.cls x) := fun x =>
    (Finset.mem_filter.mp (fFib (D₁.cls x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩).2).2
  have hcls_toM : ∀ y : Fin n, D₁.cls (toM y) = e.symm (D₂.cls y) := fun y =>
    (Finset.mem_filter.mp ((fFib (e.symm (D₂.cls y))).symm
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp⟩⟩).2).2
  let f : Fin n ≃ Fin n := {
    toFun := toN
    invFun := toM
    left_inv := fun x => by
      have hi : e.symm (D₂.cls (toN x)) = D₁.cls x := by rw [hcls_toN, Equiv.symm_apply_apply]
      have hcast : ∀ (i₁ i₂ : Fin D₁.m) (h : i₁ = i₂) (hy : toN x ∈ fib₂ (e i₁)),
          ((fFib i₁).symm ⟨toN x, hy⟩).1 = ((fFib i₂).symm ⟨toN x, h ▸ hy⟩).1 := by
        intro i₁ i₂ h _; subst h; rfl
      change ((fFib (e.symm (D₂.cls (toN x)))).symm ⟨toN x, _⟩).1 = x
      rw [hcast _ (D₁.cls x) hi _]
      have hsub : (⟨toN x, _⟩ : ↥(fib₂ (e (D₁.cls x)))) =
          fFib (D₁.cls x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    right_inv := fun y => by
      have hi : D₁.cls (toM y) = e.symm (D₂.cls y) := hcls_toM y
      have hcast : ∀ (i₁ i₂ : Fin D₁.m) (h : i₁ = i₂) (hx : toM y ∈ fib₁ i₁),
          (fFib i₁ ⟨toM y, hx⟩).1 = (fFib i₂ ⟨toM y, h ▸ hx⟩).1 := by
        intro i₁ i₂ h _; subst h; rfl
      change (fFib (D₁.cls (toM y)) ⟨toM y, _⟩).1 = y
      rw [hcast _ (e.symm (D₂.cls y)) hi _]
      have hsub : (⟨toM y, _⟩ : ↥(fib₁ (e.symm (D₂.cls y)))) =
          (fFib (e.symm (D₂.cls y))).symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp⟩⟩ :=
        Subtype.ext rfl
      rw [hsub, (fFib (e.symm (D₂.cls y))).apply_symm_apply] }
  let eG : M.E ≃ N.E := {
    toFun := fun x => ⟨f x.1, hN ▸ Set.mem_univ _⟩
    invFun := fun y => ⟨f.symm y.1, hM ▸ Set.mem_univ _⟩
    left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1)
  }
  refine ⟨MatroidIso.ofIsBase eG fun B => ?_⟩
  have himg : ((↑) '' (eG '' B) : Set (Fin n)) = f '' ((↑) '' B) := by
    ext y; simp only [Set.mem_image, eG, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨f x.1, hN ▸ Set.mem_univ _⟩, ⟨x, hx, rfl⟩, rfl⟩
  rw [himg, D₁.isBase_iff, D₂.isBase_iff]
  have hcls_f : ∀ x : Fin n, D₂.cls (f x) = e (D₁.cls x) := hcls_toN
  have hcls_fsymm : ∀ y : Fin n, D₁.cls (f.symm y) = e.symm (D₂.cls y) := hcls_toM
  constructor
  · rintro ⟨x, y, z, hBeq, hxy, hxz, hyz, hno3⟩
    refine ⟨f x, f y, f z, by rw [hBeq]; ext t; simp,
      by rw [hcls_f, hcls_f]; exact fun h => hxy (e.injective h),
      by rw [hcls_f, hcls_f]; exact fun h => hxz (e.injective h),
      by rw [hcls_f, hcls_f]; exact fun h => hyz (e.injective h), ?_⟩
    rintro ℓ₂ hℓ₂ ⟨hx2, hy2, hz2⟩
    rw [← hL, Finset.mem_image] at hℓ₂
    rcases hℓ₂ with ⟨ℓ₁, hℓ₁, rfl⟩
    rw [hcls_f] at hx2 hy2 hz2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, haEq⟩
    rcases Finset.mem_image.mp hy2 with ⟨b, hb, hbEq⟩
    rcases Finset.mem_image.mp hz2 with ⟨c, hc, hcEq⟩
    exact hno3 ℓ₁ hℓ₁ ⟨e.injective haEq ▸ ha, e.injective hbEq ▸ hb, e.injective hcEq ▸ hc⟩
  · rintro ⟨x', y', z', hBeq, hxy, hxz, hyz, hno3⟩
    refine ⟨f.symm x', f.symm y', f.symm z', ?_,
      by rw [hcls_fsymm, hcls_fsymm]; exact fun h => hxy (e.symm.injective h),
      by rw [hcls_fsymm, hcls_fsymm]; exact fun h => hxz (e.symm.injective h),
      by rw [hcls_fsymm, hcls_fsymm]; exact fun h => hyz (e.symm.injective h), ?_⟩
    · ext t
      have h1 : f t ∈ f '' ((↑) '' B : Set (Fin n)) ↔ t ∈ ((↑) '' B : Set (Fin n)) :=
        ⟨fun ⟨u, hu, hEq⟩ => f.injective hEq ▸ hu, fun ht => ⟨t, ht, rfl⟩⟩
      rw [← h1, hBeq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h)
        · left; exact f.injective (h.trans (f.apply_symm_apply x').symm)
        · right; left; exact f.injective (h.trans (f.apply_symm_apply y').symm)
        · right; right; exact f.injective (h.trans (f.apply_symm_apply z').symm)
      · rintro (rfl | rfl | rfl)
        · left; exact f.apply_symm_apply x'
        · right; left; exact f.apply_symm_apply y'
        · right; right; exact f.apply_symm_apply z'
    · rintro ℓ₁ hℓ₁ ⟨hx1, hy1, hz1⟩
      have hℓ₂ : ℓ₁.image e ∈ D₂.L := hL ▸ Finset.mem_image_of_mem _ hℓ₁
      rw [hcls_fsymm] at hx1 hy1 hz1
      exact hno3 (ℓ₁.image e) hℓ₂
        ⟨by rw [← Equiv.apply_symm_apply e (D₂.cls x')]; exact Finset.mem_image_of_mem _ hx1,
         by rw [← Equiv.apply_symm_apply e (D₂.cls y')]; exact Finset.mem_image_of_mem _ hy1,
         by rw [← Equiv.apply_symm_apply e (D₂.cls z')]; exact Finset.mem_image_of_mem _ hz1⟩

/-! ### Section 3: All-Rank Minor-Reconstructibility for `2 ≤ n ≤ 7` & Exact Minimality `n = 8` -/

private theorem alignedDeck_cdeckMultiset_eq {n : ℕ} {M N : Matroid (Fin n)}
    {s : Fin n ≃ Fin n} (hdeck : HasAlignedDeck M N s)
    (D₁ : MatroidWLS n M) (D₂ : MatroidWLS n N) :
    wlsCDeckMultiset D₁.m D₁.w D₁.L = wlsCDeckMultiset D₂.m D₂.w D₂.L := by
  rw [D₁.cdeckMultiset_eq, D₂.cdeckMultiset_eq]
  have huniv : (Finset.univ : Finset (Fin n)) = (Finset.univ : Finset (Fin n)).image s := by
    ext y; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    exact ⟨s.symm y, s.apply_symm_apply y⟩
  conv_rhs => rw [huniv, Finset.image_val_of_injOn (fun a _ b _ h => s.injective h), Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  exact (hdeck e).2.some.rank2Sig_eq

private theorem minor_reconstructible_rank3_n6 (M N : Matroid (Fin 6))
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hrM : M.eRank = 3) (hrN : N.eRank = 3)
    (hnoLM : ∀ x, ¬ M.IsLoop x) (hnoLN : ∀ x, ¬ N.IsLoop x)
    (hnoCM : ∀ x, ¬ M.IsColoop x) (hnoCN : ∀ x, ¬ N.IsColoop x)
    (s : Fin 6 ≃ Fin 6) (hdeck : HasAlignedDeck M N s) : Nonempty (M ≃i N) := by
  obtain ⟨D₁⟩ := exists_matroidWLS M hM hrM hnoLM hnoCM
  obtain ⟨D₂⟩ := exists_matroidWLS N hN hrN hnoLN hnoCN
  have hcd := alignedDeck_cdeckMultiset_eq hdeck D₁ D₂
  exact D₁.iso_of_wlsIso hM hN D₂ (wls_cdeck_determines_iso_6 D₁.hwls D₂.hwls hcd)

private theorem minor_reconstructible_rank3_n7 (M N : Matroid (Fin 7))
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hrM : M.eRank = 3) (hrN : N.eRank = 3)
    (hnoLM : ∀ x, ¬ M.IsLoop x) (hnoLN : ∀ x, ¬ N.IsLoop x)
    (hnoCM : ∀ x, ¬ M.IsColoop x) (hnoCN : ∀ x, ¬ N.IsColoop x)
    (s : Fin 7 ≃ Fin 7) (hdeck : HasAlignedDeck M N s) : Nonempty (M ≃i N) := by
  obtain ⟨D₁⟩ := exists_matroidWLS M hM hrM hnoLM hnoCM
  obtain ⟨D₂⟩ := exists_matroidWLS N hN hrN hnoLN hnoCN
  have hcd := alignedDeck_cdeckMultiset_eq hdeck D₁ D₂
  exact D₁.iso_of_wlsIso hM hN D₂ (wls_cdeck_determines_iso_7 D₁.hwls D₂.hwls hcd)

/-- Every finite matroid on `2 ≤ n ≤ 7` elements (of arbitrary rank `0 ≤ r ≤ n`) is
minor-reconstructible from its aligned single-element deletion and contraction deck. -/
theorem all_matroids_le_7_minor_reconstructible (n : ℕ) (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (M N : Matroid (Fin n)) (hM : M.E = Set.univ) (hN : N.E = Set.univ)
    (s : Fin n ≃ Fin n) (hdeck : HasAlignedDeck M N s) :
    Nonempty (MatroidIso M N) := by
  have hcard2 : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  have hrEq : M.eRank = N.eRank := hdeck.eRank_eq hM hN hcard2
  have hMfin : M.eRank = (M.eRank.toNat : ℕ∞) := eRank_eq_coe_toNat M
  have hDfin : M✶.eRank = (M✶.eRank.toNat : ℕ∞) := eRank_eq_coe_toNat M✶
  have hsum : M.eRank.toNat + M✶.eRank.toNat = n := by
    have h1 := M.eRank_add_eRank_dual
    rw [hM, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, hMfin, hDfin] at h1
    exact_mod_cast h1
  by_cases hr2 : M.eRank.toNat ≤ 2
  · exact minor_reconstructible_of_eRank_le_two hM hN hcard2 (by rw [hMfin]; exact_mod_cast hr2) hdeck
  · by_cases hcr2 : M✶.eRank.toNat ≤ 2
    · exact minor_reconstructible_of_corank_le_two hM hN hcard2 (by rw [hDfin]; exact_mod_cast hcr2) hdeck
    · by_cases hL : ∃ x : Fin n, M.IsLoop x
      · exact minor_reconstructible_of_exists_isLoop hM hN hcard2 hdeck hL
      · by_cases hC : ∃ x : Fin n, M.IsColoop x
        · exact minor_reconstructible_of_exists_isColoop hM hN hcard2 hdeck hC
        · have hnoLM : ∀ x, ¬ M.IsLoop x := fun x hx => hL ⟨x, hx⟩
          have hnoCM : ∀ x, ¬ M.IsColoop x := fun x hx => hC ⟨x, hx⟩
          have hnoLN : ∀ y, ¬ N.IsLoop y := fun y hy =>
            hnoLM (s.symm y) ((hdeck.isLoop_iff hM hN hcard2 (s.symm y)).mpr (by simpa using hy))
          have hnoCN : ∀ y, ¬ N.IsColoop y := fun y hy =>
            hnoCM (s.symm y) ((hdeck.isColoop_iff hM hN hcard2 (s.symm y)).mpr (by simpa using hy))
          have hn67 : n = 6 ∨ n = 7 := by omega
          rcases hn67 with rfl | rfl
          · have hr3 : M.eRank = 3 := by
              have : M.eRank.toNat = 3 := by omega
              rw [hMfin, this]; rfl
            exact minor_reconstructible_rank3_n6 M N hM hN hr3 (hrEq ▸ hr3)
              hnoLM hnoLN hnoCM hnoCN s hdeck
          · have hr34 : M.eRank.toNat = 3 ∨ M.eRank.toNat = 4 := by omega
            rcases hr34 with hr3 | hr4
            · have hM3 : M.eRank = 3 := by rw [hMfin, hr3]; rfl
              exact minor_reconstructible_rank3_n7 M N hM hN hM3 (hrEq ▸ hM3)
                hnoLM hnoLN hnoCM hnoCN s hdeck
            · have hD3 : M✶.eRank = 3 := by
                have : M✶.eRank.toNat = 3 := by omega
                rw [hDfin, this]; rfl
              have hND3 : N✶.eRank = 3 := by
                have h1 := N.eRank_add_eRank_dual
                have hNfin := eRank_eq_coe_toNat N
                have hNDfin := eRank_eq_coe_toNat N✶
                rw [hN, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
                  ← hrEq, hMfin, hr4, hNDfin] at h1
                have hnat : 4 + N✶.eRank.toNat = 7 := by exact_mod_cast h1
                rw [hNDfin, show N✶.eRank.toNat = 3 by omega]; rfl
              have hnoLDM : ∀ x, ¬ M✶.IsLoop x := fun x hx =>
                hnoCM x (Matroid.dual_isLoop_iff_isColoop.mp hx)
              have hnoLDN : ∀ x, ¬ N✶.IsLoop x := fun x hx =>
                hnoCN x (Matroid.dual_isLoop_iff_isColoop.mp hx)
              have hnoCDM : ∀ x, ¬ M✶.IsColoop x := fun x hx =>
                hnoLM x (Matroid.dual_isColoop_iff_isLoop.mp hx)
              have hnoCDN : ∀ x, ¬ N✶.IsColoop x := fun x hx =>
                hnoLN x (Matroid.dual_isColoop_iff_isLoop.mp hx)
              obtain ⟨φ⟩ := minor_reconstructible_rank3_n7 M✶ N✶
                (by rw [Matroid.dual_ground, hM]) (by rw [Matroid.dual_ground, hN])
                hD3 hND3 hnoLDM hnoLDN hnoCDM hnoCDN s hdeck.dual
              exact ⟨by simpa only [Matroid.dual_dual] using φ.dual⟩

/-- Exact minimality of `n = 8` for Oxley's Problem 15.4.3: every matroid on `2 ≤ n < 8` elements
is minor-reconstructible, whereas non-isomorphic matroids with aligned minor decks exist at `n = 8`. -/
theorem oxley_15_4_3_min_ground_size_eq_8 :
    (∀ n : ℕ, 2 ≤ n → n < 8 →
      ∀ (M N : Matroid (Fin n)), M.E = Set.univ → N.E = Set.univ →
        ∀ s : Fin n ≃ Fin n, HasAlignedDeck M N s → Nonempty (MatroidIso M N)) ∧
    (∃ (M N : Matroid (Fin 8)), M.E = Set.univ ∧ N.E = Set.univ ∧
      (∃ s : Fin 8 ≃ Fin 8, HasAlignedDeck M N s) ∧ ¬ Nonempty (MatroidIso M N)) :=
  ⟨fun n hn2 hn8 M N hM hN s hdeck =>
    all_matroids_le_7_minor_reconstructible n hn2 (by omega) M N hM hN s hdeck,
   M₁, M₂, M₁_ground, M₂_ground, ⟨sPerm, M₁_M₂_hasAlignedDeck⟩, M₁_not_iso_M₂⟩

end

end MatroidReconst
