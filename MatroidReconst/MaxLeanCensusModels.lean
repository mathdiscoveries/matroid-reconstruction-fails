/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.MaxLeanCensusData
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Multiset.Bind

import Mathlib.Tactic

/-!
# Classification and Contraction-Deck Separation of Rank-3 Weighted Line Systems (`n ∈ {6, 7}`)

Pure finite-combinatorics module (no `Matroid` imports) proving that every coloopless weighted
rank-3 line system on `n = 6` or `n = 7` total weight is uniquely determined up to isomorphism
by its contraction deck multiset `wlsCDeckMultiset`:

- Complete classification of simple rank-3 line systems on `m ∈ {3, 4, 5, 6}` points (`1, 2, 4, 9`
  models) and on `m = 7` points without a 6-line (`22` models).
- Weight normalization of all `39` (`n = 6`) and `154` (`n = 7`) coloopless weighted configurations
  onto `19` (`n = 6`) and `60` (`n = 7`) canonical representatives.
- Order-independent cubic multiset hash `cdeckHash` separating all `19` (`n = 6`) and all `60`
  (`n = 7`) canonical classes with zero collisions.
- Headline theorems `wls_cdeck_determines_iso_6` and `wls_cdeck_determines_iso_7`.
-/

namespace MatroidReconst

@[expose] public section

/-! ### Section 1: Core Definitions -/

/-- A simple rank-3 line system on `Fin m`: a family of subsets of cardinality at least `3` and
strictly less than `m`, any two distinct members intersecting in at most one point. -/
structure IsRank3LineSys (m : ℕ) (L : Finset (Finset (Fin m))) : Prop where
  line_card : ∀ ℓ ∈ L, 3 ≤ ℓ.card
  line_proper : ∀ ℓ ∈ L, ℓ.card < m
  line_inter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → (ℓ₁ ∩ ℓ₂).card ≤ 1

/-- A coloopless weighted rank-3 line system of total weight `n` on `m` parallel classes. -/
structure IsColooplessWLS (n m : ℕ) (w : Fin m → ℕ) (L : Finset (Finset (Fin m))) : Prop where
  hm : 3 ≤ m
  w_pos : ∀ x : Fin m, 1 ≤ w x
  sum_w : (∑ x : Fin m, w x) = n
  line_sys : IsRank3LineSys m L
  no_coloop_3 : m = 3 → ∀ x : Fin m, 2 ≤ w x
  no_coloop_erase : ∀ x : Fin m, Finset.univ.erase x ∈ L → 2 ≤ w x

/-- Isomorphism of weighted line systems. -/
def WLSIsomorphic {m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → ℕ) (L₁ : Finset (Finset (Fin m₁)))
    (w₂ : Fin m₂ → ℕ) (L₂ : Finset (Finset (Fin m₂))) : Prop :=
  ∃ e : Fin m₁ ≃ Fin m₂, (∀ x : Fin m₁, w₂ (e x) = w₁ x) ∧ L₁.image (Finset.image e) = L₂

/-- Isomorphism of unweighted line systems on `Fin m`. -/
def LineSysIso {m : ℕ} (L₁ L₂ : Finset (Finset (Fin m))) : Prop :=
  ∃ e : Fin m ≃ Fin m, L₁.image (Finset.image e) = L₂

theorem WLSIsomorphic.refl {m : ℕ} (w : Fin m → ℕ) (L : Finset (Finset (Fin m))) :
    WLSIsomorphic w L w L :=
  ⟨Equiv.refl _, fun _ => rfl, by
    ext s; simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro hs; exact ⟨s, hs, by simp⟩⟩

theorem WLSIsomorphic.symm {m₁ m₂ : ℕ}
    {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    (h : WLSIsomorphic w₁ L₁ w₂ L₂) : WLSIsomorphic w₂ L₂ w₁ L₁ := by
  rcases h with ⟨e, hw, hL⟩
  refine ⟨e.symm, fun y => by rw [← hw (e.symm y), Equiv.apply_symm_apply], ?_⟩
  rw [← hL, Finset.image_image]
  ext s; simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hEq : (t.image e).image e.symm = t := by ext x; simp
    rwa [hEq]
  · intro hs
    exact ⟨s, hs, by ext x; simp⟩

theorem WLSIsomorphic.trans {m₁ m₂ m₃ : ℕ}
    {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    {w₃ : Fin m₃ → ℕ} {L₃ : Finset (Finset (Fin m₃))}
    (h₁₂ : WLSIsomorphic w₁ L₁ w₂ L₂) (h₂₃ : WLSIsomorphic w₂ L₂ w₃ L₃) :
    WLSIsomorphic w₁ L₁ w₃ L₃ := by
  rcases h₁₂ with ⟨e₁, hw₁, hL₁⟩
  rcases h₂₃ with ⟨e₂, hw₂, hL₂⟩
  refine ⟨e₁.trans e₂, fun x => by simp [hw₂, hw₁], ?_⟩
  rw [← hL₂, ← hL₁, Finset.image_image]
  congr 1; funext s; ext y; simp

theorem LineSysIso.refl {m : ℕ} (L : Finset (Finset (Fin m))) : LineSysIso L L :=
  ⟨Equiv.refl _, by
    ext s; simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro hs; exact ⟨s, hs, by simp⟩⟩

theorem LineSysIso.symm {m : ℕ} {L₁ L₂ : Finset (Finset (Fin m))}
    (h : LineSysIso L₁ L₂) : LineSysIso L₂ L₁ := by
  rcases h with ⟨e, hL⟩
  refine ⟨e.symm, ?_⟩
  rw [← hL, Finset.image_image]
  ext s; simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hEq : (t.image e).image e.symm = t := by ext x; simp
    rwa [hEq]
  · intro hs
    exact ⟨s, hs, by ext x; simp⟩

theorem LineSysIso.trans {m : ℕ} {L₁ L₂ L₃ : Finset (Finset (Fin m))}
    (h₁₂ : LineSysIso L₁ L₂) (h₂₃ : LineSysIso L₂ L₃) : LineSysIso L₁ L₃ := by
  rcases h₁₂ with ⟨e₁, hL₁⟩
  rcases h₂₃ with ⟨e₂, hL₂⟩
  refine ⟨e₁.trans e₂, ?_⟩
  rw [← hL₂, ← hL₁, Finset.image_image]
  congr 1; funext s; ext y; simp

/-- Contraction card of contracting an element in parallel class `x`:
`(number of loops, multiset of non-loop parallel-class sizes)`. -/
def wlsPointCard (m : ℕ) (w : Fin m → ℕ) (L : Finset (Finset (Fin m))) (x : Fin m) :
    ℕ × Multiset ℕ :=
  let incLines := L.filter (fun ℓ => x ∈ ℓ)
  let lineSizes : Multiset ℕ := incLines.val.map (fun ℓ => ∑ y ∈ ℓ.erase x, w y)
  let isoPts := Finset.univ.filter (fun y : Fin m => y ≠ x ∧ ∀ ℓ ∈ L, x ∈ ℓ → y ∉ ℓ)
  let isoSizes : Multiset ℕ := isoPts.val.map w
  (w x - 1, lineSizes + isoSizes)

/-- The contraction deck multiset of a weighted line system: class `x` contributes `w x` copies of
`wlsPointCard m w L x`. -/
def wlsCDeckMultiset (m : ℕ) (w : Fin m → ℕ) (L : Finset (Finset (Fin m))) :
    Multiset (ℕ × Multiset ℕ) :=
  (Finset.univ : Finset (Fin m)).val.bind (fun x => Multiset.replicate (w x) (wlsPointCard m w L x))

/-- Order-independent hash of a single rank-2 contraction card `(nloops, classSizes)`. -/
def cardHash (p : ℕ × Multiset ℕ) : ℕ :=
  (p.1 + 8 * (p.2.map (fun s => 8 ^ s)).sum) % 1000003

/-- Order-independent cubic hash of a contraction deck multiset. -/
def cdeckHash (M : Multiset (ℕ × Multiset ℕ)) : ℕ :=
  (M.map (fun p => ((cardHash p * cardHash p % 1000003) * (cardHash p + 17)) % 1000003)).sum

theorem WLSIsomorphic.cdeckMultiset_eq {m₁ m₂ : ℕ}
    {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    (h : WLSIsomorphic w₁ L₁ w₂ L₂) :
    wlsCDeckMultiset m₁ w₁ L₁ = wlsCDeckMultiset m₂ w₂ L₂ := by
  rcases h with ⟨e, hw, rfl⟩
  have hcard : ∀ x : Fin m₁, wlsPointCard m₂ w₂ (L₁.image (Finset.image e)) (e x) =
      wlsPointCard m₁ w₁ L₁ x := fun x => by
    unfold wlsPointCard
    dsimp only
    refine Prod.ext (by rw [hw x]) ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · have hfilt : (L₁.image (Finset.image e)).filter (fun ℓ => e x ∈ ℓ) =
          (L₁.filter (fun ℓ => x ∈ ℓ)).image (Finset.image e) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨ℓ, hℓ, rfl⟩, hx⟩
          rcases Finset.mem_image.mp hx with ⟨x', hx', hEq⟩
          exact ⟨ℓ, ⟨hℓ, e.injective hEq ▸ hx'⟩, rfl⟩
        · rintro ⟨ℓ, ⟨hℓ, hx⟩, rfl⟩
          exact ⟨⟨ℓ, hℓ, rfl⟩, Finset.mem_image_of_mem e hx⟩
      rw [hfilt, Finset.image_val_of_injOn (f := Finset.image e)
        (fun a _ b _ hab => Finset.image_injective e.injective hab), Multiset.map_map]
      refine Multiset.map_congr rfl fun ℓ _ => ?_
      simp only [Function.comp_apply]
      have her : (ℓ.image e).erase (e x) = (ℓ.erase x).image e := by
        ext y; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, ⟨z, hz, rfl⟩⟩
          exact ⟨z, ⟨fun h => hne (congrArg e h), hz⟩, rfl⟩
        · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
          exact ⟨fun h => hne (e.injective h), ⟨z, hz, rfl⟩⟩
      rw [her, Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      exact Finset.sum_congr rfl fun y _ => hw y
    · have hiso : (Finset.univ : Finset (Fin m₂)).filter
          (fun y => y ≠ e x ∧ ∀ ℓ ∈ L₁.image (Finset.image e), e x ∈ ℓ → y ∉ ℓ) =
          ((Finset.univ : Finset (Fin m₁)).filter
            (fun y => y ≠ x ∧ ∀ ℓ ∈ L₁, x ∈ ℓ → y ∉ ℓ)).image e := by
        ext y
        rw [Finset.mem_image]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hall⟩
          refine ⟨e.symm y, ⟨fun h => hne (by rw [← h, Equiv.apply_symm_apply]), ?_⟩,
            Equiv.apply_symm_apply e y⟩
          intro ℓ hℓ hx hy
          exact hall (ℓ.image e) (Finset.mem_image_of_mem _ hℓ) (Finset.mem_image_of_mem _ hx)
            (by rw [← Equiv.apply_symm_apply e y]; exact Finset.mem_image_of_mem _ hy)
        · rintro ⟨z, ⟨hne, hall⟩, rfl⟩
          refine ⟨fun h => hne (e.injective h), ?_⟩
          intro s hs hx hy
          rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨x', hx', hxEq⟩
          rcases Finset.mem_image.mp hy with ⟨z', hz', hzEq⟩
          exact hall ℓ hℓ (e.injective hxEq ▸ hx') (e.injective hzEq ▸ hz')
      have hisoVal : ((Finset.univ : Finset (Fin m₂)).filter
          (fun y => y ≠ e x ∧ ∀ ℓ ∈ L₁.image (Finset.image e), e x ∈ ℓ → y ∉ ℓ)).val =
          ((Finset.univ : Finset (Fin m₁)).filter
            (fun y => y ≠ x ∧ ∀ ℓ ∈ L₁, x ∈ ℓ → y ∉ ℓ)).val.map e := by
        rw [hiso, Finset.image_val_of_injOn (fun a _ b _ hab => e.injective hab)]
      have hmap : (((Finset.univ : Finset (Fin m₁)).filter
            (fun y => y ≠ x ∧ ∀ ℓ ∈ L₁, x ∈ ℓ → y ∉ ℓ)).val.map e).map w₂ =
          ((Finset.univ : Finset (Fin m₁)).filter
            (fun y => y ≠ x ∧ ∀ ℓ ∈ L₁, x ∈ ℓ → y ∉ ℓ)).val.map w₁ := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun y _ => hw y
      refine Eq.trans (congrArg (fun M : Multiset (Fin m₂) => M.map w₂) ?_)
        (Eq.trans hmap (congrArg (fun M : Multiset (Fin m₁) => M.map w₁) ?_))
      · exact (congrArg Finset.val (by ext y; simp only [Finset.mem_filter])).trans hisoVal
      · exact congrArg Finset.val (by ext y; simp only [Finset.mem_filter])
  unfold wlsCDeckMultiset
  have huniv : (Finset.univ : Finset (Fin m₂)) = (Finset.univ : Finset (Fin m₁)).image e := by
    ext y; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    exact ⟨e.symm y, Equiv.apply_symm_apply e y⟩
  rw [huniv, Finset.image_val_of_injOn (fun a _ b _ hab => e.injective hab), Multiset.bind_map]
  refine Multiset.bind_congr fun x _ => ?_
  simp only [hw x, hcard x]

theorem WLSIsomorphic.cdeckHash_eq {m₁ m₂ : ℕ}
    {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    (h : WLSIsomorphic w₁ L₁ w₂ L₂) :
    cdeckHash (wlsCDeckMultiset m₁ w₁ L₁) = cdeckHash (wlsCDeckMultiset m₂ w₂ L₂) :=
  congrArg cdeckHash h.cdeckMultiset_eq

/-! ### Section 2: Nat-List Encodings, Permutations, and Computable Hash Bridge -/

private lemma list_contains_iff {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.contains a = true ↔ a ∈ l := by
  simp

private lemma list_getD_eq {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

def finOfNat (m x : ℕ) : Option (Fin m) :=
  if h : x < m then some ⟨x, h⟩ else none

def lineOfNat (m : ℕ) (ℓ : List ℕ) : Finset (Fin m) :=
  (ℓ.filterMap (finOfNat m)).toFinset

def linesOfNat (m : ℕ) (ls : List (List ℕ)) : Finset (Finset (Fin m)) :=
  (ls.map (lineOfNat m)).toFinset

def weightOfNat (m : ℕ) (w : List ℕ) : Fin m → ℕ :=
  fun x => w.getD x.1 0

lemma mem_lineOfNat {m : ℕ} {ℓ : List ℕ} {y : Fin m} :
    y ∈ lineOfNat m ℓ ↔ y.1 ∈ ℓ := by
  simp only [lineOfNat, List.mem_toFinset, List.mem_filterMap, finOfNat]
  constructor
  · rintro ⟨x, hx, hEq⟩
    split_ifs at hEq with hlt
    · injection hEq with hFin
      cases hFin; exact hx
  · intro hy
    refine ⟨y.1, hy, ?_⟩
    simp only [y.2, ↓reduceDIte]

def isPermNat (m : ℕ) (p : List ℕ) : Bool :=
  p.length == m && p.all (fun x => x < m) && (List.range m).all (fun i => p.contains i)

def listSetEq (a b : List ℕ) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def isLineSysImageNat (p : List ℕ) (ls₁ ls₂ : List (List ℕ)) : Bool :=
  ls₁.all (fun ℓ => ls₂.any (fun ℓ' => listSetEq (ℓ.map (fun x => p.getD x 0)) ℓ')) &&
  ls₂.all (fun ℓ' => ls₁.any (fun ℓ => listSetEq (ℓ.map (fun x => p.getD x 0)) ℓ'))

def isWeightPushNat (p w₁ w₂ : List ℕ) : Bool :=
  (List.range w₁.length).all (fun i => w₂.getD (p.getD i 0) 0 == w₁.getD i 0)

def lsBoundedNat (m : ℕ) (ls : List (List ℕ)) : Bool :=
  ls.all (fun ℓ => ℓ.all (fun x => x < m))

def lsValidNat (m : ℕ) (ls : List (List ℕ)) : Bool :=
  ls.all (fun ℓ => ℓ.all (fun x => x < m) &&
    (List.range ℓ.length).all (fun i =>
      (List.range ℓ.length).all (fun j => !(i < j) || ℓ.getD i 0 != ℓ.getD j 0))) &&
  (List.range ls.length).all (fun i =>
    (List.range ls.length).all (fun j =>
      !(i < j) || !(listSetEq (ls.getD i []) (ls.getD j []))))

def cdeckHashNat (m : ℕ) (w : List ℕ) (ls : List (List ℕ)) : ℕ :=
  ((List.range m).map (fun x =>
    let wx := w.getD x 0
    let inc := ls.filter (fun ℓ => ℓ.contains x)
    let lsum := (inc.map (fun ℓ =>
      8 ^ ((ℓ.filter (fun y => y != x)).map (fun y => w.getD y 0)).sum)).sum
    let isum := (((List.range m).filter (fun y =>
      y != x && inc.all (fun ℓ => !(ℓ.contains y)))).map (fun y => 8 ^ (w.getD y 0))).sum
    let h := ((wx - 1) + 8 * (lsum + isum)) % 1000003
    wx * (((h * h % 1000003) * (h + 17)) % 1000003))).sum

private noncomputable def equivOfPermNat {m : ℕ} (p : List ℕ) (hp : isPermNat m p = true) : Fin m ≃ Fin m := by
  have h1 : p.length = m := by
    simp only [isPermNat, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1.1
  have h2 : ∀ x ∈ p, x < m := by
    simp only [isPermNat, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  have h3 : ∀ i < m, i ∈ p := by
    simp only [isPermNat, Bool.and_eq_true, List.all_eq_true, List.mem_range, list_contains_iff] at hp
    exact hp.2
  let f : Fin m → Fin m := fun x => ⟨p[x.1]'(by omega), h2 _ (List.getElem_mem _)⟩
  have hsurj : Function.Surjective f := fun y => by
    rcases List.mem_iff_getElem.mp (h3 y.1 y.2) with ⟨i, hi, hEq⟩
    exact ⟨⟨i, by omega⟩, Fin.ext hEq⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma equivOfPermNat_val {m : ℕ} (p : List ℕ) (hp : isPermNat m p = true) (x : Fin m) :
    (equivOfPermNat p hp x).1 = p.getD x.1 0 := by
  have h1 : p.length = m := by
    simp only [isPermNat, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1.1
  change p[x.1]'(by omega) = p.getD x.1 0
  exact (list_getD_eq p 0 x.1 (by omega)).symm

private lemma lineOfNat_image_equivOfPermNat {m : ℕ} (p : List ℕ) (hp : isPermNat m p = true)
    (ℓ : List ℕ) (hℓ : ∀ x ∈ ℓ, x < m) :
    (lineOfNat m ℓ).image (equivOfPermNat p hp) = lineOfNat m (ℓ.map (fun x => p.getD x 0)) := by
  ext y
  simp only [Finset.mem_image, mem_lineOfNat, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, (equivOfPermNat_val p hp x).symm⟩
  · rintro ⟨a, ha, hEq⟩
    refine ⟨⟨a, hℓ a ha⟩, ha, Fin.ext ?_⟩
    rw [equivOfPermNat_val p hp ⟨a, hℓ a ha⟩]; exact hEq

private lemma lineOfNat_eq_of_listSetEq {m : ℕ} {a b : List ℕ} (h : listSetEq a b = true) :
    lineOfNat m a = lineOfNat m b := by
  simp only [listSetEq, Bool.and_eq_true, List.all_eq_true, list_contains_iff] at h
  ext y; simp only [mem_lineOfNat]
  exact ⟨fun hy => h.1 y.1 hy, fun hy => h.2 y.1 hy⟩

private lemma linesOfNat_image_of_bool {m : ℕ} (p : List ℕ) (hp : isPermNat m p = true)
    (ls₁ ls₂ : List (List ℕ)) (hb₁ : lsBoundedNat m ls₁ = true)
    (himg : isLineSysImageNat p ls₁ ls₂ = true) :
    (linesOfNat m ls₁).image (Finset.image (equivOfPermNat p hp)) = linesOfNat m ls₂ := by
  simp only [lsBoundedNat, List.all_eq_true, decide_eq_true_eq] at hb₁
  simp only [isLineSysImageNat, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at himg
  ext s
  simp only [Finset.mem_image, linesOfNat, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    rcases himg.1 ℓ hℓ with ⟨ℓ', hℓ', heq⟩
    refine ⟨ℓ', hℓ', ?_⟩
    rw [lineOfNat_image_equivOfPermNat p hp ℓ (hb₁ ℓ hℓ)]
    exact (lineOfNat_eq_of_listSetEq heq).symm
  · rintro ⟨ℓ', hℓ', rfl⟩
    rcases himg.2 ℓ' hℓ' with ⟨ℓ, hℓ, heq⟩
    refine ⟨lineOfNat m ℓ, ⟨ℓ, hℓ, rfl⟩, ?_⟩
    rw [lineOfNat_image_equivOfPermNat p hp ℓ (hb₁ ℓ hℓ)]
    exact lineOfNat_eq_of_listSetEq heq

private lemma weightPush_of_bool {m : ℕ} (p w₁ w₂ : List ℕ) (hp : isPermNat m p = true)
    (hwlen : w₁.length = m) (hpush : isWeightPushNat p w₁ w₂ = true) :
    ∀ x : Fin m, weightOfNat m w₂ (equivOfPermNat p hp x) = weightOfNat m w₁ x := by
  simp only [isWeightPushNat, List.all_eq_true, List.mem_range, beq_iff_eq] at hpush
  intro x
  unfold weightOfNat
  rw [equivOfPermNat_val p hp x]
  exact hpush x.1 (by omega)

private lemma univ_val_eq_finRange (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := by
  ext x
  rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ x)]
  exact (Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_finRange m))
    (List.mem_finRange x)).symm

private lemma map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

private lemma nodup_of_pairwise_getD {α : Type*} [DecidableEq α] (l : List α) (d : α)
    (h : ∀ i < l.length, ∀ j < l.length, i < j → l.getD i d ≠ l.getD j d) : l.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  simp only [List.get_eq_getElem] at hEq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h i hi j hj hlt (by rw [list_getD_eq _ _ _ hi, list_getD_eq _ _ _ hj]; exact hEq)
  · exact h j hj i hi hgt (by rw [list_getD_eq _ _ _ hj, list_getD_eq _ _ _ hi]; exact hEq.symm)

private lemma filterMap_finOfNat_val_eq {m : ℕ} (ℓ : List ℕ) (hb : ∀ y ∈ ℓ, y < m) :
    (ℓ.filterMap (finOfNat m)).map Fin.val = ℓ := by
  induction ℓ with
  | nil => rfl
  | cons a t ih =>
    have ha : a < m := hb a List.mem_cons_self
    have ht : ∀ y ∈ t, y < m := fun y hy => hb y (List.mem_cons_of_mem a hy)
    simp only [List.filterMap_cons, finOfNat, ha, ↓reduceDIte, List.map_cons, ih ht]

private lemma filterMap_finOfNat_nodup {m : ℕ} (ℓ : List ℕ) (hb : ∀ y ∈ ℓ, y < m)
    (hnd : ℓ.Nodup) : (ℓ.filterMap (finOfNat m)).Nodup := by
  have hmap := filterMap_finOfNat_val_eq ℓ hb
  exact List.Nodup.of_map Fin.val (hmap.symm ▸ hnd)

private lemma cdeckHash_linesOfNat_eq {m : ℕ} (w : List ℕ) (ls : List (List ℕ))
    (hval : lsValidNat m ls = true) :
    cdeckHash (wlsCDeckMultiset m (weightOfNat m w) (linesOfNat m ls)) = cdeckHashNat m w ls := by
  simp only [lsValidNat, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, bne_iff_ne] at hval
  have hℓ_bound : ∀ ℓ ∈ ls, ∀ y ∈ ℓ, y < m := fun ℓ hℓ => (hval.1 ℓ hℓ).1
  have hℓ_nodup : ∀ ℓ ∈ ls, ℓ.Nodup := fun ℓ hℓ =>
    nodup_of_pairwise_getD ℓ 0 fun i hi j hj hij => by
      rcases (hval.1 ℓ hℓ).2 i hi j hj with h | h
      · exact absurd hij h
      · exact h
  have hls_map_nodup : (ls.map (lineOfNat m)).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map] at hEq
    apply Fin.ext
    by_contra hne
    have hcontra : ∀ a b, (ha : a < ls.length) → (hb : b < ls.length) → a < b →
        lineOfNat m ls[a] = lineOfNat m ls[b] → False := fun a b ha hb hab hAB => by
      rcases hval.2 a ha b hb with h | h
      · exact h hab
      · apply Bool.eq_false_iff.mp h
        rw [list_getD_eq _ _ _ ha, list_getD_eq _ _ _ hb]
        simp only [listSetEq, Bool.and_eq_true, List.all_eq_true, list_contains_iff]
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have hyM : y < m := hℓ_bound ls[a] (List.getElem_mem ha) y hy
          have hmem : (⟨y, hyM⟩ : Fin m) ∈ lineOfNat m ls[a] := mem_lineOfNat.mpr hy
          rw [hAB] at hmem; exact mem_lineOfNat.mp hmem
        · have hyM : y < m := hℓ_bound ls[b] (List.getElem_mem hb) y hy
          have hmem : (⟨y, hyM⟩ : Fin m) ∈ lineOfNat m ls[b] := mem_lineOfNat.mpr hy
          rw [← hAB] at hmem; exact mem_lineOfNat.mp hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j hi hj hlt hEq
    · exact hcontra j i hj hi hgt hEq.symm
  have hpoint : ∀ x : Fin m,
      cardHash (wlsPointCard m (weightOfNat m w) (linesOfNat m ls) x) =
      let wx := w.getD x.1 0
      let inc := ls.filter (fun ℓ => ℓ.contains x.1)
      let lsum := (inc.map (fun ℓ =>
        8 ^ ((ℓ.filter (fun y => y != x.1)).map (fun y => w.getD y 0)).sum)).sum
      let isum := (((List.range m).filter (fun y =>
        y != x.1 && inc.all (fun ℓ => !(ℓ.contains y)))).map (fun y => 8 ^ (w.getD y 0))).sum
      ((wx - 1) + 8 * (lsum + isum)) % 1000003 := fun x => by
    unfold cardHash wlsPointCard
    dsimp only
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    congr 1; congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
    · have hfiltVal : ((linesOfNat m ls).filter (fun ℓ => x ∈ ℓ)).val =
          ↑((ls.filter (fun ℓ => ℓ.contains x.1)).map (lineOfNat m)) := by
        rw [Finset.filter_val, linesOfNat, List.toFinset_val,
          List.Nodup.dedup hls_map_nodup, Multiset.filter_coe]
        congr 1
        rw [List.filter_map]
        congr 2; funext ℓ
        simp only [Function.comp_apply, mem_lineOfNat]
        by_cases h : x.1 ∈ ℓ <;> simp [h]
      rw [hfiltVal, Multiset.map_coe, Multiset.sum_coe, List.map_map]
      congr 1
      refine List.map_congr_left fun ℓ hℓ => ?_
      have hℓm : ℓ ∈ ls := (List.mem_filter.mp hℓ).1
      simp only [Function.comp_apply]
      congr 1
      have herVal : ((lineOfNat m ℓ).erase x).val =
          ↑((ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m)) := by
        have hnd2 := filterMap_finOfNat_nodup (ℓ.filter (fun y => y != x.1))
          (fun y hy => hℓ_bound ℓ hℓm y (List.mem_filter.mp hy).1)
          ((hℓ_nodup ℓ hℓm).filter _)
        ext z
        by_cases hz : z ∈ (lineOfNat m ℓ).erase x
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hz]
          have hmem : z ∈ (ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m) := by
            rw [Finset.mem_erase, mem_lineOfNat] at hz
            rw [List.mem_filterMap]
            refine ⟨z.1, List.mem_filter.mpr ⟨hz.2, by simp [Fin.val_ne_of_ne hz.1]⟩, ?_⟩
            simp only [finOfNat, z.2, ↓reduceDIte]
          exact (Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd2) hmem).symm
        · rw [Multiset.count_eq_zero.mpr (show z ∉ ((lineOfNat m ℓ).erase x).val from hz)]
          have hnot : z ∉ (ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m) := fun hmem => by
            apply hz
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨a, ha, hEq⟩
            unfold finOfNat at hEq
            split_ifs at hEq with hlt
            · injection hEq with hFin; subst hFin
              rcases List.mem_filter.mp ha with ⟨ha1, ha2⟩
              simp only [bne_iff_ne] at ha2
              exact Finset.mem_erase.mpr ⟨fun h => ha2 (congrArg Fin.val h), mem_lineOfNat.mpr ha1⟩
          exact (Multiset.count_eq_zero.mpr (show z ∉ (↑((ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m)) : Multiset (Fin m)) from hnot)).symm
      rw [Finset.sum, herVal, Multiset.map_coe, Multiset.sum_coe]
      have hfm : ((ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m)).map (weightOfNat m w) =
          (ℓ.filter (fun y => y != x.1)).map (fun y => w.getD y 0) := by
        have hvalEq := filterMap_finOfNat_val_eq (ℓ.filter (fun y => y != x.1))
          (fun y hy => hℓ_bound ℓ hℓm y (List.mem_filter.mp hy).1)
        calc ((ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m)).map (fun z : Fin m => w.getD z.1 0)
            = (((ℓ.filter (fun y => y != x.1)).filterMap (finOfNat m)).map Fin.val).map (fun y => w.getD y 0) := by
              rw [List.map_map]; rfl
          _ = (ℓ.filter (fun y => y != x.1)).map (fun y => w.getD y 0) := by rw [hvalEq]
      rw [hfm]
    · have hisoVal : ((Finset.univ : Finset (Fin m)).filter
          (fun y => y ≠ x ∧ ∀ ℓ ∈ linesOfNat m ls, x ∈ ℓ → y ∉ ℓ)).val =
          ↑((List.finRange m).filter (fun y : Fin m =>
            y.1 != x.1 && (ls.filter (fun ℓ => ℓ.contains x.1)).all (fun ℓ => !(ℓ.contains y.1)))) := by
        rw [Finset.filter_val, univ_val_eq_finRange, Multiset.filter_coe]
        congr 1
        refine List.filter_congr fun y _ => ?_
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        constructor
        · rintro ⟨hne, hall⟩
          simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_filter,
            list_contains_iff, Bool.not_eq_true']
          refine ⟨Fin.val_ne_of_ne hne, fun ℓ ⟨hℓ, hx⟩ => ?_⟩
          by_cases hy : ℓ.contains y.1 = true
          · exact absurd (list_contains_iff _ _ |>.mp hy)
              (fun hy' => hall (lineOfNat m ℓ) (List.mem_toFinset.mpr (List.mem_map_of_mem hℓ))
                (mem_lineOfNat.mpr hx) (mem_lineOfNat.mpr hy'))
          · exact Bool.eq_false_iff.mpr hy
        · intro h
          simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_filter,
            list_contains_iff, Bool.not_eq_true'] at h
          refine ⟨fun hEq => h.1 (congrArg Fin.val hEq), fun s hs hx hy => ?_⟩
          rw [linesOfNat, List.mem_toFinset, List.mem_map] at hs
          rcases hs with ⟨ℓ, hℓ, rfl⟩
          have hf := h.2 ℓ ⟨hℓ, mem_lineOfNat.mp hx⟩
          have ht : ℓ.contains y.1 = true := (list_contains_iff ℓ y.1).mpr (mem_lineOfNat.mp hy)
          rw [hf] at ht; exact Bool.false_ne_true ht
      have hisoVal' : ((Finset.univ.filter (fun y : Fin m => y ≠ x ∧ ∀ ℓ ∈ linesOfNat m ls, x ∈ ℓ → y ∉ ℓ)).val.map
          ((fun s => 8 ^ s) ∘ weightOfNat m w)).sum =
          (((List.finRange m).filter (fun y : Fin m =>
            y.1 != x.1 && (ls.filter (fun ℓ => ℓ.contains x.1)).all (fun ℓ => !(ℓ.contains y.1)))).map
            (fun y : Fin m => 8 ^ (w.getD y.1 0))).sum := by
        rw [hisoVal, Multiset.map_coe, Multiset.sum_coe]; rfl
      have hfr : (((List.finRange m).filter (fun y : Fin m =>
            y.1 != x.1 && (ls.filter (fun ℓ => ℓ.contains x.1)).all (fun ℓ => !(ℓ.contains y.1)))).map
            (fun y : Fin m => 8 ^ (w.getD y.1 0))) =
          (((List.range m).filter (fun y =>
            y != x.1 && (ls.filter (fun ℓ => ℓ.contains x.1)).all (fun ℓ => !(ℓ.contains y)))).map
            (fun y => 8 ^ (w.getD y 0))) := by
        rw [← map_val_finRange m, List.filter_map, List.map_map]
        rfl
      convert hisoVal'.trans (congrArg List.sum hfr)
  unfold cdeckHash wlsCDeckMultiset
  rw [Multiset.map_bind, Multiset.sum_bind, univ_val_eq_finRange, Multiset.map_coe, Multiset.sum_coe]
  unfold cdeckHashNat
  rw [← map_val_finRange m, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul,
    hpoint x, weightOfNat, map_val_finRange]

/-! ### Section 3: Pure-Nat Bitmask Helpers for Single-Line Classification -/

private lemma sum_pow_two_lt (k : ℕ) : (∑ i ∈ Finset.range k, 2 ^ i) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private def maskOfFinset {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.1

private lemma maskOfFinset_lt {m : ℕ} (s : Finset (Fin m)) : maskOfFinset s < 2 ^ m := by
  unfold maskOfFinset
  calc ∑ i ∈ s, 2 ^ i.1
      ≤ ∑ i : Fin m, 2 ^ i.1 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ i ∈ Finset.range m, 2 ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
    _ < 2 ^ m := sum_pow_two_lt m

private lemma bit_maskOfFinset {m : ℕ} (s : Finset (Fin m)) (j : Fin m) :
    (maskOfFinset s / 2 ^ j.1) % 2 = if j ∈ s then 1 else 0 := by
  have hsplit : maskOfFinset s =
      (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) +
      (if j ∈ s then 2 ^ j.1 else 0) +
      (∑ i ∈ s.filter (fun i : Fin m => j.1 < i.1), 2 ^ i.1) := by
    unfold maskOfFinset
    have h1 := (Finset.sum_filter_add_sum_filter_not s (fun i : Fin m => i.1 < j.1)
      (fun i => 2 ^ i.1)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (s.filter (fun i : Fin m => ¬ i.1 < j.1))
      (fun i : Fin m => i = j) (fun i => 2 ^ i.1)).symm
    have hA : (s.filter (fun i : Fin m => ¬ i.1 < j.1)).filter (fun i : Fin m => i = j) =
        if j ∈ s then {j} else ∅ := by
      split_ifs with hj
      · ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, by rintro rfl; exact ⟨⟨hj, by omega⟩, rfl⟩⟩
      · ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro h heq; exact hj (heq ▸ h.1)
    have hB : (s.filter (fun i : Fin m => ¬ i.1 < j.1)).filter (fun i : Fin m => ¬ i = j) =
        s.filter (fun i : Fin m => j.1 < i.1) := by
      ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hi, hge⟩, hne⟩; exact ⟨hi, lt_of_le_of_ne (not_lt.mp hge) (fun h => hne (Fin.ext h.symm))⟩
      · rintro ⟨hi, hgt⟩; exact ⟨⟨hi, by omega⟩, fun h => by subst h; omega⟩
    rw [h1, h2, hA, hB]
    split_ifs <;> simp [add_assoc]
  have hlow : (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) < 2 ^ j.1 := by
    calc ∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1
        = ∑ k ∈ (s.filter (fun i : Fin m => i.1 < j.1)).image Fin.val, 2 ^ k := by
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
      _ ≤ ∑ k ∈ Finset.range j.1, 2 ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ < 2 ^ j.1 := sum_pow_two_lt j.1
  have hhigh : (2 * 2 ^ j.1) ∣ (∑ i ∈ s.filter (fun i : Fin m => j.1 < i.1), 2 ^ i.1) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hgt : j.1 < i.1 := (Finset.mem_filter.mp hi).2
    have hpow : 2 ^ i.1 = 2 * 2 ^ j.1 * 2 ^ (i.1 - j.1 - 1) := by
      rw [mul_comm 2 (2 ^ j.1), ← pow_succ, ← pow_add]
      congr 1; omega
    exact ⟨2 ^ (i.1 - j.1 - 1), hpow⟩
  rcases hhigh with ⟨q, hq⟩
  rw [hsplit, hq]
  have hpos : 0 < 2 ^ j.1 := Nat.two_pow_pos j.1
  split_ifs with hj
  · have hEq : (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) + 2 ^ j.1 + 2 * 2 ^ j.1 * q =
        (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) + 2 ^ j.1 * (2 * q + 1) := by ring
    rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
    omega
  · have hEq : (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) + 0 + 2 * 2 ^ j.1 * q =
        (∑ i ∈ s.filter (fun i : Fin m => i.1 < j.1), 2 ^ i.1) + 2 ^ j.1 * (2 * q) := by ring
    rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
    omega

private lemma maskOfFinset_injective {m : ℕ} {s₁ s₂ : Finset (Fin m)}
    (h : maskOfFinset s₁ = maskOfFinset s₂) : s₁ = s₂ := by
  ext j
  have hb := congrArg (fun n => (n / 2 ^ j.1) % 2) h
  rw [bit_maskOfFinset, bit_maskOfFinset] at hb
  by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂ <;> simp [h1, h2] at hb ⊢

def popcountNat (m a : ℕ) : ℕ :=
  ((List.range m).filter (fun i => (a / 2 ^ i) % 2 == 1)).length

def interCountNat (m a b : ℕ) : ℕ :=
  ((List.range m).filter (fun i => (a / 2 ^ i) % 2 == 1 && (b / 2 ^ i) % 2 == 1)).length

def maskOfListNat (ℓ : List ℕ) : ℕ :=
  (ℓ.map (fun i => 2 ^ i)).sum

private lemma card_eq_popcountNat {m : ℕ} (s : Finset (Fin m)) :
    s.card = popcountNat m (maskOfFinset s) := by
  unfold popcountNat
  rw [← map_val_finRange m, List.filter_map, List.length_map]
  have h1 : s = (Finset.univ : Finset (Fin m)).filter (fun i => (maskOfFinset s / 2 ^ i.1) % 2 = 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit_maskOfFinset]
    by_cases hi : i ∈ s <;> simp [hi]
  conv_lhs => rw [h1]
  rw [Finset.card_def, Finset.filter_val, univ_val_eq_finRange, Multiset.filter_coe, Multiset.coe_card]
  congr 1

private lemma card_inter_eq_interCountNat {m : ℕ} (s₁ s₂ : Finset (Fin m)) :
    (s₁ ∩ s₂).card = interCountNat m (maskOfFinset s₁) (maskOfFinset s₂) := by
  unfold interCountNat
  rw [← map_val_finRange m, List.filter_map, List.length_map]
  have h1 : s₁ ∩ s₂ = (Finset.univ : Finset (Fin m)).filter
      (fun i => (maskOfFinset s₁ / 2 ^ i.1) % 2 = 1 ∧ (maskOfFinset s₂ / 2 ^ i.1) % 2 = 1) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, bit_maskOfFinset]
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2]
  conv_lhs => rw [h1]
  rw [Finset.card_def, Finset.filter_val, univ_val_eq_finRange, Multiset.filter_coe, Multiset.coe_card]
  congr 1

private lemma maskOfFinset_lineOfNat {m : ℕ} (ℓ : List ℕ) (hb : ∀ x ∈ ℓ, x < m) (hnd : ℓ.Nodup) :
    maskOfFinset (lineOfNat m ℓ) = maskOfListNat ℓ := by
  unfold maskOfFinset maskOfListNat lineOfNat
  have hndF := filterMap_finOfNat_nodup ℓ hb hnd
  rw [Finset.sum, List.toFinset_val, List.Nodup.dedup hndF,
    Multiset.map_coe, Multiset.sum_coe]
  have hmap : ((ℓ.filterMap (finOfNat m)).map (fun i : Fin m => 2 ^ i.1)) =
      ℓ.map (fun i => 2 ^ i) := by
    calc (ℓ.filterMap (finOfNat m)).map (fun i : Fin m => 2 ^ i.1)
        = ((ℓ.filterMap (finOfNat m)).map Fin.val).map (fun i => 2 ^ i) := by
          rw [List.map_map]; rfl
      _ = ℓ.map (fun i => 2 ^ i) := by rw [filterMap_finOfNat_val_eq ℓ hb]
  rw [hmap]

/-! ### Section 4: Canonical Simple Rank-3 Line-System Models (`m = 3, 4, 5, 6, 7`) -/

def modelsNat : ℕ → List (List (List ℕ))
  | 3 => [[]]
  | 4 => [[], [[0,1,2]]]
  | 5 => [[], [[0,1,2]], [[0,1,2],[0,3,4]], [[0,1,2,3]]]
  | 6 => [
      [],
      [[0,1,2]],
      [[0,1,2],[3,4,5]],
      [[0,1,2],[0,3,4]],
      [[0,1,2],[0,3,4],[1,3,5]],
      [[0,1,2],[0,3,4],[1,4,5],[2,3,5]],
      [[0,1,2,3]],
      [[0,1,2,3],[0,4,5]],
      [[0,1,2,3,4]]
    ]
  | 7 => [
      [[0,1,2,3,4]],
      [[0,1,2,3,4],[0,5,6]],
      [[0,1,2,3]],
      [[0,1,2,3],[0,4,5]],
      [[0,1,2,3],[0,4,5],[1,4,6]],
      [[0,1,2,3],[0,4,5],[1,4,6],[2,5,6]],
      [[0,1,2,3],[4,5,6]],
      [[0,1,2,3],[0,4,5,6]],
      [],
      [[0,1,2]],
      [[0,1,2],[3,4,5]],
      [[0,1,2],[0,3,4]],
      [[0,1,2],[0,3,4],[1,5,6]],
      [[0,1,2],[0,3,4],[1,5,6],[2,3,5]],
      [[0,1,2],[0,3,4],[1,3,5]],
      [[0,1,2],[0,3,4],[1,3,5],[2,4,5]],
      [[0,1,2],[0,3,4],[0,5,6]],
      [[0,1,2],[0,3,4],[0,5,6],[1,3,5]],
      [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[2,4,6]],
      [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6]],
      [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6]],
      [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]
    ]
  | _ => []

def modelLines (m k : ℕ) : Finset (Finset (Fin m)) :=
  linesOfNat m ((modelsNat m).getD k [])

private lemma modelsNat_all_valid :
    ([3, 4, 5, 6, 7].all (fun m =>
      (modelsNat m).all (fun ls => lsValidNat m ls && lsBoundedNat m ls))) = true := by
  decide

/-! ### Section 5: Relabeling Permutations & Simple Line-System Classification (`m = 3..7`) -/

private lemma IsRank3LineSys.image_equiv {m : ℕ} {L : Finset (Finset (Fin m))}
    (hL : IsRank3LineSys m L) (e : Fin m ≃ Fin m) :
    IsRank3LineSys m (L.image (Finset.image e)) where
  line_card := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]; exact hL.line_card ℓ hℓ
  line_proper := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]; exact hL.line_proper ℓ hℓ
  line_inter := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨ℓ₁, hℓ₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨ℓ₂, hℓ₂, rfl⟩
    have hne' : ℓ₁ ≠ ℓ₂ := fun h => hne (by rw [h])
    rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective]
    exact hL.line_inter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne'

private lemma exists_perm_sending_prefix {m : ℕ} (xs : List (Fin m)) (hnd : xs.Nodup) :
    ∀ k (hk : k ≤ xs.length), ∃ e : Fin m ≃ Fin m,
      ∀ (i : ℕ) (hi : i < k), (e (xs[i]'(by omega))).1 = i := by
  have hlen_le : xs.length ≤ m := by
    calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  intro k
  induction k with
  | zero => intro _; exact ⟨Equiv.refl _, fun _ hi => nomatch hi⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨e, he⟩
    let y : Fin m := e (xs[k]'(by omega))
    let z : Fin m := ⟨k, by omega⟩
    refine ⟨e.trans (Equiv.swap y z), fun i hi => ?_⟩
    simp only [Equiv.trans_apply]
    by_cases hik : i = k
    · subst hik
      change (Equiv.swap y z y).1 = i
      rw [Equiv.swap_apply_left]
    · have hilt : i < k := by omega
      have hne_z : e (xs[i]'(by omega)) ≠ z := fun h => by
        have hv := congrArg Fin.val h
        rw [he i hilt] at hv; exact hik hv
      have hne_y : e (xs[i]'(by omega)) ≠ y := fun h => by
        have hxs := e.injective h
        have hij := (List.Nodup.getElem_inj_iff hnd).mp hxs
        exact hik hij
      rw [Equiv.swap_apply_of_ne_of_ne hne_y hne_z, he i hilt]

private lemma exists_perm_sending {m : ℕ} (xs : List (Fin m)) (hnd : xs.Nodup) :
    ∃ e : Fin m ≃ Fin m, ∀ (i : ℕ) (hi : i < xs.length), (e xs[i]).1 = i :=
  exists_perm_sending_prefix xs hnd xs.length le_rfl

private lemma image_of_sending_slice {m : ℕ} (xs : List (Fin m)) (e : Fin m ≃ Fin m)
    (he : ∀ (i : ℕ) (hi : i < xs.length), (e xs[i]).1 = i)
    (s : Finset (Fin m)) (a b : ℕ) (hb : b ≤ xs.length)
    (hs : ∀ x : Fin m, x ∈ s ↔ ∃ i, ∃ hi : i < xs.length, a ≤ i ∧ i < b ∧ xs[i] = x) :
    s.image e = lineOfNat m (List.range' a (b - a)) := by
  ext y
  simp only [Finset.mem_image, mem_lineOfNat, List.mem_range']
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (hs x).mp hx with ⟨i, hi, hai, hib, rfl⟩
    rw [he i hi]
    exact ⟨i - a, by omega, by omega⟩
  · rintro ⟨k, hk, hEq⟩
    have hi : a + k < xs.length := by omega
    refine ⟨xs[a + k], (hs _).mpr ⟨a + k, hi, by omega, by omega, rfl⟩, Fin.ext ?_⟩
    rw [he (a + k) hi]; omega

private lemma relabel_one_line {m k : ℕ} {L : Finset (Finset (Fin m))}
    (hL : IsRank3LineSys m L) {ℓ : Finset (Fin m)} (hℓ : ℓ ∈ L) (hk : ℓ.card = k) :
    ∃ L', LineSysIso L L' ∧ IsRank3LineSys m L' ∧ lineOfNat m (List.range k) ∈ L' := by
  let xs := ℓ.toList
  have hnd : xs.Nodup := ℓ.nodup_toList
  have hlen : xs.length = k := by simp [xs, hk]
  rcases exists_perm_sending xs hnd with ⟨e, he⟩
  refine ⟨L.image (Finset.image e), ⟨e, rfl⟩, hL.image_equiv e, ?_⟩
  have himg : ℓ.image e = lineOfNat m (List.range k) := by
    have h1 := image_of_sending_slice xs e he ℓ 0 k (by omega) (fun x => by
      constructor
      · intro hx
        have hx' : x ∈ xs := Finset.mem_toList.mpr hx
        rcases List.mem_iff_getElem.mp hx' with ⟨i, hi, rfl⟩
        exact ⟨i, hi, Nat.zero_le _, by omega, rfl⟩
      · rintro ⟨i, hi, -, -, rfl⟩
        exact Finset.mem_toList.mp (List.getElem_mem hi))
    simpa [List.range_eq_range'] using h1
  rw [← himg]
  exact Finset.mem_image_of_mem _ hℓ

private lemma relabel_two_disjoint {m : ℕ} {L : Finset (Finset (Fin m))}
    (hL : IsRank3LineSys m L) {ℓ₁ ℓ₂ : Finset (Fin m)}
    (h₁ : ℓ₁ ∈ L) (h₂ : ℓ₂ ∈ L) (hc₁ : ℓ₁.card = 3) (hc₂ : ℓ₂.card = 3)
    (hdisj : Disjoint ℓ₁ ℓ₂) :
    ∃ L', LineSysIso L L' ∧ IsRank3LineSys m L' ∧
      lineOfNat m [0,1,2] ∈ L' ∧ lineOfNat m [3,4,5] ∈ L' := by
  let xs := ℓ₁.toList ++ ℓ₂.toList
  have hnd : xs.Nodup := List.nodup_append.mpr ⟨ℓ₁.nodup_toList, ℓ₂.nodup_toList, fun a ha b hb hab => by
    subst hab
    exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
  have hlen1 : ℓ₁.toList.length = 3 := by simp [hc₁]
  have hlen2 : ℓ₂.toList.length = 3 := by simp [hc₂]
  have hlen : xs.length = 6 := by simp [xs, hlen1, hlen2]
  rcases exists_perm_sending xs hnd with ⟨e, he⟩
  refine ⟨L.image (Finset.image e), ⟨e, rfl⟩, hL.image_equiv e, ?_, ?_⟩
  · have himg : ℓ₁.image e = lineOfNat m [0,1,2] := by
      have h1 := image_of_sending_slice xs e he ℓ₁ 0 3 (by omega) (fun x => by
        constructor
        · intro hx
          rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx) with ⟨i, hi, rfl⟩
          refine ⟨i, by omega, Nat.zero_le _, by omega, ?_⟩
          simp [xs, List.getElem_append_left hi]
        · rintro ⟨i, hi, -, hib, rfl⟩
          have hi1 : i < ℓ₁.toList.length := by omega
          simp only [xs, List.getElem_append_left hi1]
          exact Finset.mem_toList.mp (List.getElem_mem hi1))
      exact h1
    rw [← himg]; exact Finset.mem_image_of_mem _ h₁
  · have himg : ℓ₂.image e = lineOfNat m [3,4,5] := by
      have h1 := image_of_sending_slice xs e he ℓ₂ 3 6 (by omega) (fun x => by
        constructor
        · intro hx
          rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx) with ⟨j, hj, rfl⟩
          refine ⟨3 + j, by omega, by omega, by omega, ?_⟩
          have hge : ℓ₁.toList.length ≤ 3 + j := by omega
          simp [xs, List.getElem_append_right hge, hlen1]
        · rintro ⟨i, hi, hai, hib, rfl⟩
          have hge : ℓ₁.toList.length ≤ i := by omega
          simp only [xs, List.getElem_append_right hge]
          exact Finset.mem_toList.mp (List.getElem_mem _) )
      exact h1
    rw [← himg]; exact Finset.mem_image_of_mem _ h₂

private lemma relabel_two_inter {m : ℕ} {L : Finset (Finset (Fin m))}
    (hL : IsRank3LineSys m L) {ℓ₁ ℓ₂ : Finset (Fin m)} {p : Fin m}
    (h₁ : ℓ₁ ∈ L) (h₂ : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂) (hc₁ : ℓ₁.card = 3) (hc₂ : ℓ₂.card = 3)
    (hp₁ : p ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) :
    ∃ L', LineSysIso L L' ∧ IsRank3LineSys m L' ∧
      lineOfNat m [0,1,2] ∈ L' ∧ lineOfNat m [0,3,4] ∈ L' := by
  have hinter : ℓ₁ ∩ ℓ₂ = {p} := by
    have hle := hL.line_inter ℓ₁ h₁ ℓ₂ h₂ hne
    have hsub : {p} ⊆ ℓ₁ ∩ ℓ₂ := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hp₁, hp₂⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
  have hdisj : Disjoint (ℓ₁.erase p) (ℓ₂.erase p) := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
    have hmem : x ∈ ℓ₁ ∩ ℓ₂ := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx₁, Finset.mem_of_mem_erase hx₂⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hx₁).1 hmem
  let a₁ := (ℓ₁.erase p).toList
  let a₂ := (ℓ₂.erase p).toList
  let xs := p :: (a₁ ++ a₂)
  have hlen1 : a₁.length = 2 := by simp [a₁, Finset.card_erase_of_mem hp₁, hc₁]
  have hlen2 : a₂.length = 2 := by simp [a₂, Finset.card_erase_of_mem hp₂, hc₂]
  have hlen : xs.length = 5 := by simp [xs, hlen1, hlen2]
  have hnd12 : (a₁ ++ a₂).Nodup := List.nodup_append.mpr
    ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun x hx y hy hxy => by
      subst hxy
      exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)⟩
  have hnd : xs.Nodup := List.nodup_cons.mpr ⟨fun hmem => by
    rcases List.mem_append.mp hmem with h | h
    · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, hnd12⟩
  rcases exists_perm_sending xs hnd with ⟨e, he⟩
  refine ⟨L.image (Finset.image e), ⟨e, rfl⟩, hL.image_equiv e, ?_, ?_⟩
  · have himg : ℓ₁.image e = lineOfNat m [0,1,2] := by
      have h1 := image_of_sending_slice xs e he ℓ₁ 0 3 (by omega) (fun x => by
        constructor
        · intro hx
          by_cases hxp : x = p
          · exact ⟨0, by omega, le_rfl, by omega, hxp.symm⟩
          · have hxe : x ∈ a₁ := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxp, hx⟩)
            rcases List.mem_iff_getElem.mp hxe with ⟨j, hj, rfl⟩
            refine ⟨j + 1, by omega, Nat.zero_le _, by omega, ?_⟩
            simp [xs, List.getElem_append_left hj]
        · rintro ⟨i, hi, -, hib, rfl⟩
          cases i with
          | zero => exact hp₁
          | succ j =>
            have hj : j < a₁.length := by omega
            simp only [xs, List.getElem_cons_succ, List.getElem_append_left hj]
            exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem hj)))
      exact h1
    rw [← himg]; exact Finset.mem_image_of_mem _ h₁
  · have himg : ℓ₂.image e = lineOfNat m [0,3,4] := by
      ext y; simp only [Finset.mem_image, mem_lineOfNat, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxp : x = p
        · subst hxp; left; exact he 0 (by omega)
        · have hxe : x ∈ a₂ := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxp, hx⟩)
          rcases List.mem_iff_getElem.mp hxe with ⟨j, hj, rfl⟩
          have hval : (e (xs[j + 3]'(by omega))).1 = j + 3 := he (j + 3) (by omega)
          have hget : xs[j + 3]'(by omega) = a₂[j] := by
            have hge : a₁.length ≤ j + 2 := by omega
            simp [xs, List.getElem_append_right hge, hlen1]
          rw [hget] at hval; omega
      · intro hy
        rcases hy with hy0 | hy3 | hy4
        · exact ⟨p, hp₂, Fin.ext (by rw [hy0]; exact he 0 (by omega))⟩
        · have h3 : 3 < xs.length := by omega
          have hget : xs[3] = a₂[0]'(by omega) := by
            simp [xs, List.getElem_append_right (show a₁.length ≤ 2 by omega), hlen1]
          refine ⟨xs[3], ?_, Fin.ext (by rw [hy3]; exact he 3 h3)⟩
          rw [hget]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _))
        · have h4 : 4 < xs.length := by omega
          have hget : xs[4] = a₂[1]'(by omega) := by
            simp [xs, List.getElem_append_right (show a₁.length ≤ 3 by omega), hlen1]
          refine ⟨xs[4], ?_, Fin.ext (by rw [hy4]; exact he 4 h4)⟩
          rw [hget]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _))
    rw [← himg]; exact Finset.mem_image_of_mem _ h₂

private lemma relabel_three_star {m : ℕ} {L : Finset (Finset (Fin m))}
    (hL : IsRank3LineSys m L) {ℓ₁ ℓ₂ ℓ₃ : Finset (Fin m)} {p : Fin m}
    (h₁ : ℓ₁ ∈ L) (h₂ : ℓ₂ ∈ L) (h₃ : ℓ₃ ∈ L)
    (hne12 : ℓ₁ ≠ ℓ₂) (hne13 : ℓ₁ ≠ ℓ₃) (hne23 : ℓ₂ ≠ ℓ₃)
    (hc₁ : ℓ₁.card = 3) (hc₂ : ℓ₂.card = 3) (hc₃ : ℓ₃.card = 3)
    (hp₁ : p ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hp₃ : p ∈ ℓ₃) :
    ∃ L', LineSysIso L L' ∧ IsRank3LineSys m L' ∧
      lineOfNat m [0,1,2] ∈ L' ∧ lineOfNat m [0,3,4] ∈ L' ∧ lineOfNat m [0,5,6] ∈ L' := by
  have hdisj : ∀ {A B : Finset (Fin m)}, A ∈ L → B ∈ L → A ≠ B → p ∈ A → p ∈ B →
      Disjoint (A.erase p) (B.erase p) := fun {A B} hA hB hAB hpA hpB => by
    have hinter : A ∩ B = {p} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpA, hpB⟩))
        (by simpa using hL.line_inter A hA B hB hAB)).symm
    exact Finset.disjoint_left.mpr fun x hxA hxB => by
      have hm : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxA, Finset.mem_of_mem_erase hxB⟩
      rw [hinter, Finset.mem_singleton] at hm
      exact (Finset.mem_erase.mp hxA).1 hm
  have hd12 := hdisj h₁ h₂ hne12 hp₁ hp₂
  have hd13 := hdisj h₁ h₃ hne13 hp₁ hp₃
  have hd23 := hdisj h₂ h₃ hne23 hp₂ hp₃
  let a₁ := (ℓ₁.erase p).toList
  let a₂ := (ℓ₂.erase p).toList
  let a₃ := (ℓ₃.erase p).toList
  let xs := p :: (a₁ ++ (a₂ ++ a₃))
  have hlen1 : a₁.length = 2 := by simp [a₁, Finset.card_erase_of_mem hp₁, hc₁]
  have hlen2 : a₂.length = 2 := by simp [a₂, Finset.card_erase_of_mem hp₂, hc₂]
  have hlen3 : a₃.length = 2 := by simp [a₃, Finset.card_erase_of_mem hp₃, hc₃]
  have hlen : xs.length = 7 := by simp [xs, hlen1, hlen2, hlen3]
  have hnd23 : (a₂ ++ a₃).Nodup := List.nodup_append.mpr
    ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun x hx y hy hxy => by
      subst hxy; exact Finset.disjoint_left.mp hd23 (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)⟩
  have hnd123 : (a₁ ++ (a₂ ++ a₃)).Nodup := List.nodup_append.mpr
    ⟨Finset.nodup_toList _, hnd23, fun x hx y hy hxy => by
      subst hxy
      rcases List.mem_append.mp hy with h | h
      · exact Finset.disjoint_left.mp hd12 (Finset.mem_toList.mp hx) (Finset.mem_toList.mp h)
      · exact Finset.disjoint_left.mp hd13 (Finset.mem_toList.mp hx) (Finset.mem_toList.mp h)⟩
  have hnd : xs.Nodup := List.nodup_cons.mpr ⟨fun hmem => by
    rcases List.mem_append.mp hmem with h | h
    · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
    · rcases List.mem_append.mp h with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, hnd123⟩
  rcases exists_perm_sending xs hnd with ⟨e, he⟩
  have h_img_branch : ∀ (ℓ : Finset (Fin m)) (k : ℕ) (hk : k + 2 < xs.length),
      p ∈ ℓ →
      (∀ x ∈ ℓ.erase p, x = xs[k + 1]'(by omega) ∨ x = xs[k + 2]'hk) →
      (xs[k + 1]'(by omega) ∈ ℓ ∧ xs[k + 2]'hk ∈ ℓ) →
      ℓ.image e = lineOfNat m [0, k + 1, k + 2] := fun ℓ k hk hpℓ hsub ⟨hm1, hm2⟩ => by
    ext y; simp only [Finset.mem_image, mem_lineOfNat, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxp : x = p
      · subst hxp; left; exact he 0 (by omega)
      · rcases hsub x (Finset.mem_erase.mpr ⟨hxp, hx⟩) with rfl | rfl
        · right; left; exact he (k + 1) (by omega)
        · right; right; exact he (k + 2) hk
    · rintro (hy0 | hy1 | hy2)
      · exact ⟨p, hpℓ, Fin.ext (by rw [hy0]; exact he 0 (by omega))⟩
      · exact ⟨xs[k + 1]'(by omega), hm1, Fin.ext (by rw [hy1]; exact he (k + 1) (by omega))⟩
      · exact ⟨xs[k + 2]'hk, hm2, Fin.ext (by rw [hy2]; exact he (k + 2) hk)⟩
  have hxs1 : xs[1]'(by omega) = a₁[0]'(by omega) := by simp [xs, List.getElem_append_left (by omega : 0 < a₁.length)]
  have hxs2 : xs[2]'(by omega) = a₁[1]'(by omega) := by simp [xs, List.getElem_append_left (by omega : 1 < a₁.length)]
  have hxs3 : xs[3]'(by omega) = a₂[0]'(by omega) := by
    simp [xs, List.getElem_append_right (by omega : a₁.length ≤ 2), hlen1,
      List.getElem_append_left (by omega : 0 < a₂.length)]
  have hxs4 : xs[4]'(by omega) = a₂[1]'(by omega) := by
    simp [xs, List.getElem_append_right (by omega : a₁.length ≤ 3), hlen1,
      List.getElem_append_left (by omega : 1 < a₂.length)]
  have hxs5 : xs[5]'(by omega) = a₃[0]'(by omega) := by
    simp [xs, List.getElem_append_right (by omega : a₁.length ≤ 4), hlen1,
      List.getElem_append_right (by omega : a₂.length ≤ 2), hlen2]
  have hxs6 : xs[6]'(by omega) = a₃[1]'(by omega) := by
    simp [xs, List.getElem_append_right (by omega : a₁.length ≤ 5), hlen1,
      List.getElem_append_right (by omega : a₂.length ≤ 3), hlen2]
  have hmem2 : ∀ (s : Finset (Fin m)) (l : List (Fin m)) (_hl : l = s.toList) (hlenl : l.length = 2),
      ∀ x ∈ s, x = l[0]'(by omega) ∨ x = l[1]'(by omega) := fun s l hl hlenl x hx => by
    have hx' : x ∈ l := hl ▸ Finset.mem_toList.mpr hx
    rcases List.mem_iff_getElem.mp hx' with ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl
  refine ⟨L.image (Finset.image e), ⟨e, rfl⟩, hL.image_equiv e, ?_, ?_, ?_⟩
  · have himg := h_img_branch ℓ₁ 0 (by omega) hp₁
      (fun x hx => by rw [hxs1, hxs2]; exact hmem2 _ a₁ rfl hlen1 x hx)
      ⟨by rw [hxs1]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)),
       by rw [hxs2]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _))⟩
    rw [← himg]; exact Finset.mem_image_of_mem _ h₁
  · have himg := h_img_branch ℓ₂ 2 (by omega) hp₂
      (fun x hx => by rw [hxs3, hxs4]; exact hmem2 _ a₂ rfl hlen2 x hx)
      ⟨by rw [hxs3]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)),
       by rw [hxs4]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _))⟩
    rw [← himg]; exact Finset.mem_image_of_mem _ h₂
  · have himg := h_img_branch ℓ₃ 4 (by omega) hp₃
      (fun x hx => by rw [hxs5, hxs6]; exact hmem2 _ a₃ rfl hlen3 x hx)
      ⟨by rw [hxs5]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)),
       by rw [hxs6]; exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _))⟩
    rw [← himg]; exact Finset.mem_image_of_mem _ h₃

/-! #### Pure-Nat Bitmask Single-Line Lemmas (`m = 5, 6, 7`) -/

private lemma no_third_line_m5_bool :
    ((List.range 32).all (fun a =>
      !(popcountNat 5 a == 3 &&
        interCountNat 5 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 5 a (maskOfListNat [0,3,4]) ≤ 1))) = true := by
  decide

private lemma no_third_line_m6_disj_bool :
    ((List.range 64).all (fun a =>
      !(popcountNat 6 a == 3 &&
        interCountNat 6 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 6 a (maskOfListNat [3,4,5]) ≤ 1))) = true := by
  decide

private lemma m6_k4_extra_bool :
    ((List.range 64).all (fun a =>
      !(3 ≤ popcountNat 6 a && popcountNat 6 a < 6 &&
        interCountNat 6 a (maskOfListNat [0,1,2,3]) ≤ 1) ||
      ([maskOfListNat [0,4,5], maskOfListNat [1,4,5],
        maskOfListNat [2,4,5], maskOfListNat [3,4,5]].contains a))) = true := by
  decide

private lemma m6_k3_extra_bool :
    ((List.range 64).all (fun a =>
      !(popcountNat 6 a == 3 &&
        interCountNat 6 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 6 a (maskOfListNat [0,3,4]) ≤ 1) ||
      ([maskOfListNat [1,3,5], maskOfListNat [1,4,5],
        maskOfListNat [2,3,5], maskOfListNat [2,4,5]].contains a))) = true := by
  decide

private lemma m7_k5_extra_bool :
    ((List.range 128).all (fun a =>
      !(3 ≤ popcountNat 7 a && popcountNat 7 a ≤ 5 &&
        interCountNat 7 a (maskOfListNat [0,1,2,3,4]) ≤ 1) ||
      ([maskOfListNat [0,5,6], maskOfListNat [1,5,6], maskOfListNat [2,5,6],
        maskOfListNat [3,5,6], maskOfListNat [4,5,6]].contains a))) = true := by
  decide

private lemma m7_k4_extra_bool :
    ((List.range 128).all (fun a =>
      !(3 ≤ popcountNat 7 a && popcountNat 7 a ≤ 4 &&
        interCountNat 7 a (maskOfListNat [0,1,2,3]) ≤ 1) ||
      ([maskOfListNat [0,4,5,6], maskOfListNat [1,4,5,6],
        maskOfListNat [2,4,5,6], maskOfListNat [3,4,5,6],
        maskOfListNat [4,5,6],
        maskOfListNat [0,4,5], maskOfListNat [1,4,5], maskOfListNat [2,4,5], maskOfListNat [3,4,5],
        maskOfListNat [0,4,6], maskOfListNat [1,4,6], maskOfListNat [2,4,6], maskOfListNat [3,4,6],
        maskOfListNat [0,5,6], maskOfListNat [1,5,6], maskOfListNat [2,5,6], maskOfListNat [3,5,6]
       ].contains a))) = true := by
  decide

private lemma m7_k3_star_extra_bool :
    ((List.range 128).all (fun a =>
      !(popcountNat 7 a == 3 &&
        interCountNat 7 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [0,3,4]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [0,5,6]) ≤ 1) ||
      ([maskOfListNat [1,3,5], maskOfListNat [1,3,6], maskOfListNat [1,4,5], maskOfListNat [1,4,6],
        maskOfListNat [2,3,5], maskOfListNat [2,3,6], maskOfListNat [2,4,5], maskOfListNat [2,4,6]
       ].contains a))) = true := by
  decide

private lemma m7_k3_inter_no0_extra_bool :
    ((List.range 128).all (fun a =>
      !(popcountNat 7 a == 3 && a % 2 == 0 &&
        interCountNat 7 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [0,3,4]) ≤ 1) ||
      ([maskOfListNat [1,5,6], maskOfListNat [2,5,6], maskOfListNat [3,5,6], maskOfListNat [4,5,6],
        maskOfListNat [1,3,5], maskOfListNat [1,3,6], maskOfListNat [1,4,5], maskOfListNat [1,4,6],
        maskOfListNat [2,3,5], maskOfListNat [2,3,6], maskOfListNat [2,4,5], maskOfListNat [2,4,6]
       ].contains a))) = true := by
  decide

private lemma m7_k3_B1_extra_bool :
    ((List.range 128).all (fun a =>
      !(popcountNat 7 a == 3 && a % 2 == 0 && (a / 2) % 2 == 0 &&
        interCountNat 7 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [0,3,4]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [1,5,6]) ≤ 1) ||
      ([maskOfListNat [2,3,5], maskOfListNat [2,3,6],
        maskOfListNat [2,4,5], maskOfListNat [2,4,6]].contains a))) = true := by
  decide

private lemma m7_k3_B2_extra_bool :
    ((List.range 128).all (fun a =>
      !(popcountNat 7 a == 3 && a % 2 == 0 && (a / 2) % 2 == 0 && (a / 8) % 2 == 0 &&
        interCountNat 7 a (maskOfListNat [0,1,2]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [0,3,4]) ≤ 1 &&
        interCountNat 7 a (maskOfListNat [1,3,5]) ≤ 1) ||
      ([maskOfListNat [2,5,6], maskOfListNat [4,5,6],
        maskOfListNat [2,4,5], maskOfListNat [2,4,6]].contains a))) = true := by
  decide

/-! #### Constructive Lookup Tables for `6K3`, `7K4`, and `7A` -/

private def cands6K3 : List (List ℕ) := [[1,3,5],[1,4,5],[2,3,5],[2,4,5]]

private def linesOfMask6K3 (mask : ℕ) : List (List ℕ) :=
  [[0,1,2],[0,3,4]] ++
    ((List.range 4).filter (fun i => (mask / 2 ^ i) % 2 == 1)).map (fun i => cands6K3.getD i [])

private def validMask6K3 (mask : ℕ) : Bool :=
  let ls := linesOfMask6K3 mask
  (List.range ls.length).all (fun i =>
    (List.range ls.length).all (fun j =>
      !(i < j) || interCountNat 6 (maskOfListNat (ls.getD i [])) (maskOfListNat (ls.getD j [])) ≤ 1))

private def solve6K3 (mask : ℕ) : ℕ × List ℕ :=
  match mask with
  | 0 => (3, [0, 1, 2, 3, 4, 5])
  | 1 => (4, [0, 1, 2, 3, 4, 5])
  | 2 => (4, [0, 1, 2, 4, 3, 5])
  | 4 => (4, [0, 2, 1, 3, 4, 5])
  | 6 => (5, [0, 1, 2, 3, 4, 5])
  | 8 => (4, [0, 2, 1, 4, 3, 5])
  | 9 => (5, [0, 1, 2, 4, 3, 5])
  | _ => (3, [0, 1, 2, 3, 4, 5])

private lemma solve6K3_sound :
    ((List.range 16).all (fun mask =>
      !(validMask6K3 mask) ||
      let (idx, p) := solve6K3 mask
      idx < (modelsNat 6).length &&
      isPermNat 6 p &&
      lsBoundedNat 6 (linesOfMask6K3 mask) &&
      isLineSysImageNat p (linesOfMask6K3 mask) ((modelsNat 6).getD idx []))) = true := by
  decide

private def lines7K4 (c1 c2 c3 : ℕ) : List (List ℕ) :=
  [[0,1,2,3]] ++
    (if c1 < 4 then [[c1,4,5]] else []) ++
    (if c2 < 4 then [[c2,4,6]] else []) ++
    (if c3 < 4 then [[c3,5,6]] else [])

private def valid7K4 (c1 c2 c3 : ℕ) : Bool :=
  (!(c1 < 4 && c2 < 4) || c1 != c2) &&
  (!(c1 < 4 && c3 < 4) || c1 != c3) &&
  (!(c2 < 4 && c3 < 4) || c2 != c3)

private def perm4Send (cs : List ℕ) : List ℕ :=
  let order := cs ++ ([0,1,2,3].filter (fun x => !(cs.contains x)))
  [0,1,2,3].map (fun x =>
    if order.getD 0 0 == x then 0
    else if order.getD 1 0 == x then 1
    else if order.getD 2 0 == x then 2
    else 3)

private def solve7K4 (c1 c2 c3 : ℕ) : ℕ × List ℕ :=
  match decide (c1 < 4), decide (c2 < 4), decide (c3 < 4) with
  | false, false, false => (2, [0,1,2,3,4,5,6])
  | true, false, false => (3, perm4Send [c1] ++ [4,5,6])
  | false, true, false => (3, perm4Send [c2] ++ [4,6,5])
  | false, false, true => (3, perm4Send [c3] ++ [6,4,5])
  | true, true, false => (4, perm4Send [c1,c2] ++ [4,5,6])
  | true, false, true => (4, perm4Send [c1,c3] ++ [5,4,6])
  | false, true, true => (4, perm4Send [c2,c3] ++ [5,6,4])
  | true, true, true => (5, perm4Send [c1,c2,c3] ++ [4,5,6])

private lemma solve7K4_sound :
    ((List.range 5).all (fun c1 =>
      (List.range 5).all (fun c2 =>
        (List.range 5).all (fun c3 =>
          !(valid7K4 c1 c2 c3) ||
          let (idx, p) := solve7K4 c1 c2 c3
          idx < (modelsNat 7).length &&
          isPermNat 7 p &&
          lsBoundedNat 7 (lines7K4 c1 c2 c3) &&
          isLineSysImageNat p (lines7K4 c1 c2 c3) ((modelsNat 7).getD idx []))))) = true := by
  decide

private def cands7A : List (List ℕ) :=
  [[1,3,5],[1,3,6],[1,4,5],[1,4,6],[2,3,5],[2,3,6],[2,4,5],[2,4,6]]

private def linesOfMask7A (mask : ℕ) : List (List ℕ) :=
  [[0,1,2],[0,3,4],[0,5,6]] ++
    ((List.range 8).filter (fun i => (mask / 2 ^ i) % 2 == 1)).map (fun i => cands7A.getD i [])

private def validMask7A (mask : ℕ) : Bool :=
  let ls := linesOfMask7A mask
  (List.range ls.length).all (fun i =>
    (List.range ls.length).all (fun j =>
      !(i < j) || interCountNat 7 (maskOfListNat (ls.getD i [])) (maskOfListNat (ls.getD j [])) ≤ 1))

private def solve7A (mask : ℕ) : ℕ × List ℕ :=
  match mask with
  | 0 => (16, [0, 1, 2, 3, 4, 5, 6])
  | 1 => (17, [0, 1, 2, 3, 4, 5, 6])
  | 2 => (17, [0, 1, 2, 3, 4, 6, 5])
  | 4 => (17, [0, 1, 2, 4, 3, 5, 6])
  | 6 => (19, [0, 1, 2, 3, 4, 6, 5])
  | 8 => (17, [0, 1, 2, 4, 3, 6, 5])
  | 9 => (19, [0, 1, 2, 3, 4, 5, 6])
  | 16 => (17, [0, 2, 1, 3, 4, 5, 6])
  | 18 => (19, [0, 3, 4, 1, 2, 6, 5])
  | 20 => (19, [0, 3, 4, 6, 5, 1, 2])
  | 22 => (20, [0, 1, 2, 3, 4, 6, 5])
  | 24 => (18, [0, 1, 2, 4, 3, 6, 5])
  | 32 => (17, [0, 2, 1, 3, 4, 6, 5])
  | 33 => (19, [0, 3, 4, 1, 2, 5, 6])
  | 36 => (18, [0, 1, 2, 4, 3, 5, 6])
  | 40 => (19, [0, 3, 4, 6, 5, 2, 1])
  | 41 => (20, [0, 1, 2, 3, 4, 5, 6])
  | 64 => (17, [0, 2, 1, 4, 3, 5, 6])
  | 65 => (19, [0, 3, 4, 5, 6, 1, 2])
  | 66 => (18, [0, 1, 2, 3, 4, 6, 5])
  | 72 => (19, [0, 3, 4, 2, 1, 6, 5])
  | 73 => (20, [0, 1, 2, 4, 3, 6, 5])
  | 96 => (19, [0, 2, 1, 3, 4, 6, 5])
  | 97 => (20, [0, 2, 1, 3, 4, 6, 5])
  | 104 => (20, [0, 2, 1, 4, 3, 5, 6])
  | 105 => (21, [0, 1, 2, 3, 4, 5, 6])
  | 128 => (17, [0, 2, 1, 4, 3, 6, 5])
  | 129 => (18, [0, 1, 2, 3, 4, 5, 6])
  | 130 => (19, [0, 3, 4, 5, 6, 2, 1])
  | 132 => (19, [0, 3, 4, 2, 1, 5, 6])
  | 134 => (20, [0, 1, 2, 4, 3, 5, 6])
  | 144 => (19, [0, 2, 1, 3, 4, 5, 6])
  | 146 => (20, [0, 2, 1, 3, 4, 5, 6])
  | 148 => (20, [0, 2, 1, 4, 3, 6, 5])
  | 150 => (21, [0, 1, 2, 3, 4, 6, 5])
  | _ => (16, [0, 1, 2, 3, 4, 5, 6])

private lemma solve7A_sound :
    ((List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let mask := 16 * hi + lo
        !(validMask7A mask) ||
        let (idx, p) := solve7A mask
        idx < (modelsNat 7).length &&
        isPermNat 7 p &&
        lsBoundedNat 7 (linesOfMask7A mask) &&
        isLineSysImageNat p (linesOfMask7A mask) ((modelsNat 7).getD idx [])))) = true := by
  decide

/-! #### Small Explicit Permutation Witnesses for Remaining Subcases -/

private lemma perm_swap_check :
    (isPermNat 6 [0,1,2,3,4,5] &&
     isPermNat 6 [1,0,2,3,4,5] && isPermNat 6 [2,1,0,3,4,5] && isPermNat 6 [3,1,2,0,4,5] &&
     isPermNat 7 [0,1,2,3,4,5,6] &&
     isPermNat 7 [1,0,2,3,4,5,6] && isPermNat 7 [2,1,0,3,4,5,6] &&
     isPermNat 7 [3,1,2,0,4,5,6] && isPermNat 7 [4,1,2,3,0,5,6] &&
     isPermNat 7 [0,2,1,3,4,5,6] && isPermNat 7 [0,3,4,1,2,5,6] && isPermNat 7 [0,4,3,1,2,5,6] &&
     isPermNat 7 [0,1,2,4,3,5,6] && isPermNat 7 [0,1,2,3,4,6,5] && isPermNat 7 [0,1,2,4,3,6,5] &&
     isPermNat 7 [0,2,1,4,3,5,6] && isPermNat 7 [0,2,1,3,4,6,5] && isPermNat 7 [0,2,1,4,3,6,5] &&
     isPermNat 7 [2,0,1,3,5,4,6]) = true := by
  decide

private lemma lineSysIso_of_nat {m k : ℕ} (L : Finset (Finset (Fin m)))
    (ls : List (List ℕ)) (p : List ℕ)
    (hEq : L = linesOfNat m ls)
    (hp : isPermNat m p = true) (hb : lsBoundedNat m ls = true)
    (himg : isLineSysImageNat p ls ((modelsNat m).getD k []) = true) :
    LineSysIso L (modelLines m k) :=
  ⟨equivOfPermNat p hp, by rw [hEq]; exact linesOfNat_image_of_bool p hp ls _ hb himg⟩

/-! #### Classification Theorems `m = 3, 4, 5, 6, 7` -/

theorem classify_simple_m3 {L : Finset (Finset (Fin 3))} (hL : IsRank3LineSys 3 L) :
    ∃ k < (modelsNat 3).length, LineSysIso L (modelLines 3 k) := by
  refine ⟨0, by decide, ?_⟩
  have hEmpty : L = ∅ := by
    ext ℓ; simp only [Finset.notMem_empty, iff_false]
    intro hℓ
    have h1 := hL.line_card ℓ hℓ
    have h2 := hL.line_proper ℓ hℓ
    omega
  rw [hEmpty]
  exact LineSysIso.refl _

theorem classify_simple_m4 {L : Finset (Finset (Fin 4))} (hL : IsRank3LineSys 4 L) :
    ∃ k < (modelsNat 4).length, LineSysIso L (modelLines 4 k) := by
  by_cases hE : L = ∅
  · exact ⟨0, by decide, hE ▸ LineSysIso.refl _⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨ℓ, hℓ⟩
    have hcard : ℓ.card = 3 := by
      have := hL.line_card ℓ hℓ; have := hL.line_proper ℓ hℓ; omega
    rcases relabel_one_line hL hℓ hcard with ⟨L', hiso, hL', hmem⟩
    change lineOfNat 4 [0,1,2] ∈ L' at hmem
    have hEq : L' = modelLines 4 1 := by
      ext s
      simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · intro hs
        by_contra hne
        have h1 := hL'.line_card s hs
        have h2 := hL'.line_inter s hs (lineOfNat 4 [0,1,2]) hmem hne
        have h3 : (lineOfNat 4 [0,1,2]).card = 3 := by decide
        have h4 : (s ∪ lineOfNat 4 [0,1,2]).card ≤ 4 :=
          (Finset.card_le_univ _).trans (by simp)
        have h5 := Finset.card_union_add_card_inter s (lineOfNat 4 [0,1,2])
        omega
      · rintro rfl; exact hmem
    exact ⟨1, by decide, hEq ▸ hiso⟩

theorem classify_simple_m5 {L : Finset (Finset (Fin 5))} (hL : IsRank3LineSys 5 L) :
    ∃ k < (modelsNat 5).length, LineSysIso L (modelLines 5 k) := by
  by_cases h4 : ∃ ℓ ∈ L, ℓ.card = 4
  · rcases h4 with ⟨ℓ, hℓ, hc⟩
    rcases relabel_one_line hL hℓ hc with ⟨L', hiso, hL', hmem⟩
    change lineOfNat 5 [0,1,2,3] ∈ L' at hmem
    have hEq : L' = modelLines 5 3 := by
      ext s
      simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · intro hs
        by_contra hne
        have h1 := hL'.line_card s hs
        have h2 := hL'.line_inter s hs (lineOfNat 5 [0,1,2,3]) hmem hne
        have h3 : (lineOfNat 5 [0,1,2,3]).card = 4 := by decide
        have h4 : (s ∪ lineOfNat 5 [0,1,2,3]).card ≤ 5 :=
          (Finset.card_le_univ _).trans (by simp)
        have h5 := Finset.card_union_add_card_inter s (lineOfNat 5 [0,1,2,3])
        omega
      · rintro rfl; exact hmem
    exact ⟨3, by decide, hEq ▸ hiso⟩
  · have hall3 : ∀ ℓ ∈ L, ℓ.card = 3 := fun ℓ hℓ => by
      have h1 := hL.line_card ℓ hℓ; have h2 := hL.line_proper ℓ hℓ
      have h3 : ℓ.card ≠ 4 := fun h => h4 ⟨ℓ, hℓ, h⟩; omega
    by_cases hE : L = ∅
    · exact ⟨0, by decide, hE ▸ LineSysIso.refl _⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨ℓ₁, hℓ₁⟩
      by_cases h2 : ∃ ℓ₂ ∈ L, ℓ₂ ≠ ℓ₁
      · rcases h2 with ⟨ℓ₂, hℓ₂, hne⟩
        have hc₁ := hall3 ℓ₁ hℓ₁
        have hc₂ := hall3 ℓ₂ hℓ₂
        have hnonempty : (ℓ₁ ∩ ℓ₂).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h5 := Finset.card_union_add_card_inter ℓ₁ ℓ₂
          have h6 : (ℓ₁ ∪ ℓ₂).card ≤ 5 := (Finset.card_le_univ _).trans (by simp)
          rw [hempty, Finset.card_empty] at h5; omega
        rcases hnonempty with ⟨p, hp⟩
        rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
        rcases relabel_two_inter hL hℓ₁ hℓ₂ hne.symm hc₁ hc₂ hp₁ hp₂ with
          ⟨L', hiso, hL', hm1, hm2⟩
        have hEq : L' = modelLines 5 2 := by
          ext s
          simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
            List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.notMem_empty, or_false]
          constructor
          · intro hs
            by_contra hnot
            push Not at hnot
            have hsc : s.card = 3 := by
              rcases hiso with ⟨e, rfl⟩
              rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
              rw [Finset.card_image_of_injective _ e.injective]; exact hall3 t ht
            have hi1 := hL'.line_inter s hs _ hm1 hnot.1
            have hi2 := hL'.line_inter s hs _ hm2 hnot.2
            have hbool := no_third_line_m5_bool
            simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le] at hbool
            have hlt : maskOfFinset s < 32 := maskOfFinset_lt s
            rw [card_eq_popcountNat] at hsc
            rw [card_inter_eq_interCountNat,
              maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
            rw [card_inter_eq_interCountNat,
              maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
            rcases hbool (maskOfFinset s) hlt with (h | h) | h <;> omega
          · rintro (rfl | rfl)
            · exact hm1
            · exact hm2
        exact ⟨2, by decide, hEq ▸ hiso⟩
      · rcases relabel_one_line hL hℓ₁ (hall3 ℓ₁ hℓ₁) with ⟨L', hiso, -, hmem⟩
        change lineOfNat 5 [0,1,2] ∈ L' at hmem
        have hEq : L' = modelLines 5 1 := by
          rcases hiso with ⟨e, rfl⟩
          ext s
          simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
            List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.notMem_empty, or_false]
          constructor
          · intro hs
            rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
            have hteq : t = ℓ₁ := by by_contra hne; exact h2 ⟨t, ht, hne⟩
            rcases Finset.mem_image.mp hmem with ⟨u, hu, huEq⟩
            have hueq : u = ℓ₁ := by by_contra hne; exact h2 ⟨u, hu, hne⟩
            rw [hteq, ← hueq, huEq]
          · rintro rfl; exact hmem
        exact ⟨1, by decide, hEq ▸ hiso⟩

theorem classify_simple_m6 {L : Finset (Finset (Fin 6))} (hL : IsRank3LineSys 6 L) :
    ∃ k < (modelsNat 6).length, LineSysIso L (modelLines 6 k) := by
  by_cases h5 : ∃ ℓ ∈ L, ℓ.card = 5
  · rcases h5 with ⟨ℓ, hℓ, hc⟩
    rcases relabel_one_line hL hℓ hc with ⟨L', hiso, hL', hmem⟩
    change lineOfNat 6 [0,1,2,3,4] ∈ L' at hmem
    have hEq : L' = modelLines 6 8 := by
      ext s
      simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · intro hs
        by_contra hne
        have h1 := hL'.line_card s hs
        have h2 := hL'.line_inter s hs (lineOfNat 6 [0,1,2,3,4]) hmem hne
        have h3 : (lineOfNat 6 [0,1,2,3,4]).card = 5 := by decide
        have h4 : (s ∪ lineOfNat 6 [0,1,2,3,4]).card ≤ 6 := (Finset.card_le_univ _).trans (by simp)
        have h5 := Finset.card_union_add_card_inter s (lineOfNat 6 [0,1,2,3,4])
        omega
      · rintro rfl; exact hmem
    exact ⟨8, by decide, hEq ▸ hiso⟩
  · by_cases h4 : ∃ ℓ ∈ L, ℓ.card = 4
    · rcases h4 with ⟨ℓ, hℓ, hc⟩
      rcases relabel_one_line hL hℓ hc with ⟨L', hiso, hL', hmem⟩
      change lineOfNat 6 [0,1,2,3] ∈ L' at hmem
      have hextra : ∀ s ∈ L', s ≠ lineOfNat 6 [0,1,2,3] →
          s = lineOfNat 6 [0,4,5] ∨ s = lineOfNat 6 [1,4,5] ∨
          s = lineOfNat 6 [2,4,5] ∨ s = lineOfNat 6 [3,4,5] := fun s hs hne => by
        have hc1 := hL'.line_card s hs
        have hc2 := hL'.line_proper s hs
        have hi := hL'.line_inter s hs (lineOfNat 6 [0,1,2,3]) hmem hne
        rw [card_eq_popcountNat] at hc1 hc2
        rw [card_inter_eq_interCountNat,
          maskOfFinset_lineOfNat [0,1,2,3] (by decide) (by decide)] at hi
        have hbool := m6_k4_extra_bool
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt,
          list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
        rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with ((h | h) | h) | hm
        · omega
        · omega
        · omega
        · rcases hm with h | h | h | h
          · left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,4,5] (by decide) (by decide)).symm)
          · right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5] (by decide) (by decide)).symm)
          · right; right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)
          · right; right; right; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,4,5] (by decide) (by decide)).symm)
      by_cases hother : ∃ s ∈ L', s ≠ lineOfNat 6 [0,1,2,3]
      · rcases hother with ⟨s₀, hs₀, hne₀⟩
        have huniq : ∀ s ∈ L', s ≠ lineOfNat 6 [0,1,2,3] → s = s₀ := fun s hs hne => by
          by_contra hss
          have hi := hL'.line_inter s hs s₀ hs₀ hss
          rcases hextra s hs hne with rfl | rfl | rfl | rfl <;>
            rcases hextra s₀ hs₀ hne₀ with rfl | rfl | rfl | rfl <;>
            first | exact hss rfl | exact absurd hi (by decide)
        have hL'eq : L' = {lineOfNat 6 [0,1,2,3], s₀} := by
          ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hs
            by_cases h : s = lineOfNat 6 [0,1,2,3]
            · left; exact h
            · right; exact huniq s hs h
          · rintro (rfl | rfl)
            · exact hmem
            · exact hs₀
        refine ⟨7, by decide, hiso.trans ?_⟩
        rcases hextra s₀ hs₀ hne₀ with rfl | rfl | rfl | rfl
        · exact lineSysIso_of_nat L' [[0,1,2,3],[0,4,5]] [0,1,2,3,4,5]
            (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
        · exact lineSysIso_of_nat L' [[0,1,2,3],[1,4,5]] [1,0,2,3,4,5]
            (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
        · exact lineSysIso_of_nat L' [[0,1,2,3],[2,4,5]] [2,1,0,3,4,5]
            (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
        · exact lineSysIso_of_nat L' [[0,1,2,3],[3,4,5]] [3,1,2,0,4,5]
            (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
      · have hEq : L' = modelLines 6 6 := by
          ext s
          simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
            List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.notMem_empty, or_false]
          exact ⟨fun hs => by by_contra hne; exact hother ⟨s, hs, hne⟩, fun h => h ▸ hmem⟩
        exact ⟨6, by decide, hEq ▸ hiso⟩
    · have hall3 : ∀ ℓ ∈ L, ℓ.card = 3 := fun ℓ hℓ => by
        have h1 := hL.line_card ℓ hℓ; have h2 := hL.line_proper ℓ hℓ
        have h3 : ℓ.card ≠ 5 := fun h => h5 ⟨ℓ, hℓ, h⟩
        have h4' : ℓ.card ≠ 4 := fun h => h4 ⟨ℓ, hℓ, h⟩; omega
      by_cases hE : L = ∅
      · exact ⟨0, by decide, hE ▸ LineSysIso.refl _⟩
      · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨ℓ₁, hℓ₁⟩
        by_cases h2 : ∃ ℓ₂ ∈ L, ℓ₂ ≠ ℓ₁
        · by_cases hdisj : ∃ a ∈ L, ∃ b ∈ L, Disjoint a b
          · rcases hdisj with ⟨a, ha, b, hb, hab⟩
            rcases relabel_two_disjoint hL ha hb (hall3 a ha) (hall3 b hb) hab with
              ⟨L', hiso, hL', hm1, hm2⟩
            have hEq : L' = modelLines 6 2 := by
              ext s
              simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.notMem_empty, or_false]
              constructor
              · intro hs
                by_contra hnot; push Not at hnot
                have hsc : s.card = 3 := by
                  rcases hiso with ⟨e, rfl⟩
                  rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                  rw [Finset.card_image_of_injective _ e.injective]; exact hall3 t ht
                have hi1 := hL'.line_inter s hs _ hm1 hnot.1
                have hi2 := hL'.line_inter s hs _ hm2 hnot.2
                rw [card_eq_popcountNat] at hsc
                rw [card_inter_eq_interCountNat,
                  maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
                rw [card_inter_eq_interCountNat,
                  maskOfFinset_lineOfNat [3,4,5] (by decide) (by decide)] at hi2
                have hbool := no_third_line_m6_disj_bool
                simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
                  beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le] at hbool
                rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with (h | h) | h <;> omega
              · rintro (rfl | rfl); exact hm1; exact hm2
            exact ⟨2, by decide, hEq ▸ hiso⟩
          · rcases h2 with ⟨ℓ₂, hℓ₂, hne⟩
            have hnonempty : (ℓ₁ ∩ ℓ₂).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              exact hdisj ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, Finset.disjoint_iff_inter_eq_empty.mpr hempty⟩
            rcases hnonempty with ⟨p, hp⟩
            rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
            rcases relabel_two_inter hL hℓ₁ hℓ₂ hne.symm (hall3 ℓ₁ hℓ₁) (hall3 ℓ₂ hℓ₂) hp₁ hp₂ with
              ⟨L', hiso, hL', hm1, hm2⟩
            have hall3' : ∀ s ∈ L', s.card = 3 := fun s hs => by
              rcases hiso with ⟨e, rfl⟩
              rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
              rw [Finset.card_image_of_injective _ e.injective]; exact hall3 t ht
            let mask : ℕ :=
              (if lineOfNat 6 [1,3,5] ∈ L' then 1 else 0) +
              (if lineOfNat 6 [1,4,5] ∈ L' then 2 else 0) +
              (if lineOfNat 6 [2,3,5] ∈ L' then 4 else 0) +
              (if lineOfNat 6 [2,4,5] ∈ L' then 8 else 0)
            have hmask_lt : mask < 16 := by dsimp [mask]; split_ifs <;> omega
            have hmask_bit : ∀ i < 4,
                ((mask / 2 ^ i) % 2 = 1 ↔ lineOfNat 6 (cands6K3.getD i []) ∈ L') := by
              intro i hi
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;>
                · dsimp [mask, cands6K3]; split_ifs <;> simp_all
            have hL'_eq : L' = linesOfNat 6 (linesOfMask6K3 mask) := by
              ext s
              simp only [linesOfNat, linesOfMask6K3, List.map_append, List.toFinset_append,
                Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
                List.mem_range, beq_iff_eq]
              constructor
              · intro hs
                by_cases h1 : s = lineOfNat 6 [0,1,2]
                · left; simp [h1]
                · by_cases h2 : s = lineOfNat 6 [0,3,4]
                  · left; simp [h2]
                  · right
                    have hsc := hall3' s hs
                    have hi1 := hL'.line_inter s hs _ hm1 h1
                    have hi2 := hL'.line_inter s hs _ hm2 h2
                    rw [card_eq_popcountNat] at hsc
                    rw [card_inter_eq_interCountNat,
                      maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
                    rw [card_inter_eq_interCountNat,
                      maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
                    have hbool := m6_k3_extra_bool
                    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                      Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
                      list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
                    rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with ((h | h) | h) | hm
                    · omega
                    · omega
                    · omega
                    · rcases hm with h | h | h | h
                      · have hsEq : s = lineOfNat 6 [1,3,5] :=
                          maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,3,5] (by decide) (by decide)).symm)
                        refine ⟨[1,3,5], ⟨0, ⟨by omega, (hmask_bit 0 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
                      · have hsEq : s = lineOfNat 6 [1,4,5] :=
                          maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5] (by decide) (by decide)).symm)
                        refine ⟨[1,4,5], ⟨1, ⟨by omega, (hmask_bit 1 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
                      · have hsEq : s = lineOfNat 6 [2,3,5] :=
                          maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,5] (by decide) (by decide)).symm)
                        refine ⟨[2,3,5], ⟨2, ⟨by omega, (hmask_bit 2 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
                      · have hsEq : s = lineOfNat 6 [2,4,5] :=
                          maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)
                        refine ⟨[2,4,5], ⟨3, ⟨by omega, (hmask_bit 3 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · rintro (h | ⟨ℓ, ⟨i, ⟨hi, hbit⟩, rfl⟩, rfl⟩)
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with ⟨_, (rfl | rfl), rfl⟩; exact hm1; exact hm2
                · exact (hmask_bit i hi).mp hbit
            have hvalid : validMask6K3 mask = true := by
              unfold validMask6K3
              simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, decide_eq_true_eq]
              intro i hi j hj
              by_cases hij : i < j
              · right
                let ls := linesOfMask6K3 mask
                have hli_mem : lineOfNat 6 (ls.getD i []) ∈ L' := by
                  rw [hL'_eq, linesOfNat, List.mem_toFinset, List.mem_map]
                  exact ⟨ls.getD i [], by rw [list_getD_eq _ _ _ hi]; exact List.getElem_mem hi, rfl⟩
                have hlj_mem : lineOfNat 6 (ls.getD j []) ∈ L' := by
                  rw [hL'_eq, linesOfNat, List.mem_toFinset, List.mem_map]
                  exact ⟨ls.getD j [], by rw [list_getD_eq _ _ _ hj]; exact List.getElem_mem hj, rfl⟩
                have hneij : lineOfNat 6 (ls.getD i []) ≠ lineOfNat 6 (ls.getD j []) := by
                  have hnd_all : (([0,1,2] :: [0,3,4] :: cands6K3).map (lineOfNat 6)).Nodup := by decide
                  have hsub_ls : ls.Sublist ([0,1,2] :: [0,3,4] :: cands6K3) := by
                    dsimp [ls, linesOfMask6K3, cands6K3]
                    refine List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ?_)
                    have : ∀ l : List ℕ, l.Sublist [0,1,2,3] →
                        (l.map (fun k => cands6K3.getD k [])).Sublist cands6K3 := fun l hl => by
                      have hEq : cands6K3 = [0,1,2,3].map (fun k => cands6K3.getD k []) := by decide
                      conv_rhs => rw [hEq]
                      exact hl.map _
                    exact this _ (List.filter_sublist)
                  have hnd_ls : (ls.map (lineOfNat 6)).Nodup := hnd_all.sublist (hsub_ls.map _)
                  rw [list_getD_eq _ _ _ hi, list_getD_eq _ _ _ hj]
                  intro hEq
                  have := (List.Nodup.getElem_inj_iff hnd_ls).mp
                    (by simp only [List.getElem_map]; exact hEq :
                      (ls.map (lineOfNat 6))[i]'(by simpa using hi) =
                      (ls.map (lineOfNat 6))[j]'(by simpa using hj))
                  omega
                have hbound_all : ∀ ℓ ∈ ls, (∀ x ∈ ℓ, x < 6) ∧ ℓ.Nodup := fun ℓ hℓ => by
                  have hsub : ℓ ∈ ([0,1,2] :: [0,3,4] :: cands6K3) := by
                    simp only [ls, linesOfMask6K3, List.mem_append, List.mem_cons,
                      List.not_mem_nil, or_false, List.mem_map, List.mem_filter, List.mem_range] at hℓ
                    rcases hℓ with (rfl | rfl) | ⟨k, ⟨hk4, -⟩, rfl⟩
                    · simp
                    · simp
                    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                      rcases this with rfl | rfl | rfl | rfl <;> simp [cands6K3]
                  simp only [cands6K3, List.mem_cons, List.not_mem_nil, or_false] at hsub
                  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have hbi := hbound_all (ls.getD i []) (by rw [list_getD_eq _ _ _ hi]; exact List.getElem_mem hi)
                have hbj := hbound_all (ls.getD j []) (by rw [list_getD_eq _ _ _ hj]; exact List.getElem_mem hj)
                have hinter := hL'.line_inter _ hli_mem _ hlj_mem hneij
                rw [card_inter_eq_interCountNat,
                  maskOfFinset_lineOfNat _ hbi.1 hbi.2,
                  maskOfFinset_lineOfNat _ hbj.1 hbj.2] at hinter
                exact hinter
              · left; exact hij
            have hsound := solve6K3_sound
            simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
              Bool.and_eq_true, decide_eq_true_eq] at hsound
            have hrow := (hsound mask hmask_lt).resolve_left (by simp [hvalid])
            refine ⟨(solve6K3 mask).1, hrow.1.1.1, hiso.trans ?_⟩
            exact lineSysIso_of_nat L' (linesOfMask6K3 mask) (solve6K3 mask).2 hL'_eq
              hrow.1.1.2 hrow.1.2 hrow.2
        · rcases relabel_one_line hL hℓ₁ (hall3 ℓ₁ hℓ₁) with ⟨L', hiso, -, hmem⟩
          change lineOfNat 6 [0,1,2] ∈ L' at hmem
          have hEq : L' = modelLines 6 1 := by
            rcases hiso with ⟨e, rfl⟩
            ext s
            simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
              List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_insert, Finset.notMem_empty, or_false]
            constructor
            · intro hs
              rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
              have hteq : t = ℓ₁ := by by_contra hne; exact h2 ⟨t, ht, hne⟩
              rcases Finset.mem_image.mp hmem with ⟨u, hu, huEq⟩
              have hueq : u = ℓ₁ := by by_contra hne; exact h2 ⟨u, hu, hne⟩
              rw [hteq, ← hueq, huEq]
            · rintro rfl; exact hmem
          exact ⟨1, by decide, hEq ▸ hiso⟩

private lemma classify_m7_k5 {L : Finset (Finset (Fin 7))} (hL : IsRank3LineSys 7 L)
    (hno6 : ∀ ℓ ∈ L, ℓ.card ≤ 5) (h5 : ∃ ℓ ∈ L, ℓ.card = 5) :
    ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) := by
  rcases h5 with ⟨ℓ, hℓ, hc⟩
  rcases relabel_one_line hL hℓ hc with ⟨L', hiso, hL', hmem⟩
  change lineOfNat 7 [0,1,2,3,4] ∈ L' at hmem
  have hno6' : ∀ s ∈ L', s.card ≤ 5 := fun s hs => by
    rcases hiso with ⟨e, rfl⟩; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]; exact hno6 t ht
  have hextra : ∀ s ∈ L', s ≠ lineOfNat 7 [0,1,2,3,4] →
      s = lineOfNat 7 [0,5,6] ∨ s = lineOfNat 7 [1,5,6] ∨ s = lineOfNat 7 [2,5,6] ∨
      s = lineOfNat 7 [3,5,6] ∨ s = lineOfNat 7 [4,5,6] := fun s hs hne => by
    have hc1 := hL'.line_card s hs
    have hc2 := hno6' s hs
    have hi := hL'.line_inter s hs (lineOfNat 7 [0,1,2,3,4]) hmem hne
    rw [card_eq_popcountNat] at hc1 hc2
    rw [card_inter_eq_interCountNat,
      maskOfFinset_lineOfNat [0,1,2,3,4] (by decide) (by decide)] at hi
    have hbool := m7_k5_extra_bool
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
      list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
    rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with ((h | h) | h) | hm
    · omega
    · omega
    · omega
    · rcases hm with h | h | h | h | h
      · left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,5,6] (by decide) (by decide)).symm)
      · right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,5,6] (by decide) (by decide)).symm)
      · right; right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,5,6] (by decide) (by decide)).symm)
      · right; right; right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,5,6] (by decide) (by decide)).symm)
      · right; right; right; right; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [4,5,6] (by decide) (by decide)).symm)
  by_cases hother : ∃ s ∈ L', s ≠ lineOfNat 7 [0,1,2,3,4]
  · rcases hother with ⟨s₀, hs₀, hne₀⟩
    have huniq : ∀ s ∈ L', s ≠ lineOfNat 7 [0,1,2,3,4] → s = s₀ := fun s hs hne => by
      by_contra hss
      have hi := hL'.line_inter s hs s₀ hs₀ hss
      rcases hextra s hs hne with rfl | rfl | rfl | rfl | rfl <;>
        rcases hextra s₀ hs₀ hne₀ with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hss rfl | exact absurd hi (by decide)
    have hL'eq : L' = {lineOfNat 7 [0,1,2,3,4], s₀} := by
      ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hs => by by_cases h : s = lineOfNat 7 [0,1,2,3,4]; · left; exact h
                          · right; exact huniq s hs h,
             fun h => h.elim (fun he => he ▸ hmem) (fun he => he ▸ hs₀)⟩
    refine ⟨1, by decide, hiso.trans ?_⟩
    rcases hextra s₀ hs₀ hne₀ with rfl | rfl | rfl | rfl | rfl
    · exact lineSysIso_of_nat L' [[0,1,2,3,4],[0,5,6]] [0,1,2,3,4,5,6]
        (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
    · exact lineSysIso_of_nat L' [[0,1,2,3,4],[1,5,6]] [1,0,2,3,4,5,6]
        (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
    · exact lineSysIso_of_nat L' [[0,1,2,3,4],[2,5,6]] [2,1,0,3,4,5,6]
        (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
    · exact lineSysIso_of_nat L' [[0,1,2,3,4],[3,5,6]] [3,1,2,0,4,5,6]
        (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
    · exact lineSysIso_of_nat L' [[0,1,2,3,4],[4,5,6]] [4,1,2,3,0,5,6]
        (by rw [hL'eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
  · have hEq : L' = modelLines 7 0 := by
      ext s
      simp only [modelLines, modelsNat, List.getD_cons_zero, linesOfNat,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      exact ⟨fun hs => by by_contra hne; exact hother ⟨s, hs, hne⟩, fun h => h ▸ hmem⟩
    exact ⟨0, by decide, hEq ▸ hiso⟩

private lemma m7_k4_extra_mem {L' : Finset (Finset (Fin 7))} (hL' : IsRank3LineSys 7 L')
    (hle4 : ∀ s ∈ L', s.card ≤ 4) (hmem : lineOfNat 7 [0,1,2,3] ∈ L')
    (s : Finset (Fin 7)) (hs : s ∈ L') (hne : s ≠ lineOfNat 7 [0,1,2,3]) :
    s ∈ ([ [0,4,5,6], [1,4,5,6], [2,4,5,6], [3,4,5,6], [4,5,6],
           [0,4,5], [1,4,5], [2,4,5], [3,4,5],
           [0,4,6], [1,4,6], [2,4,6], [3,4,6],
           [0,5,6], [1,5,6], [2,5,6], [3,5,6] ].map (lineOfNat 7)) := by
  have hc1 := hL'.line_card s hs
  have hc2 := hle4 s hs
  have hi := hL'.line_inter s hs (lineOfNat 7 [0,1,2,3]) hmem hne
  rw [card_eq_popcountNat] at hc1 hc2
  rw [card_inter_eq_interCountNat,
    maskOfFinset_lineOfNat [0,1,2,3] (by decide) (by decide)] at hi
  have hbool := m7_k4_extra_bool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
    list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
  rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with ((h | h) | h) | hm
  · omega
  · omega
  · omega
  · simp only [List.mem_map]
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨[0,4,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,4,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[1,4,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[2,4,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[3,4,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,4,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[4,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [4,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[0,4,5], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,4,5] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[1,4,5], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[2,4,5], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[3,4,5], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,4,5] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[0,4,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,4,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[1,4,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[2,4,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[3,4,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,4,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[0,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [0,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[1,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[2,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,5,6] (by decide) (by decide)).symm)).symm⟩
    · exact ⟨[3,5,6], by simp, (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,5,6] (by decide) (by decide)).symm)).symm⟩

private lemma m7_k4_456_excl {L' : Finset (Finset (Fin 7))} (hL' : IsRank3LineSys 7 L')
    (hle4 : ∀ s ∈ L', s.card ≤ 4) (hmem : lineOfNat 7 [0,1,2,3] ∈ L')
    (s₀ : Finset (Fin 7)) (hs₀ : s₀ ∈ L')
    (hbig : s₀ ∈ ([ [0,4,5,6], [1,4,5,6], [2,4,5,6], [3,4,5,6], [4,5,6] ].map (lineOfNat 7))) :
    L' = {lineOfNat 7 [0,1,2,3], s₀} := by
  ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hs
    by_cases h0 : s = lineOfNat 7 [0,1,2,3]
    · left; exact h0
    · right
      by_contra hss
      have hi := hL'.line_inter s hs s₀ hs₀ hss
      have hsm := m7_k4_extra_mem hL' hle4 hmem s hs h0
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hbig hsm
      rcases hbig with ⟨b, hb, rfl⟩
      rcases hsm with ⟨a, ha, rfl⟩
      have h2le : 2 ≤ (lineOfNat 7 a ∩ lineOfNat 7 b).card := by
        have hdec : ([[0,4,5,6],[1,4,5,6],[2,4,5,6],[3,4,5,6],[4,5,6]].all (fun l2 =>
          [[0,4,5,6],[1,4,5,6],[2,4,5,6],[3,4,5,6],[4,5,6],
           [0,4,5],[1,4,5],[2,4,5],[3,4,5],
           [0,4,6],[1,4,6],[2,4,6],[3,4,6],
           [0,5,6],[1,5,6],[2,5,6],[3,5,6]].all (fun l1 =>
            2 ≤ interCountNat 7 (maskOfListNat l1) (maskOfListNat l2)))) = true := by decide
        simp only [List.all_eq_true, decide_eq_true_eq] at hdec
        have hboundA : (∀ x ∈ a, x < 7) ∧ a.Nodup := by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hboundB : (∀ x ∈ b, x < 7) ∧ b.Nodup := by
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [card_inter_eq_interCountNat,
          maskOfFinset_lineOfNat a hboundA.1 hboundA.2,
          maskOfFinset_lineOfNat b hboundB.1 hboundB.2]
        exact hdec b (by simp [hb]) a (by simp [ha])
      omega
  · rintro (rfl | rfl); exact hmem; exact hs₀

private lemma m7_k4_small_branch {L' : Finset (Finset (Fin 7))} (hL' : IsRank3LineSys 7 L')
    (hle4 : ∀ s ∈ L', s.card ≤ 4) (hmem : lineOfNat 7 [0,1,2,3] ∈ L')
    (hb0 : lineOfNat 7 [0,4,5,6] ∉ L') (hb1 : lineOfNat 7 [1,4,5,6] ∉ L')
    (hb2 : lineOfNat 7 [2,4,5,6] ∉ L') (hb3 : lineOfNat 7 [3,4,5,6] ∉ L')
    (hb456 : lineOfNat 7 [4,5,6] ∉ L') :
    ∃ k < (modelsNat 7).length, LineSysIso L' (modelLines 7 k) := by
  let pickC (p q : ℕ) : ℕ :=
    if lineOfNat 7 [0,p,q] ∈ L' then 0
    else if lineOfNat 7 [1,p,q] ∈ L' then 1
    else if lineOfNat 7 [2,p,q] ∈ L' then 2
    else if lineOfNat 7 [3,p,q] ∈ L' then 3
    else 4
  have hpair_uniq : ∀ (p q : ℕ), (p = 4 ∧ q = 5 ∨ p = 4 ∧ q = 6 ∨ p = 5 ∧ q = 6) →
      ∀ (a b : ℕ), a < 4 → b < 4 → a ≠ b →
      lineOfNat 7 [a,p,q] ∈ L' → lineOfNat 7 [b,p,q] ∈ L' → False := by
    intro p q hpq a b ha hb hab hmA hmB
    have hneAB : lineOfNat 7 [a,p,q] ≠ lineOfNat 7 [b,p,q] := fun h => by
      have hm : (⟨a, by omega⟩ : Fin 7) ∈ lineOfNat 7 [a,p,q] := mem_lineOfNat.mpr (by simp)
      rw [h, mem_lineOfNat] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hi := hL'.line_inter _ hmA _ hmB hneAB
    have hp_in : (⟨p, by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega⟩ : Fin 7) ∈
        lineOfNat 7 [a,p,q] ∩ lineOfNat 7 [b,p,q] :=
      Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩
    have hq_in : (⟨q, by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega⟩ : Fin 7) ∈
        lineOfNat 7 [a,p,q] ∩ lineOfNat 7 [b,p,q] :=
      Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩
    have hpqne : (⟨p, by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega⟩ : Fin 7) ≠
        ⟨q, by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have h2le : 2 ≤ (lineOfNat 7 [a,p,q] ∩ lineOfNat 7 [b,p,q]).card :=
      Finset.one_lt_card.mpr ⟨_, hp_in, _, hq_in, hpqne⟩
    omega
  have hpick_lt : ∀ p q, pickC p q < 5 := fun p q => by dsimp [pickC]; split_ifs <;> omega
  have hpick_mem : ∀ p q, pickC p q < 4 → lineOfNat 7 [pickC p q, p, q] ∈ L' := by
    intro p q hlt; dsimp [pickC] at hlt ⊢; split_ifs at hlt ⊢ <;> first | assumption | omega
  have hpick_eq : ∀ p q, (p = 4 ∧ q = 5 ∨ p = 4 ∧ q = 6 ∨ p = 5 ∧ q = 6) →
      ∀ a < 4, lineOfNat 7 [a, p, q] ∈ L' → pickC p q = a := by
    intro p q hpq a ha hma
    by_contra hne
    have hlt : pickC p q < 4 := by
      dsimp [pickC]; split_ifs <;> try omega
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> contradiction
    exact hpair_uniq p q hpq (pickC p q) a hlt ha hne (hpick_mem p q hlt) hma
  have hcross_ne : ∀ (a p₁ q₁ p₂ q₂ : ℕ), a < 4 →
      (p₁ = 4 ∧ q₁ = 5 ∧ p₂ = 4 ∧ q₂ = 6 ∨
       p₁ = 4 ∧ q₁ = 5 ∧ p₂ = 5 ∧ q₂ = 6 ∨
       p₁ = 4 ∧ q₁ = 6 ∧ p₂ = 5 ∧ q₂ = 6) →
      lineOfNat 7 [a,p₁,q₁] ∈ L' → lineOfNat 7 [a,p₂,q₂] ∈ L' → False := by
    intro a p₁ q₁ p₂ q₂ ha hcases hm1 hm2
    have hne12 : lineOfNat 7 [a,p₁,q₁] ≠ lineOfNat 7 [a,p₂,q₂] := by
      intro hEq
      rcases hcases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · have hm : (⟨5, by omega⟩ : Fin 7) ∈ lineOfNat 7 [a,4,5] := mem_lineOfNat.mpr (by simp)
        rw [hEq, mem_lineOfNat] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      · have hm : (⟨4, by omega⟩ : Fin 7) ∈ lineOfNat 7 [a,4,5] := mem_lineOfNat.mpr (by simp)
        rw [hEq, mem_lineOfNat] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      · have hm : (⟨4, by omega⟩ : Fin 7) ∈ lineOfNat 7 [a,4,6] := mem_lineOfNat.mpr (by simp)
        rw [hEq, mem_lineOfNat] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    have hi := hL'.line_inter _ hm1 _ hm2 hne12
    rcases hcases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · have h2le : 2 ≤ (lineOfNat 7 [a,4,5] ∩ lineOfNat 7 [a,4,6]).card :=
        Finset.one_lt_card.mpr ⟨⟨a, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          ⟨4, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
      omega
    · have h2le : 2 ≤ (lineOfNat 7 [a,4,5] ∩ lineOfNat 7 [a,5,6]).card :=
        Finset.one_lt_card.mpr ⟨⟨a, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          ⟨5, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
      omega
    · have h2le : 2 ≤ (lineOfNat 7 [a,4,6] ∩ lineOfNat 7 [a,5,6]).card :=
        Finset.one_lt_card.mpr ⟨⟨a, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          ⟨6, by omega⟩, Finset.mem_inter.mpr ⟨mem_lineOfNat.mpr (by simp), mem_lineOfNat.mpr (by simp)⟩,
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
      omega
  obtain ⟨c1, hc1_def⟩ : ∃ x : ℕ, x = pickC 4 5 := ⟨pickC 4 5, rfl⟩
  obtain ⟨c2, hc2_def⟩ : ∃ x : ℕ, x = pickC 4 6 := ⟨pickC 4 6, rfl⟩
  obtain ⟨c3, hc3_def⟩ : ∃ x : ℕ, x = pickC 5 6 := ⟨pickC 5 6, rfl⟩
  have hc1_lt : c1 < 5 := hc1_def ▸ hpick_lt 4 5
  have hc2_lt : c2 < 5 := hc2_def ▸ hpick_lt 4 6
  have hc3_lt : c3 < 5 := hc3_def ▸ hpick_lt 5 6
  have hc1_mem : c1 < 4 → lineOfNat 7 [c1, 4, 5] ∈ L' := fun h => hc1_def ▸ hpick_mem 4 5 (hc1_def ▸ h)
  have hc2_mem : c2 < 4 → lineOfNat 7 [c2, 4, 6] ∈ L' := fun h => hc2_def ▸ hpick_mem 4 6 (hc2_def ▸ h)
  have hc3_mem : c3 < 4 → lineOfNat 7 [c3, 5, 6] ∈ L' := fun h => hc3_def ▸ hpick_mem 5 6 (hc3_def ▸ h)
  have hc1_eq : ∀ a < 4, lineOfNat 7 [a, 4, 5] ∈ L' → c1 = a := fun a ha hma =>
    hc1_def.trans (hpick_eq 4 5 (Or.inl ⟨rfl,rfl⟩) a ha hma)
  have hc2_eq : ∀ a < 4, lineOfNat 7 [a, 4, 6] ∈ L' → c2 = a := fun a ha hma =>
    hc2_def.trans (hpick_eq 4 6 (Or.inr (Or.inl ⟨rfl,rfl⟩)) a ha hma)
  have hc3_eq : ∀ a < 4, lineOfNat 7 [a, 5, 6] ∈ L' → c3 = a := fun a ha hma =>
    hc3_def.trans (hpick_eq 5 6 (Or.inr (Or.inr ⟨rfl,rfl⟩)) a ha hma)
  have hvalid : valid7K4 c1 c2 c3 = true := by
    unfold valid7K4
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, bne_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h12 : c1 < 4 ∧ c2 < 4
      · right; intro hEq
        exact hcross_ne c1 4 5 4 6 h12.1 (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
          (hc1_mem h12.1) (hEq ▸ hc2_mem h12.2)
      · left; omega
    · by_cases h13 : c1 < 4 ∧ c3 < 4
      · right; intro hEq
        exact hcross_ne c1 4 5 5 6 h13.1 (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
          (hc1_mem h13.1) (hEq ▸ hc3_mem h13.2)
      · left; omega
    · by_cases h23 : c2 < 4 ∧ c3 < 4
      · right; intro hEq
        exact hcross_ne c2 4 6 5 6 h23.1 (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))
          (hc2_mem h23.1) (hEq ▸ hc3_mem h23.2)
      · left; omega
  have hb1_in : ∀ a < 4, lineOfNat 7 [a, 4, 5] ∈ L' →
      ∃ ℓ ∈ lines7K4 c1 c2 c3, lineOfNat 7 ℓ = lineOfNat 7 [a, 4, 5] := fun a ha hma => by
    have hc := hc1_eq a ha hma
    exact ⟨[c1, 4, 5], by simp [lines7K4, hc, ha], by rw [hc]⟩
  have hb2_in : ∀ a < 4, lineOfNat 7 [a, 4, 6] ∈ L' →
      ∃ ℓ ∈ lines7K4 c1 c2 c3, lineOfNat 7 ℓ = lineOfNat 7 [a, 4, 6] := fun a ha hma => by
    have hc := hc2_eq a ha hma
    exact ⟨[c2, 4, 6], by simp [lines7K4, hc, ha], by rw [hc]⟩
  have hb3_in : ∀ a < 4, lineOfNat 7 [a, 5, 6] ∈ L' →
      ∃ ℓ ∈ lines7K4 c1 c2 c3, lineOfNat 7 ℓ = lineOfNat 7 [a, 5, 6] := fun a ha hma => by
    have hc := hc3_eq a ha hma
    exact ⟨[c3, 5, 6], by simp [lines7K4, hc, ha], by rw [hc]⟩
  have hL'_eq : L' = linesOfNat 7 (lines7K4 c1 c2 c3) := by
    ext s
    rw [linesOfNat, List.mem_toFinset, List.mem_map]
    constructor
    · intro hs
      by_cases h0 : s = lineOfNat 7 [0,1,2,3]
      · exact ⟨[0,1,2,3], by simp [lines7K4], h0.symm⟩
      · have hsm := m7_k4_extra_mem hL' hle4 hmem s hs h0
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with ⟨a, ha, rfl⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hs hb0
        · exact absurd hs hb1
        · exact absurd hs hb2
        · exact absurd hs hb3
        · exact absurd hs hb456
        · exact hb1_in 0 (by omega) hs
        · exact hb1_in 1 (by omega) hs
        · exact hb1_in 2 (by omega) hs
        · exact hb1_in 3 (by omega) hs
        · exact hb2_in 0 (by omega) hs
        · exact hb2_in 1 (by omega) hs
        · exact hb2_in 2 (by omega) hs
        · exact hb2_in 3 (by omega) hs
        · exact hb3_in 0 (by omega) hs
        · exact hb3_in 1 (by omega) hs
        · exact hb3_in 2 (by omega) hs
        · exact hb3_in 3 (by omega) hs
    · rintro ⟨ℓ, hℓ, rfl⟩
      simp only [lines7K4, List.mem_append] at hℓ
      rcases hℓ with ((h | h) | h) | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hmem
      · split_ifs at h with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hc1_mem hlt
        · simp at h
      · split_ifs at h with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hc2_mem hlt
        · simp at h
      · split_ifs at h with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hc3_mem hlt
        · simp at h
  have hsound := solve7K4_sound
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at hsound
  have hrow := (hsound c1 hc1_lt c2 hc2_lt c3 hc3_lt).resolve_left (by rw [hvalid]; decide)
  exact ⟨(solve7K4 c1 c2 c3).1, hrow.1.1.1,
    lineSysIso_of_nat L' (lines7K4 c1 c2 c3) (solve7K4 c1 c2 c3).2 hL'_eq
      hrow.1.1.2 hrow.1.2 hrow.2⟩

private lemma classify_m7_k4 {L : Finset (Finset (Fin 7))} (hL : IsRank3LineSys 7 L)
    (hno6 : ∀ ℓ ∈ L, ℓ.card ≤ 5) (h5 : ¬ ∃ ℓ ∈ L, ℓ.card = 5) (h4 : ∃ ℓ ∈ L, ℓ.card = 4) :
    ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) := by
  rcases h4 with ⟨ℓ, hℓ, hc⟩
  rcases relabel_one_line hL hℓ hc with ⟨L', hiso, hL', hmem⟩
  change lineOfNat 7 [0,1,2,3] ∈ L' at hmem
  have hle4 : ∀ s ∈ L', s.card ≤ 4 := fun s hs => by
    rcases hiso with ⟨e, rfl⟩; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]
    have h1 := hno6 t ht; have h2 : t.card ≠ 5 := fun h => h5 ⟨t, ht, h⟩; omega
  have h456_excl := m7_k4_456_excl hL' hle4 hmem
  by_cases hb0 : lineOfNat 7 [0,4,5,6] ∈ L'
  · have hEq := h456_excl _ hb0 (by simp)
    exact ⟨7, by decide, hiso.trans (lineSysIso_of_nat L' [[0,1,2,3],[0,4,5,6]] [0,1,2,3,4,5,6]
      (by rw [hEq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide))⟩
  · by_cases hb1 : lineOfNat 7 [1,4,5,6] ∈ L'
    · have hEq := h456_excl _ hb1 (by simp)
      exact ⟨7, by decide, hiso.trans (lineSysIso_of_nat L' [[0,1,2,3],[1,4,5,6]] [1,0,2,3,4,5,6]
        (by rw [hEq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide))⟩
    · by_cases hb2 : lineOfNat 7 [2,4,5,6] ∈ L'
      · have hEq := h456_excl _ hb2 (by simp)
        exact ⟨7, by decide, hiso.trans (lineSysIso_of_nat L' [[0,1,2,3],[2,4,5,6]] [2,1,0,3,4,5,6]
          (by rw [hEq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide))⟩
      · by_cases hb3 : lineOfNat 7 [3,4,5,6] ∈ L'
        · have hEq := h456_excl _ hb3 (by simp)
          exact ⟨7, by decide, hiso.trans (lineSysIso_of_nat L' [[0,1,2,3],[3,4,5,6]] [3,1,2,0,4,5,6]
            (by rw [hEq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide))⟩
        · by_cases hb456 : lineOfNat 7 [4,5,6] ∈ L'
          · have hEq := h456_excl _ hb456 (by simp)
            exact ⟨6, by decide, hiso.trans (lineSysIso_of_nat L' [[0,1,2,3],[4,5,6]] [0,1,2,3,4,5,6]
              (by rw [hEq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide))⟩
          · rcases m7_k4_small_branch hL' hle4 hmem hb0 hb1 hb2 hb3 hb456 with ⟨k, hk, hiso'⟩
            exact ⟨k, hk, hiso.trans hiso'⟩

private lemma classify_m7_k3_star {L : Finset (Finset (Fin 7))} (hL : IsRank3LineSys 7 L)
    (hall3 : ∀ ℓ ∈ L, ℓ.card = 3) (hstar : ∃ p : Fin 7, 3 ≤ (L.filter (fun ℓ => p ∈ ℓ)).card) :
    ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) := by
  rcases hstar with ⟨p, hdeg⟩
  obtain ⟨ℓ₁, h₁, ℓ₂, h₂, ℓ₃, h₃, hne12, hne13, hne23⟩ :
      ∃ ℓ₁ ∈ L.filter (fun ℓ => p ∈ ℓ), ∃ ℓ₂ ∈ L.filter (fun ℓ => p ∈ ℓ),
      ∃ ℓ₃ ∈ L.filter (fun ℓ => p ∈ ℓ), ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃ := by
    have hpos : 0 < (L.filter (fun ℓ => p ∈ ℓ)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
    have hpos2 : 0 < ((L.filter (fun ℓ => p ∈ ℓ)).erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    rcases Finset.card_pos.mp hpos2 with ⟨b, hb⟩
    have hpos3 : 0 < (((L.filter (fun ℓ => p ∈ ℓ)).erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    rcases Finset.card_pos.mp hpos3 with ⟨c, hc⟩
    exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
      (Finset.mem_erase.mp hb).1.symm,
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm,
      (Finset.mem_erase.mp hc).1.symm⟩
  rcases Finset.mem_filter.mp h₁ with ⟨h₁L, hp₁⟩
  rcases Finset.mem_filter.mp h₂ with ⟨h₂L, hp₂⟩
  rcases Finset.mem_filter.mp h₃ with ⟨h₃L, hp₃⟩
  rcases relabel_three_star hL h₁L h₂L h₃L hne12 hne13 hne23
      (hall3 ℓ₁ h₁L) (hall3 ℓ₂ h₂L) (hall3 ℓ₃ h₃L) hp₁ hp₂ hp₃ with
    ⟨L', hiso, hL', hm1, hm2, hm3⟩
  have hall3' : ∀ s ∈ L', s.card = 3 := fun s hs => by
    rcases hiso with ⟨e, rfl⟩; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]; exact hall3 t ht
  let S : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => lineOfNat 7 (cands7A.getD i.1 []) ∈ L')
  let mask : ℕ := maskOfFinset S
  have hmask_lt : mask < 256 := maskOfFinset_lt S
  have hmask_bit : ∀ i < 8, ((mask / 2 ^ i) % 2 = 1 ↔ lineOfNat 7 (cands7A.getD i []) ∈ L') := by
    intro i hi
    have hb := bit_maskOfFinset S ⟨i, hi⟩
    change (mask / 2 ^ i) % 2 = if (⟨i, hi⟩ : Fin 8) ∈ S then 1 else 0 at hb
    rw [hb]
    by_cases hm : (⟨i, hi⟩ : Fin 8) ∈ S
    · simp only [hm, ↓reduceIte, true_iff]
      exact (Finset.mem_filter.mp hm).2
    · simp only [hm, ↓reduceIte, zero_ne_one, false_iff]
      intro hmem; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  have hL'_eq : L' = linesOfNat 7 (linesOfMask7A mask) := by
    ext s
    simp only [linesOfNat, linesOfMask7A, List.map_append, List.toFinset_append,
      Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_range, beq_iff_eq]
    constructor
    · intro hs
      by_cases h1 : s = lineOfNat 7 [0,1,2]
      · left; simp [h1]
      · by_cases h2 : s = lineOfNat 7 [0,3,4]
        · left; simp [h2]
        · by_cases h3 : s = lineOfNat 7 [0,5,6]
          · left; simp [h3]
          · right
            have hsc := hall3' s hs
            have hi1 := hL'.line_inter s hs _ hm1 h1
            have hi2 := hL'.line_inter s hs _ hm2 h2
            have hi3 := hL'.line_inter s hs _ hm3 h3
            rw [card_eq_popcountNat] at hsc
            rw [card_inter_eq_interCountNat,
              maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
            rw [card_inter_eq_interCountNat,
              maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
            rw [card_inter_eq_interCountNat,
              maskOfFinset_lineOfNat [0,5,6] (by decide) (by decide)] at hi3
            have hbool := m7_k3_star_extra_bool
            simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
              list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
            rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with (((h | h) | h) | h) | hm
            · omega
            · omega
            · omega
            · omega
            · rcases hm with h | h | h | h | h | h | h | h
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,3,5] (by decide) (by decide)).symm)
                exact ⟨[1,3,5], ⟨0, ⟨by omega, (hmask_bit 0 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,3,6] (by decide) (by decide)).symm)
                exact ⟨[1,3,6], ⟨1, ⟨by omega, (hmask_bit 1 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5] (by decide) (by decide)).symm)
                exact ⟨[1,4,5], ⟨2, ⟨by omega, (hmask_bit 2 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,6] (by decide) (by decide)).symm)
                exact ⟨[1,4,6], ⟨3, ⟨by omega, (hmask_bit 3 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,5] (by decide) (by decide)).symm)
                exact ⟨[2,3,5], ⟨4, ⟨by omega, (hmask_bit 4 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,6] (by decide) (by decide)).symm)
                exact ⟨[2,3,6], ⟨5, ⟨by omega, (hmask_bit 5 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)
                exact ⟨[2,4,5], ⟨6, ⟨by omega, (hmask_bit 6 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
              · have hsEq := maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,6] (by decide) (by decide)).symm)
                exact ⟨[2,4,6], ⟨7, ⟨by omega, (hmask_bit 7 (by omega)).mpr (hsEq ▸ hs)⟩, rfl⟩, hsEq.symm⟩
    · rintro (h | ⟨ℓ, ⟨i, ⟨hi, hbit⟩, rfl⟩, rfl⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ⟨_, (rfl | rfl | rfl), rfl⟩; exact hm1; exact hm2; exact hm3
      · exact (hmask_bit i hi).mp hbit
  have hvalid : validMask7A mask = true := by
    unfold validMask7A
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro i hi j hj
    by_cases hij : i < j
    · right
      let ls := linesOfMask7A mask
      have hli_mem : lineOfNat 7 (ls.getD i []) ∈ L' := by
        rw [hL'_eq, linesOfNat, List.mem_toFinset, List.mem_map]
        exact ⟨ls.getD i [], by rw [list_getD_eq _ _ _ hi]; exact List.getElem_mem hi, rfl⟩
      have hlj_mem : lineOfNat 7 (ls.getD j []) ∈ L' := by
        rw [hL'_eq, linesOfNat, List.mem_toFinset, List.mem_map]
        exact ⟨ls.getD j [], by rw [list_getD_eq _ _ _ hj]; exact List.getElem_mem hj, rfl⟩
      have hneij : lineOfNat 7 (ls.getD i []) ≠ lineOfNat 7 (ls.getD j []) := by
        have hnd_all : (([0,1,2] :: [0,3,4] :: [0,5,6] :: cands7A).map (lineOfNat 7)).Nodup := by decide
        have hsub_ls : ls.Sublist ([0,1,2] :: [0,3,4] :: [0,5,6] :: cands7A) := by
          dsimp [ls, linesOfMask7A, cands7A]
          refine List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ?_))
          have : ∀ l : List ℕ, l.Sublist [0,1,2,3,4,5,6,7] →
              (l.map (fun k => cands7A.getD k [])).Sublist cands7A := fun l hl => by
            have hEq : cands7A = [0,1,2,3,4,5,6,7].map (fun k => cands7A.getD k []) := by decide
            conv_rhs => rw [hEq]
            exact hl.map _
          exact this _ (List.filter_sublist)
        have hnd_ls : (ls.map (lineOfNat 7)).Nodup := hnd_all.sublist (hsub_ls.map _)
        rw [list_getD_eq _ _ _ hi, list_getD_eq _ _ _ hj]
        intro hEq
        have := (List.Nodup.getElem_inj_iff hnd_ls).mp
          (by simp only [List.getElem_map]; exact hEq :
            (ls.map (lineOfNat 7))[i]'(by simpa using hi) =
            (ls.map (lineOfNat 7))[j]'(by simpa using hj))
        omega
      have hbound_all : ∀ ℓ ∈ ls, (∀ x ∈ ℓ, x < 7) ∧ ℓ.Nodup := fun ℓ hℓ => by
        have hsub : ℓ ∈ ([0,1,2] :: [0,3,4] :: [0,5,6] :: cands7A) := by
          simp only [ls, linesOfMask7A, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map, List.mem_filter, List.mem_range] at hℓ
          rcases hℓ with (rfl | rfl | rfl) | ⟨k, ⟨hk8, -⟩, rfl⟩
          · simp
          · simp
          · simp
          · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cands7A]
        simp only [cands7A, List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hbi := hbound_all (ls.getD i []) (by rw [list_getD_eq _ _ _ hi]; exact List.getElem_mem hi)
      have hbj := hbound_all (ls.getD j []) (by rw [list_getD_eq _ _ _ hj]; exact List.getElem_mem hj)
      have hinter := hL'.line_inter _ hli_mem _ hlj_mem hneij
      rw [card_inter_eq_interCountNat,
        maskOfFinset_lineOfNat _ hbi.1 hbi.2,
        maskOfFinset_lineOfNat _ hbj.1 hbj.2] at hinter
      exact hinter
    · left; exact hij
  have hsound := solve7A_sound
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at hsound
  have hdiv : 16 * (mask / 16) + mask % 16 = mask := by omega
  have hrow := (hsound (mask / 16) (by omega) (mask % 16) (by omega)).resolve_left
    (by rw [hdiv, hvalid]; decide)
  rw [hdiv] at hrow
  refine ⟨(solve7A mask).1, hrow.1.1.1, hiso.trans ?_⟩
  exact lineSysIso_of_nat L' (linesOfMask7A mask) (solve7A mask).2 hL'_eq
    hrow.1.1.2 hrow.1.2 hrow.2

private lemma classify_m7_k3_deg2 {L : Finset (Finset (Fin 7))} (hL : IsRank3LineSys 7 L)
    (hall3 : ∀ ℓ ∈ L, ℓ.card = 3) (hdeg2 : ∀ p : Fin 7, (L.filter (fun ℓ => p ∈ ℓ)).card ≤ 2) :
    ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) := by
        by_cases hE : L = ∅
        · exact ⟨8, by decide, hE ▸ LineSysIso.refl _⟩
        · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨ℓ₁, hℓ₁⟩
          by_cases h2 : ∃ ℓ₂ ∈ L, ℓ₂ ≠ ℓ₁
          · by_cases hinter : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ (a ∩ b).Nonempty
            · rcases hinter with ⟨a, ha, b, hb, hab, ⟨p, hp⟩⟩
              rcases Finset.mem_inter.mp hp with ⟨hpa, hpb⟩
              rcases relabel_two_inter hL ha hb hab (hall3 a ha) (hall3 b hb) hpa hpb with
                ⟨L', hiso, hL', hm1, hm2⟩
              have hall3' : ∀ s ∈ L', s.card = 3 := fun s hs => by
                rcases hiso with ⟨e, rfl⟩; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                rw [Finset.card_image_of_injective _ e.injective]; exact hall3 t ht
              have hdeg2' : ∀ q : Fin 7, (L'.filter (fun s => q ∈ s)).card ≤ 2 := fun q => by
                rcases hiso with ⟨e, rfl⟩
                have hf : (L.image (Finset.image e)).filter (fun s => q ∈ s) =
                    (L.filter (fun t => e.symm q ∈ t)).image (Finset.image e) := by
                  ext s; simp only [Finset.mem_filter, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨t, ht, rfl⟩, hq⟩
                    rcases Finset.mem_image.mp hq with ⟨x, hx, hxEq⟩
                    exact ⟨t, ⟨ht, by rw [← hxEq, Equiv.symm_apply_apply]; exact hx⟩, rfl⟩
                  · rintro ⟨t, ⟨ht, hq⟩, rfl⟩
                    exact ⟨⟨t, ht, rfl⟩, by rw [← Equiv.apply_symm_apply e q]; exact Finset.mem_image_of_mem _ hq⟩
                rw [hf, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]
                exact hdeg2 (e.symm q)
              have hdeg_forbid : ∀ (L₀ : Finset (Finset (Fin 7))) (q : Fin 7) (A B C : Finset (Fin 7)),
                  (L₀.filter (fun s => q ∈ s)).card ≤ 2 →
                  A ∈ L₀ → B ∈ L₀ → C ∈ L₀ → q ∈ A → q ∈ B → q ∈ C →
                  A ≠ B → A ≠ C → B ≠ C → False := fun L₀ q A B C hd hA hB hC hqA hqB hqC hAB hAC hBC => by
                have hsub : ({A, B, C} : Finset (Finset (Fin 7))) ⊆ L₀.filter (fun s => q ∈ s) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
                have h3 : ({A, B, C} : Finset (Finset (Fin 7))).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
                    Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
                have hle := Finset.card_le_card hsub
                omega
              -- Helper: apply a perm p fixing {012,034} to move any chosen line into standard spot
              have hrelabel_perm : ∀ (L₀ : Finset (Finset (Fin 7))) (p : List ℕ)
                  (hp : isPermNat 7 p = true),
                  LineSysIso L₀ (L₀.image (Finset.image (equivOfPermNat p hp))) :=
                fun _ p hp => ⟨equivOfPermNat p hp, rfl⟩
              -- Check whether any Type P line ([1,5,6],[2,5,6],[3,5,6],[4,5,6]) is in L'
              have hB1_step : ∀ (L₁ : Finset (Finset (Fin 7))),
                  LineSysIso L L₁ → IsRank3LineSys 7 L₁ →
                  (∀ s ∈ L₁, s.card = 3) →
                  (∀ q : Fin 7, (L₁.filter (fun s => q ∈ s)).card ≤ 2) →
                  lineOfNat 7 [0,1,2] ∈ L₁ → lineOfNat 7 [0,3,4] ∈ L₁ →
                  lineOfNat 7 [1,5,6] ∈ L₁ →
                  ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) :=
                fun L₁ hiso₁ hL₁ hall3₁ hdeg₁ h012 h034 h156 => by
                have hextra1 : ∀ s ∈ L₁, s ≠ lineOfNat 7 [0,1,2] → s ≠ lineOfNat 7 [0,3,4] →
                    s ≠ lineOfNat 7 [1,5,6] →
                    s = lineOfNat 7 [2,3,5] ∨ s = lineOfNat 7 [2,3,6] ∨
                    s = lineOfNat 7 [2,4,5] ∨ s = lineOfNat 7 [2,4,6] := fun s hs h1 h2 h3 => by
                  have h0not : (0 : Fin 7) ∉ s := fun h0s =>
                    hdeg_forbid L₁ 0 _ _ s (hdeg₁ 0) h012 h034 hs
                      (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h0s
                      (by decide) h1.symm h2.symm
                  have h1not : (1 : Fin 7) ∉ s := fun h1s =>
                    hdeg_forbid L₁ 1 _ _ s (hdeg₁ 1) h012 h156 hs
                      (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h1s
                      (by decide) h1.symm h3.symm
                  have hsc := hall3₁ s hs
                  have hi1 := hL₁.line_inter s hs _ h012 h1
                  have hi2 := hL₁.line_inter s hs _ h034 h2
                  have hi3 := hL₁.line_inter s hs _ h156 h3
                  have hb0 : maskOfFinset s % 2 = 0 := by
                    have := bit_maskOfFinset s 0; simp [h0not] at this; exact this
                  have hb1 : (maskOfFinset s / 2) % 2 = 0 := by
                    have := bit_maskOfFinset s 1; simp [h1not] at this; exact this
                  rw [card_eq_popcountNat] at hsc
                  rw [card_inter_eq_interCountNat,
                    maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
                  rw [card_inter_eq_interCountNat,
                    maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
                  rw [card_inter_eq_interCountNat,
                    maskOfFinset_lineOfNat [1,5,6] (by decide) (by decide)] at hi3
                  have hbool := m7_k3_B1_extra_bool
                  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                    Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
                    list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
                  rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with (((((h | h) | h) | h) | h) | h) | hm
                  · omega
                  · omega
                  · omega
                  · omega
                  · omega
                  · omega
                  · rcases hm with h | h | h | h
                    · left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,5] (by decide) (by decide)).symm)
                    · right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,6] (by decide) (by decide)).symm)
                    · right; right; left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)
                    · right; right; right; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,6] (by decide) (by decide)).symm)
                by_cases h4th : ∃ s ∈ L₁, s ≠ lineOfNat 7 [0,1,2] ∧ s ≠ lineOfNat 7 [0,3,4] ∧ s ≠ lineOfNat 7 [1,5,6]
                · rcases h4th with ⟨s₀, hs₀, h1, h2, h3⟩
                  have huniq : ∀ s ∈ L₁, s ≠ lineOfNat 7 [0,1,2] → s ≠ lineOfNat 7 [0,3,4] →
                      s ≠ lineOfNat 7 [1,5,6] → s = s₀ := fun s hs ha1 ha2 ha3 => by
                    by_contra hss
                    have h2s : (2 : Fin 7) ∈ s := by
                      rcases hextra1 s hs ha1 ha2 ha3 with rfl | rfl | rfl | rfl <;> exact mem_lineOfNat.mpr (by decide)
                    have h2s0 : (2 : Fin 7) ∈ s₀ := by
                      rcases hextra1 s₀ hs₀ h1 h2 h3 with rfl | rfl | rfl | rfl <;> exact mem_lineOfNat.mpr (by decide)
                    exact hdeg_forbid L₁ 2 _ s₀ s (hdeg₁ 2) h012 hs₀ hs
                      (mem_lineOfNat.mpr (by decide)) h2s0 h2s h1.symm ha1.symm (Ne.symm hss)
                  have hL1eq : L₁ = {lineOfNat 7 [0,1,2], lineOfNat 7 [0,3,4], lineOfNat 7 [1,5,6], s₀} := by
                    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro hs
                      by_cases c1 : s = lineOfNat 7 [0,1,2]; · left; exact c1
                      by_cases c2 : s = lineOfNat 7 [0,3,4]; · right; left; exact c2
                      by_cases c3 : s = lineOfNat 7 [1,5,6]; · right; right; left; exact c3
                      right; right; right; exact huniq s hs c1 c2 c3
                    · rintro (rfl | rfl | rfl | rfl); exact h012; exact h034; exact h156; exact hs₀
                  refine ⟨13, by decide, hiso₁.trans ?_⟩
                  rcases hextra1 s₀ hs₀ h1 h2 h3 with rfl | rfl | rfl | rfl
                  · exact lineSysIso_of_nat L₁ [[0,1,2],[0,3,4],[1,5,6],[2,3,5]] [0,1,2,3,4,5,6]
                      (by rw [hL1eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
                  · exact lineSysIso_of_nat L₁ [[0,1,2],[0,3,4],[1,5,6],[2,3,6]] [0,1,2,3,4,6,5]
                      (by rw [hL1eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
                  · exact lineSysIso_of_nat L₁ [[0,1,2],[0,3,4],[1,5,6],[2,4,5]] [0,1,2,4,3,5,6]
                      (by rw [hL1eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
                  · exact lineSysIso_of_nat L₁ [[0,1,2],[0,3,4],[1,5,6],[2,4,6]] [0,1,2,4,3,6,5]
                      (by rw [hL1eq]; ext x; simp [linesOfNat]) (by decide) (by decide) (by decide)
                · have hL1eq : L₁ = modelLines 7 12 := by
                    ext s
                    simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_insert, Finset.notMem_empty, or_false]
                    constructor
                    · intro hs
                      by_contra hnot; push Not at hnot; exact h4th ⟨s, hs, hnot.1, hnot.2.1, hnot.2.2⟩
                    · rintro (rfl | rfl | rfl); exact h012; exact h034; exact h156
                  exact ⟨12, by decide, hL1eq ▸ hiso₁⟩
              have hpush_inv : ∀ (p : List ℕ) (hp : isPermNat 7 p = true),
                  let e := equivOfPermNat p hp
                  let L₁ := L'.image (Finset.image e)
                  LineSysIso L L₁ ∧ IsRank3LineSys 7 L₁ ∧ (∀ s ∈ L₁, s.card = 3) ∧
                  (∀ q : Fin 7, (L₁.filter (fun s => q ∈ s)).card ≤ 2) := fun p hp => by
                let e := equivOfPermNat p hp
                refine ⟨hiso.trans ⟨e, rfl⟩, hL'.image_equiv e, ?_, ?_⟩
                · intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                  rw [Finset.card_image_of_injective _ e.injective]; exact hall3' t ht
                · intro q
                  have hf : (L'.image (Finset.image e)).filter (fun s => q ∈ s) =
                      (L'.filter (fun t => e.symm q ∈ t)).image (Finset.image e) := by
                    ext s; simp only [Finset.mem_filter, Finset.mem_image]
                    constructor
                    · rintro ⟨⟨t, ht, rfl⟩, hq⟩
                      rcases Finset.mem_image.mp hq with ⟨x, hx, hxEq⟩
                      exact ⟨t, ⟨ht, by rw [← hxEq, Equiv.symm_apply_apply]; exact hx⟩, rfl⟩
                    · rintro ⟨t, ⟨ht, hq⟩, rfl⟩
                      exact ⟨⟨t, ht, rfl⟩, by rw [← Equiv.apply_symm_apply e q]; exact Finset.mem_image_of_mem _ hq⟩
                  rw [hf, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]
                  exact hdeg2' (e.symm q)
              have hline_push : ∀ (p : List ℕ) (hp : isPermNat 7 p = true) (a b : List ℕ),
                  (∀ x ∈ a, x < 7) → listSetEq (a.map (fun x => p.getD x 0)) b = true →
                  lineOfNat 7 a ∈ L' → lineOfNat 7 b ∈ L'.image (Finset.image (equivOfPermNat p hp)) := by
                intro p hp a b ha hEq hm
                rw [← lineOfNat_eq_of_listSetEq hEq, ← lineOfNat_image_equivOfPermNat p hp a ha]
                exact Finset.mem_image_of_mem _ hm
              by_cases hp1 : lineOfNat 7 [1,5,6] ∈ L'
              · exact hB1_step L' hiso hL' hall3' hdeg2' hm1 hm2 hp1
              · by_cases hp2 : lineOfNat 7 [2,5,6] ∈ L'
                · have hpi := hpush_inv [0,2,1,3,4,5,6] (by decide)
                  exact hB1_step _ hpi.1 hpi.2.1 hpi.2.2.1 hpi.2.2.2
                    (hline_push [0,2,1,3,4,5,6] (by decide) [0,1,2] [0,1,2] (by decide) (by decide) hm1)
                    (hline_push [0,2,1,3,4,5,6] (by decide) [0,3,4] [0,3,4] (by decide) (by decide) hm2)
                    (hline_push [0,2,1,3,4,5,6] (by decide) [2,5,6] [1,5,6] (by decide) (by decide) hp2)
                · by_cases hp3 : lineOfNat 7 [3,5,6] ∈ L'
                  · have hpi := hpush_inv [0,3,4,1,2,5,6] (by decide)
                    exact hB1_step _ hpi.1 hpi.2.1 hpi.2.2.1 hpi.2.2.2
                      (hline_push [0,3,4,1,2,5,6] (by decide) [0,3,4] [0,1,2] (by decide) (by decide) hm2)
                      (hline_push [0,3,4,1,2,5,6] (by decide) [0,1,2] [0,3,4] (by decide) (by decide) hm1)
                      (hline_push [0,3,4,1,2,5,6] (by decide) [3,5,6] [1,5,6] (by decide) (by decide) hp3)
                  · by_cases hp4 : lineOfNat 7 [4,5,6] ∈ L'
                    · have hpi := hpush_inv [0,3,4,2,1,5,6] (by decide)
                      exact hB1_step _ hpi.1 hpi.2.1 hpi.2.2.1 hpi.2.2.2
                        (hline_push [0,3,4,2,1,5,6] (by decide) [0,3,4] [0,1,2] (by decide) (by decide) hm2)
                        (hline_push [0,3,4,2,1,5,6] (by decide) [0,1,2] [0,3,4] (by decide) (by decide) hm1)
                        (hline_push [0,3,4,2,1,5,6] (by decide) [4,5,6] [1,5,6] (by decide) (by decide) hp4)
                    · -- Case B2: no Type P line! Every extra line is in {1,2}x{3,4}x{5,6}
                      have hB2_step : ∀ (L₁ : Finset (Finset (Fin 7))),
                          LineSysIso L L₁ → IsRank3LineSys 7 L₁ →
                          (∀ s ∈ L₁, s.card = 3) →
                          (∀ q : Fin 7, (L₁.filter (fun s => q ∈ s)).card ≤ 2) →
                          lineOfNat 7 [0,1,2] ∈ L₁ → lineOfNat 7 [0,3,4] ∈ L₁ →
                          lineOfNat 7 [1,3,5] ∈ L₁ →
                          lineOfNat 7 [2,5,6] ∉ L₁ → lineOfNat 7 [4,5,6] ∉ L₁ →
                          ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) :=
                        fun L₁ hiso₁ hL₁ hall3₁ hdeg₁ h012 h034 h135 hno256 hno456 => by
                        have hextra2 : ∀ s ∈ L₁, s ≠ lineOfNat 7 [0,1,2] → s ≠ lineOfNat 7 [0,3,4] →
                            s ≠ lineOfNat 7 [1,3,5] →
                            s = lineOfNat 7 [2,4,5] ∨ s = lineOfNat 7 [2,4,6] := fun s hs h1 h2 h3 => by
                          have h0not : (0 : Fin 7) ∉ s := fun h0s =>
                            hdeg_forbid L₁ 0 _ _ s (hdeg₁ 0) h012 h034 hs
                              (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h0s
                              (by decide) h1.symm h2.symm
                          have h1not : (1 : Fin 7) ∉ s := fun h1s =>
                            hdeg_forbid L₁ 1 _ _ s (hdeg₁ 1) h012 h135 hs
                              (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h1s
                              (by decide) h1.symm h3.symm
                          have h3not : (3 : Fin 7) ∉ s := fun h3s =>
                            hdeg_forbid L₁ 3 _ _ s (hdeg₁ 3) h034 h135 hs
                              (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h3s
                              (by decide) h2.symm h3.symm
                          have hsc := hall3₁ s hs
                          have hi1 := hL₁.line_inter s hs _ h012 h1
                          have hi2 := hL₁.line_inter s hs _ h034 h2
                          have hi3 := hL₁.line_inter s hs _ h135 h3
                          have hb0 : maskOfFinset s % 2 = 0 := by
                            have := bit_maskOfFinset s 0; simp [h0not] at this; exact this
                          have hb1 : (maskOfFinset s / 2) % 2 = 0 := by
                            have := bit_maskOfFinset s 1; simp [h1not] at this; exact this
                          have hb3 : (maskOfFinset s / 8) % 2 = 0 := by
                            have := bit_maskOfFinset s 3; simp [h3not] at this; exact this
                          rw [card_eq_popcountNat] at hsc
                          rw [card_inter_eq_interCountNat,
                            maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
                          rw [card_inter_eq_interCountNat,
                            maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
                          rw [card_inter_eq_interCountNat,
                            maskOfFinset_lineOfNat [1,3,5] (by decide) (by decide)] at hi3
                          have hbool := m7_k3_B2_extra_bool
                          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                            Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
                            list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
                          rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with ((((((h | h) | h) | h) | h) | h) | h) | hm
                          · omega
                          · omega
                          · omega
                          · omega
                          · omega
                          · omega
                          · omega
                          · rcases hm with h | h | h | h
                            · exact absurd (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,5,6] (by decide) (by decide)).symm) ▸ hs) hno256
                            · exact absurd (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [4,5,6] (by decide) (by decide)).symm) ▸ hs) hno456
                            · left; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm)
                            · right; exact maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,6] (by decide) (by decide)).symm)
                        have hnotboth : ¬ (lineOfNat 7 [2,4,5] ∈ L₁ ∧ lineOfNat 7 [2,4,6] ∈ L₁) := fun ⟨ha, hb⟩ => by
                          have hi := hL₁.line_inter _ ha _ hb (by decide)
                          exact absurd hi (by decide)
                        by_cases h245 : lineOfNat 7 [2,4,5] ∈ L₁
                        · have hL1eq : L₁ = modelLines 7 15 := by
                            ext s
                            simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                              List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                              Finset.mem_insert, Finset.notMem_empty, or_false]
                            constructor
                            · intro hs
                              by_cases c1 : s = lineOfNat 7 [0,1,2]; · left; exact c1
                              by_cases c2 : s = lineOfNat 7 [0,3,4]; · right; left; exact c2
                              by_cases c3 : s = lineOfNat 7 [1,3,5]; · right; right; left; exact c3
                              rcases hextra2 s hs c1 c2 c3 with rfl | rfl
                              · right; right; right; rfl
                              · exact absurd ⟨h245, hs⟩ hnotboth
                            · rintro (rfl | rfl | rfl | rfl); exact h012; exact h034; exact h135; exact h245
                          exact ⟨15, by decide, hL1eq ▸ hiso₁⟩
                        · by_cases h246 : lineOfNat 7 [2,4,6] ∈ L₁
                          · have hL1eq : L₁ = linesOfNat 7 [[0,1,2],[0,3,4],[1,3,5],[2,4,6]] := by
                              ext s
                              simp only [linesOfNat, List.map_cons, List.map_nil, List.toFinset_cons,
                                List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
                              constructor
                              · intro hs
                                by_cases c1 : s = lineOfNat 7 [0,1,2]; · left; exact c1
                                by_cases c2 : s = lineOfNat 7 [0,3,4]; · right; left; exact c2
                                by_cases c3 : s = lineOfNat 7 [1,3,5]; · right; right; left; exact c3
                                rcases hextra2 s hs c1 c2 c3 with rfl | rfl
                                · exact absurd hs h245
                                · right; right; right; rfl
                              · rintro (rfl | rfl | rfl | rfl); exact h012; exact h034; exact h135; exact h246
                            exact ⟨13, by decide, hiso₁.trans (lineSysIso_of_nat L₁
                              [[0,1,2],[0,3,4],[1,3,5],[2,4,6]] [2,0,1,3,5,4,6]
                              hL1eq (by decide) (by decide) (by decide))⟩
                          · have hL1eq : L₁ = modelLines 7 14 := by
                              ext s
                              simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                                List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                                Finset.mem_insert, Finset.notMem_empty, or_false]
                              constructor
                              · intro hs
                                by_cases c1 : s = lineOfNat 7 [0,1,2]; · left; exact c1
                                by_cases c2 : s = lineOfNat 7 [0,3,4]; · right; left; exact c2
                                by_cases c3 : s = lineOfNat 7 [1,3,5]; · right; right; exact c3
                                rcases hextra2 s hs c1 c2 c3 with rfl | rfl
                                · exact absurd hs h245
                                · exact absurd hs h246
                              · rintro (rfl | rfl | rfl); exact h012; exact h034; exact h135
                            exact ⟨14, by decide, hL1eq ▸ hiso₁⟩
                      have hnoTypeP_push : ∀ (p : List ℕ) (hp : isPermNat 7 p = true) (b : List ℕ),
                          (∀ x ∈ [1,5,6], x < 7) →
                          (∃ a ∈ [[1,5,6],[2,5,6],[3,5,6],[4,5,6]],
                            listSetEq (a.map (fun x => p.getD x 0)) b = true) →
                          lineOfNat 7 b ∉ L'.image (Finset.image (equivOfPermNat p hp)) := by
                        intro p hp b _ ⟨a, ha, hEq⟩ hmemB
                        rcases Finset.mem_image.mp hmemB with ⟨t, ht, htEq⟩
                        have haB : ∀ x ∈ a, x < 7 := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                          rcases ha with rfl | rfl | rfl | rfl <;> decide
                        have himgA : (lineOfNat 7 a).image (equivOfPermNat p hp) = lineOfNat 7 b := by
                          rw [lineOfNat_image_equivOfPermNat p hp a haB, lineOfNat_eq_of_listSetEq hEq]
                        have hta : t = lineOfNat 7 a :=
                          Finset.image_injective (equivOfPermNat p hp).injective (htEq.trans himgA.symm)
                        rw [hta] at ht
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                        rcases ha with rfl | rfl | rfl | rfl
                        · exact hp1 ht
                        · exact hp2 ht
                        · exact hp3 ht
                        · exact hp4 ht
                      have hB2_apply : ∀ (p : List ℕ) (hp : isPermNat 7 p = true) (c : List ℕ),
                          (∀ x ∈ c, x < 7) → lineOfNat 7 c ∈ L' →
                          listSetEq ([0,1,2].map (fun x => p.getD x 0)) [0,1,2] = true →
                          listSetEq ([0,3,4].map (fun x => p.getD x 0)) [0,3,4] = true →
                          listSetEq (c.map (fun x => p.getD x 0)) [1,3,5] = true →
                          (∃ a ∈ [[1,5,6],[2,5,6],[3,5,6],[4,5,6]], listSetEq (a.map (fun x => p.getD x 0)) [2,5,6] = true) →
                          (∃ a ∈ [[1,5,6],[2,5,6],[3,5,6],[4,5,6]], listSetEq (a.map (fun x => p.getD x 0)) [4,5,6] = true) →
                          ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) :=
                        fun p hp c hc hmc h1 h2 h3 hn1 hn2 => by
                        have hpi := hpush_inv p hp
                        exact hB2_step _ hpi.1 hpi.2.1 hpi.2.2.1 hpi.2.2.2
                          (hline_push p hp [0,1,2] [0,1,2] (by decide) h1 hm1)
                          (hline_push p hp [0,3,4] [0,3,4] (by decide) h2 hm2)
                          (hline_push p hp c [1,3,5] hc h3 hmc)
                          (hnoTypeP_push p hp [2,5,6] (by decide) hn1)
                          (hnoTypeP_push p hp [4,5,6] (by decide) hn2)
                      by_cases hq1 : lineOfNat 7 [1,3,5] ∈ L'
                      · exact hB2_apply [0,1,2,3,4,5,6] (by decide) [1,3,5] (by decide) hq1
                          (by decide) (by decide) (by decide) ⟨[2,5,6], by simp, by decide⟩ ⟨[4,5,6], by simp, by decide⟩
                      · by_cases hq2 : lineOfNat 7 [1,3,6] ∈ L'
                        · exact hB2_apply [0,1,2,3,4,6,5] (by decide) [1,3,6] (by decide) hq2
                            (by decide) (by decide) (by decide) ⟨[2,5,6], by simp, by decide⟩ ⟨[4,5,6], by simp, by decide⟩
                        · by_cases hq3 : lineOfNat 7 [1,4,5] ∈ L'
                          · exact hB2_apply [0,1,2,4,3,5,6] (by decide) [1,4,5] (by decide) hq3
                              (by decide) (by decide) (by decide) ⟨[2,5,6], by simp, by decide⟩ ⟨[3,5,6], by simp, by decide⟩
                          · by_cases hq4 : lineOfNat 7 [1,4,6] ∈ L'
                            · exact hB2_apply [0,1,2,4,3,6,5] (by decide) [1,4,6] (by decide) hq4
                                (by decide) (by decide) (by decide) ⟨[2,5,6], by simp, by decide⟩ ⟨[3,5,6], by simp, by decide⟩
                            · by_cases hq5 : lineOfNat 7 [2,3,5] ∈ L'
                              · exact hB2_apply [0,2,1,3,4,5,6] (by decide) [2,3,5] (by decide) hq5
                                  (by decide) (by decide) (by decide) ⟨[1,5,6], by simp, by decide⟩ ⟨[4,5,6], by simp, by decide⟩
                              · by_cases hq6 : lineOfNat 7 [2,3,6] ∈ L'
                                · exact hB2_apply [0,2,1,3,4,6,5] (by decide) [2,3,6] (by decide) hq6
                                    (by decide) (by decide) (by decide) ⟨[1,5,6], by simp, by decide⟩ ⟨[4,5,6], by simp, by decide⟩
                                · by_cases hq7 : lineOfNat 7 [2,4,5] ∈ L'
                                  · exact hB2_apply [0,2,1,4,3,5,6] (by decide) [2,4,5] (by decide) hq7
                                      (by decide) (by decide) (by decide) ⟨[1,5,6], by simp, by decide⟩ ⟨[3,5,6], by simp, by decide⟩
                                  · by_cases hq8 : lineOfNat 7 [2,4,6] ∈ L'
                                    · exact hB2_apply [0,2,1,4,3,6,5] (by decide) [2,4,6] (by decide) hq8
                                        (by decide) (by decide) (by decide) ⟨[1,5,6], by simp, by decide⟩ ⟨[3,5,6], by simp, by decide⟩
                                    · have hEq : L' = modelLines 7 11 := by
                                        ext s
                                        simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                                          List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                                          Finset.mem_insert, Finset.notMem_empty, or_false]
                                        constructor
                                        · intro hs
                                          by_contra hnot; push Not at hnot
                                          have h0not : (0 : Fin 7) ∉ s := fun h0s =>
                                            hdeg_forbid L' 0 _ _ s (hdeg2' 0) hm1 hm2 hs
                                              (mem_lineOfNat.mpr (by decide)) (mem_lineOfNat.mpr (by decide)) h0s
                                              (by decide) hnot.1.symm hnot.2.symm
                                          have hsc := hall3' s hs
                                          have hi1 := hL'.line_inter s hs _ hm1 hnot.1
                                          have hi2 := hL'.line_inter s hs _ hm2 hnot.2
                                          have hb0 : maskOfFinset s % 2 = 0 := by
                                            have := bit_maskOfFinset s 0; simp [h0not] at this; exact this
                                          rw [card_eq_popcountNat] at hsc
                                          rw [card_inter_eq_interCountNat,
                                            maskOfFinset_lineOfNat [0,1,2] (by decide) (by decide)] at hi1
                                          rw [card_inter_eq_interCountNat,
                                            maskOfFinset_lineOfNat [0,3,4] (by decide) (by decide)] at hi2
                                          have hbool := m7_k3_inter_no0_extra_bool
                                          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                                            Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
                                            list_contains_iff, List.mem_cons, List.not_mem_nil, or_false] at hbool
                                          rcases hbool (maskOfFinset s) (maskOfFinset_lt s) with (((h | h) | h) | h) | hm
                                          · omega
                                          · omega
                                          · omega
                                          · omega
                                          · rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
                                            · exact hp1 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,5,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hp2 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,5,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hp3 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [3,5,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hp4 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [4,5,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq1 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,3,5] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq2 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,3,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq3 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,5] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq4 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [1,4,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq5 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,5] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq6 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,3,6] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq7 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,5] (by decide) (by decide)).symm) ▸ hs)
                                            · exact hq8 (maskOfFinset_injective (h.trans (maskOfFinset_lineOfNat [2,4,6] (by decide) (by decide)).symm) ▸ hs)
                                        · rintro (rfl | rfl); exact hm1; exact hm2
                                      exact ⟨11, by decide, hEq ▸ hiso⟩
            · -- No two lines intersect: pairwise disjoint 3-sets in Fin 7 => at most 2 lines
              rcases h2 with ⟨ℓ₂, hℓ₂, hne⟩
              have hd12 : Disjoint ℓ₁ ℓ₂ := Finset.disjoint_iff_inter_eq_empty.mpr (by
                by_contra hneE
                exact hinter ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne.symm, Finset.nonempty_iff_ne_empty.mpr hneE⟩)
              rcases relabel_two_disjoint hL hℓ₁ hℓ₂ (hall3 ℓ₁ hℓ₁) (hall3 ℓ₂ hℓ₂) hd12 with
                ⟨L', hiso, -, hm1, hm2⟩
              have hmem_pair : ∀ w ∈ L, w = ℓ₁ ∨ w = ℓ₂ := fun w hw => by
                by_contra hW; push Not at hW
                have hda : Disjoint w ℓ₁ := Finset.disjoint_iff_inter_eq_empty.mpr (by
                  by_contra he; exact hinter ⟨w, hw, ℓ₁, hℓ₁, hW.1, Finset.nonempty_iff_ne_empty.mpr he⟩)
                have hdb : Disjoint w ℓ₂ := Finset.disjoint_iff_inter_eq_empty.mpr (by
                  by_contra he; exact hinter ⟨w, hw, ℓ₂, hℓ₂, hW.2, Finset.nonempty_iff_ne_empty.mpr he⟩)
                have hcard9 : (w ∪ (ℓ₁ ∪ ℓ₂)).card = 9 := by
                  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hda, hdb⟩),
                    Finset.card_union_of_disjoint hd12, hall3 w hw, hall3 ℓ₁ hℓ₁, hall3 ℓ₂ hℓ₂]
                have hle7 : (w ∪ (ℓ₁ ∪ ℓ₂)).card ≤ 7 := (Finset.card_le_univ _).trans (by simp)
                omega
              have hEq : L' = modelLines 7 10 := by
                rcases hiso with ⟨e, rfl⟩
                ext s
                simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                  List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false]
                constructor
                · intro hs
                  rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                  rcases Finset.mem_image.mp hm1 with ⟨u, hu, huEq⟩
                  rcases Finset.mem_image.mp hm2 with ⟨v, hv, hvEq⟩
                  rcases hmem_pair u hu with rfl | rfl <;> rcases hmem_pair v hv with rfl | rfl
                  · exact absurd (huEq.symm.trans hvEq) (by decide)
                  · rcases hmem_pair t ht with rfl | rfl
                    · left; exact huEq
                    · right; exact hvEq
                  · rcases hmem_pair t ht with rfl | rfl
                    · right; exact hvEq
                    · left; exact huEq
                  · exact absurd (huEq.symm.trans hvEq) (by decide)
                · rintro (rfl | rfl); exact hm1; exact hm2
              exact ⟨10, by decide, hEq ▸ hiso⟩
          · rcases relabel_one_line hL hℓ₁ (hall3 ℓ₁ hℓ₁) with ⟨L', hiso, -, hmem⟩
            change lineOfNat 7 [0,1,2] ∈ L' at hmem
            have hEq : L' = modelLines 7 9 := by
              rcases hiso with ⟨e, rfl⟩
              ext s
              simp only [modelLines, modelsNat, List.getD_cons_succ, List.getD_cons_zero, linesOfNat,
                List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.notMem_empty, or_false]
              constructor
              · intro hs
                rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
                have hteq : t = ℓ₁ := by by_contra hne; exact h2 ⟨t, ht, hne⟩
                rcases Finset.mem_image.mp hmem with ⟨u, hu, huEq⟩
                have hueq : u = ℓ₁ := by by_contra hne; exact h2 ⟨u, hu, hne⟩
                rw [hteq, ← hueq, huEq]
              · rintro rfl; exact hmem
            exact ⟨9, by decide, hEq ▸ hiso⟩

theorem classify_simple_m7_no6 {L : Finset (Finset (Fin 7))} (hL : IsRank3LineSys 7 L)
    (hno6 : ∀ ℓ ∈ L, ℓ.card ≤ 5) :
    ∃ k < (modelsNat 7).length, LineSysIso L (modelLines 7 k) := by
  by_cases h5 : ∃ ℓ ∈ L, ℓ.card = 5
  · exact classify_m7_k5 hL hno6 h5
  · by_cases h4 : ∃ ℓ ∈ L, ℓ.card = 4
    · exact classify_m7_k4 hL hno6 h5 h4
    · have hall3 : ∀ ℓ ∈ L, ℓ.card = 3 := fun ℓ hℓ => by
        have h1 := hL.line_card ℓ hℓ; have h2 := hno6 ℓ hℓ
        have h3 : ℓ.card ≠ 5 := fun h => h5 ⟨ℓ, hℓ, h⟩
        have h4' : ℓ.card ≠ 4 := fun h => h4 ⟨ℓ, hℓ, h⟩; omega
      by_cases hstar : ∃ p : Fin 7, 3 ≤ (L.filter (fun ℓ => p ∈ ℓ)).card
      · exact classify_m7_k3_star hL hall3 hstar
      · exact classify_m7_k3_deg2 hL hall3 (fun p => by by_contra h; exact hstar ⟨p, by omega⟩)

/-! ### Section 6: Positive Compositions, Normalization Tables, and Hash Separation (`n = 6, 7`) -/

def posComps : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | _, 0 => []
  | n, 1 => if 1 ≤ n then [[n]] else []
  | n, m + 2 =>
    if n < m + 2 then []
    else ((List.range (n - m - 1)).map (fun k => k + 1)).flatMap fun x =>
      (posComps (n - x) (m + 1)).map (fun rest => x :: rest)

private lemma mem_posComps : ∀ (m n : ℕ) (l : List ℕ),
    l.length = m → (∀ x ∈ l, 1 ≤ x) → l.sum = n → l ∈ posComps n m
  | 0, n, l, hlen, _, hsum => by
    cases l with
    | nil => simp only [List.sum_nil] at hsum; subst hsum; simp [posComps]
    | cons _ _ => simp at hlen
  | 1, n, l, hlen, hpos, hsum => by
    cases l with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil =>
        have ha : 1 ≤ a := hpos a List.mem_cons_self
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum
        simp [posComps, ha]
      | cons _ _ => simp at hlen
  | m + 2, n, l, hlen, hpos, hsum => by
    cases l with
    | nil => simp at hlen
    | cons a t =>
      have htlen : t.length = m + 1 := by simp at hlen; exact hlen
      have ha : 1 ≤ a := hpos a List.mem_cons_self
      have htpos : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
      have htsum_ge : m + 1 ≤ t.sum := by
        have h1 : ∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x) → u.length ≤ u.sum := by
          intro u; induction u with
          | nil => intro _; simp
          | cons b s ih =>
            intro h; simp only [List.length_cons, List.sum_cons]
            have := h b List.mem_cons_self
            have := ih (fun x hx => h x (List.mem_cons_of_mem b hx)); omega
        have := h1 t htpos; omega
      simp only [List.sum_cons] at hsum
      have hn_ge : ¬ n < m + 2 := by omega
      have ha_lt : a - 1 < n - m - 1 := by omega
      have htsum : t.sum = n - a := by omega
      have htmem : t ∈ posComps (n - a) (m + 1) := mem_posComps (m + 1) (n - a) t htlen htpos htsum
      unfold posComps
      simp only [hn_ge, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨a, ⟨a - 1, ha_lt, by omega⟩, t, htmem, rfl⟩

def isColooplessNat (m : ℕ) (w : List ℕ) (ls : List (List ℕ)) : Bool :=
  if m == 3 then w.all (fun x => 2 ≤ x)
  else (List.range m).all (fun x =>
    let compl := (List.range m).filter (fun y => y != x)
    !(ls.any (fun ℓ => listSetEq ℓ compl)) || 2 ≤ w.getD x 0)

private lemma isColooplessNat_of_wls {n m k : ℕ} {w : Fin m → ℕ}
    (hwls : IsColooplessWLS n m w (modelLines m k)) :
    isColooplessNat m ((List.finRange m).map w) ((modelsNat m).getD k []) = true := by
  let wL := (List.finRange m).map w
  have hwL : ∀ x : Fin m, wL.getD x.1 0 = w x := fun x => by
    rw [list_getD_eq _ _ _ (by simp [wL])]
    simp [wL]
  unfold isColooplessNat
  split_ifs with hm3
  · have hm : m = 3 := by simpa using hm3
    simp only [List.all_eq_true, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    rintro _ ⟨x, rfl⟩; exact hwls.no_coloop_3 hm x
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    intro x hx
    by_cases h2 : 2 ≤ wL.getD x 0
    · right; exact h2
    · left
      rw [List.any_eq_false]
      intro ℓ hℓ hEq
      have hset : lineOfNat m ℓ = Finset.univ.erase (⟨x, hx⟩ : Fin m) := by
        rw [lineOfNat_eq_of_listSetEq hEq]
        ext y; simp only [mem_lineOfNat, List.mem_filter, List.mem_range, bne_iff_ne,
          Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨_, hne⟩ => fun h => hne (congrArg Fin.val h), fun hne => ⟨y.2, Fin.val_ne_of_ne hne⟩⟩
      have hmem : Finset.univ.erase (⟨x, hx⟩ : Fin m) ∈ modelLines m k := by
        rw [← hset, modelLines, linesOfNat, List.mem_toFinset, List.mem_map]
        exact ⟨ℓ, hℓ, rfl⟩
      have hge := hwls.no_coloop_erase ⟨x, hx⟩ hmem
      rw [hwL ⟨x, hx⟩] at h2
      exact h2 hge

private lemma checkAllWitness6 :
    ([3, 4, 5, 6].all (fun m =>
      (List.range (modelsNat m).length).all (fun k =>
        let ls := (modelsNat m).getD k []
        (posComps 6 m).all (fun w =>
          !(isColooplessNat m w ls) ||
          let (idx, p) := witnessWLS6 m k w
          idx < canonWLS6.length &&
          let (cm, ck, cw) := canonWLS6.getD idx (0, 0, [])
          cm == m && ck == k &&
          isPermNat m p &&
          lsBoundedNat m ls &&
          isLineSysImageNat p ls ls &&
          isWeightPushNat p w cw)))) = true := by
  decide

private lemma checkAllWitness7 :
    ([3, 4, 5, 6, 7].all (fun m =>
      (List.range (modelsNat m).length).all (fun k =>
        let ls := (modelsNat m).getD k []
        (posComps 7 m).all (fun w =>
          !(isColooplessNat m w ls) ||
          let (idx, p) := witnessWLS7 m k w
          idx < canonWLS7.length &&
          let (cm, ck, cw) := canonWLS7.getD idx (0, 0, [])
          cm == m && ck == k &&
          isPermNat m p &&
          lsBoundedNat m ls &&
          isLineSysImageNat p ls ls &&
          isWeightPushNat p w cw)))) = true := by
  decide

private def canonHash (entry : ℕ × ℕ × List ℕ) : ℕ :=
  cdeckHashNat entry.1 entry.2.2 ((modelsNat entry.1).getD entry.2.1 [])

private lemma canonWLS6_hashes_distinct :
    (let hs := canonWLS6.map canonHash
     (List.range hs.length).all (fun i =>
      (List.range hs.length).all (fun j =>
        !(i < j) || hs.getD i 0 != hs.getD j 0))) = true := by
  decide

private lemma canonWLS7_hashes_distinct :
    (let hs := canonWLS7.map canonHash
     (List.range hs.length).all (fun i =>
      (List.range hs.length).all (fun j =>
        !(i < j) || hs.getD i 0 != hs.getD j 0))) = true := by
  decide

private lemma canonWLS6_valid :
    (canonWLS6.all (fun e =>
      [3,4,5,6].contains e.1 && e.2.1 < (modelsNat e.1).length &&
      lsValidNat e.1 ((modelsNat e.1).getD e.2.1 []))) = true := by
  decide

private lemma canonWLS7_valid :
    (canonWLS7.all (fun e =>
      [3,4,5,6,7].contains e.1 && e.2.1 < (modelsNat e.1).length &&
      lsValidNat e.1 ((modelsNat e.1).getD e.2.1 []))) = true := by
  decide

private lemma wls_push_equiv {n m : ℕ} {w : Fin m → ℕ} {L : Finset (Finset (Fin m))}
    (hwls : IsColooplessWLS n m w L) (e : Fin m ≃ Fin m) :
    IsColooplessWLS n m (fun y => w (e.symm y)) (L.image (Finset.image e)) ∧
    WLSIsomorphic w L (fun y => w (e.symm y)) (L.image (Finset.image e)) := by
  refine ⟨⟨hwls.hm, fun y => hwls.w_pos (e.symm y), ?_, hwls.line_sys.image_equiv e,
      fun hm y => hwls.no_coloop_3 hm (e.symm y), ?_⟩,
    ⟨e, fun x => by simp, rfl⟩⟩
  · rw [← hwls.sum_w]
    exact Fintype.sum_equiv e.symm (fun y => w (e.symm y)) w (fun _ => rfl)
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, hℓEq⟩
    have hℓ_er : ℓ = Finset.univ.erase (e.symm y) := by
      ext z
      have h1 : e z ∈ ℓ.image e ↔ e z ∈ Finset.univ.erase y := by rw [hℓEq]
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 ⊢
      constructor
      · intro hz
        have : e z ≠ y := h1.mp ⟨z, hz, rfl⟩
        exact fun h => this (by rw [h, Equiv.apply_symm_apply])
      · intro hne
        have : e z ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        rcases h1.mpr this with ⟨z', hz', hEq⟩
        exact e.injective hEq ▸ hz'
    exact hwls.no_coloop_erase (e.symm y) (hℓ_er ▸ hℓ)

private lemma wls_le_n {n m : ℕ} {w : Fin m → ℕ} {L : Finset (Finset (Fin m))}
    (hwls : IsColooplessWLS n m w L) : m ≤ n := by
  calc m = ∑ _ : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ x : Fin m, w x := Finset.sum_le_sum fun x _ => hwls.w_pos x
    _ = n := hwls.sum_w

private lemma wls_m7_n7_no6 {w : Fin 7 → ℕ} {L : Finset (Finset (Fin 7))}
    (hwls : IsColooplessWLS 7 7 w L) : ∀ ℓ ∈ L, ℓ.card ≤ 5 := by
  have hw1 : ∀ x : Fin 7, w x = 1 := fun x => by
    have hsum := hwls.sum_w
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ x)
    have hge : 6 ≤ ∑ y ∈ Finset.univ.erase x, w y := by
      calc 6 = (Finset.univ.erase x).card := by simp
        _ = ∑ _ ∈ Finset.univ.erase x, (1 : ℕ) := by simp
        _ ≤ ∑ y ∈ Finset.univ.erase x, w y := Finset.sum_le_sum fun y _ => hwls.w_pos y
    have hpos := hwls.w_pos x
    omega
  intro ℓ hℓ
  have hlt := hwls.line_sys.line_proper ℓ hℓ
  by_contra hgt
  have hc6 : ℓ.card = 6 := by omega
  have hcompl : (Finset.univ \ ℓ).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℓ), Finset.card_univ, Fintype.card_fin, hc6]
  rcases Finset.card_eq_one.mp hcompl with ⟨x, hx⟩
  have hℓeq : ℓ = Finset.univ.erase x := by
    ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have h1 : y ∈ Finset.univ \ ℓ ↔ y = x := by rw [hx, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
    tauto
  have h2 := hwls.no_coloop_erase x (hℓeq ▸ hℓ)
  have h1 := hw1 x
  omega

private lemma normalize_wls_6 {m : ℕ} {w : Fin m → ℕ} {L : Finset (Finset (Fin m))}
    (hwls : IsColooplessWLS 6 m w L) :
    ∃ idx < canonWLS6.length,
      let e := canonWLS6.getD idx (0, 0, [])
      WLSIsomorphic w L (weightOfNat e.1 e.2.2) (modelLines e.1 e.2.1) := by
  have hm3 := hwls.hm
  have hm6 := wls_le_n hwls
  have hstep : ∀ (m' : ℕ) (hm' : m' ∈ [3, 4, 5, 6]) (w' : Fin m' → ℕ)
      (L' : Finset (Finset (Fin m'))) (hwls' : IsColooplessWLS 6 m' w' L')
      (k : ℕ) (hk : k < (modelsNat m').length) (hisoL : LineSysIso L' (modelLines m' k)),
      ∃ idx < canonWLS6.length,
        let e := canonWLS6.getD idx (0, 0, [])
        WLSIsomorphic w' L' (weightOfNat e.1 e.2.2) (modelLines e.1 e.2.1) := by
    intro m' hm' w' L' hwls' k hk ⟨e, heL⟩
    have hpush := wls_push_equiv hwls' e
    rw [heL] at hpush
    let w1 : Fin m' → ℕ := fun y => w' (e.symm y)
    have hwls1 : IsColooplessWLS 6 m' w1 (modelLines m' k) := hpush.1
    have hiso1 : WLSIsomorphic w' L' w1 (modelLines m' k) := hpush.2
    let wL : List ℕ := (List.finRange m').map w1
    have hwL_len : wL.length = m' := by simp [wL]
    have hwL_pos : ∀ x ∈ wL, 1 ≤ x := fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact hwls1.w_pos y
    have hwL_sum : wL.sum = 6 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, ← univ_val_eq_finRange]
      exact hwls1.sum_w
    have hwL_mem : wL ∈ posComps 6 m' := mem_posComps m' 6 wL hwL_len hwL_pos hwL_sum
    have hcol : isColooplessNat m' wL ((modelsNat m').getD k []) = true :=
      isColooplessNat_of_wls hwls1
    have hchk := checkAllWitness6
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hrow := (hchk m' hm' k hk wL hwL_mem).resolve_left (by rw [hcol]; decide)
    let idx := (witnessWLS6 m' k wL).1
    let p := (witnessWLS6 m' k wL).2
    let entry := canonWLS6.getD idx (0, 0, [])
    rcases hrow with ⟨hidx, ⟨⟨⟨⟨⟨hcm, hck⟩, hp⟩, hb⟩, himg⟩, hwp⟩⟩
    have hw1_eq : w1 = weightOfNat m' wL := by
      funext x; unfold weightOfNat; rw [list_getD_eq _ _ _ (by simp [wL])]; simp [wL]
    have hiso2 : WLSIsomorphic w1 (modelLines m' k) (weightOfNat m' entry.2.2) (modelLines m' k) := by
      refine ⟨equivOfPermNat p hp, ?_, linesOfNat_image_of_bool p hp _ _ hb himg⟩
      rw [hw1_eq]; exact weightPush_of_bool p wL entry.2.2 hp hwL_len hwp
    refine ⟨idx, hidx, ?_⟩
    have hiso12 := hiso1.trans hiso2
    change WLSIsomorphic w' L' (weightOfNat entry.1 entry.2.2) (modelLines entry.1 entry.2.1)
    rw [hcm, hck]
    exact hiso12
  have hmcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hmcases with rfl | rfl | rfl | rfl
  · rcases classify_simple_m3 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 3 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m4 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 4 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m5 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 5 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m6 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 6 (by simp) w L hwls k hk hiso

private lemma normalize_wls_7 {m : ℕ} {w : Fin m → ℕ} {L : Finset (Finset (Fin m))}
    (hwls : IsColooplessWLS 7 m w L) :
    ∃ idx < canonWLS7.length,
      let e := canonWLS7.getD idx (0, 0, [])
      WLSIsomorphic w L (weightOfNat e.1 e.2.2) (modelLines e.1 e.2.1) := by
  have hm3 := hwls.hm
  have hm7 := wls_le_n hwls
  have hstep : ∀ (m' : ℕ) (hm' : m' ∈ [3, 4, 5, 6, 7]) (w' : Fin m' → ℕ)
      (L' : Finset (Finset (Fin m'))) (hwls' : IsColooplessWLS 7 m' w' L')
      (k : ℕ) (hk : k < (modelsNat m').length) (hisoL : LineSysIso L' (modelLines m' k)),
      ∃ idx < canonWLS7.length,
        let e := canonWLS7.getD idx (0, 0, [])
        WLSIsomorphic w' L' (weightOfNat e.1 e.2.2) (modelLines e.1 e.2.1) := by
    intro m' hm' w' L' hwls' k hk ⟨e, heL⟩
    have hpush := wls_push_equiv hwls' e
    rw [heL] at hpush
    let w1 : Fin m' → ℕ := fun y => w' (e.symm y)
    have hwls1 : IsColooplessWLS 7 m' w1 (modelLines m' k) := hpush.1
    have hiso1 : WLSIsomorphic w' L' w1 (modelLines m' k) := hpush.2
    let wL : List ℕ := (List.finRange m').map w1
    have hwL_len : wL.length = m' := by simp [wL]
    have hwL_pos : ∀ x ∈ wL, 1 ≤ x := fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact hwls1.w_pos y
    have hwL_sum : wL.sum = 7 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, ← univ_val_eq_finRange]
      exact hwls1.sum_w
    have hwL_mem : wL ∈ posComps 7 m' := mem_posComps m' 7 wL hwL_len hwL_pos hwL_sum
    have hcol : isColooplessNat m' wL ((modelsNat m').getD k []) = true :=
      isColooplessNat_of_wls hwls1
    have hchk := checkAllWitness7
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hrow := (hchk m' hm' k hk wL hwL_mem).resolve_left (by rw [hcol]; decide)
    let idx := (witnessWLS7 m' k wL).1
    let p := (witnessWLS7 m' k wL).2
    let entry := canonWLS7.getD idx (0, 0, [])
    rcases hrow with ⟨hidx, ⟨⟨⟨⟨⟨hcm, hck⟩, hp⟩, hb⟩, himg⟩, hwp⟩⟩
    have hw1_eq : w1 = weightOfNat m' wL := by
      funext x; unfold weightOfNat; rw [list_getD_eq _ _ _ (by simp [wL])]; simp [wL]
    have hiso2 : WLSIsomorphic w1 (modelLines m' k) (weightOfNat m' entry.2.2) (modelLines m' k) := by
      refine ⟨equivOfPermNat p hp, ?_, linesOfNat_image_of_bool p hp _ _ hb himg⟩
      rw [hw1_eq]; exact weightPush_of_bool p wL entry.2.2 hp hwL_len hwp
    refine ⟨idx, hidx, ?_⟩
    have hiso12 := hiso1.trans hiso2
    change WLSIsomorphic w' L' (weightOfNat entry.1 entry.2.2) (modelLines entry.1 entry.2.1)
    rw [hcm, hck]
    exact hiso12
  have hmcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hmcases with rfl | rfl | rfl | rfl | rfl
  · rcases classify_simple_m3 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 3 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m4 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 4 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m5 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 5 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m6 hwls.line_sys with ⟨k, hk, hiso⟩
    exact hstep 6 (by simp) w L hwls k hk hiso
  · rcases classify_simple_m7_no6 hwls.line_sys (wls_m7_n7_no6 hwls) with ⟨k, hk, hiso⟩
    exact hstep 7 (by simp) w L hwls k hk hiso

/-- Every coloopless weighted rank-3 line system of total weight `6` is uniquely determined up to
isomorphism by its contraction deck multiset. -/
theorem wls_cdeck_determines_iso_6
    {m₁ m₂ : ℕ} {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    (h₁ : IsColooplessWLS 6 m₁ w₁ L₁) (h₂ : IsColooplessWLS 6 m₂ w₂ L₂)
    (hcd : wlsCDeckMultiset m₁ w₁ L₁ = wlsCDeckMultiset m₂ w₂ L₂) :
    WLSIsomorphic w₁ L₁ w₂ L₂ := by
  rcases normalize_wls_6 h₁ with ⟨i, hi, hiso₁⟩
  rcases normalize_wls_6 h₂ with ⟨j, hj, hiso₂⟩
  have hval := canonWLS6_valid
  simp only [List.all_eq_true, Bool.and_eq_true] at hval
  have hvi : lsValidNat (canonWLS6.getD i (0,0,[])).1
      ((modelsNat (canonWLS6.getD i (0,0,[])).1).getD (canonWLS6.getD i (0,0,[])).2.1 []) = true := by
    rw [list_getD_eq _ _ _ hi]; exact (hval _ (List.getElem_mem hi)).2
  have hvj : lsValidNat (canonWLS6.getD j (0,0,[])).1
      ((modelsNat (canonWLS6.getD j (0,0,[])).1).getD (canonWLS6.getD j (0,0,[])).2.1 []) = true := by
    rw [list_getD_eq _ _ _ hj]; exact (hval _ (List.getElem_mem hj)).2
  have hhashEq : canonHash (canonWLS6.getD i (0,0,[])) = canonHash (canonWLS6.getD j (0,0,[])) := by
    unfold canonHash
    rw [← cdeckHash_linesOfNat_eq _ _ hvi, ← cdeckHash_linesOfNat_eq _ _ hvj]
    exact (hiso₁.cdeckHash_eq.symm.trans (congrArg cdeckHash hcd)).trans hiso₂.cdeckHash_eq
  have hij : i = j := by
    by_contra hne
    have hdist := canonWLS6_hashes_distinct
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, bne_iff_ne, List.length_map] at hdist
    have hget : ∀ k, (hk : k < canonWLS6.length) →
        (canonWLS6.map canonHash).getD k 0 = canonHash (canonWLS6.getD k (0,0,[])) := fun k hk => by
      rw [list_getD_eq _ _ _ (by simp [hk]), List.getElem_map, list_getD_eq _ _ _ hk]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneH := (hdist i hi j hj).resolve_left (not_not.mpr hlt)
      rw [hget i hi, hget j hj] at hneH; exact hneH hhashEq
    · have hneH := (hdist j hj i hi).resolve_left (not_not.mpr hgt)
      rw [hget j hj, hget i hi] at hneH; exact hneH hhashEq.symm
  subst hij
  exact hiso₁.trans hiso₂.symm

/-- Every coloopless weighted rank-3 line system of total weight `7` is uniquely determined up to
isomorphism by its contraction deck multiset. -/
theorem wls_cdeck_determines_iso_7
    {m₁ m₂ : ℕ} {w₁ : Fin m₁ → ℕ} {L₁ : Finset (Finset (Fin m₁))}
    {w₂ : Fin m₂ → ℕ} {L₂ : Finset (Finset (Fin m₂))}
    (h₁ : IsColooplessWLS 7 m₁ w₁ L₁) (h₂ : IsColooplessWLS 7 m₂ w₂ L₂)
    (hcd : wlsCDeckMultiset m₁ w₁ L₁ = wlsCDeckMultiset m₂ w₂ L₂) :
    WLSIsomorphic w₁ L₁ w₂ L₂ := by
  rcases normalize_wls_7 h₁ with ⟨i, hi, hiso₁⟩
  rcases normalize_wls_7 h₂ with ⟨j, hj, hiso₂⟩
  have hval := canonWLS7_valid
  simp only [List.all_eq_true, Bool.and_eq_true] at hval
  have hvi : lsValidNat (canonWLS7.getD i (0,0,[])).1
      ((modelsNat (canonWLS7.getD i (0,0,[])).1).getD (canonWLS7.getD i (0,0,[])).2.1 []) = true := by
    rw [list_getD_eq _ _ _ hi]; exact (hval _ (List.getElem_mem hi)).2
  have hvj : lsValidNat (canonWLS7.getD j (0,0,[])).1
      ((modelsNat (canonWLS7.getD j (0,0,[])).1).getD (canonWLS7.getD j (0,0,[])).2.1 []) = true := by
    rw [list_getD_eq _ _ _ hj]; exact (hval _ (List.getElem_mem hj)).2
  have hhashEq : canonHash (canonWLS7.getD i (0,0,[])) = canonHash (canonWLS7.getD j (0,0,[])) := by
    unfold canonHash
    rw [← cdeckHash_linesOfNat_eq _ _ hvi, ← cdeckHash_linesOfNat_eq _ _ hvj]
    exact (hiso₁.cdeckHash_eq.symm.trans (congrArg cdeckHash hcd)).trans hiso₂.cdeckHash_eq
  have hij : i = j := by
    by_contra hne
    have hdist := canonWLS7_hashes_distinct
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, bne_iff_ne, List.length_map] at hdist
    have hget : ∀ k, (hk : k < canonWLS7.length) →
        (canonWLS7.map canonHash).getD k 0 = canonHash (canonWLS7.getD k (0,0,[])) := fun k hk => by
      rw [list_getD_eq _ _ _ (by simp [hk]), List.getElem_map, list_getD_eq _ _ _ hk]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneH := (hdist i hi j hj).resolve_left (not_not.mpr hlt)
      rw [hget i hi, hget j hj] at hneH; exact hneH hhashEq
    · have hneH := (hdist j hj i hi).resolve_left (not_not.mpr hgt)
      rw [hget j hj, hget i hi] at hneH; exact hneH hhashEq.symm
  subst hij
  exact hiso₁.trans hiso₂.symm

end

end MatroidReconst
