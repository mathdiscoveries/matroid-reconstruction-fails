/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.MaxLeanStruct
public import MatroidReconst.MaxLeanGreenwell

import Mathlib.Tactic

/-!
# Rank-3 Minor Reconstruction ⇒ Harary's Edge Reconstruction Conjecture (`MatroidReconst.MaxLeanERC`)

Pure-kernel Lean 4 formalization of the conditional graph-reconstruction reductions in
Proposition 5 (`prop:rank2-trunc`), combining our linear-space matroid construction
`graphMatroid G` with our separate unconditional pure-kernel proof of Greenwell's Theorem (1971)
(`MatroidReconst.MaxLeanGreenwell`, proved without Conjecture 7):

1. **Cross-type sparse-paving minor isomorphism criteria** (`sparsePaving_deleteElem_iso_equiv`,
   `sparsePaving_contractElem_iso_equiv`).
2. **Linear-space rank-3 matroid `graphMatroid G`**: for any finite simple graph `G` with
   `|E(G)| ≥ 2`, `graphMatroid G` is a rank-3 sparse paving matroid on `V ⊕ G.edgeFinset`
   whose 3-point lines are `{u, v, e}` for `e = uv`.
3. **Canonical graph recovery** (`graphIso_of_graphMatroidIso`):
   `graphMatroid G ≃i graphMatroid H` implies `G ≃g H`.
4. **Aligned minor deck construction** (`graphMatroid_alignedDeck`):
   matching vertex- and edge-deleted decks yield an aligned minor deck of `graphMatroid G`.
5. **Conditional graph-reconstruction reductions assuming Conjecture 7 (`Rank3MinorReconstructible`)**:
   - Combined-deck reconstruction (`rank3_reconstructible_implies_vertex_edge_reconstructible`):
     assuming Conjecture 7, any two finite simple graphs with `|E(G)| ≥ 2` sharing both
     edge-deleted and vertex-deleted decks are isomorphic;
   - Edge-only reconstruction / Harary's Edge Reconstruction Conjecture
     (`rank3_reconstructible_implies_ERC`): assuming Conjecture 7, any two finite simple graphs
     where `G` has `|E(G)| ≥ 4` and no isolated vertices sharing their edge-deleted decks are
     isomorphic, deduced by combining the combined-deck reduction above with our separate
     unconditional proof of Greenwell's Theorem (1971) (`greenwell_1971_vertexDeck_of_edgeDeck`,
     which does not assume Conjecture 7).
-/

@[expose] public section

namespace MatroidReconst

open Set Matroid SimpleGraph

private theorem sym2_toFinset_inj {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α}
    (h : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have ha : a = c ∨ a = d :=
        Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))
      have hb : b = c ∨ b = d :=
        Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)))
      have hc : c = a ∨ c = b :=
        Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (h.symm ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left c d)))
      have hd : d = a ∨ d = b :=
        Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (h.symm ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right c d)))
      rw [Sym2.eq_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl ⟨rfl, hd.elim Eq.symm Eq.symm⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨hc.elim Eq.symm Eq.symm, rfl⟩

/-! ## 1. Cross-Type Sparse Paving Minor Isomorphism Criteria -/

section SparsePavingCrossType

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {r : ℕ}

/-- Cross-type sufficient criterion for `(M₁ ＼ {e₁}) ≃i (M₂ ＼ {e₂})` between two rank-`r`
sparse paving matroids on possibly distinct ground types `α, β`. -/
def sparsePaving_deleteElem_iso_equiv
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ : α} {e₂ : β}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∉ B)
    (he₂ : ∃ B : Finset β, B.card = r ∧ B ∉ H₂ ∧ e₂ ∉ B)
    (p : α ≃ β) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∉ h)).image (Finset.image p) =
      H₂.filter (fun h => e₂ ∉ h)) :
    ((sparsePavingMatroid h₁) ＼ {e₁}) ≃i ((sparsePavingMatroid h₂) ＼ {e₂}) :=
  MatroidIso.ofEquivIsBase p
    (by
      ext y
      simp only [Matroid.delete_ground, sparsePavingMatroid_ground, Set.mem_image, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hpx
        exact hx (p.injective (hpx.trans hpe.symm))
      · intro hy
        refine ⟨p.symm y, fun h => hy (by rw [← hpe, ← h]; simp), p.apply_symm_apply y⟩)
    (fun B => by
      obtain ⟨F, rfl⟩ : ∃ F : Finset α, (F : Set α) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
      rw [← Finset.coe_image,
        sparsePavingMatroid_deleteElem_isBase_coe h₁ he₁ F,
        sparsePavingMatroid_deleteElem_isBase_coe h₂ he₂ (F.image p)]
      have hcard : (F.image p).card = F.card := Finset.card_image_of_injective F p.injective
      have hmem_e : e₂ ∉ F.image p ↔ e₁ ∉ F := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact ⟨fun h he1F => h e₁ he1F hpe, fun h x hxF hpx => h (p.injective (hpx.trans hpe.symm) ▸ hxF)⟩
      rw [hcard, hmem_e]
      constructor
      · rintro ⟨hFcard, hFH₁, he1F⟩
        refine ⟨hFcard, ?_, he1F⟩
        intro hFpH₂
        have hFpFilt : F.image p ∈ H₂.filter (fun h => e₂ ∉ h) :=
          Finset.mem_filter.mpr ⟨hFpH₂, hmem_e.mpr he1F⟩
        rw [← himg, Finset.mem_image] at hFpFilt
        rcases hFpFilt with ⟨h, hhFilt, hhEq⟩
        exact hFH₁ ((Finset.image_injective p.injective hhEq) ▸ (Finset.mem_filter.mp hhFilt).1)
      · rintro ⟨hFcard, hFpH₂, he1F⟩
        refine ⟨hFcard, ?_, he1F⟩
        intro hFH₁
        have hFFilt : F ∈ H₁.filter (fun h => e₁ ∉ h) := Finset.mem_filter.mpr ⟨hFH₁, he1F⟩
        have hFpFilt : F.image p ∈ H₂.filter (fun h => e₂ ∉ h) :=
          himg ▸ Finset.mem_image_of_mem (Finset.image p) hFFilt
        exact hFpH₂ (Finset.mem_filter.mp hFpFilt).1)

/-- Cross-type sufficient criterion for `(M₁ ／ {e₁}) ≃i (M₂ ／ {e₂})` between two rank-`r`
sparse paving matroids on possibly distinct ground types `α, β`. -/
def sparsePaving_contractElem_iso_equiv
    {H₁ : Finset (Finset α)} {H₂ : Finset (Finset β)}
    (h₁ : IsSparsePaving r H₁) (h₂ : IsSparsePaving r H₂)
    {e₁ : α} {e₂ : β}
    (he₁ : ∃ B : Finset α, B.card = r ∧ B ∉ H₁ ∧ e₁ ∈ B)
    (he₂ : ∃ B : Finset β, B.card = r ∧ B ∉ H₂ ∧ e₂ ∈ B)
    (p : α ≃ β) (hpe : p e₁ = e₂)
    (himg : (H₁.filter (fun h => e₁ ∈ h)).image (Finset.image p) =
      H₂.filter (fun h => e₂ ∈ h)) :
    ((sparsePavingMatroid h₁) ／ {e₁}) ≃i ((sparsePavingMatroid h₂) ／ {e₂}) :=
  MatroidIso.ofEquivIsBase p
    (by
      ext y
      simp only [Matroid.contract_ground, sparsePavingMatroid_ground, Set.mem_image, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hpx
        exact hx (p.injective (hpx.trans hpe.symm))
      · intro hy
        refine ⟨p.symm y, fun h => hy (by rw [← hpe, ← h]; simp), p.apply_symm_apply y⟩)
    (fun B => by
      obtain ⟨F, rfl⟩ : ∃ F : Finset α, (F : Set α) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
      rw [← Finset.coe_image,
        sparsePavingMatroid_contractElem_isBase_coe h₁ he₁ F,
        sparsePavingMatroid_contractElem_isBase_coe h₂ he₂ (F.image p)]
      have hmem_e : e₂ ∉ F.image p ↔ e₁ ∉ F := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact ⟨fun h he1F => h e₁ he1F hpe, fun h x hxF hpx => h (p.injective (hpx.trans hpe.symm) ▸ hxF)⟩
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
        exact hFH₁ ((Finset.image_injective p.injective hhEq) ▸ (Finset.mem_filter.mp hhFilt).1)
      · rintro ⟨he1F, hFcard, hFpH₂⟩
        refine ⟨he1F, hFcard, ?_⟩
        intro hFH₁
        have hFFilt : insert e₁ F ∈ H₁.filter (fun h => e₁ ∈ h) :=
          Finset.mem_filter.mpr ⟨hFH₁, Finset.mem_insert_self e₁ F⟩
        have hFpFilt : (insert e₁ F).image p ∈ H₂.filter (fun h => e₂ ∈ h) :=
          himg ▸ Finset.mem_image_of_mem (Finset.image p) hFFilt
        exact hFpH₂ (Finset.mem_filter.mp hFpFilt).1)

end SparsePavingCrossType

/-! ## 2. The Linear-Space Rank-3 Matroid `graphMatroid G` -/

/-- The 3-point line `{inl u, inl v, inr e}` associated to an edge `e = s(u, v)` of `G`. -/
def lineOfEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) :
    Finset (V ⊕ G.edgeFinset) :=
  insert (Sum.inr e) (e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)

/-- The family of all 3-point lines `{u, v, e}` of `G` on `V ⊕ G.edgeFinset`. -/
def graphLines {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (V ⊕ G.edgeFinset)) :=
  Finset.univ.image (lineOfEdge G)

theorem lineOfEdge_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) :
    (lineOfEdge G e).card = 3 := by
  have hnotdiag : ¬ e.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e.2)
  have h2 : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 hnotdiag
  have hnotmem : Sum.inr e ∉ e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    simp
  rw [lineOfEdge, Finset.card_insert_of_notMem hnotmem, Finset.card_map, h2]

theorem lineOfEdge_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (lineOfEdge G) := by
  intro e₁ e₂ hEq
  have hmem : Sum.inr e₁ ∈ lineOfEdge G e₂ := hEq ▸ Finset.mem_insert_self _ _
  simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
  rcases hmem with h | ⟨_, _, h⟩
  · exact Sum.inr.inj h
  · exact absurd h (by simp)

/-- For any finite simple graph `G` with at least 2 edges, `graphLines G` is a rank-3
sparse paving family on `V ⊕ G.edgeFinset`. -/
theorem graphLines_isSparsePaving {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    IsSparsePaving 3 (graphLines G) where
  card_eq h hh := by
    rcases Finset.mem_image.mp hh with ⟨e, -, rfl⟩
    exact lineOfEdge_card G e
  inter_le h₁ hh₁ h₂ hh₂ hne := by
    rcases Finset.mem_image.mp hh₁ with ⟨e₁, -, rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨e₂, -, rfl⟩
    have hene : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
    have hval_ne : e₁.1 ≠ e₂.1 := fun h => hene (Subtype.ext h)
    have hsub : lineOfEdge G e₁ ∩ lineOfEdge G e₂ ⊆
        (e₁.1.toFinset ∩ e₂.1.toFinset).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with rfl | ⟨v₁, hv₁, rfl⟩
      · rcases h2 with h | ⟨_, _, h⟩
        · exact absurd (Sum.inr.inj h) hene
        · exact absurd h (by simp)
      · rcases h2 with h | ⟨v₂, hv₂, h⟩
        · exact absurd h (by simp)
        · have hvEq : v₁ = v₂ := Sum.inl.inj h.symm
          exact Finset.mem_map.mpr ⟨v₁, Finset.mem_inter.mpr ⟨hv₁, hvEq ▸ hv₂⟩, rfl⟩
    have hnd1 : ¬ e₁.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e₁.2)
    have hnd2 : ¬ e₂.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e₂.2)
    have hc1 : e₁.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₁.1 hnd1
    have hc2 : e₂.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₂.1 hnd2
    have htoNe : e₁.1.toFinset ≠ e₂.1.toFinset := fun h => hval_ne (sym2_toFinset_inj h)
    have hinter_le1 : (e₁.1.toFinset ∩ e₂.1.toFinset).card ≤ 1 := by
      have hle2 : (e₁.1.toFinset ∩ e₂.1.toFinset).card ≤ 2 :=
        hc1 ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hgt
      have heq2 : (e₁.1.toFinset ∩ e₂.1.toFinset).card = 2 := by omega
      have h1 : e₁.1.toFinset ∩ e₂.1.toFinset = e₁.1.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : e₁.1.toFinset ∩ e₂.1.toFinset = e₂.1.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact htoNe (h1.symm.trans h2)
    have hcard_le : (lineOfEdge G e₁ ∩ lineOfEdge G e₂).card ≤ 1 :=
      calc (lineOfEdge G e₁ ∩ lineOfEdge G e₂).card
          ≤ ((e₁.1.toFinset ∩ e₂.1.toFinset).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
            Finset.card_le_card hsub
        _ = (e₁.1.toFinset ∩ e₂.1.toFinset).card := Finset.card_map _
        _ ≤ 1 := hinter_le1
    omega
  exists_base := by
    have h1 : 1 < G.edgeFinset.card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1
    let e₁' : G.edgeFinset := ⟨e₁, he₁⟩
    let e₂' : G.edgeFinset := ⟨e₂, he₂⟩
    have hene' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
    have hnd1 : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp he₁)
    obtain ⟨u, _⟩ := Finset.card_pos.mp
      (by rw [Sym2.card_toFinset_of_not_isDiag e₁ hnd1]; decide : 0 < e₁.toFinset.card)
    refine ⟨{Sum.inl u, Sum.inr e₁', Sum.inr e₂'}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hene']
      · simp
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
      have h1in : Sum.inr e₁' ∈ lineOfEdge G e := hEq ▸ by simp
      have h2in : Sum.inr e₂' ∈ lineOfEdge G e := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at h1in h2in
      have he1 : e₁' = e := h1in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))
      have he2 : e₂' = e := h2in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))
      exact hene' (he1.trans he2.symm)

/-- The rank-3 linear-space matroid `M_G` on `V ⊕ G.edgeFinset` associated to a simple graph `G`
with at least 2 edges. -/
def graphMatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    Matroid (V ⊕ G.edgeFinset) :=
  sparsePavingMatroid (graphLines_isSparsePaving G hE2)

theorem graphMatroid_ground {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    (graphMatroid G hE2).E = Set.univ := rfl

theorem graphMatroid_eRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card) :
    (graphMatroid G hE2).eRank = 3 :=
  sparsePavingMatroid_eRank (graphLines_isSparsePaving G hE2)

private theorem graphMatroid_exists_base_containing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card)
    (x : V ⊕ G.edgeFinset) :
    ∃ B : Finset (V ⊕ G.edgeFinset), B.card = 3 ∧ B ∉ graphLines G ∧ x ∈ B := by
  have h1 : 1 < G.edgeFinset.card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1
  let e₁' : G.edgeFinset := ⟨e₁, he₁⟩
  let e₂' : G.edgeFinset := ⟨e₂, he₂⟩
  have hene' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
  cases x with
  | inl v =>
    refine ⟨{Sum.inl v, Sum.inr e₁', Sum.inr e₂'}, ?_, ?_, by simp⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hene']
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
      have h1in : Sum.inr e₁' ∈ lineOfEdge G e := hEq ▸ by simp
      have h2in : Sum.inr e₂' ∈ lineOfEdge G e := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at h1in h2in
      exact hene' ((h1in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).trans
        (h2in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).symm)
  | inr e₀ =>
    have hexOther : ∃ e' : G.edgeFinset, e' ≠ e₀ := by
      by_cases h : e₁' = e₀
      · exact ⟨e₂', fun h' => hene' (h.trans h'.symm)⟩
      · exact ⟨e₁', h⟩
    obtain ⟨e', he'ne⟩ := hexOther
    have hnd : ¬ e₀.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e₀.2)
    obtain ⟨u, _⟩ := Finset.card_pos.mp
      (by rw [Sym2.card_toFinset_of_not_isDiag e₀.1 hnd]; decide : 0 < e₀.1.toFinset.card)
    refine ⟨{Sum.inl u, Sum.inr e₀, Sum.inr e'}, ?_, ?_, by simp⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [he'ne.symm]
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
      have h1in : Sum.inr e₀ ∈ lineOfEdge G e := hEq ▸ by simp
      have h2in : Sum.inr e' ∈ lineOfEdge G e := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at h1in h2in
      exact he'ne ((h2in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).trans
        (h1in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).symm)

private theorem graphMatroid_exists_base_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE2 : 2 ≤ G.edgeFinset.card)
    (x : V ⊕ G.edgeFinset) :
    ∃ B : Finset (V ⊕ G.edgeFinset), B.card = 3 ∧ B ∉ graphLines G ∧ x ∉ B := by
  have h1 : 1 < G.edgeFinset.card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1
  let e₁' : G.edgeFinset := ⟨e₁, he₁⟩
  let e₂' : G.edgeFinset := ⟨e₂, he₂⟩
  have hene' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
  have hV3 : 3 ≤ Fintype.card V := by
    have hnd1 : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp he₁)
    have hnd2 : ¬ e₂.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp he₂)
    have hc1 : e₁.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₁ hnd1
    have hc2 : e₂.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₂ hnd2
    have hneS : e₁.toFinset ≠ e₂.toFinset := fun h => hne (sym2_toFinset_inj h)
    have hnotSub : ¬ e₂.toFinset ⊆ e₁.toFinset := fun hsub =>
      hneS (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hnotSub
    have hcard3 : (insert w e₁.toFinset).card = 3 := by
      rw [Finset.card_insert_of_notMem hw1, hc1]
    exact hcard3 ▸ Finset.card_le_univ _
  cases x with
  | inl v =>
    obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
      have hpos : 0 < (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_erase.mp hu).1⟩
    refine ⟨{Sum.inl u, Sum.inr e₁', Sum.inr e₂'}, ?_, ?_, by simp [huv.symm]⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hene']
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
      have h1in : Sum.inr e₁' ∈ lineOfEdge G e := hEq ▸ by simp
      have h2in : Sum.inr e₂' ∈ lineOfEdge G e := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at h1in h2in
      exact hene' ((h1in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).trans
        (h2in.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))).symm)
  | inr e₀ =>
    have hexOther : ∃ e' : G.edgeFinset, e' ≠ e₀ := by
      by_cases h : e₁' = e₀
      · exact ⟨e₂', fun h' => hene' (h.trans h'.symm)⟩
      · exact ⟨e₁', h⟩
    obtain ⟨e', he'ne⟩ := hexOther
    have hnd' : ¬ e'.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e'.2)
    have hc' : e'.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e'.1 hnd'
    have hdiff_pos : 0 < (Finset.univ \ e'.1.toFinset).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc']; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdiff_pos
    have huNot : u ∉ e'.1.toFinset := (Finset.mem_sdiff.mp hu).2
    obtain ⟨w, hwu⟩ : ∃ w : V, w ≠ u := by
      have hpos : 0 < (Finset.univ.erase u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (Finset.mem_erase.mp hw).1⟩
    refine ⟨{Sum.inl u, Sum.inl w, Sum.inr e'}, ?_, ?_, by simp [he'ne.symm]⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hwu.symm]
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
      have hin : Sum.inr e' ∈ lineOfEdge G e := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      have hee : e' = e := hin.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))
      subst hee
      have huIn : Sum.inl u ∈ lineOfEdge G e' := hEq ▸ by simp
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at huIn
      rcases huIn with h | ⟨v, hv, h⟩
      · exact absurd h (by simp)
      · exact huNot ((Sum.inl.inj h) ▸ hv)

/-! ## 3. Canonical Graph Recovery from `graphMatroid G ≃i graphMatroid H` -/

private theorem lineDeg_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((graphLines G).filter (fun L => Sum.inl v ∈ L)).card = G.degree v := by
  rw [SimpleGraph.degree]
  refine (Finset.card_bij (fun u hu => lineOfEdge G ⟨s(v, u), (G.mem_edgeFinset).mpr
      ((G.mem_neighborFinset v u).mp hu)⟩) ?_ ?_ ?_).symm
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    right
    exact ⟨v, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v u), rfl⟩
  · intro u₁ hu₁ u₂ _ hEq
    have huv₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁
    have hsub := congrArg Subtype.val (lineOfEdge_injective G hEq)
    rcases Sym2.eq_iff.mp hsub with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h huv₁.ne.symm
  · intro L hL
    rcases Finset.mem_filter.mp hL with ⟨hLmem, hvL⟩
    rcases Finset.mem_image.mp hLmem with ⟨e, -, rfl⟩
    simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hvL
    have hv_e : v ∈ e.1 := by
      rcases hvL with h | ⟨w, hw, h⟩
      · exact absurd h (by simp)
      · exact Sym2.mem_toFinset.mp ((Sum.inl.inj h) ▸ hw)
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
      rcases Sym2.mem_iff.mp hv_e with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset _ _).mpr hab, rfl⟩
      · refine ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm, ?_⟩
        congr 1; apply Subtype.ext; exact Sym2.eq_swap

private theorem lineDeg_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) :
    ((graphLines G).filter (fun L => Sum.inr e ∈ L)).card = 1 := by
  have hEq : (graphLines G).filter (fun L => Sum.inr e ∈ L) = {lineOfEdge G e} := by
    ext L
    simp only [Finset.mem_filter, graphLines, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨e', rfl⟩, hin⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      have hEq' : e = e' := hin.elim Sum.inr.inj (fun ⟨_, _, h⟩ => absurd h (by simp))
      rw [hEq']
    · rintro rfl
      exact ⟨⟨e, rfl⟩, Finset.mem_insert_self _ _⟩
  rw [hEq, Finset.card_singleton]

/-- **Canonical Graph Recovery**: if `graphMatroid G hG ≃i graphMatroid H hH` (for graphs with
at least 2 edges), then `G ≃g H`. -/
theorem graphIso_of_graphMatroidIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (φ : graphMatroid G hG ≃i graphMatroid H hH) :
    Nonempty (G ≃g H) := by
  classical
  let f : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset) := φ.toEquivUniv rfl rfl
  have hf_lines : ∀ F : Finset (V ⊕ G.edgeFinset), F ∈ graphLines G ↔ F.image f ∈ graphLines H := by
    intro F
    constructor
    · intro hF
      have hcard : F.card = 3 := (graphLines_isSparsePaving G hG).card_eq F hF
      have hnotBase : ¬ (graphMatroid G hG).IsBase (F : Set (V ⊕ G.edgeFinset)) := by
        rw [graphMatroid, sparsePavingMatroid_isBase_coe]; exact fun h => h.2 hF
      have hnotBase2 : ¬ (graphMatroid H hH).IsBase ((F.image f : Finset _) : Set _) := by
        rw [Finset.coe_image, ← φ.toEquivUniv_isBase_iff rfl rfl (F : Set _)]
        exact hnotBase
      rw [graphMatroid, sparsePavingMatroid_isBase_coe, Finset.card_image_of_injective F f.injective,
        hcard] at hnotBase2
      push Not at hnotBase2
      exact hnotBase2 rfl
    · intro hFf
      have hcard : F.card = 3 := by
        have := (graphLines_isSparsePaving H hH).card_eq (F.image f) hFf
        rwa [Finset.card_image_of_injective F f.injective] at this
      have hnotBase2 : ¬ (graphMatroid H hH).IsBase ((F.image f : Finset _) : Set _) := by
        rw [graphMatroid, sparsePavingMatroid_isBase_coe]; exact fun h => h.2 hFf
      have hnotBase : ¬ (graphMatroid G hG).IsBase (F : Set _) := by
        rwa [φ.toEquivUniv_isBase_iff rfl rfl (F : Set _), ← Finset.coe_image]
      rw [graphMatroid, sparsePavingMatroid_isBase_coe, hcard] at hnotBase
      push Not at hnotBase
      exact hnotBase rfl
  have hex_edge : ∀ e : G.edgeFinset, ∃ e' : H.edgeFinset, (lineOfEdge G e).image f = lineOfEdge H e' := by
    intro e
    have hmem : (lineOfEdge G e).image f ∈ graphLines H :=
      (hf_lines (lineOfEdge G e)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    rcases Finset.mem_image.mp hmem with ⟨e', -, hEq⟩
    exact ⟨e', hEq.symm⟩
  have hex_edge_inv : ∀ e' : H.edgeFinset, ∃ e : G.edgeFinset, (lineOfEdge H e').image f.symm = lineOfEdge G e := by
    intro e'
    have hpre : ((lineOfEdge H e').image f.symm).image f = lineOfEdge H e' := by
      rw [Finset.image_image]; simp [Function.comp_def]
    have hmem : (lineOfEdge H e').image f.symm ∈ graphLines G :=
      (hf_lines _).mpr (by rw [hpre]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e'))
    rcases Finset.mem_image.mp hmem with ⟨e, -, hEq⟩
    exact ⟨e, hEq.symm⟩
  let gE : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun e => Classical.choose (hex_edge e)
      invFun := fun e' => Classical.choose (hex_edge_inv e')
      left_inv := fun e => by
        apply lineOfEdge_injective G
        have h1 : (lineOfEdge G e).image f = lineOfEdge H (Classical.choose (hex_edge e)) :=
          Classical.choose_spec (hex_edge e)
        have h2 : (lineOfEdge H (Classical.choose (hex_edge e))).image f.symm =
            lineOfEdge G (Classical.choose (hex_edge_inv (Classical.choose (hex_edge e)))) :=
          Classical.choose_spec (hex_edge_inv (Classical.choose (hex_edge e)))
        rw [← h2, ← h1, Finset.image_image]; simp [Function.comp_def]
      right_inv := fun e' => by
        apply lineOfEdge_injective H
        have h1 : (lineOfEdge H e').image f.symm = lineOfEdge G (Classical.choose (hex_edge_inv e')) :=
          Classical.choose_spec (hex_edge_inv e')
        have h2 : (lineOfEdge G (Classical.choose (hex_edge_inv e'))).image f =
            lineOfEdge H (Classical.choose (hex_edge (Classical.choose (hex_edge_inv e')))) :=
          Classical.choose_spec (hex_edge (Classical.choose (hex_edge_inv e')))
        rw [← h2, ← h1, Finset.image_image]; simp [Function.comp_def] }
  have hgE_line : ∀ e : G.edgeFinset, (lineOfEdge G e).image f = lineOfEdge H (gE e) :=
    fun e => Classical.choose_spec (hex_edge e)
  have hf_lineDeg : ∀ x : V ⊕ G.edgeFinset,
      ((graphLines G).filter (fun L => x ∈ L)).card =
      ((graphLines H).filter (fun L => f x ∈ L)).card := by
    intro x
    refine Finset.card_bij (fun L _ => L.image f) ?_ ?_ ?_
    · intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLG, hxL⟩
      exact Finset.mem_filter.mpr ⟨(hf_lines L).mp hLG, Finset.mem_image_of_mem f hxL⟩
    · intro L₁ _ L₂ _ hEq; exact Finset.image_injective f.injective hEq
    · intro L' hL'
      rcases Finset.mem_filter.mp hL' with ⟨hLH, hfxL'⟩
      refine ⟨L'.image f.symm, ?_, by rw [Finset.image_image]; simp [Function.comp_def]⟩
      refine Finset.mem_filter.mpr ⟨(hf_lines _).mpr (by
        rw [Finset.image_image]; simpa [Function.comp_def] using hLH), ?_⟩
      exact Finset.mem_image.mpr ⟨f x, hfxL', by simp⟩
  have hf_deg0 : ∀ v : V, G.degree v = 0 → ∃ w : W, f (Sum.inl v) = Sum.inl w ∧ H.degree w = 0 := by
    intro v hv0
    have hd : ((graphLines H).filter (fun L => f (Sum.inl v) ∈ L)).card = 0 := by
      rw [← hf_lineDeg (Sum.inl v), lineDeg_inl, hv0]
    cases hfx : f (Sum.inl v) with
    | inl w =>
      rw [hfx, lineDeg_inl] at hd
      exact ⟨w, rfl, hd⟩
    | inr e' =>
      rw [hfx, lineDeg_inr] at hd
      omega
  have hf_deg2 : ∀ v : V, 2 ≤ G.degree v → ∃ w : W, f (Sum.inl v) = Sum.inl w ∧ 2 ≤ H.degree w := by
    intro v hv2
    have hd : 2 ≤ ((graphLines H).filter (fun L => f (Sum.inl v) ∈ L)).card := by
      rw [← hf_lineDeg (Sum.inl v), lineDeg_inl]; exact hv2
    cases hfx : f (Sum.inl v) with
    | inl w =>
      rw [hfx, lineDeg_inl] at hd
      exact ⟨w, rfl, hd⟩
    | inr e' =>
      rw [hfx, lineDeg_inr] at hd
      omega
  have hf_symm_deg0 : ∀ w : W, H.degree w = 0 → ∃ v : V, f.symm (Sum.inl w) = Sum.inl v ∧ G.degree v = 0 := by
    intro w hw0
    have hd : ((graphLines G).filter (fun L => f.symm (Sum.inl w) ∈ L)).card = 0 := by
      have := hf_lineDeg (f.symm (Sum.inl w))
      simp only [Equiv.apply_symm_apply, lineDeg_inl] at this
      omega
    cases hfy : f.symm (Sum.inl w) with
    | inl v =>
      rw [hfy, lineDeg_inl] at hd
      exact ⟨v, rfl, hd⟩
    | inr e =>
      rw [hfy, lineDeg_inr] at hd
      omega
  have hf_symm_deg2 : ∀ w : W, 2 ≤ H.degree w → ∃ v : V, f.symm (Sum.inl w) = Sum.inl v ∧ 2 ≤ G.degree v := by
    intro w hw2
    have hd : 2 ≤ ((graphLines G).filter (fun L => f.symm (Sum.inl w) ∈ L)).card := by
      have := hf_lineDeg (f.symm (Sum.inl w))
      simp only [Equiv.apply_symm_apply, lineDeg_inl] at this
      omega
    cases hfy : f.symm (Sum.inl w) with
    | inl v =>
      rw [hfy, lineDeg_inl] at hd
      exact ⟨v, rfl, hd⟩
    | inr e =>
      rw [hfy, lineDeg_inr] at hd
      omega
  have hHighEndpoints : ∀ (e : G.edgeFinset),
      (e.1.toFinset.filter (fun v : V => 2 ≤ G.degree v)).card =
      ((gE e).1.toFinset.filter (fun w : W => 2 ≤ H.degree w)).card := by
    intro e
    have h1 : (e.1.toFinset.filter (fun v : V => 2 ≤ G.degree v)).card =
        ((lineOfEdge G e).filter (fun x => 2 ≤ ((graphLines G).filter (fun L => x ∈ L)).card)).card := by
      refine Finset.card_bij (fun v _ => Sum.inl v) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hve, hdv⟩
        refine Finset.mem_filter.mpr ⟨?_, by rw [lineDeg_inl]; exact hdv⟩
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact Or.inr ⟨v, hve, rfl⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxL, hdx⟩
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hxL
        rcases hxL with rfl | ⟨v, hv, rfl⟩
        · rw [lineDeg_inr] at hdx; omega
        · rw [lineDeg_inl] at hdx
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdx⟩, rfl⟩
    have h2 : ((gE e).1.toFinset.filter (fun w : W => 2 ≤ H.degree w)).card =
        ((lineOfEdge H (gE e)).filter (fun y => 2 ≤ ((graphLines H).filter (fun L => y ∈ L)).card)).card := by
      refine Finset.card_bij (fun w _ => Sum.inl w) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwe, hdw⟩
        refine Finset.mem_filter.mpr ⟨?_, by rw [lineDeg_inl]; exact hdw⟩
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact Or.inr ⟨w, hwe, rfl⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyL, hdy⟩
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hyL
        rcases hyL with rfl | ⟨w, hw, rfl⟩
        · rw [lineDeg_inr] at hdy; omega
        · rw [lineDeg_inl] at hdy
          exact ⟨w, Finset.mem_filter.mpr ⟨hw, hdy⟩, rfl⟩
    rw [h1, h2, ← hgE_line e]
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hdx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxL, by rw [← hf_lineDeg x]; exact hdx⟩
    · intro _ _ _ _ h; exact f.injective h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyL, hdy⟩
      rcases Finset.mem_image.mp hyL with ⟨x, hxL, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxL, by rw [hf_lineDeg x]; exact hdy⟩, rfl⟩
  have hDeg1Card : ∀ e : G.edgeFinset,
      (e.1.toFinset.filter (fun v : V => G.degree v = 1)).card =
      ((gE e).1.toFinset.filter (fun w : W => H.degree w = 1)).card := by
    intro e
    have hndG : ¬ e.1.IsDiag := G.not_isDiag_of_mem_edgeSet ((G.mem_edgeFinset).mp e.2)
    have hndH : ¬ (gE e).1.IsDiag := H.not_isDiag_of_mem_edgeSet ((H.mem_edgeFinset).mp (gE e).2)
    have hG_pos : ∀ v ∈ e.1.toFinset, 1 ≤ G.degree v := by
      intro v hv
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
        · exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab⟩
        · exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm⟩
    have hH_pos : ∀ w ∈ (gE e).1.toFinset, 1 ≤ H.degree w := by
      intro w hw
      have heMem := (gE e).2
      generalize hEq : (gE e).1 = eVal at heMem hw
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
        · exact Finset.card_pos.mpr ⟨b, (H.mem_neighborFinset _ _).mpr hab⟩
        · exact Finset.card_pos.mpr ⟨a, (H.mem_neighborFinset _ _).mpr hab.symm⟩
    have hG_split : (e.1.toFinset.filter (fun v => G.degree v = 1)).card +
        (e.1.toFinset.filter (fun v => 2 ≤ G.degree v)).card = 2 := by
      have hs := Finset.card_filter_add_card_filter_not (s := e.1.toFinset)
        (p := fun v => 2 ≤ G.degree v)
      rw [Sym2.card_toFinset_of_not_isDiag e.1 hndG] at hs
      have hEqF : e.1.toFinset.filter (fun v => ¬ 2 ≤ G.degree v) =
          e.1.toFinset.filter (fun v => G.degree v = 1) := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, h⟩ => ⟨hv, by have := hG_pos v hv; omega⟩, fun ⟨hv, h⟩ => ⟨hv, by omega⟩⟩
      rw [hEqF] at hs; omega
    have hH_split : ((gE e).1.toFinset.filter (fun w => H.degree w = 1)).card +
        ((gE e).1.toFinset.filter (fun w => 2 ≤ H.degree w)).card = 2 := by
      have hs := Finset.card_filter_add_card_filter_not (s := (gE e).1.toFinset)
        (p := fun w => 2 ≤ H.degree w)
      rw [Sym2.card_toFinset_of_not_isDiag (gE e).1 hndH] at hs
      have hEqF : (gE e).1.toFinset.filter (fun w => ¬ 2 ≤ H.degree w) =
          (gE e).1.toFinset.filter (fun w => H.degree w = 1) := by
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, h⟩ => ⟨hw, by have := hH_pos w hw; omega⟩, fun ⟨hw, h⟩ => ⟨hw, by omega⟩⟩
      rw [hEqF] at hs; omega
    have := hHighEndpoints e
    omega
  let eDeg1 (e : G.edgeFinset) :
      ↥(e.1.toFinset.filter (fun v : V => G.degree v = 1)) ≃
      ↥((gE e).1.toFinset.filter (fun w : W => H.degree w = 1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hDeg1Card e])
  have hex_unique_edgeG : ∀ v : V, G.degree v = 1 → ∃! e : G.edgeFinset, v ∈ e.1.toFinset := by
    intro v hv1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hv1
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
    refine ⟨⟨s(v, u), (G.mem_edgeFinset).mpr huv⟩, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v u), ?_⟩
    rintro ⟨eVal, heMem⟩ hve
    apply Subtype.ext
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl | rfl
      · have hb : b = u := Finset.mem_singleton.mp (hu ▸ (G.mem_neighborFinset _ _).mpr hab)
        subst hb; rfl
      · have ha : a = u := Finset.mem_singleton.mp (hu ▸ (G.mem_neighborFinset _ _).mpr hab.symm)
        subst ha; exact Sym2.eq_swap
  have hex_unique_edgeH : ∀ w : W, H.degree w = 1 → ∃! e' : H.edgeFinset, w ∈ e'.1.toFinset := by
    intro w hw1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hw1
    have hwu : H.Adj w u := (H.mem_neighborFinset w u).mp (hu ▸ Finset.mem_singleton_self u)
    refine ⟨⟨s(w, u), (H.mem_edgeFinset).mpr hwu⟩, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left w u), ?_⟩
    rintro ⟨eVal, heMem⟩ hwe
    apply Subtype.ext
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl
      · have hb : b = u := Finset.mem_singleton.mp (hu ▸ (H.mem_neighborFinset _ _).mpr hab)
        subst hb; rfl
      · have ha : a = u := Finset.mem_singleton.mp (hu ▸ (H.mem_neighborFinset _ _).mpr hab.symm)
        subst ha; exact Sym2.eq_swap
  let toW (v : V) : W :=
    if h0 : G.degree v = 0 then Classical.choose (hf_deg0 v h0)
    else if h2 : 2 ≤ G.degree v then Classical.choose (hf_deg2 v h2)
    else
      have h1 : G.degree v = 1 := by omega
      let e := Classical.choose (hex_unique_edgeG v h1)
      have hve : v ∈ e.1.toFinset := (Classical.choose_spec (hex_unique_edgeG v h1)).1
      (eDeg1 e ⟨v, Finset.mem_filter.mpr ⟨hve, h1⟩⟩).1
  let toV (w : W) : V :=
    if h0 : H.degree w = 0 then Classical.choose (hf_symm_deg0 w h0)
    else if h2 : 2 ≤ H.degree w then Classical.choose (hf_symm_deg2 w h2)
    else
      have h1 : H.degree w = 1 := by omega
      let e' := Classical.choose (hex_unique_edgeH w h1)
      have hwe' : w ∈ e'.1.toFinset := (Classical.choose_spec (hex_unique_edgeH w h1)).1
      ((eDeg1 (gE.symm e')).symm ⟨w, Finset.mem_filter.mpr ⟨by simpa using hwe', h1⟩⟩).1
  have htoW_deg0 : ∀ v : V, (h0 : G.degree v = 0) →
      f (Sum.inl v) = Sum.inl (toW v) ∧ H.degree (toW v) = 0 := fun v h0 => by
    have hspec := Classical.choose_spec (hf_deg0 v h0)
    have : toW v = Classical.choose (hf_deg0 v h0) := dite_eq_left h0
    rw [this]; exact hspec
  have htoW_deg2 : ∀ v : V, (h2 : 2 ≤ G.degree v) →
      f (Sum.inl v) = Sum.inl (toW v) ∧ 2 ≤ H.degree (toW v) := fun v h2 => by
    have h0 : ¬ G.degree v = 0 := by omega
    have hspec := Classical.choose_spec (hf_deg2 v h2)
    have : toW v = Classical.choose (hf_deg2 v h2) := by
      dsimp only [toW]; rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h2]
    rw [this]; exact hspec
  have htoW_deg1 : ∀ v : V, (h1 : G.degree v = 1) → ∀ (e : G.edgeFinset) (hve : v ∈ e.1.toFinset),
      toW v = (eDeg1 e ⟨v, Finset.mem_filter.mpr ⟨hve, h1⟩⟩).1 := fun v h1 e hve => by
    have h0 : ¬ G.degree v = 0 := by omega
    have h2 : ¬ 2 ≤ G.degree v := by omega
    have heEq : Classical.choose (hex_unique_edgeG v h1) = e :=
      (Classical.choose_spec (hex_unique_edgeG v h1)).2 e hve |>.symm
    dsimp only [toW]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h2)]
    subst heEq; rfl
  have htoV_deg0 : ∀ w : W, (h0 : H.degree w = 0) →
      f.symm (Sum.inl w) = Sum.inl (toV w) ∧ G.degree (toV w) = 0 := fun w h0 => by
    have hspec := Classical.choose_spec (hf_symm_deg0 w h0)
    have : toV w = Classical.choose (hf_symm_deg0 w h0) := dite_eq_left h0
    rw [this]; exact hspec
  have htoV_deg2 : ∀ w : W, (h2 : 2 ≤ H.degree w) →
      f.symm (Sum.inl w) = Sum.inl (toV w) ∧ 2 ≤ G.degree (toV w) := fun w h2 => by
    have h0 : ¬ H.degree w = 0 := by omega
    have hspec := Classical.choose_spec (hf_symm_deg2 w h2)
    have : toV w = Classical.choose (hf_symm_deg2 w h2) := by
      dsimp only [toV]; rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h2]
    rw [this]; exact hspec
  have htoV_deg1 : ∀ w : W, (h1 : H.degree w = 1) → ∀ (e : G.edgeFinset) (hwe : w ∈ (gE e).1.toFinset),
      toV w = ((eDeg1 e).symm ⟨w, Finset.mem_filter.mpr ⟨hwe, h1⟩⟩).1 := fun w h1 e hwe => by
    have h0 : ¬ H.degree w = 0 := by omega
    have h2 : ¬ 2 ≤ H.degree w := by omega
    have heEq : Classical.choose (hex_unique_edgeH w h1) = gE e :=
      (Classical.choose_spec (hex_unique_edgeH w h1)).2 (gE e) hwe |>.symm
    dsimp only [toV]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h2)]
    have hsym : gE.symm (Classical.choose (hex_unique_edgeH w h1)) = e := by
      rw [heEq, Equiv.symm_apply_apply]
    have hcast : ∀ (e₁ e₂ : G.edgeFinset) (he : e₁ = e₂) (hw1 : w ∈ (gE e₁).1.toFinset),
        ((eDeg1 e₁).symm ⟨w, Finset.mem_filter.mpr ⟨hw1, h1⟩⟩).1 =
        ((eDeg1 e₂).symm ⟨w, Finset.mem_filter.mpr ⟨he ▸ hw1, h1⟩⟩).1 := by
      intro e₁ e₂ he _; subst he; rfl
    exact hcast _ e hsym (by rw [Equiv.apply_symm_apply]; exact (Classical.choose_spec (hex_unique_edgeH w h1)).1)
  let ψV : V ≃ W :=
    { toFun := toW
      invFun := toV
      left_inv := fun v => by
        by_cases h0 : G.degree v = 0
        · obtain ⟨hfv, hw0⟩ := htoW_deg0 v h0
          obtain ⟨hfw, _⟩ := htoV_deg0 (toW v) hw0
          have : (Sum.inl v : V ⊕ G.edgeFinset) = Sum.inl (toV (toW v)) := by rw [← hfw, ← hfv]; simp
          exact (Sum.inl.inj this).symm
        · by_cases h2 : 2 ≤ G.degree v
          · obtain ⟨hfv, hw2⟩ := htoW_deg2 v h2
            obtain ⟨hfw, _⟩ := htoV_deg2 (toW v) hw2
            have : (Sum.inl v : V ⊕ G.edgeFinset) = Sum.inl (toV (toW v)) := by rw [← hfw, ← hfv]; simp
            exact (Sum.inl.inj this).symm
          · have h1 : G.degree v = 1 := by omega
            let e := Classical.choose (hex_unique_edgeG v h1)
            have hve : v ∈ e.1.toFinset := (Classical.choose_spec (hex_unique_edgeG v h1)).1
            have hwEq := htoW_deg1 v h1 e hve
            have hwMem := Finset.mem_filter.mp (eDeg1 e ⟨v, Finset.mem_filter.mpr ⟨hve, h1⟩⟩).2
            have hw1 : H.degree (toW v) = 1 := hwEq ▸ hwMem.2
            have hwe : toW v ∈ (gE e).1.toFinset := hwEq ▸ hwMem.1
            rw [htoV_deg1 (toW v) hw1 e hwe]
            have hsub : (⟨toW v, Finset.mem_filter.mpr ⟨hwe, hw1⟩⟩ :
                ↥((gE e).1.toFinset.filter (fun w => H.degree w = 1))) =
                eDeg1 e ⟨v, Finset.mem_filter.mpr ⟨hve, h1⟩⟩ := Subtype.ext hwEq
            exact congrArg Subtype.val ((congrArg (eDeg1 e).symm hsub).trans
              ((eDeg1 e).symm_apply_apply _))
      right_inv := fun w => by
        by_cases h0 : H.degree w = 0
        · obtain ⟨hfw, hv0⟩ := htoV_deg0 w h0
          obtain ⟨hfv, _⟩ := htoW_deg0 (toV w) hv0
          have : (Sum.inl w : W ⊕ H.edgeFinset) = Sum.inl (toW (toV w)) := by rw [← hfv, ← hfw]; simp
          exact (Sum.inl.inj this).symm
        · by_cases h2 : 2 ≤ H.degree w
          · obtain ⟨hfw, hv2⟩ := htoV_deg2 w h2
            obtain ⟨hfv, _⟩ := htoW_deg2 (toV w) hv2
            have : (Sum.inl w : W ⊕ H.edgeFinset) = Sum.inl (toW (toV w)) := by rw [← hfv, ← hfw]; simp
            exact (Sum.inl.inj this).symm
          · have h1 : H.degree w = 1 := by omega
            let e' := Classical.choose (hex_unique_edgeH w h1)
            let e := gE.symm e'
            have hge : gE e = e' := gE.apply_symm_apply e'
            have hwe : w ∈ (gE e).1.toFinset := by
              rw [hge]; exact (Classical.choose_spec (hex_unique_edgeH w h1)).1
            have hvEq := htoV_deg1 w h1 e hwe
            have hvMem := Finset.mem_filter.mp ((eDeg1 e).symm ⟨w, Finset.mem_filter.mpr ⟨hwe, h1⟩⟩).2
            have hv1 : G.degree (toV w) = 1 := hvEq ▸ hvMem.2
            have hve : toV w ∈ e.1.toFinset := hvEq ▸ hvMem.1
            rw [htoW_deg1 (toV w) hv1 e hve]
            have hsub : (⟨toV w, Finset.mem_filter.mpr ⟨hve, hv1⟩⟩ :
                ↥(e.1.toFinset.filter (fun v => G.degree v = 1))) =
                (eDeg1 e).symm ⟨w, Finset.mem_filter.mpr ⟨hwe, h1⟩⟩ := Subtype.ext hvEq
            exact congrArg Subtype.val ((congrArg (eDeg1 e) hsub).trans
              ((eDeg1 e).apply_symm_apply _)) }
  have hMapEdge : ∀ (e : G.edgeFinset) (v : V), v ∈ e.1.toFinset → ψV v ∈ (gE e).1.toFinset := by
    intro e v hve
    have hpos : 1 ≤ G.degree v := by
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl | rfl
        · exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab⟩
        · exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm⟩
    by_cases h2 : 2 ≤ G.degree v
    · obtain ⟨hfv, _⟩ := htoW_deg2 v h2
      have hmemL : Sum.inl (ψV v) ∈ lineOfEdge H (gE e) := by
        change Sum.inl (toW v) ∈ lineOfEdge H (gE e)
        rw [← hgE_line e, ← hfv]
        refine Finset.mem_image_of_mem f ?_
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact Or.inr ⟨v, hve, rfl⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hmemL
      rcases hmemL with h | ⟨w, hw, h⟩
      · exact absurd h (by simp)
      · exact (Sum.inl.inj h) ▸ hw
    · have h1 : G.degree v = 1 := by omega
      change toW v ∈ (gE e).1.toFinset
      rw [htoW_deg1 v h1 e hve]
      exact (Finset.mem_filter.mp (eDeg1 e ⟨v, Finset.mem_filter.mpr ⟨hve, h1⟩⟩).2).1
  have hMapEdgeInv : ∀ (e : G.edgeFinset) (w : W), w ∈ (gE e).1.toFinset → ψV.symm w ∈ e.1.toFinset := by
    intro e w hwe
    have hpos : 1 ≤ H.degree w := by
      have heMem := (gE e).2
      generalize hEq : (gE e).1 = eVal at heMem hwe
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl
        · exact Finset.card_pos.mpr ⟨b, (H.mem_neighborFinset _ _).mpr hab⟩
        · exact Finset.card_pos.mpr ⟨a, (H.mem_neighborFinset _ _).mpr hab.symm⟩
    by_cases h2 : 2 ≤ H.degree w
    · obtain ⟨hfw, _⟩ := htoV_deg2 w h2
      have hmemL : Sum.inl (ψV.symm w) ∈ lineOfEdge G e := by
        have hpre : (lineOfEdge H (gE e)).image f.symm = lineOfEdge G e := by
          rw [← hgE_line e, Finset.image_image]; simp [Function.comp_def]
        change Sum.inl (toV w) ∈ lineOfEdge G e
        rw [← hpre, ← hfw]
        refine Finset.mem_image_of_mem f.symm ?_
        simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact Or.inr ⟨w, hwe, rfl⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hmemL
      rcases hmemL with h | ⟨v, hv, h⟩
      · exact absurd h (by simp)
      · exact (Sum.inl.inj h) ▸ hv
    · have h1 : H.degree w = 1 := by omega
      change toV w ∈ e.1.toFinset
      rw [htoV_deg1 w h1 e hwe]
      exact (Finset.mem_filter.mp ((eDeg1 e).symm ⟨w, Finset.mem_filter.mpr ⟨hwe, h1⟩⟩).2).1
  refine ⟨{
    toEquiv := ψV
    map_rel_iff' := by
      intro u v
      constructor
      · intro hHadj
        let e' : H.edgeFinset := ⟨s(ψV u, ψV v), (H.mem_edgeFinset).mpr hHadj⟩
        let e : G.edgeFinset := gE.symm e'
        have hge : gE e = e' := gE.apply_symm_apply e'
        have huMem : u ∈ e.1.toFinset := by
          have := hMapEdgeInv e (ψV u) (by rw [hge]; exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
          simpa using this
        have hvMem : v ∈ e.1.toFinset := by
          have := hMapEdgeInv e (ψV v) (by rw [hge]; exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
          simpa using this
        have huv_ne : u ≠ v := fun h => hHadj.ne (h ▸ rfl)
        rcases e with ⟨eVal, heMem⟩
        induction eVal using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp huMem) with rfl | rfl <;>
            rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hvMem) with rfl | rfl
          · exact absurd rfl huv_ne
          · exact hab
          · exact hab.symm
          · exact absurd rfl huv_ne
      · intro hGadj
        let e : G.edgeFinset := ⟨s(u, v), (G.mem_edgeFinset).mpr hGadj⟩
        have huMem : ψV u ∈ (gE e).1.toFinset :=
          hMapEdge e u (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
        have hvMem : ψV v ∈ (gE e).1.toFinset :=
          hMapEdge e v (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
        have huv_ne : ψV u ≠ ψV v := fun h => hGadj.ne (ψV.injective h)
        have heMem := (gE e).2
        generalize hEq : (gE e).1 = eVal at heMem huMem hvMem
        induction eVal using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp huMem) with h1 | h1 <;>
            rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hvMem) with h2 | h2
          · exact absurd (h1.trans h2.symm) huv_ne
          · rw [h1, h2]; exact hab
          · rw [h1, h2]; exact hab.symm
          · exact absurd (h1.trans h2.symm) huv_ne }⟩

/-! ## 4. Aligned Minor Decks of `graphMatroid G` and Reduction from Rank-3 Minor Reconstruction -/

private theorem graphMatroid_deleteEdge_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (e : G.edgeFinset) (e' : H.edgeFinset)
    (φ : (G.deleteEdges {e.1}) ≃g (H.deleteEdges {e'.1})) :
    Nonempty (((graphMatroid G hG) ＼ {Sum.inr e}) ≃i ((graphMatroid H hH) ＼ {Sum.inr e'})) := by
  classical
  have hφ_edge : ∀ e₁ : G.edgeFinset, e₁ ≠ e →
      Sym2.map φ.toEquiv e₁.1 ∈ H.edgeFinset ∧ Sym2.map φ.toEquiv e₁.1 ≠ e'.1 := by
    intro e₁ he₁
    have h1 : e₁.1 ∈ (G.deleteEdges {e.1}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨(G.mem_edgeFinset).mp e₁.2, fun h => he₁ (Subtype.ext h)⟩
    have h2 : Sym2.map φ.toEquiv e₁.1 ∈ (H.deleteEdges {e'.1}).edgeSet := by
      rcases e₁ with ⟨eVal, _⟩
      induction eVal using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.mpr h1
    rw [SimpleGraph.edgeSet_deleteEdges] at h2
    exact ⟨(H.mem_edgeFinset).mpr h2.1, h2.2⟩
  have hφ_edge_inv : ∀ e₂ : H.edgeFinset, e₂ ≠ e' →
      Sym2.map φ.toEquiv.symm e₂.1 ∈ G.edgeFinset ∧ Sym2.map φ.toEquiv.symm e₂.1 ≠ e.1 := by
    intro e₂ he₂
    have h1 : e₂.1 ∈ (H.deleteEdges {e'.1}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨(H.mem_edgeFinset).mp e₂.2, fun h => he₂ (Subtype.ext h)⟩
    have h2 : Sym2.map φ.toEquiv.symm e₂.1 ∈ (G.deleteEdges {e.1}).edgeSet := by
      rcases e₂ with ⟨eVal, _⟩
      induction eVal using Sym2.ind with
      | _ a b => exact φ.symm.map_rel_iff.mpr h1
    rw [SimpleGraph.edgeSet_deleteEdges] at h2
    exact ⟨(G.mem_edgeFinset).mpr h2.1, h2.2⟩
  let pE : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun e₁ =>
        if h : e₁ = e then e'
        else ⟨Sym2.map φ.toEquiv e₁.1, (hφ_edge e₁ h).1⟩
      invFun := fun e₂ =>
        if h : e₂ = e' then e
        else ⟨Sym2.map φ.toEquiv.symm e₂.1, (hφ_edge_inv e₂ h).1⟩
      left_inv := fun e₁ => by
        by_cases h : e₁ = e
        · subst h; simp
        · have hne : (⟨Sym2.map φ.toEquiv e₁.1, (hφ_edge e₁ h).1⟩ : H.edgeFinset) ≠ e' :=
            fun hEq => (hφ_edge e₁ h).2 (congrArg Subtype.val hEq)
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          apply Subtype.ext
          dsimp only
          have hcomp : φ.toEquiv.symm ∘ φ.toEquiv = id := funext φ.toEquiv.symm_apply_apply
          rw [Sym2.map_map, hcomp, Sym2.map_id]; rfl
      right_inv := fun e₂ => by
        by_cases h : e₂ = e'
        · subst h; simp
        · have hne : (⟨Sym2.map φ.toEquiv.symm e₂.1, (hφ_edge_inv e₂ h).1⟩ : G.edgeFinset) ≠ e :=
            fun hEq => (hφ_edge_inv e₂ h).2 (congrArg Subtype.val hEq)
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          apply Subtype.ext
          dsimp only
          have hcomp : φ.toEquiv ∘ φ.toEquiv.symm = id := funext φ.toEquiv.apply_symm_apply
          rw [Sym2.map_map, hcomp, Sym2.map_id]; rfl }
  have hpE_e : pE e = e' := by simp only [pE, Equiv.coe_fn_mk, ↓reduceDIte]
  let p : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset) := Equiv.sumCongr φ.toEquiv pE
  refine ⟨sparsePaving_deleteElem_iso_equiv (graphLines_isSparsePaving G hG)
    (graphLines_isSparsePaving H hH) (graphMatroid_exists_base_avoiding G hG (Sum.inr e))
    (graphMatroid_exists_base_avoiding H hH (Sum.inr e')) p
    (by simp [p, hpE_e]) ?_⟩
  ext L
  simp only [Finset.mem_image, Finset.mem_filter, graphLines]
  constructor
  · rintro ⟨L₁, ⟨⟨e₁, -, rfl⟩, hnot⟩, rfl⟩
    have hene : e₁ ≠ e := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
    have hpE : pE e₁ = ⟨Sym2.map φ.toEquiv e₁.1, (hφ_edge e₁ hene).1⟩ :=
      dite_eq_right_of_eq_false (eq_false hene)
    have himgL : (lineOfEdge G e₁).image p = lineOfEdge H (pE e₁) := by
      ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, rfl | ⟨v, hv, rfl⟩, rfl⟩
        · left; rfl
        · right; refine ⟨φ v, ?_, rfl⟩
          rw [hpE, Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e₁, Or.inl rfl, rfl⟩
        · rw [hpE, Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨v, hv, rfl⟩
          exact ⟨Sum.inl v, Or.inr ⟨v, Sym2.mem_toFinset.mpr hv, rfl⟩, rfl⟩
    rw [himgL]
    refine ⟨⟨pE e₁, Finset.mem_univ _, rfl⟩, ?_⟩
    intro hin
    simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
    have hEq : e' = pE e₁ := hin.elim Sum.inr.inj (fun ⟨_, _, h⟩ => nomatch h)
    exact hene (pE.injective (hEq.symm.trans hpE_e.symm))
  · rintro ⟨⟨e₂, -, rfl⟩, hnot⟩
    have hene : e₂ ≠ e' := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
    let e₁ := pE.symm e₂
    have he₁ne : e₁ ≠ e := fun h => hene (by rw [← pE.apply_symm_apply e₂, show pE.symm e₂ = e from h, hpE_e])
    have hpE : pE e₁ = e₂ := pE.apply_symm_apply e₂
    have hpE' : pE e₁ = ⟨Sym2.map φ.toEquiv e₁.1, (hφ_edge e₁ he₁ne).1⟩ :=
      dite_eq_right_of_eq_false (eq_false he₁ne)
    refine ⟨lineOfEdge G e₁, ⟨⟨e₁, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · intro hin
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      exact he₁ne (hin.elim (fun h => (Sum.inr.inj h).symm) (fun ⟨_, _, h⟩ => nomatch h))
    · ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, rfl | ⟨v, hv, rfl⟩, rfl⟩
        · left; exact congrArg Sum.inr hpE
        · right; refine ⟨φ v, ?_, rfl⟩
          rw [← hpE, hpE', Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e₁, Or.inl rfl, congrArg Sum.inr hpE⟩
        · rw [← hpE, hpE', Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨v, hv, rfl⟩
          exact ⟨Sum.inl v, Or.inr ⟨v, Sym2.mem_toFinset.mpr hv, rfl⟩, rfl⟩

private theorem graphMatroid_contractEdge_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (hVeq : Fintype.card V = Fintype.card W) (hEeq : G.edgeFinset.card = H.edgeFinset.card)
    (e : G.edgeFinset) (e' : H.edgeFinset) :
    Nonempty (((graphMatroid G hG) ／ {Sum.inr e}) ≃i ((graphMatroid H hH) ／ {Sum.inr e'})) := by
  classical
  let L₁ : Finset (V ⊕ G.edgeFinset) := lineOfEdge G e
  let L₂ : Finset (W ⊕ H.edgeFinset) := lineOfEdge H e'
  have hL1m : Sum.inr e ∈ L₁ := Finset.mem_insert_self _ _
  have hL2m : Sum.inr e' ∈ L₂ := Finset.mem_insert_self _ _
  let eL : ↥(L₁.erase (Sum.inr e)) ≃ ↥(L₂.erase (Sum.inr e')) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_erase_of_mem hL1m, Finset.card_erase_of_mem hL2m,
        lineOfEdge_card, lineOfEdge_card])
  let rest₁ : Finset (V ⊕ G.edgeFinset) := Finset.univ \ L₁
  let rest₂ : Finset (W ⊕ H.edgeFinset) := Finset.univ \ L₂
  let eR : ↥rest₁ ≃ ↥rest₂ :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_coe, Fintype.card_coe, hVeq, hEeq, lineOfEdge_card, lineOfEdge_card])
  let p : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset) :=
    { toFun := fun z =>
        if hz0 : z = Sum.inr e then Sum.inr e'
        else if hz1 : z ∈ L₁.erase (Sum.inr e) then (eL ⟨z, hz1⟩).1
        else (eR ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h =>
          hz1 (Finset.mem_erase.mpr ⟨hz0, h⟩)⟩⟩).1
      invFun := fun y =>
        if hy0 : y = Sum.inr e' then Sum.inr e
        else if hy1 : y ∈ L₂.erase (Sum.inr e') then (eL.symm ⟨y, hy1⟩).1
        else (eR.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h =>
          hy1 (Finset.mem_erase.mpr ⟨hy0, h⟩)⟩⟩).1
      left_inv := fun z => by
        by_cases hz0 : z = Sum.inr e
        · subst hz0; simp
        · by_cases hz1 : z ∈ L₁.erase (Sum.inr e)
          · have hm := (eL ⟨z, hz1⟩).2
            have hne : (eL ⟨z, hz1⟩).1 ≠ Sum.inr e' := (Finset.mem_erase.mp hm).1
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hz0), dite_eq_left hz1,
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hm]
            have hEq : (⟨(eL ⟨z, hz1⟩).1, hm⟩ : ↥(L₂.erase (Sum.inr e'))) = eL ⟨z, hz1⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
          · have hmem : z ∈ rest₁ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => hz1 (Finset.mem_erase.mpr ⟨hz0, h⟩)⟩
            have hm := (eR ⟨z, hmem⟩).2
            have hnotL2 : (eR ⟨z, hmem⟩).1 ∉ L₂ := (Finset.mem_sdiff.mp hm).2
            have hne : (eR ⟨z, hmem⟩).1 ≠ Sum.inr e' := fun h => hnotL2 (h ▸ hL2m)
            have hnotE : (eR ⟨z, hmem⟩).1 ∉ L₂.erase (Sum.inr e') :=
              fun h => hnotL2 (Finset.mem_of_mem_erase h)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hz0), dite_eq_right_of_eq_false (eq_false hz1),
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hnotE)]
            have hEq : (⟨(eR ⟨z, hmem⟩).1, _⟩ : ↥rest₂) = eR ⟨z, hmem⟩ := Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy0 : y = Sum.inr e'
        · subst hy0; simp
        · by_cases hy1 : y ∈ L₂.erase (Sum.inr e')
          · have hm := (eL.symm ⟨y, hy1⟩).2
            have hne : (eL.symm ⟨y, hy1⟩).1 ≠ Sum.inr e := (Finset.mem_erase.mp hm).1
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hy0), dite_eq_left hy1,
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hm]
            have hEq : (⟨(eL.symm ⟨y, hy1⟩).1, hm⟩ : ↥(L₁.erase (Sum.inr e))) = eL.symm ⟨y, hy1⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply]
          · have hmem : y ∈ rest₂ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy1 (Finset.mem_erase.mpr ⟨hy0, h⟩)⟩
            have hm := (eR.symm ⟨y, hmem⟩).2
            have hnotL1 : (eR.symm ⟨y, hmem⟩).1 ∉ L₁ := (Finset.mem_sdiff.mp hm).2
            have hne : (eR.symm ⟨y, hmem⟩).1 ≠ Sum.inr e := fun h => hnotL1 (h ▸ hL1m)
            have hnotE : (eR.symm ⟨y, hmem⟩).1 ∉ L₁.erase (Sum.inr e) :=
              fun h => hnotL1 (Finset.mem_of_mem_erase h)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hy0), dite_eq_right_of_eq_false (eq_false hy1),
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hnotE)]
            have hEq : (⟨(eR.symm ⟨y, hmem⟩).1, _⟩ : ↥rest₁) = eR.symm ⟨y, hmem⟩ := Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply] }
  have hp_e : p (Sum.inr e) = Sum.inr e' := by simp only [p, Equiv.coe_fn_mk, ↓reduceDIte]
  have hpL : L₁.image p = L₂ := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hz0 : z = Sum.inr e
      · subst hz0; rw [hp_e]; exact hL2m
      · have hz1 : z ∈ L₁.erase (Sum.inr e) := Finset.mem_erase.mpr ⟨hz0, hz⟩
        have : p z = (eL ⟨z, hz1⟩).1 := by
          simp only [p, Equiv.coe_fn_mk]
          rw [dite_eq_right_of_eq_false (eq_false hz0), dite_eq_left hz1]
        rw [this]
        exact Finset.mem_of_mem_erase (eL ⟨z, hz1⟩).2
    · intro hy
      by_cases hy0 : y = Sum.inr e'
      · subst hy0; exact ⟨Sum.inr e, hL1m, hp_e⟩
      · have hy1 : y ∈ L₂.erase (Sum.inr e') := Finset.mem_erase.mpr ⟨hy0, hy⟩
        refine ⟨(eL.symm ⟨y, hy1⟩).1, Finset.mem_of_mem_erase (eL.symm ⟨y, hy1⟩).2, ?_⟩
        have hm := (eL.symm ⟨y, hy1⟩).2
        have hne : (eL.symm ⟨y, hy1⟩).1 ≠ Sum.inr e := (Finset.mem_erase.mp hm).1
        simp only [p, Equiv.coe_fn_mk]
        rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hm]
        have hEq : (⟨(eL.symm ⟨y, hy1⟩).1, hm⟩ : ↥(L₁.erase (Sum.inr e))) = eL.symm ⟨y, hy1⟩ :=
          Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
  have hfilt1 : (graphLines G).filter (fun L => Sum.inr e ∈ L) = {L₁} := by
    ext L; simp only [Finset.mem_filter, graphLines, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton, L₁]
    constructor
    · rintro ⟨⟨e₁, rfl⟩, hin⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      have := hin.elim Sum.inr.inj (fun ⟨_, _, h⟩ => nomatch h)
      rw [this]
    · rintro rfl; exact ⟨⟨e, rfl⟩, Finset.mem_insert_self _ _⟩
  have hfilt2 : (graphLines H).filter (fun L => Sum.inr e' ∈ L) = {L₂} := by
    ext L; simp only [Finset.mem_filter, graphLines, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton, L₂]
    constructor
    · rintro ⟨⟨e₂, rfl⟩, hin⟩
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      have := hin.elim Sum.inr.inj (fun ⟨_, _, h⟩ => nomatch h)
      rw [this]
    · rintro rfl; exact ⟨⟨e', rfl⟩, Finset.mem_insert_self _ _⟩
  refine ⟨sparsePaving_contractElem_iso_equiv (graphLines_isSparsePaving G hG)
    (graphLines_isSparsePaving H hH) (graphMatroid_exists_base_containing G hG (Sum.inr e))
    (graphMatroid_exists_base_containing H hH (Sum.inr e')) p hp_e ?_⟩
  rw [hfilt1, hfilt2, Finset.image_singleton, hpL]

private theorem graphMatroid_deleteVert_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (hEeq : G.edgeFinset.card = H.edgeFinset.card)
    (v : V) (w₀ : W) (φ : (G.induce ({v}ᶜ : Set V)) ≃g (H.induce ({w₀}ᶜ : Set W))) :
    Nonempty (((graphMatroid G hG) ＼ {Sum.inl v}) ≃i ((graphMatroid H hH) ＼ {Sum.inl w₀})) := by
  classical
  have hdeg_eq : G.degree v = H.degree w₀ := by
    have h1 := card_edgeFinset_induce_add_degree G v
    have h2 := card_edgeFinset_induce_add_degree H w₀
    have h3 : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
        (H.induce ({w₀}ᶜ : Set W)).edgeFinset.card := by
      have := Fintype.card_congr φ.mapEdgeSet; simpa [SimpleGraph.edgeFinset_card] using this
    omega
  let pV : V ≃ W :=
    { toFun := fun u => if h : u = v then w₀ else (φ ⟨u, h⟩).1
      invFun := fun w => if h : w = w₀ then v else (φ.symm ⟨w, h⟩).1
      left_inv := fun u => by
        by_cases h : u = v
        · subst h; simp
        · have hne : (φ ⟨u, h⟩).1 ≠ w₀ := (φ ⟨u, h⟩).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          have hEq : (⟨(φ ⟨u, h⟩).1, hne⟩ : ({w₀}ᶜ : Set W)) = φ ⟨u, h⟩ := Subtype.ext rfl
          rw [hEq, RelIso.symm_apply_apply]
      right_inv := fun w => by
        by_cases h : w = w₀
        · subst h; simp
        · have hne : (φ.symm ⟨w, h⟩).1 ≠ v := (φ.symm ⟨w, h⟩).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hne)]
          have hEq : (⟨(φ.symm ⟨w, h⟩).1, hne⟩ : ({v}ᶜ : Set V)) = φ.symm ⟨w, h⟩ := Subtype.ext rfl
          rw [hEq, RelIso.apply_symm_apply] }
  let incG : Finset G.edgeFinset := Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1)
  let incH : Finset H.edgeFinset := Finset.univ.filter (fun e' : H.edgeFinset => w₀ ∈ e'.1)
  have hincG_card : incG.card = G.degree v := by
    rw [SimpleGraph.degree]
    refine (Finset.card_bij (fun u hu => ⟨s(v, u), (G.mem_edgeFinset).mpr
        ((G.mem_neighborFinset v u).mp hu)⟩) ?_ ?_ ?_).symm
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ _ hEq
      have huv₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h huv₁.ne.symm
    · intro e he
      have hve : v ∈ e.1 := (Finset.mem_filter.mp he).2
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, (G.mem_neighborFinset _ _).mpr hab, rfl⟩
        · exact ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩
  have hincH_card : incH.card = H.degree w₀ := by
    rw [SimpleGraph.degree]
    refine (Finset.card_bij (fun w hw => ⟨s(w₀, w), (H.mem_edgeFinset).mpr
        ((H.mem_neighborFinset w₀ w).mp hw)⟩) ?_ ?_ ?_).symm
    · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left w₀ w⟩
    · intro w₁ hw₁ w₂ _ hEq
      have hwv₁ : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h hwv₁.ne.symm
    · intro e' he'
      have hwe' : w₀ ∈ e'.1 := (Finset.mem_filter.mp he').2
      rcases e' with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
        rcases Sym2.mem_iff.mp hwe' with rfl | rfl
        · exact ⟨b, (H.mem_neighborFinset _ _).mpr hab, rfl⟩
        · exact ⟨a, (H.mem_neighborFinset _ _).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩
  let eInc : ↥incG ≃ ↥incH :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hincG_card, hincH_card, hdeg_eq])
  have hnonInc_to : ∀ e : G.edgeFinset, v ∉ e.1 →
      Sym2.map pV e.1 ∈ H.edgeFinset ∧ w₀ ∉ Sym2.map pV e.1 := by
    intro e hve
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
      have ha : a ≠ v := fun h => hve (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v := fun h => hve (h ▸ Sym2.mem_mk_right a b)
      have hpa : pV a = (φ ⟨a, ha⟩).1 := dite_eq_right_of_eq_false (eq_false ha)
      have hpb : pV b = (φ ⟨b, hb⟩).1 := dite_eq_right_of_eq_false (eq_false hb)
      have hHadj : H.Adj (pV a) (pV b) := by rw [hpa, hpb]; exact φ.map_rel_iff.mpr hab
      refine ⟨(H.mem_edgeFinset).mpr hHadj, fun hmem => ?_⟩
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact (φ ⟨a, ha⟩).2 (hpa ▸ h.symm)
      · exact (φ ⟨b, hb⟩).2 (hpb ▸ h.symm)
  have hnonInc_inv : ∀ e' : H.edgeFinset, w₀ ∉ e'.1 →
      Sym2.map pV.symm e'.1 ∈ G.edgeFinset ∧ v ∉ Sym2.map pV.symm e'.1 := by
    intro e' hwe'
    rcases e' with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
      have ha : a ≠ w₀ := fun h => hwe' (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ w₀ := fun h => hwe' (h ▸ Sym2.mem_mk_right a b)
      have hpa : pV.symm a = (φ.symm ⟨a, ha⟩).1 := dite_eq_right_of_eq_false (eq_false ha)
      have hpb : pV.symm b = (φ.symm ⟨b, hb⟩).1 := dite_eq_right_of_eq_false (eq_false hb)
      have hGadj : G.Adj (pV.symm a) (pV.symm b) := by rw [hpa, hpb]; exact φ.symm.map_rel_iff.mpr hab
      refine ⟨(G.mem_edgeFinset).mpr hGadj, fun hmem => ?_⟩
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact (φ.symm ⟨a, ha⟩).2 (hpa ▸ h.symm)
      · exact (φ.symm ⟨b, hb⟩).2 (hpb ▸ h.symm)
  let pE : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun e =>
        if h : v ∈ e.1 then (eInc ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).1
        else ⟨Sym2.map pV e.1, (hnonInc_to e h).1⟩
      invFun := fun e' =>
        if h : w₀ ∈ e'.1 then (eInc.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).1
        else ⟨Sym2.map pV.symm e'.1, (hnonInc_inv e' h).1⟩
      left_inv := fun e => by
        by_cases h : v ∈ e.1
        · have hm := (eInc ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).2
          have hmemH : w₀ ∈ (eInc ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).1.1 :=
            (Finset.mem_filter.mp hm).2
          dsimp only
          rw [dite_eq_left h, dite_eq_left hmemH]
          have hEq : (⟨(eInc ⟨e, _⟩).1, _⟩ : ↥incH) =
              eInc ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩ := Subtype.ext rfl
          rw [hEq, Equiv.symm_apply_apply]
        · have hnotH : w₀ ∉ Sym2.map pV e.1 := (hnonInc_to e h).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hnotH)]
          apply Subtype.ext; dsimp only; rw [Sym2.map_map]; simp
      right_inv := fun e' => by
        by_cases h : w₀ ∈ e'.1
        · have hm := (eInc.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).2
          have hmemG : v ∈ (eInc.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).1.1 :=
            (Finset.mem_filter.mp hm).2
          dsimp only
          rw [dite_eq_left h, dite_eq_left hmemG]
          have hEq : (⟨(eInc.symm ⟨e', _⟩).1, _⟩ : ↥incG) =
              eInc.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩ := Subtype.ext rfl
          rw [hEq, Equiv.apply_symm_apply]
        · have hnotG : v ∉ Sym2.map pV.symm e'.1 := (hnonInc_inv e' h).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hnotG)]
          apply Subtype.ext; dsimp only; rw [Sym2.map_map]; simp }
  let p : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset) := Equiv.sumCongr pV pE
  have hpV_v : pV v = w₀ := by simp only [pV, Equiv.coe_fn_mk, ↓reduceDIte]
  refine ⟨sparsePaving_deleteElem_iso_equiv (graphLines_isSparsePaving G hG)
    (graphLines_isSparsePaving H hH) (graphMatroid_exists_base_avoiding G hG (Sum.inl v))
    (graphMatroid_exists_base_avoiding H hH (Sum.inl w₀)) p (by simp [p, hpV_v]) ?_⟩
  ext L
  simp only [Finset.mem_image, Finset.mem_filter, graphLines]
  constructor
  · rintro ⟨L₁, ⟨⟨e, -, rfl⟩, hnot⟩, rfl⟩
    have hve : v ∉ e.1 := fun h => hnot (by
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact Or.inr ⟨v, Sym2.mem_toFinset.mpr h, rfl⟩)
    have hpE : pE e = ⟨Sym2.map pV e.1, (hnonInc_to e hve).1⟩ :=
      dite_eq_right_of_eq_false (eq_false hve)
    have himgL : (lineOfEdge G e).image p = lineOfEdge H (pE e) := by
      ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · left; rfl
        · right; refine ⟨pV u, ?_, rfl⟩
          rw [hpE, Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hu, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e, Or.inl rfl, rfl⟩
        · rw [hpE, Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨u, hu, rfl⟩
          exact ⟨Sum.inl u, Or.inr ⟨u, Sym2.mem_toFinset.mpr hu, rfl⟩, rfl⟩
    rw [himgL]
    refine ⟨⟨pE e, Finset.mem_univ _, rfl⟩, ?_⟩
    intro hin
    simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
    rcases hin with h | ⟨w, hw, h⟩
    · exact nomatch h
    · have hbw : w₀ ∈ (pE e).1 := Sym2.mem_toFinset.mp ((Sum.inl.inj h) ▸ hw)
      rw [hpE] at hbw
      exact (hnonInc_to e hve).2 hbw
  · rintro ⟨⟨e', -, rfl⟩, hnot⟩
    have hwe' : w₀ ∉ e'.1 := fun h => hnot (by
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact Or.inr ⟨w₀, Sym2.mem_toFinset.mpr h, rfl⟩)
    let e := pE.symm e'
    have hve : v ∉ e.1 := by
      have : e = ⟨Sym2.map pV.symm e'.1, (hnonInc_inv e' hwe').1⟩ :=
        dite_eq_right_of_eq_false (eq_false hwe')
      rw [this]; exact (hnonInc_inv e' hwe').2
    have hpE : pE e = e' := pE.apply_symm_apply e'
    have hpE' : pE e = ⟨Sym2.map pV e.1, (hnonInc_to e hve).1⟩ :=
      dite_eq_right_of_eq_false (eq_false hve)
    refine ⟨lineOfEdge G e, ⟨⟨e, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · intro hin
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      rcases hin with h | ⟨u, hu, h⟩
      · exact nomatch h
      · exact hve (Sym2.mem_toFinset.mp ((Sum.inl.inj h) ▸ hu))
    · ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · left; exact congrArg Sum.inr hpE
        · right; refine ⟨pV u, ?_, rfl⟩
          rw [← hpE, hpE', Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hu, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e, Or.inl rfl, congrArg Sum.inr hpE⟩
        · rw [← hpE, hpE', Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨u, hu, rfl⟩
          exact ⟨Sum.inl u, Or.inr ⟨u, Sym2.mem_toFinset.mpr hu, rfl⟩, rfl⟩

private theorem graphMatroid_contractVert_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (hVeq : Fintype.card V = Fintype.card W) (hEeq : G.edgeFinset.card = H.edgeFinset.card)
    (v : V) (w₀ : W) (φ : (G.induce ({v}ᶜ : Set V)) ≃g (H.induce ({w₀}ᶜ : Set W))) :
    Nonempty (((graphMatroid G hG) ／ {Sum.inl v}) ≃i ((graphMatroid H hH) ／ {Sum.inl w₀})) := by
  classical
  have hdeg_eq : G.degree v = H.degree w₀ := by
    have h1 := card_edgeFinset_induce_add_degree G v
    have h2 := card_edgeFinset_induce_add_degree H w₀
    have h3 : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
        (H.induce ({w₀}ᶜ : Set W)).edgeFinset.card := by
      have := Fintype.card_congr φ.mapEdgeSet; simpa [SimpleGraph.edgeFinset_card] using this
    omega
  let eNb : ↥(G.neighborFinset v) ≃ ↥(H.neighborFinset w₀) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hdeg_eq)
  let restV : Finset V := Finset.univ \ insert v (G.neighborFinset v)
  let restW : Finset W := Finset.univ \ insert w₀ (H.neighborFinset w₀)
  let eRestV : ↥restV ≃ ↥restW :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Finset.card_univ,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w₀), hVeq]
      change Fintype.card W - (G.degree v + 1) = Fintype.card W - (H.degree w₀ + 1)
      rw [hdeg_eq])
  let pV : V ≃ W :=
    { toFun := fun u =>
        if h0 : u = v then w₀
        else if h1 : u ∈ G.neighborFinset v then (eNb ⟨u, h1⟩).1
        else (eRestV ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [h0, h1]⟩⟩).1
      invFun := fun w =>
        if h0 : w = w₀ then v
        else if h1 : w ∈ H.neighborFinset w₀ then (eNb.symm ⟨w, h1⟩).1
        else (eRestV.symm ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [h0, h1]⟩⟩).1
      left_inv := fun u => by
        by_cases h0 : u = v
        · subst h0; simp
        · by_cases h1 : u ∈ G.neighborFinset v
          · have hm := (eNb ⟨u, h1⟩).2
            have hne : (eNb ⟨u, h1⟩).1 ≠ w₀ := fun h =>
              H.notMem_neighborFinset_self w₀ (by rwa [h] at hm)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h1,
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hm]
            have hEq : (⟨(eNb ⟨u, h1⟩).1, hm⟩ : ↥(H.neighborFinset w₀)) = eNb ⟨u, h1⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
          · have hmem : u ∈ restV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [h0, h1]⟩
            have hm := (eRestV ⟨u, hmem⟩).2
            have hnotIns := (Finset.mem_sdiff.mp hm).2
            have hne : (eRestV ⟨u, hmem⟩).1 ≠ w₀ := fun h => hnotIns (h ▸ Finset.mem_insert_self _ _)
            have hnotNb : (eRestV ⟨u, hmem⟩).1 ∉ H.neighborFinset w₀ :=
              fun h => hnotIns (Finset.mem_insert_of_mem h)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hnotNb)]
            have hEq : (⟨(eRestV ⟨u, hmem⟩).1, _⟩ : ↥restW) = eRestV ⟨u, hmem⟩ := Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
      right_inv := fun w => by
        by_cases h0 : w = w₀
        · subst h0; simp
        · by_cases h1 : w ∈ H.neighborFinset w₀
          · have hm := (eNb.symm ⟨w, h1⟩).2
            have hne : (eNb.symm ⟨w, h1⟩).1 ≠ v := fun h =>
              G.notMem_neighborFinset_self v (by rwa [h] at hm)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h1,
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hm]
            have hEq : (⟨(eNb.symm ⟨w, h1⟩).1, hm⟩ : ↥(G.neighborFinset v)) = eNb.symm ⟨w, h1⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply]
          · have hmem : w ∈ restW := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [h0, h1]⟩
            have hm := (eRestV.symm ⟨w, hmem⟩).2
            have hnotIns := (Finset.mem_sdiff.mp hm).2
            have hne : (eRestV.symm ⟨w, hmem⟩).1 ≠ v := fun h => hnotIns (h ▸ Finset.mem_insert_self _ _)
            have hnotNb : (eRestV.symm ⟨w, hmem⟩).1 ∉ G.neighborFinset v :=
              fun h => hnotIns (Finset.mem_insert_of_mem h)
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hnotNb)]
            have hEq : (⟨(eRestV.symm ⟨w, hmem⟩).1, _⟩ : ↥restV) = eRestV.symm ⟨w, hmem⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply] }
  have hpV_nb : ∀ u : V, G.Adj v u → H.Adj w₀ (pV u) := fun u huv => by
    have h0 : u ≠ v := huv.ne.symm
    have h1 : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
    have : pV u = (eNb ⟨u, h1⟩).1 := by
      simp only [pV, Equiv.coe_fn_mk]
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h1]
    rw [this]
    exact (H.mem_neighborFinset w₀ _).mp (eNb ⟨u, h1⟩).2
  have hpV_nb_inv : ∀ w : W, H.Adj w₀ w → G.Adj v (pV.symm w) := fun w hvw => by
    have h0 : w ≠ w₀ := hvw.ne.symm
    have h1 : w ∈ H.neighborFinset w₀ := (H.mem_neighborFinset w₀ w).mpr hvw
    have : pV.symm w = (eNb.symm ⟨w, h1⟩).1 := by
      simp only [pV, Equiv.symm_mk, Equiv.coe_fn_mk]
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left h1]
    rw [this]
    exact (G.mem_neighborFinset v _).mp (eNb.symm ⟨w, h1⟩).2
  let nonIncG : Finset G.edgeFinset := Finset.univ.filter (fun e : G.edgeFinset => v ∉ e.1)
  let nonIncH : Finset H.edgeFinset := Finset.univ.filter (fun e' : H.edgeFinset => w₀ ∉ e'.1)
  have hnonInc_card : nonIncG.card = nonIncH.card := by
    have hGcard : nonIncG.card = (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
      have hs := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G.edgeFinset)) (p := fun e : G.edgeFinset => v ∈ e.1)
      have h1 : (Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1)).card = G.degree v := by
        rw [SimpleGraph.degree]
        refine (Finset.card_bij (fun u hu => ⟨s(v, u), (G.mem_edgeFinset).mpr
            ((G.mem_neighborFinset v u).mp hu)⟩) ?_ ?_ ?_).symm
        · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩
        · intro u₁ hu₁ u₂ _ hEq
          have huv₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h huv₁.ne.symm
        · intro e he
          rcases e with ⟨eVal, heMem⟩
          have hve : v ∈ eVal := (Finset.mem_filter.mp he).2
          induction eVal using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨b, (G.mem_neighborFinset _ _).mpr hab, rfl⟩
            · exact ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩
      have h2 := card_edgeFinset_induce_add_degree G v
      rw [Finset.card_univ, Fintype.card_coe] at hs
      change _ + nonIncG.card = G.edgeFinset.card at hs
      omega
    have hHcard : nonIncH.card = (H.induce ({w₀}ᶜ : Set W)).edgeFinset.card := by
      have hs := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset H.edgeFinset)) (p := fun e' : H.edgeFinset => w₀ ∈ e'.1)
      have h1 : (Finset.univ.filter (fun e' : H.edgeFinset => w₀ ∈ e'.1)).card = H.degree w₀ := by
        rw [SimpleGraph.degree]
        refine (Finset.card_bij (fun w hw => ⟨s(w₀, w), (H.mem_edgeFinset).mpr
            ((H.mem_neighborFinset w₀ w).mp hw)⟩) ?_ ?_ ?_).symm
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left w₀ w⟩
        · intro w₁ hw₁ w₂ _ hEq
          have hwv₁ : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hwv₁.ne.symm
        · intro e' he'
          rcases e' with ⟨eVal, heMem⟩
          have hwe' : w₀ ∈ eVal := (Finset.mem_filter.mp he').2
          induction eVal using Sym2.ind with
          | _ a b =>
            have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
            rcases Sym2.mem_iff.mp hwe' with rfl | rfl
            · exact ⟨b, (H.mem_neighborFinset _ _).mpr hab, rfl⟩
            · exact ⟨a, (H.mem_neighborFinset _ _).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩
      have h2 := card_edgeFinset_induce_add_degree H w₀
      rw [Finset.card_univ, Fintype.card_coe] at hs
      change _ + nonIncH.card = H.edgeFinset.card at hs
      omega
    have h3 : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
        (H.induce ({w₀}ᶜ : Set W)).edgeFinset.card := by
      have := Fintype.card_congr φ.mapEdgeSet; simpa [SimpleGraph.edgeFinset_card] using this
    omega
  let eRestE : ↥nonIncG ≃ ↥nonIncH :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hnonInc_card])
  have hInc_to : ∀ e : G.edgeFinset, v ∈ e.1 →
      Sym2.map pV e.1 ∈ H.edgeFinset ∧ w₀ ∈ Sym2.map pV e.1 := by
    intro e hve
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (G.mem_edgeFinset).mp heMem
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · have hpv : pV v = w₀ := by simp only [pV, Equiv.coe_fn_mk, ↓reduceDIte]
        have hHadj : H.Adj w₀ (pV b) := hpV_nb b hab
        refine ⟨(H.mem_edgeFinset).mpr (by change H.Adj (pV v) (pV b); rw [hpv]; exact hHadj), ?_⟩
        change w₀ ∈ s(pV v, pV b); rw [hpv]; exact Sym2.mem_mk_left _ _
      · have hpv : pV v = w₀ := by simp only [pV, Equiv.coe_fn_mk, ↓reduceDIte]
        have hHadj : H.Adj w₀ (pV a) := hpV_nb a hab.symm
        refine ⟨(H.mem_edgeFinset).mpr (by change H.Adj (pV a) (pV v); rw [hpv]; exact hHadj.symm), ?_⟩
        change w₀ ∈ s(pV a, pV v); rw [hpv]; exact Sym2.mem_mk_right _ _
  have hInc_inv : ∀ e' : H.edgeFinset, w₀ ∈ e'.1 →
      Sym2.map pV.symm e'.1 ∈ G.edgeFinset ∧ v ∈ Sym2.map pV.symm e'.1 := by
    intro e' hwe'
    rcases e' with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := (H.mem_edgeFinset).mp heMem
      rcases Sym2.mem_iff.mp hwe' with rfl | rfl
      · have hpw : pV.symm w₀ = v := by simp only [pV, Equiv.symm_mk, Equiv.coe_fn_mk, ↓reduceDIte]
        have hGadj : G.Adj v (pV.symm b) := hpV_nb_inv b hab
        refine ⟨(G.mem_edgeFinset).mpr (by change G.Adj (pV.symm w₀) (pV.symm b); rw [hpw]; exact hGadj), ?_⟩
        change v ∈ s(pV.symm w₀, pV.symm b); rw [hpw]; exact Sym2.mem_mk_left _ _
      · have hpw : pV.symm w₀ = v := by simp only [pV, Equiv.symm_mk, Equiv.coe_fn_mk, ↓reduceDIte]
        have hGadj : G.Adj v (pV.symm a) := hpV_nb_inv a hab.symm
        refine ⟨(G.mem_edgeFinset).mpr (by change G.Adj (pV.symm a) (pV.symm w₀); rw [hpw]; exact hGadj.symm), ?_⟩
        change v ∈ s(pV.symm a, pV.symm w₀); rw [hpw]; exact Sym2.mem_mk_right _ _
  let pE : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun e =>
        if h : v ∈ e.1 then ⟨Sym2.map pV e.1, (hInc_to e h).1⟩
        else (eRestE ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).1
      invFun := fun e' =>
        if h : w₀ ∈ e'.1 then ⟨Sym2.map pV.symm e'.1, (hInc_inv e' h).1⟩
        else (eRestE.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).1
      left_inv := fun e => by
        by_cases h : v ∈ e.1
        · have hmemH : w₀ ∈ Sym2.map pV e.1 := (hInc_to e h).2
          dsimp only; rw [dite_eq_left h, dite_eq_left hmemH]
          apply Subtype.ext; dsimp only; rw [Sym2.map_map]; simp
        · have hm := (eRestE ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).2
          have hnotH : w₀ ∉ (eRestE ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩).1.1 :=
            (Finset.mem_filter.mp hm).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hnotH)]
          have hEq : (⟨(eRestE ⟨e, _⟩).1, _⟩ : ↥nonIncH) =
              eRestE ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩ := Subtype.ext rfl
          rw [hEq, Equiv.symm_apply_apply]
      right_inv := fun e' => by
        by_cases h : w₀ ∈ e'.1
        · have hmemG : v ∈ Sym2.map pV.symm e'.1 := (hInc_inv e' h).2
          dsimp only; rw [dite_eq_left h, dite_eq_left hmemG]
          apply Subtype.ext; dsimp only; rw [Sym2.map_map]; simp
        · have hm := (eRestE.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).2
          have hnotG : v ∉ (eRestE.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩).1.1 :=
            (Finset.mem_filter.mp hm).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hnotG)]
          have hEq : (⟨(eRestE.symm ⟨e', _⟩).1, _⟩ : ↥nonIncG) =
              eRestE.symm ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩⟩ := Subtype.ext rfl
          rw [hEq, Equiv.apply_symm_apply] }
  let p : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset) := Equiv.sumCongr pV pE
  have hpV_v : pV v = w₀ := by simp only [pV, Equiv.coe_fn_mk, ↓reduceDIte]
  refine ⟨sparsePaving_contractElem_iso_equiv (graphLines_isSparsePaving G hG)
    (graphLines_isSparsePaving H hH) (graphMatroid_exists_base_containing G hG (Sum.inl v))
    (graphMatroid_exists_base_containing H hH (Sum.inl w₀)) p (by simp [p, hpV_v]) ?_⟩
  ext L
  simp only [Finset.mem_image, Finset.mem_filter, graphLines]
  constructor
  · rintro ⟨L₁, ⟨⟨e, -, rfl⟩, hin⟩, rfl⟩
    have hve : v ∈ e.1 := by
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      rcases hin with h | ⟨u, hu, h⟩
      · exact nomatch h
      · exact Sym2.mem_toFinset.mp ((Sum.inl.inj h) ▸ hu)
    have hpE : pE e = ⟨Sym2.map pV e.1, (hInc_to e hve).1⟩ := dite_eq_left hve
    have himgL : (lineOfEdge G e).image p = lineOfEdge H (pE e) := by
      ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · left; rfl
        · right; refine ⟨pV u, ?_, rfl⟩
          rw [hpE, Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hu, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e, Or.inl rfl, rfl⟩
        · rw [hpE, Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨u, hu, rfl⟩
          exact ⟨Sum.inl u, Or.inr ⟨u, Sym2.mem_toFinset.mpr hu, rfl⟩, rfl⟩
    rw [himgL]
    refine ⟨⟨pE e, Finset.mem_univ _, rfl⟩, ?_⟩
    simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact Or.inr ⟨w₀, Sym2.mem_toFinset.mpr (by rw [hpE]; exact (hInc_to e hve).2), rfl⟩
  · rintro ⟨⟨e', -, rfl⟩, hin⟩
    have hwe' : w₀ ∈ e'.1 := by
      simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hin
      rcases hin with h | ⟨w, hw, h⟩
      · exact nomatch h
      · exact Sym2.mem_toFinset.mp ((Sum.inl.inj h) ▸ hw)
    let e := pE.symm e'
    have hve : v ∈ e.1 := by
      have : e = ⟨Sym2.map pV.symm e'.1, (hInc_inv e' hwe').1⟩ := dite_eq_left hwe'
      rw [this]; exact (hInc_inv e' hwe').2
    have hpE : pE e = e' := pE.apply_symm_apply e'
    have hpE' : pE e = ⟨Sym2.map pV e.1, (hInc_to e hve).1⟩ := dite_eq_left hve
    refine ⟨lineOfEdge G e, ⟨⟨e, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · simp only [lineOfEdge, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact Or.inr ⟨v, Sym2.mem_toFinset.mpr hve, rfl⟩
    · ext y
      simp only [Finset.mem_image, lineOfEdge, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
        · left; exact congrArg Sum.inr hpE
        · right; refine ⟨pV u, ?_, rfl⟩
          rw [← hpE, hpE', Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hu, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨Sum.inr e, Or.inl rfl, congrArg Sum.inr hpE⟩
        · rw [← hpE, hpE', Sym2.mem_toFinset] at hw
          rcases Sym2.mem_map.mp hw with ⟨u, hu, rfl⟩
          exact ⟨Sum.inl u, Or.inr ⟨u, Sym2.mem_toFinset.mpr hu, rfl⟩, rfl⟩

/-- Combined vertex-deck + edge-deck agreement induces an aligned minor deck between
`graphMatroid G` and `graphMatroid H`. -/
theorem graphMatroid_alignedDeck {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : 2 ≤ G.edgeFinset.card) (hH : 2 ≤ H.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) (hVertDeck : HasSameVertexDeck G H) :
    ∃ s : (V ⊕ G.edgeFinset) ≃ (W ⊕ H.edgeFinset),
      HasAlignedDeck (graphMatroid G hG) (graphMatroid H hH) s := by
  rcases hEdgeDeck with ⟨βE, hβE⟩
  rcases hVertDeck with ⟨βV, hβV⟩
  have hEeq : G.edgeFinset.card = H.edgeFinset.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr βE
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr βV
  refine ⟨Equiv.sumCongr βV βE, fun x => ?_⟩
  cases x with
  | inr e =>
    exact ⟨graphMatroid_deleteEdge_iso hG hH e (βE e) (hβE e).some,
      graphMatroid_contractEdge_iso hG hH hVeq hEeq e (βE e)⟩
  | inl v =>
    exact ⟨graphMatroid_deleteVert_iso hG hH hEeq v (βV v) (hβV v).some,
      graphMatroid_contractVert_iso hG hH hVeq hEeq v (βV v) (hβV v).some⟩

/-- Statement of Conjecture 7 (Rank-3 Minor Reconstruction): every rank-3 matroid on a finite
ground type `Fin k` is minor-reconstructible. -/
def Rank3MinorReconstructible : Prop :=
  ∀ (k : ℕ) (M N : Matroid (Fin k)),
    M.E = Set.univ → N.E = Set.univ → M.eRank = 3 →
    HasAlignedDeck M N (Equiv.refl (Fin k)) → Nonempty (M ≃i N)

/-- `Rank3MinorReconstructible` implies cross-type rank-3 minor reconstructibility for any
finite ground types `α, β` and bijection `s : α ≃ β`. -/
theorem Rank3MinorReconstructible.of_equiv
    (hR3 : Rank3MinorReconstructible)
    {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} {s : α ≃ β}
    (hM : M.E = Set.univ) (hN : N.E = Set.univ) (hr : M.eRank = 3)
    (hdeck : HasAlignedDeck M N s) : Nonempty (M ≃i N) := by
  let k := Fintype.card α
  let eα : α ≃ Fin k := Fintype.equivFin α
  let M' : Matroid (Fin k) := M.mapEquiv eα
  let N' : Matroid (Fin k) := N.mapEquiv (s.symm.trans eα)
  have hM'iso : M ≃i M' := MatroidIso.mapEquiv M eα
  have hN'iso : N ≃i N' := MatroidIso.mapEquiv N (s.symm.trans eα)
  have hM'E : M'.E = Set.univ := by simp [M', hM]
  have hN'E : N'.E = Set.univ := by simp [N', hN]
  have hM'r : M'.eRank = 3 := by rw [← hM'iso.eRank_eq, hr]
  have hdeck' : HasAlignedDeck M' N' (Equiv.refl (Fin k)) := by
    intro i
    let a : α := eα.symm i
    have hia : eα a = i := eα.apply_symm_apply i
    have his : (s.symm.trans eα) (s a) = i := by simp [a]
    obtain ⟨⟨hd⟩, ⟨hc⟩⟩ := hdeck a
    have hMd : M' ＼ {i} = (M ＼ {a}).mapEquiv eα := by
      change (M.mapEquiv eα) ＼ {i} = (M ＼ {a}).mapEquiv eα
      rw [← hia, mapEquiv_deleteElem]
    have hNd : N' ＼ {i} = (N ＼ {s a}).mapEquiv (s.symm.trans eα) := by
      change (N.mapEquiv (s.symm.trans eα)) ＼ {i} = (N ＼ {s a}).mapEquiv (s.symm.trans eα)
      rw [← his, mapEquiv_deleteElem]
    have hMc : M' ／ {i} = (M ／ {a}).mapEquiv eα := by
      change (M.mapEquiv eα) ／ {i} = (M ／ {a}).mapEquiv eα
      rw [← hia, mapEquiv_contractElem]
    have hNc : N' ／ {i} = (N ／ {s a}).mapEquiv (s.symm.trans eα) := by
      change (N.mapEquiv (s.symm.trans eα)) ／ {i} = (N ／ {s a}).mapEquiv (s.symm.trans eα)
      rw [← his, mapEquiv_contractElem]
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · simp only [Equiv.refl_apply, hMd, hNd]
      exact (MatroidIso.mapEquiv (M ＼ {a}) eα).symm.trans
        (hd.trans (MatroidIso.mapEquiv (N ＼ {s a}) (s.symm.trans eα)))
    · simp only [Equiv.refl_apply, hMc, hNc]
      exact (MatroidIso.mapEquiv (M ／ {a}) eα).symm.trans
        (hc.trans (MatroidIso.mapEquiv (N ／ {s a}) (s.symm.trans eα)))
  obtain ⟨φ⟩ := hR3 k M' N' hM'E hN'E hM'r hdeck'
  exact ⟨hM'iso.trans (φ.trans hN'iso.symm)⟩

/-- **Rank-3 minor reconstruction implies combined-deck reconstruction (Proposition 5)**:
Assuming Conjecture 7 (`Rank3MinorReconstructible`: every full-ground rank-3 matroid on `Fin k`
is minor-reconstructible), any two finite simple graphs `G, H` with at least 2 edges sharing
both edge-deleted and vertex-deleted decks are isomorphic. -/
theorem rank3_reconstructible_implies_vertex_edge_reconstructible
    (hR3 : Rank3MinorReconstructible)
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hE2 : 2 ≤ G.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) (hVertDeck : HasSameVertexDeck G H) :
    Nonempty (G ≃g H) := by
  have hE2H : 2 ≤ H.edgeFinset.card := by
    rcases hEdgeDeck with ⟨β, _⟩
    have := Fintype.card_congr β
    simp only [Fintype.card_coe] at this
    omega
  obtain ⟨s, hs⟩ := graphMatroid_alignedDeck hE2 hE2H hEdgeDeck hVertDeck
  obtain ⟨φ⟩ := hR3.of_equiv (graphMatroid_ground G hE2) (graphMatroid_ground H hE2H)
    (graphMatroid_eRank G hE2) hs
  exact graphIso_of_graphMatroidIso hE2 hE2H φ

/-- **Rank-3 Minor Reconstruction ⇒ Harary's Edge Reconstruction Conjecture (Proposition 5)**:
Assuming Conjecture 7 (`Rank3MinorReconstructible`: every full-ground rank-3 matroid on `Fin k`
is minor-reconstructible), every finite simple graph `G` with at least 4 edges and no isolated
vertices is determined up to isomorphism by its edge-deleted deck alone. This combines the
conditional combined-deck reduction (`rank3_reconstructible_implies_vertex_edge_reconstructible`)
with our separate unconditional pure-kernel proof of Greenwell's Theorem (1971)
(`greenwell_1971_vertexDeck_of_edgeDeck`), which does not assume Conjecture 7. -/
theorem rank3_reconstructible_implies_ERC
    (hR3 : Rank3MinorReconstructible)
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hEdgeDeck : HasSameEdgeDeck G H) :
    Nonempty (G ≃g H) := by
  have ⟨_, hVertDeck⟩ := greenwell_1971_vertexDeck_of_edgeDeck hG_noIso hE4 hEdgeDeck
  exact rank3_reconstructible_implies_vertex_edge_reconstructible hR3 (by omega) hEdgeDeck hVertDeck

end MatroidReconst
