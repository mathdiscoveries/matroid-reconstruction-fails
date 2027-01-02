/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.MaxLean

/-!
# Headline Bundles for `matroid-reconstruction-fails` (`MatroidReconst.PaperDraft2`)

Pure-kernel, 100% additive headline theorem wrappers aligning the companion paper's Propositions 4, 5, and 6
one-to-one with the formal library (`MatroidReconst.MaxLean`), plus explicit basis-cardinality
receipts (`62` for `matroidA`/`matroidB`, `63` for `matroidC`/`matroidD`).
-/

namespace MatroidReconst

@[expose] public section

private theorem card_bases_of_fin8_quads {H : Finset (Finset (Fin 8))} {k : ℕ}
    (hcard : ∀ h ∈ H, h.card = 4) (hH : H.card = k) :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H)).card = 70 - k := by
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
  rfl

/-- `matroidA` has exactly `C(8, 4) - 8 = 62` bases. -/
theorem matroidA_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_A)).card = 62 :=
  card_bases_of_fin8_quads H_A_isSparsePaving.card_eq H_A_card

/-- `matroidB` has exactly `C(8, 4) - 8 = 62` bases. -/
theorem matroidB_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_B)).card = 62 :=
  card_bases_of_fin8_quads H_B_isSparsePaving.card_eq H_B_card

/-- `matroidC` has exactly `C(8, 4) - 7 = 63` bases. -/
theorem matroidC_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_C)).card = 63 :=
  card_bases_of_fin8_quads H_C_isSparsePaving.card_eq H_C_card

/-- `matroidD` has exactly `C(8, 4) - 7 = 63` bases. -/
theorem matroidD_bases_card :
    (Finset.univ.filter (fun B : Finset (Fin 8) => B.card = 4 ∧ B ∉ H_D)).card = 63 :=
  card_bases_of_fin8_quads H_D_isSparsePaving.card_eq H_D_card

/-- **Proposition 4 (Representability Contrast)**:
1. `M₁` is representable over `ℚ` (and every `CharZero` field `F`) via the 8 explicit integer
   points `m1PointZ` in `ℤ³` lifted to `m1Vec F`, whose coplanar quadruples (`det4 = 0`) are
   precisely the 7 non-bases `H₁` lying on the 7 explicit affine planes in the proof
   of Proposition 4 for the points of Table 2.
2. `M₂` is not representable over any field `F` of any characteristic. -/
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
    (∀ (F : Type u) [Field F], ¬ IsRepresentableOver F M₂) :=
  ⟨M₁_representable_over_rat,
   fun F _ _ => M₁_isVectorRep_charZero F,
   m1VecZ_det4_zero_iff,
   m1PointZ_seven_planes,
   fun F _ => M₂_not_representable_over_any_field F⟩

/-- **Proposition 5 (Structural Boundaries, Truncation Invariance, Greenwell's Theorem, and ERC
Reductions)**:
1. Every finite matroid on `n ≥ 2` elements of rank `≤ 2`, corank `≤ 2`, or containing a loop or
   coloop is minor-reconstructible from its aligned minor deck.
2. Truncation preserves aligned minor decks under the same ground bijection `s` (for rank `≥ 2`
   and `n ≥ 2` elements).
3. Greenwell's Theorem (1971), proved unconditionally without Conjecture 7: for finite simple
   graphs `G, H` where `G` has no isolated vertices and at least 4 edges, equal edge-deleted decks
   imply that `H` has no isolated vertices and `G, H` have the same vertex-deleted deck.
4. Conditional graph-reconstruction reductions assuming Conjecture 7 (`Rank3MinorReconstructible`):
   any two finite simple graphs `G, H` with at least 2 edges sharing both edge-deleted and
   vertex-deleted decks are isomorphic, and any two finite simple graphs `G, H` where `G` has no
   isolated vertices and at least 4 edges sharing their edge-deleted decks are isomorphic
   (Harary's Edge Reconstruction Conjecture in that range). -/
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
        (truncate M (le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM))
        (truncate N (hdeck.eRank_eq hM hN h2 ▸ le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM)) s) ∧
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
        HasSameEdgeDeck G H → Nonempty (G ≃g H)) :=
  ⟨fun hM hN h2 hr hdeck => minor_reconstructible_of_eRank_le_two hM hN h2 hr hdeck,
   fun hM hN h2 hcr hdeck => minor_reconstructible_of_corank_le_two hM hN h2 hcr hdeck,
   fun hM hN h2 hdeck hL => minor_reconstructible_of_exists_isLoop hM hN h2 hdeck hL,
   fun hM hN h2 hdeck hC => minor_reconstructible_of_exists_isColoop hM hN h2 hdeck hC,
   fun hM hN h2 hrM hdeck => hdeck.truncate hM hN h2 hrM,
   fun hnoIso hE4 hEdge => greenwell_1971_vertexDeck_of_edgeDeck hnoIso hE4 hEdge,
   by intro hR3 V W _ _ _ _ G H _ _ hE2 hEdge hVert
      exact rank3_reconstructible_implies_vertex_edge_reconstructible hR3 hE2 hEdge hVert,
   by intro hR3 V W _ _ _ _ G H _ _ hnoIso hE4 hEdge
      exact rank3_reconstructible_implies_ERC hR3 hnoIso hE4 hEdge⟩

/-- **Proposition 6 (Exact Minimality `n = 8` and Three Eight-Element Failing Pairs)**:
1. Every finite matroid on `2 ≤ n ≤ 7` elements (of arbitrary rank `0 ≤ r ≤ n`) is
   minor-reconstructible from its aligned minor deck, establishing `n = 8` as the exact minimum
   ground-set cardinality of a counterexample to Oxley Problem 15.4.3.
2. Three explicit rank-4 sparse paving pairs on `Fin 8` — `(M₁, M₂)` (63 bases, 7 non-bases),
   point-transitive `(matroidA, matroidB)` (62 bases, 8 non-bases, identity deck bijection), and
   `(matroidC, matroidD)` (63 bases, 7 non-bases) — share aligned minor decks, comprise 6 pairwise
   non-isomorphic matroids, have exact automorphism-group orders `(1, 4, 32, 8, 3, 3)`, and all
   truncate to the uniform matroid `U_{3,8}`.
3. Matroid duality is an involution on aligned-deck failing pairs. -/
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
      ((truncate M₁ (by rw [M₁_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate M₂ (by rw [M₂_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidA (by rw [matroidA_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidB (by rw [matroidB_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidC (by rw [matroidC_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3) ∧
      ((truncate matroidD (by rw [matroidD_eRank]; norm_num)).Indep I ↔ I.encard ≤ 3)) ∧
    (∀ {α β : Type} {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      (HasAlignedDeck M N s ∧ ¬ Nonempty (MatroidIso M N)) ↔
        (HasAlignedDeck M✶ N✶ s ∧ ¬ Nonempty (MatroidIso M✶ N✶))) :=
  ⟨all_matroids_le_7_minor_reconstructible,
   ⟨M₁_eRank, M₂_eRank, matroidA_eRank, matroidB_eRank, matroidC_eRank, matroidD_eRank⟩,
   ⟨H₁_card, H₂_card, H_A_card, H_B_card, H_C_card, H_D_card⟩,
   ⟨M₁_bases_card, M₂_bases_card, matroidA_bases_card, matroidB_bases_card,
    matroidC_bases_card, matroidD_bases_card⟩,
   ⟨M₁_M₂_hasAlignedDeck, matroidA_matroidB_hasAlignedDeck, matroidC_matroidD_hasAlignedDeck⟩,
   six_n8_matroids_pairwise_nonIso,
   ⟨M₁_aut_card, M₂_aut_card, matroidA_aut_card, matroidB_aut_card,
    matroidC_aut_card, matroidD_aut_card⟩,
   ⟨matroidA_pointTransitive, matroidB_pointTransitive⟩,
   six_n8_matroids_truncate_eq_U38,
   failingPair_dual_iff⟩

end

end MatroidReconst
