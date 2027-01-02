/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.Counterexample
public import MatroidReconst.MaxLeanRep
public import MatroidReconst.MaxLeanStruct
public import MatroidReconst.MaxLeanGreenwell
public import MatroidReconst.MaxLeanERC
public import MatroidReconst.MaxLeanPairs
public import MatroidReconst.MaxLeanCensusData
public import MatroidReconst.MaxLeanCensusModels
public import MatroidReconst.MaxLeanCensus

/-!
# Full Pure-Kernel Formalization of `matroid-reconstruction-fails` (`MatroidReconst.MaxLean`)

Top-level facade uniting the refutation of Oxley Problem 15.4.3 (`MatroidReconst`)
with the pure-kernel formalizations of Propositions 4–6 (Propositions 4 and 6, Proposition 5
Parts 1–2, and Greenwell's Theorem (1971) are proved unconditionally; the two graph-reconstruction
reductions in Proposition 5 take the open rank-3 Conjecture 7, `Rank3MinorReconstructible`, as an
explicit premise):

- **Proposition 4 (`MaxLeanRep`):** `M₁` is representable over `ℚ` (and every `CharZero` field,
  `M₁_isVectorRep_charZero`), whereas `M₂` is representable over NO field `F` of any
  characteristic (`prop_representability_complete`).
- **Proposition 5 (`MaxLeanStruct`, `MaxLeanGreenwell`, `MaxLeanERC`):**
  1. Every finite matroid on `n ≥ 2` elements of rank `≤ 2` or corank `≤ 2` (or with a loop or
     coloop) is minor-reconstructible (`minor_reconstructible_of_eRank_le_two`,
     `minor_reconstructible_of_corank_le_two`).
  2. Truncation preserves aligned minor decks for rank `≥ 2` on `n ≥ 2` elements
     (`HasAlignedDeck.truncate`).
  3. **Greenwell's Theorem (1971)** (`greenwell_1971_vertexDeck_of_edgeDeck`, proved
     unconditionally without Conjecture 7): for finite simple graphs `G, H` where `G` has no
     isolated vertices and at least 4 edges, equal edge-deleted decks imply that `H` has no
     isolated vertices and `G, H` have the same vertex-deleted deck.
  4. **Conditional graph-reconstruction reductions assuming Conjecture 7
     (`Rank3MinorReconstructible`)**: any two finite simple graphs with at least 2 edges sharing
     both edge-deleted and vertex-deleted decks are isomorphic
     (`rank3_reconstructible_implies_vertex_edge_reconstructible`), and any two finite simple
     graphs where `G` has no isolated vertices and at least 4 edges sharing their edge-deleted
     decks are isomorphic (`rank3_reconstructible_implies_ERC`, Harary's Edge Reconstruction
     Conjecture in that range).
- **Proposition 6 (`MaxLeanPairs`, `MaxLeanCensusModels`, `MaxLeanCensus`):**
  1. All finite matroids on `2 ≤ n ≤ 7` elements of every rank are minor-reconstructible
     (`all_matroids_le_7_minor_reconstructible`), proving `n = 8` is the exact minimum ground-set
     cardinality (`oxley_15_4_3_min_ground_size_eq_8`).
  2. Three explicit non-isomorphic `n = 8`, rank-4 sparse paving failing pairs `(M₁, M₂)`,
     `(matroidA, matroidB)`, `(matroidC, matroidD)` with exact automorphism-group orders
     `1, 4, 32, 8, 3, 3`, point-transitivity of `matroidA`/`matroidB`, pairwise non-isomorphism
     of all 6 matroids, uniform `U_{3,8}` truncations, and duality involution
     (`failingPair_dual_iff`).
-/

namespace MatroidReconst

@[expose] public section

/-- **Selected results from Proposition 5**. The full statement — including loops, coloops,
Greenwell's Theorem (1971) (proved unconditionally without Conjecture 7), and the combined-deck
reduction for graphs with at least 2 edges (assuming Conjecture 7) — is
`paper_prop2_rank2_trunc_erc` in `PaperDraft2.lean`.
The results bundled here are: rank/corank `≤ 2` minor-reconstructibility (on `n ≥ 2` elements),
truncation invariance of aligned minor decks (for rank `≥ 2` on `n ≥ 2` elements), and, assuming
Conjecture 7 (`Rank3MinorReconstructible`), Harary's Edge Reconstruction Conjecture for all finite
simple graphs without isolated vertices and with at least 4 edges. -/
theorem prop_rank2_trunc_erc_complete :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (M ≃i N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matroid α} {N : Matroid β} {s : α ≃ β},
      M.E = Set.univ → N.E = Set.univ → 2 ≤ Fintype.card α → M✶.eRank ≤ 2 →
      HasAlignedDeck M N s → Nonempty (M ≃i N)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β} {s : α ≃ β}
      (hM : M.E = Set.univ) (hN : N.E = Set.univ) (h2 : 2 ≤ Fintype.card α)
      (hrM : 2 ≤ M.eRank) (hdeck : HasAlignedDeck M N s),
      HasAlignedDeck
        (truncate M (le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM))
        (truncate N (hdeck.eRank_eq hM hN h2 ▸ le_trans (by decide : (1 : ℕ∞) ≤ 2) hrM)) s) ∧
    (Rank3MinorReconstructible →
      ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj],
        NoIsolatedVertices G → 4 ≤ G.edgeFinset.card →
        HasSameEdgeDeck G H → Nonempty (G ≃g H)) :=
  ⟨fun hM hN h2 hr hdeck => minor_reconstructible_of_eRank_le_two hM hN h2 hr hdeck,
   fun hM hN h2 hcr hdeck => minor_reconstructible_of_corank_le_two hM hN h2 hcr hdeck,
   fun hM hN h2 hrM hdeck => hdeck.truncate hM hN h2 hrM,
   by intro hR3 V W _ _ _ _ G H _ _ hnoIso hE4 hEdge
      exact rank3_reconstructible_implies_ERC hR3 hnoIso hE4 hEdge⟩

/-- **Proposition 6 Pure-Kernel Bundle**:
1. Exact minimality `n = 8`: every matroid on `2 ≤ n ≤ 7` elements is minor-reconstructible.
2. Three explicit rank-4 failing pairs on eight elements `(M₁, M₂)`, `(matroidA, matroidB)`,
   `(matroidC, matroidD)` have aligned minor decks (pairwise non-isomorphism across all 6
   matroids and `U_{3,8}` truncation are proved in sibling lemmas in `MaxLeanPairs.lean`;
   the exhaustive `n = 8` census lies outside this Lean package).
3. Exact automorphism-group orders `(1, 4, 32, 8, 3, 3)` and point-transitivity of
   `matroidA`/`matroidB`. -/
theorem prop_census_min_size_and_n8_pairs :
    (∀ n : ℕ, 2 ≤ n → n ≤ 7 →
      ∀ (M N : Matroid (Fin n)), M.E = Set.univ → N.E = Set.univ →
        ∀ s : Fin n ≃ Fin n, HasAlignedDeck M N s → Nonempty (M ≃i N)) ∧
    HasAlignedDeck M₁ M₂ sPerm ∧
    HasAlignedDeck matroidA matroidB (Equiv.refl (Fin 8)) ∧
    HasAlignedDeck matroidC matroidD sCD ∧
    (Nat.card (M₁ ≃i M₁) = 1 ∧ Nat.card (M₂ ≃i M₂) = 4 ∧
     Nat.card (matroidA ≃i matroidA) = 32 ∧ Nat.card (matroidB ≃i matroidB) = 8 ∧
     Nat.card (matroidC ≃i matroidC) = 3 ∧ Nat.card (matroidD ≃i matroidD) = 3) ∧
    (IsPointTransitive matroidA ∧ IsPointTransitive matroidB) :=
  ⟨all_matroids_le_7_minor_reconstructible,
   M₁_M₂_hasAlignedDeck, matroidA_matroidB_hasAlignedDeck, matroidC_matroidD_hasAlignedDeck,
   ⟨M₁_aut_card, M₂_aut_card, matroidA_aut_card, matroidB_aut_card, matroidC_aut_card, matroidD_aut_card⟩,
   ⟨matroidA_pointTransitive, matroidB_pointTransitive⟩⟩

end

end MatroidReconst
