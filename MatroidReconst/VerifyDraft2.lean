/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatroidReconst.PaperDraft2

/-!
# Pure-Kernel Axiom Verification Audit for `MatroidReconst`

Issues `222` explicit `#print axioms` queries across the `MatroidReconst` library (`Defs`,
`Counterexample`, `MaxLeanRep`, `MaxLeanStruct`, `MaxLeanGreenwell`, `MaxLeanERC`,
`MaxLeanPairs`, `MaxLeanCensusData`, `MaxLeanCensusModels`, `MaxLeanCensus`, `MaxLean`,
and `PaperDraft2`), auditing those named declarations together with all axioms used in their
transitive dependencies (omitting unqueried definitions such as `HasAlignedDeck` and
generated equation lemmas such as `m1VecZ.eq_1`).

A clean audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Bundled matroid isomorphism & sparse paving foundations (Defs.lean)
#print axioms MatroidReconst.MatroidIso.refl
#print axioms MatroidReconst.MatroidIso.symm
#print axioms MatroidReconst.MatroidIso.trans
#print axioms MatroidReconst.MatroidIso.mapSetEquiv_eq
#print axioms MatroidReconst.MatroidIso.ofMapSetEquiv
#print axioms MatroidReconst.MatroidIso.isBase_iff
#print axioms MatroidReconst.MatroidIso.ofIsBase
#print axioms MatroidReconst.MatroidIso.ofEquivIsBase
#print axioms MatroidReconst.MatroidIso.mapEquiv
#print axioms MatroidReconst.MatroidIso.ofMapEquiv
#print axioms MatroidReconst.MatroidIso.toEquivUniv
#print axioms MatroidReconst.MatroidIso.toEquivUniv_isBase_iff
#print axioms MatroidReconst.mapEquiv_delete
#print axioms MatroidReconst.mapEquiv_dual
#print axioms MatroidReconst.mapEquiv_contract
#print axioms MatroidReconst.mapEquiv_deleteElem
#print axioms MatroidReconst.mapEquiv_contractElem
#print axioms MatroidReconst.IsSparsePaving.exchangeProperty
#print axioms MatroidReconst.sparsePavingMatroid
#print axioms MatroidReconst.sparsePavingMatroid_ground
#print axioms MatroidReconst.sparsePavingMatroid_isBase_coe
#print axioms MatroidReconst.sparsePavingMatroid_isBase_iff
#print axioms MatroidReconst.sparsePavingMatroid_eRank
#print axioms MatroidReconst.sparsePavingMatroid_not_isColoop
#print axioms MatroidReconst.sparsePavingMatroid_coindep_singleton
#print axioms MatroidReconst.sparsePavingMatroid_deleteElem_isBase_coe
#print axioms MatroidReconst.sparsePavingMatroid_not_isLoop
#print axioms MatroidReconst.sparsePavingMatroid_indep_singleton
#print axioms MatroidReconst.sparsePavingMatroid_contractElem_isBase_coe
#print axioms MatroidReconst.sparsePaving_deleteElem_ground_image
#print axioms MatroidReconst.sparsePaving_deleteElem_isBase_image
#print axioms MatroidReconst.sparsePaving_deleteElem_iso
#print axioms MatroidReconst.sparsePaving_contractElem_ground_image
#print axioms MatroidReconst.sparsePaving_contractElem_isBase_image
#print axioms MatroidReconst.sparsePaving_contractElem_iso
#print axioms MatroidReconst.IsSparsePaving.iso_preserves_hasOnePtFourCycle

-- 8-element counterexample pair M₁, M₂, N & refutation of Oxley Problem 15.4.3 (Counterexample.lean)
#print axioms MatroidReconst.H₁_card
#print axioms MatroidReconst.H₂_card
#print axioms MatroidReconst.H₁_isSparsePaving
#print axioms MatroidReconst.H₂_isSparsePaving
#print axioms MatroidReconst.M₁_ground
#print axioms MatroidReconst.M₂_ground
#print axioms MatroidReconst.M₁_eRank
#print axioms MatroidReconst.M₂_eRank
#print axioms MatroidReconst.M₁_bases_card
#print axioms MatroidReconst.M₂_bases_card
#print axioms MatroidReconst.H₁_exists_base_avoiding
#print axioms MatroidReconst.H₂_exists_base_avoiding
#print axioms MatroidReconst.H₁_exists_base_containing
#print axioms MatroidReconst.H₂_exists_base_containing
#print axioms MatroidReconst.M₁_no_loops
#print axioms MatroidReconst.M₂_no_loops
#print axioms MatroidReconst.M₁_no_coloops
#print axioms MatroidReconst.M₂_no_coloops
#print axioms MatroidReconst.N_ground
#print axioms MatroidReconst.N_iso_M₂
#print axioms MatroidReconst.N_eRank
#print axioms MatroidReconst.hasOnePtFourCycle_H₂
#print axioms MatroidReconst.mem_H₁_exists_h1Row
#print axioms MatroidReconst.h1Row_inter_eq_one_imp_h1Adj
#print axioms MatroidReconst.not_hasOnePtFourCycle_H₁
#print axioms MatroidReconst.M₁_not_iso_M₂
#print axioms MatroidReconst.M₁_not_iso_N
#print axioms MatroidReconst.delPerm_apply_self
#print axioms MatroidReconst.conPerm_apply_self
#print axioms MatroidReconst.delPerm_maps_nonbases
#print axioms MatroidReconst.conPerm_maps_nonbases
#print axioms MatroidReconst.deck_deletions_iso_M₂
#print axioms MatroidReconst.deck_contractions_iso_M₂
#print axioms MatroidReconst.N_deleteElem_eq_mapEquiv
#print axioms MatroidReconst.N_contractElem_eq_mapEquiv
#print axioms MatroidReconst.N_deleteElem_iso_M₂
#print axioms MatroidReconst.N_contractElem_iso_M₂
#print axioms MatroidReconst.deck_deletions_iso
#print axioms MatroidReconst.deck_contractions_iso
#print axioms MatroidReconst.oxley_15_4_3_refuted

-- MaxLeanRep.lean (Proposition 4: Representability Contrast)
#print axioms MatroidReconst.det4_eq_matrix_det
#print axioms MatroidReconst.map_det4
#print axioms MatroidReconst.linearIndependent_fin4_iff_det4_ne_zero
#print axioms MatroidReconst.m1VecZ_det4_zero_iff
#print axioms MatroidReconst.m1PointZ_seven_planes
#print axioms MatroidReconst.exists_base_of_card_le_three_M₁
#print axioms MatroidReconst.m1Vec_linearIndependent_quad_iff
#print axioms MatroidReconst.M₁_isVectorRep_charZero
#print axioms MatroidReconst.M₁_representable_over_rat
#print axioms MatroidReconst.M₂_not_isVectorRep
#print axioms MatroidReconst.M₂_not_representable_over_any_field
#print axioms MatroidReconst.prop_representability_complete

-- MaxLeanStruct.lean (Proposition 5, Parts 1 & 2: Structural Reconstructibility & Truncation)
#print axioms MatroidReconst.MatroidIso.eRank_eq
#print axioms MatroidReconst.MatroidIso.isLoop_iff
#print axioms MatroidReconst.MatroidIso.loops_encard_eq
#print axioms MatroidReconst.HasAlignedDeck.dual
#print axioms MatroidReconst.deleteElem_eRank_of_not_isColoop
#print axioms MatroidReconst.contractElem_eRank_add_one_of_not_isLoop
#print axioms MatroidReconst.deleteElem_eRank_add_one_of_isColoop
#print axioms MatroidReconst.contractElem_eRank_add_one_of_isColoop
#print axioms MatroidReconst.deleteElem_eRank_of_isLoop
#print axioms MatroidReconst.contractElem_eRank_of_isLoop
#print axioms MatroidReconst.eRank_eq_coe_toNat
#print axioms MatroidReconst.card_rank_cases
#print axioms MatroidReconst.eRank_eq_zero_of_forall_isLoop
#print axioms MatroidReconst.eRank_eq_card_of_forall_isColoop
#print axioms MatroidReconst.HasAlignedDeck.eRank_eq
#print axioms MatroidReconst.HasAlignedDeck.isLoop_iff
#print axioms MatroidReconst.HasAlignedDeck.isColoop_iff
#print axioms MatroidReconst.minor_reconstructible_of_exists_isLoop
#print axioms MatroidReconst.minor_reconstructible_of_exists_isColoop
#print axioms MatroidReconst.parallelClass_encard_add_loops
#print axioms MatroidReconst.minor_reconstructible_of_eRank_le_two
#print axioms MatroidReconst.minor_reconstructible_of_corank_le_two
#print axioms MatroidReconst.truncate_ground
#print axioms MatroidReconst.truncate_indep_iff
#print axioms MatroidReconst.truncate_indepAxioms
#print axioms MatroidReconst.truncate_deleteElem_of_not_isColoop
#print axioms MatroidReconst.truncate_deleteElem_of_isColoop
#print axioms MatroidReconst.one_le_contractElem_eRank
#print axioms MatroidReconst.truncate_contractElem_of_not_isLoop
#print axioms MatroidReconst.truncate_contractElem_of_isLoop
#print axioms MatroidReconst.HasAlignedDeck.truncate

-- MaxLeanGreenwell.lean (Kelly's Lemmas & Greenwell's Theorem 1971)
#print axioms MatroidReconst.card_edgeFinset_induce_add_degree
#print axioms MatroidReconst.spanSubCount_iso_eq
#print axioms MatroidReconst.kelly_spanSubCount
#print axioms MatroidReconst.spanSubCount_eq_of_edgeDeck
#print axioms MatroidReconst.vertexSubCount_iso_eq
#print axioms MatroidReconst.kelly_vertexSubCount
#print axioms MatroidReconst.greenwell_vertexDeck_of_noIsolated
#print axioms MatroidReconst.greenwell_noIsolated_of_edgeDeck
#print axioms MatroidReconst.greenwell_1971_vertexDeck_of_edgeDeck

-- MaxLeanERC.lean (Proposition 5, Part 3: Rank-3 Minor Reconstruction => ERC)
#print axioms MatroidReconst.lineOfEdge_card
#print axioms MatroidReconst.lineOfEdge_injective
#print axioms MatroidReconst.graphLines_isSparsePaving
#print axioms MatroidReconst.graphMatroid_ground
#print axioms MatroidReconst.graphMatroid_eRank
#print axioms MatroidReconst.graphIso_of_graphMatroidIso
#print axioms MatroidReconst.graphMatroid_alignedDeck
#print axioms MatroidReconst.Rank3MinorReconstructible.of_equiv
#print axioms MatroidReconst.rank3_reconstructible_implies_vertex_edge_reconstructible
#print axioms MatroidReconst.rank3_reconstructible_implies_ERC

-- MaxLeanPairs.lean (Proposition 6: Three Explicit n=8 Pairs, |Aut|, Point-Transitivity, U_{3,8}, Duality)
#print axioms MatroidReconst.MatroidIso.ext
#print axioms MatroidReconst.sparsePaving_iso_maps_H
#print axioms MatroidReconst.sparsePaving_iso_card_nonBases_eq
#print axioms MatroidReconst.IsSparsePaving.iso_preserves_hasIsolatedOnePtVertex
#print axioms MatroidReconst.IsSparsePaving.iso_preserves_hasOnePtDegGeThree
#print axioms MatroidReconst.finset_sum_pow_two_lt
#print axioms MatroidReconst.finset_sum_pow_two_injective
#print axioms MatroidReconst.sparsePaving_fin8_aut_card
#print axioms MatroidReconst.M₁_M₂_hasAlignedDeck
#print axioms MatroidReconst.M₁_aut_card
#print axioms MatroidReconst.M₂_aut_card
#print axioms MatroidReconst.H_A_card
#print axioms MatroidReconst.H_B_card
#print axioms MatroidReconst.H_A_isSparsePaving
#print axioms MatroidReconst.H_B_isSparsePaving
#print axioms MatroidReconst.matroidA_eRank
#print axioms MatroidReconst.matroidB_eRank
#print axioms MatroidReconst.H_A_exists_base_avoiding
#print axioms MatroidReconst.H_B_exists_base_avoiding
#print axioms MatroidReconst.H_A_exists_base_containing
#print axioms MatroidReconst.H_B_exists_base_containing
#print axioms MatroidReconst.matroidA_matroidB_hasAlignedDeck
#print axioms MatroidReconst.hasOnePtFourCycle_H_A
#print axioms MatroidReconst.not_hasOnePtFourCycle_H_B
#print axioms MatroidReconst.matroidA_not_iso_matroidB
#print axioms MatroidReconst.matroidA_pointTransitive
#print axioms MatroidReconst.matroidB_pointTransitive
#print axioms MatroidReconst.matroidA_aut_card
#print axioms MatroidReconst.matroidB_aut_card
#print axioms MatroidReconst.H_C_card
#print axioms MatroidReconst.H_D_card
#print axioms MatroidReconst.H_C_isSparsePaving
#print axioms MatroidReconst.H_D_isSparsePaving
#print axioms MatroidReconst.matroidC_eRank
#print axioms MatroidReconst.matroidD_eRank
#print axioms MatroidReconst.H_C_exists_base_avoiding
#print axioms MatroidReconst.H_D_exists_base_avoiding
#print axioms MatroidReconst.H_C_exists_base_containing
#print axioms MatroidReconst.H_D_exists_base_containing
#print axioms MatroidReconst.matroidC_matroidD_hasAlignedDeck
#print axioms MatroidReconst.matroidC_aut_card
#print axioms MatroidReconst.matroidD_aut_card
#print axioms MatroidReconst.hasIsolatedOnePtVertex_H_D
#print axioms MatroidReconst.not_hasIsolatedOnePtVertex_H_C
#print axioms MatroidReconst.not_hasIsolatedOnePtVertex_H₁
#print axioms MatroidReconst.not_hasIsolatedOnePtVertex_H₂
#print axioms MatroidReconst.hasOnePtDegGeThree_H_C
#print axioms MatroidReconst.not_hasOnePtDegGeThree_H₁
#print axioms MatroidReconst.not_hasOnePtDegGeThree_H₂
#print axioms MatroidReconst.matroidC_not_iso_matroidD
#print axioms MatroidReconst.six_n8_matroids_pairwise_nonIso
#print axioms MatroidReconst.sparsePaving_fin8_rank4_indep_of_card_le_three
#print axioms MatroidReconst.sparsePaving_fin8_rank4_truncate_uniform
#print axioms MatroidReconst.six_n8_matroids_truncate_eq_U38
#print axioms MatroidReconst.failingPair_dual_iff
#print axioms MatroidReconst.dual_eRank_add_eRank

-- MaxLeanCensusModels.lean (Simple Rank-3 Line-System Classification & WLS Separation for n=6,7)
#print axioms MatroidReconst.WLSIsomorphic.refl
#print axioms MatroidReconst.WLSIsomorphic.symm
#print axioms MatroidReconst.WLSIsomorphic.trans
#print axioms MatroidReconst.LineSysIso.refl
#print axioms MatroidReconst.LineSysIso.symm
#print axioms MatroidReconst.LineSysIso.trans
#print axioms MatroidReconst.WLSIsomorphic.cdeckMultiset_eq
#print axioms MatroidReconst.WLSIsomorphic.cdeckHash_eq
#print axioms MatroidReconst.mem_lineOfNat
#print axioms MatroidReconst.classify_simple_m3
#print axioms MatroidReconst.classify_simple_m4
#print axioms MatroidReconst.classify_simple_m5
#print axioms MatroidReconst.classify_simple_m6
#print axioms MatroidReconst.classify_simple_m7_no6
#print axioms MatroidReconst.wls_cdeck_determines_iso_6
#print axioms MatroidReconst.wls_cdeck_determines_iso_7

-- MaxLeanCensus.lean (All-Rank n <= 7 Exhaustive Minor-Reconstructibility & Exact Minimality n = 8)
#print axioms MatroidReconst.MatroidIso.rank2Sig_eq
#print axioms MatroidReconst.all_matroids_le_7_minor_reconstructible
#print axioms MatroidReconst.oxley_15_4_3_min_ground_size_eq_8

-- MaxLean.lean (Headline Proposition Bundles)
#print axioms MatroidReconst.prop_rank2_trunc_erc_complete
#print axioms MatroidReconst.prop_census_min_size_and_n8_pairs

-- PaperDraft2.lean (1-to-1 Proposition Bundles & Exact Basis Counts)
#print axioms MatroidReconst.matroidA_bases_card
#print axioms MatroidReconst.matroidB_bases_card
#print axioms MatroidReconst.matroidC_bases_card
#print axioms MatroidReconst.matroidD_bases_card
#print axioms MatroidReconst.paper_prop1_representability
#print axioms MatroidReconst.paper_prop2_rank2_trunc_erc
#print axioms MatroidReconst.paper_prop3_min_size_and_n8_pairs
