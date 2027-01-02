/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic

/-!
# Kelly's Edge-Deletion Lemma and Greenwell's Theorem (1971) (`MatroidReconst.MaxLeanGreenwell`)

Unconditional, self-contained pure-kernel Lean 4 proof of Greenwell's Theorem (1971)
("Reconstructing graphs", *Proc. Amer. Math. Soc.* 30 (1971), 431–433, `doi:10.2307/2037710`),
proved independently from scratch without assuming Conjecture 7 (`Rank3MinorReconstructible`),
adapting the subgraph double-counting method of Paul J. Kelly ("A congruence theorem for trees",
*Pacific J. Math.* 7 (1957), no. 1, 961–968, `doi:10.2140/pjm.1957.7.961`) from vertex-deleted
decks to edge-deleted decks (neither original paper was read in full; only bibliographic metadata
and, for Greenwell, the abstract were checked):

1. **Adaptation of Kelly's counting method to edge-deleted decks** (`kelly_spanSubCount`,
   `kelly_vertexSubCount`):
   - `kelly_spanSubCount` double-counts pairs `(S, e)` with `S ≤ G`, `S ≃g K`, and
     `e ∈ E(G) \ E(S)` to give `(|E(G)| - |E(K)|) * spanSubCount K G = ∑ e ∈ E(G), spanSubCount K (G - e)`,
     recovering spanning subgraph counts from the edge-deleted deck whenever `|E(K)| < |E(G)|`
     (`spanSubCount_eq_of_edgeDeck`).
   - `kelly_vertexSubCount` sums over vertices `v` and splits edges of `G` into edges incident to
     `v` (whose deletion leaves `G - v` unchanged) and edges avoiding `v` (applying
     `kelly_spanSubCount` to `G - v`) to give
     `(|E(G)| - |E(K)|) * vertexSubCount K G = ∑ e ∈ E(G), vertexSubCount K (G - e)`,
     recovering vertex-deleted subgraph counts from the edge-deleted deck whenever
     `|E(K)| < |E(G)|`.
2. **Core Greenwell Theorem** (`greenwell_vertexDeck_of_noIsolated`):
   for finite simple graphs `G, H` with `|E(G)| ≥ 1` and no isolated vertices, equal edge-deleted
   decks imply equal vertex-deleted decks (by upper-triangular inversion on `|E(K)|`).
3. **Strong Greenwell Theorem (1971)** (`greenwell_1971_vertexDeck_of_edgeDeck`):
   for any finite simple graph `G` with `|E(G)| ≥ 4` and no isolated vertices, every graph `H`
   with the same edge-deleted deck also has no isolated vertices (via star-forest characterization
   using `K₃`, `P₄`, and `K_{1, k}` counts) and hence has the same vertex-deleted deck.
-/

@[expose] public section

namespace MatroidReconst

open Set SimpleGraph

/-! ## 1. Graph Decks and Subgraph Counting -/

/-- A simple graph has no isolated vertices if every vertex has at least one neighbor. -/
def NoIsolatedVertices {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

/-- Two finite simple graphs have the same **edge-deleted deck** if there is a bijection between
their edges matching their single-edge deletions up to graph isomorphism. -/
def HasSameEdgeDeck {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ β : G.edgeFinset ≃ H.edgeFinset,
    ∀ e : G.edgeFinset, Nonempty ((G.deleteEdges {e.1}) ≃g (H.deleteEdges {(β e).1}))

/-- Two finite simple graphs have the same **vertex-deleted deck** if there is a bijection between
their vertices matching their single-vertex deletions up to graph isomorphism. -/
def HasSameVertexDeck {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ β : V ≃ W,
    ∀ v : V, Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g (H.induce ({β v}ᶜ : Set W)))

/-- Transport a `SimpleGraph V` along a bijection `f : V ≃ W`. -/
def mapSimpleGraph {V W : Type*} (f : V ≃ W) (S : SimpleGraph V) : SimpleGraph W where
  Adj x y := S.Adj (f.symm x) (f.symm y)
  symm := ⟨fun _ _ h => S.symm.symm _ _ h⟩
  loopless := ⟨fun x h => S.loopless.irrefl (f.symm x) h⟩

/-- `S` is isomorphic to `mapSimpleGraph f S`. -/
def mapSimpleGraphIso {V W : Type*} (f : V ≃ W) (S : SimpleGraph V) :
    S ≃g mapSimpleGraph f S where
  toEquiv := f
  map_rel_iff' := by intro a b; simp [mapSimpleGraph]

/-- Helper: `G.degree x ≤ G.edgeFinset.card`. -/
private theorem degree_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x ≤ G.edgeFinset.card := by
  rw [← G.card_incidenceFinset_eq_degree x]
  exact Finset.card_le_card (G.incidenceFinset_subset x)

/-- Helper: `card (G.induce {x}ᶜ).edgeFinset + G.degree x = G.edgeFinset.card`. -/
theorem card_edgeFinset_induce_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by
  rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
    SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  have hle := degree_le_card_edgeFinset G x
  omega

/-- Helper: a graph isomorphism `ψ : S ≃g K` preserves vertex degrees. -/
private theorem iso_degree_eq {U V : Type*} [Fintype U] [Fintype V]
    {S : SimpleGraph V} {K : SimpleGraph U} [DecidableRel S.Adj] [DecidableRel K.Adj]
    (ψ : S ≃g K) (v : V) : S.degree v = K.degree (ψ v) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (ψ.mapNeighborSet v)

/-- Helper: a graph isomorphism `ψ : S ≃g K` preserves `edgeFinset.card`. -/
private theorem iso_edgeFinset_card {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    {S : SimpleGraph V} {K : SimpleGraph U} [DecidableRel S.Adj] [DecidableRel K.Adj]
    (ψ : S ≃g K) : S.edgeFinset.card = K.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr ψ.mapEdgeSet

/-- Number of spanning subgraphs `S ≤ G` isomorphic to `K`. -/
noncomputable def spanSubCount {U V : Type*} [Fintype V]
    (K : SimpleGraph U) (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : SimpleGraph V => S ≤ G ∧ Nonempty (S ≃g K))).card

/-- `spanSubCount K G` equals the cardinality of the classical filter `{S ≤ G | S ≃g K}`. -/
private theorem spanSubCount_eq_card_filter {U V : Type*} [Fintype V]
    [Fintype (SimpleGraph V)]
    (K : SimpleGraph U) (G : SimpleGraph V)
    (P : SimpleGraph V → Prop) [DecidablePred P]
    (hP : ∀ S : SimpleGraph V, P S ↔ S ≤ G ∧ Nonempty (S ≃g K)) :
    spanSubCount K G = (Finset.univ.filter P).card := by
  classical
  unfold spanSubCount
  refine Finset.card_bij (fun S _ => S) ?_ (fun _ _ _ _ h => h) ?_
  · intro S hS
    have hU : ∀ inst : Fintype (SimpleGraph V), S ∈ @Finset.univ (SimpleGraph V) inst :=
      fun _ => Finset.mem_univ S
    rw [Finset.mem_filter]
    exact ⟨hU _, (hP S).mpr (Finset.mem_filter.mp hS).2⟩
  · intro S hS
    have hU : ∀ inst : Fintype (SimpleGraph V), S ∈ @Finset.univ (SimpleGraph V) inst :=
      fun _ => Finset.mem_univ S
    refine ⟨S, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hU _, (hP S).mp (Finset.mem_filter.mp hS).2⟩

/-- `spanSubCount K G` is invariant under graph isomorphism `G ≃g G'`. -/
theorem spanSubCount_iso_eq {U V W : Type*} [Fintype V] [Fintype W]
    (K : SimpleGraph U) {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    spanSubCount K G = spanSubCount K G' := by
  classical
  unfold spanSubCount
  refine Finset.card_bij (fun S _ => mapSimpleGraph φ.toEquiv S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rcases hS with ⟨hSG, ⟨ψ⟩⟩
    refine ⟨fun x y hxy => ?_, ⟨(mapSimpleGraphIso φ.toEquiv S).symm.trans ψ⟩⟩
    have h1 := hSG hxy
    have h2 : G'.Adj (φ (φ.symm x)) (φ (φ.symm y)) := φ.map_rel_iff.mpr h1
    simpa using h2
  · intro S₁ _ S₂ _ hEq
    ext a b
    have h := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) (φ a)) (φ b)
    simp only [mapSimpleGraph, eq_iff_iff] at h
    have ha : φ.toEquiv.symm (φ a) = a := φ.toEquiv.symm_apply_apply a
    have hb : φ.toEquiv.symm (φ b) = b := φ.toEquiv.symm_apply_apply b
    rwa [ha, hb] at h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨hTG', ⟨ψ⟩⟩
    refine ⟨mapSimpleGraph φ.toEquiv.symm T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x y hxy => ?_, ⟨(mapSimpleGraphIso φ.toEquiv.symm T).symm.trans ψ⟩⟩
      have h1 : G'.Adj (φ x) (φ y) := hTG' (by simpa [mapSimpleGraph] using hxy)
      exact φ.map_rel_iff.mp h1
    · ext x y
      change T.Adj (φ (φ.symm x)) (φ (φ.symm y)) ↔ T.Adj x y
      simp

/-! ## 2. Kelly's Edge-Deletion Lemmas -/

/-- **Kelly's Edge-Deletion Lemma for Spanning Subgraphs**:
`(|E(G)| - |E(K)|) * spanSubCount K G = ∑ e ∈ G.edgeFinset, spanSubCount K (G.deleteEdges {e})`. -/
theorem kelly_spanSubCount {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K G =
      ∑ e ∈ G.edgeFinset, spanSubCount K (G.deleteEdges {e}) := by
  classical
  let goodS : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun S : SimpleGraph V => S ≤ G ∧ Nonempty (S ≃g K))
  have hgoodCard : goodS.card = spanSubCount K G :=
    (spanSubCount_eq_card_filter K G _ (fun _ => Iff.rfl)).symm
  have hEdgeCard : ∀ S ∈ goodS, S.edgeFinset.card = K.edgeFinset.card := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2.2 with ⟨ψ⟩
    exact iso_edgeFinset_card ψ
  have hSubEdge : ∀ S ∈ goodS, S.edgeFinset ⊆ G.edgeFinset := by
    intro S hS e he
    have hSG : S ≤ G := (Finset.mem_filter.mp hS).2.1
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hSG he
  have hDelIff : ∀ (e : Sym2 V) (S : SimpleGraph V),
      S ≤ G.deleteEdges {e} ↔ S ≤ G ∧ e ∉ S.edgeFinset := by
    intro e S
    constructor
    · intro h
      refine ⟨le_trans h (SimpleGraph.deleteEdges_le _), fun he => ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : S.Adj a b := (S.mem_edgeFinset).mp he
        exact (SimpleGraph.deleteEdges_adj.mp (h hab)).2 rfl
    · rintro ⟨hSG, he⟩ a b hab
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hSG hab, fun heq => he (heq ▸ (S.mem_edgeFinset).mpr hab)⟩
  have hLHS : ∑ S ∈ goodS, (G.edgeFinset \ S.edgeFinset).card =
      (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K G := by
    have hterm : ∀ S ∈ goodS,
        (G.edgeFinset \ S.edgeFinset).card = G.edgeFinset.card - K.edgeFinset.card := by
      intro S hS
      rw [Finset.card_sdiff_of_subset (hSubEdge S hS), hEdgeCard S hS]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hgoodCard, mul_comm]
  have hRHS : ∑ S ∈ goodS, (G.edgeFinset \ S.edgeFinset).card =
      ∑ e ∈ G.edgeFinset, spanSubCount K (G.deleteEdges {e}) := by
    have h1 : ∀ S ∈ goodS, (G.edgeFinset \ S.edgeFinset).card =
        ∑ e ∈ G.edgeFinset, if e ∉ S.edgeFinset then 1 else 0 := by
      intro S _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext e; simp [Finset.mem_sdiff, Finset.mem_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_boole, Nat.cast_id,
      spanSubCount_eq_card_filter K (G.deleteEdges {e}) _ (fun _ => Iff.rfl)]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodS, hDelIff]
    tauto
  rw [← hLHS, hRHS]

/-- Consequence of Kelly's Lemma: graphs with the same edge deck have equal `spanSubCount K`
for every `K` with `|E(K)| < |E(G)|`. -/
theorem spanSubCount_eq_of_edgeDeck {U V W : Type*}
    [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeck : HasSameEdgeDeck G H) (hlt : K.edgeFinset.card < G.edgeFinset.card) :
    spanSubCount K G = spanSubCount K H := by
  rcases hdeck with ⟨β, hβ⟩
  have hEeq : G.edgeFinset.card = H.edgeFinset.card := by
    have := Fintype.card_congr β
    rw [Fintype.card_coe, Fintype.card_coe] at this
    exact this
  have h1 := kelly_spanSubCount K G
  have h2 := kelly_spanSubCount K H
  have hsum : ∑ e ∈ G.edgeFinset, spanSubCount K (G.deleteEdges {e}) =
      ∑ e ∈ H.edgeFinset, spanSubCount K (H.deleteEdges {e}) := by
    rw [← Finset.sum_attach G.edgeFinset, ← Finset.sum_attach H.edgeFinset]
    refine Fintype.sum_equiv β _ _ fun e => ?_
    exact spanSubCount_iso_eq K (hβ e).some
  have hmul : (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K G =
      (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K H := by
    rw [h1, hsum, ← h2, hEeq]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Number of pairs `(v, S)` where `v : V` and `S ≤ G.induce {v}ᶜ` is isomorphic to `K`. -/
noncomputable def vertexSubCount {U V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  ∑ v : V, spanSubCount K (G.induce ({v}ᶜ : Set V))

/-- `vertexSubCount K G` is invariant under graph isomorphism `G ≃g G'`. -/
theorem vertexSubCount_iso_eq {U V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (K : SimpleGraph U) {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    vertexSubCount K G = vertexSubCount K G' := by
  unfold vertexSubCount
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v => ?_
  let eCompl : ({v}ᶜ : Set V) ≃ ({φ v}ᶜ : Set W) :=
    { toFun := fun x => ⟨φ x.1, fun h => x.2 (φ.injective h)⟩
      invFun := fun y => ⟨φ.symm y.1, fun h => y.2 (by
        have hy : φ (φ.symm y.1) = φ v := congrArg φ h
        simpa using hy)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  let ψ : (G.induce ({v}ᶜ : Set V)) ≃g (G'.induce ({φ v}ᶜ : Set W)) :=
    { toEquiv := eCompl
      map_rel_iff' := by
        intro a b
        change G'.Adj (φ a.1) (φ b.1) ↔ G.Adj a.1 b.1
        exact φ.map_rel_iff }
  exact spanSubCount_iso_eq K ψ

/-- **Kelly's Edge-Deletion Lemma for Vertex-Deleted Subgraphs**:
`(|E(G)| - |E(K)|) * vertexSubCount K G = ∑ e ∈ G.edgeFinset, vertexSubCount K (G.deleteEdges {e})`. -/
theorem kelly_vertexSubCount {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card - K.edgeFinset.card) * vertexSubCount K G =
      ∑ e ∈ G.edgeFinset, vertexSubCount K (G.deleteEdges {e}) := by
  classical
  unfold vertexSubCount
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  let Gv : SimpleGraph ({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
  let embV : Sym2 ({v}ᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hInc : ∀ e ∈ G.edgeFinset, v ∈ e →
      (G.deleteEdges {e}).induce ({v}ᶜ : Set V) = Gv := by
    intro e _ hve
    ext a b
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Gv]
    constructor
    · exact fun h => h.1
    · intro hab
      refine ⟨hab, fun heq => ?_⟩
      have hvmem : v ∈ s(a.1, b.1) := heq ▸ hve
      rcases Sym2.mem_iff.mp hvmem with h | h
      · exact a.2 h.symm
      · exact b.2 h.symm
  have hNonInc : ∀ e' : Sym2 ({v}ᶜ : Set V),
      (G.deleteEdges {embV e'}).induce ({v}ᶜ : Set V) = Gv.deleteEdges {e'} := by
    intro e'
    ext a b
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Gv, embV,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hab, hne⟩
      exact ⟨hab, fun heq => hne (by rw [← heq]; rfl)⟩
    · rintro ⟨hab, hne⟩
      exact ⟨hab, fun heq => hne (Sym2.map.injective Subtype.val_injective heq)⟩
  let E_avoid : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
  let E_inc : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∈ e)
  have hE_split : ∑ e ∈ G.edgeFinset, spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V)) =
      (∑ e ∈ E_inc, spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V))) +
      (∑ e ∈ E_avoid, spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V))) := by
    rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e => v ∈ e)]
  have hE_avoid_map : Gv.edgeFinset.map embV = E_avoid := by
    ext e
    simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, E_avoid,
      Finset.mem_filter, embV, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        refine ⟨he', fun hve => ?_⟩
        rcases Sym2.mem_iff.mp hve with h | h
        · exact a.2 h.symm
        · exact b.2 h.symm
    · rintro ⟨he, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v := fun h => hve (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ v := fun h => hve (h ▸ Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
  have hSumInc : ∑ e ∈ E_inc, spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V)) =
      E_inc.card * spanSubCount K Gv := by
    have hconst : ∀ e ∈ E_inc,
        spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V)) = spanSubCount K Gv := by
      intro e he
      rw [hInc e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hSumAvoid : ∑ e ∈ E_avoid, spanSubCount K ((G.deleteEdges {e}).induce ({v}ᶜ : Set V)) =
      (Gv.edgeFinset.card - K.edgeFinset.card) * spanSubCount K Gv := by
    rw [← hE_avoid_map, Finset.sum_map]
    have hcongr : ∀ e' ∈ Gv.edgeFinset,
        spanSubCount K ((G.deleteEdges {embV e'}).induce ({v}ᶜ : Set V)) =
          spanSubCount K (Gv.deleteEdges {e'}) := fun e' _ => by rw [hNonInc e']
    rw [Finset.sum_congr rfl hcongr, ← kelly_spanSubCount K Gv]
  have hCardAdd : E_inc.card + Gv.edgeFinset.card = G.edgeFinset.card := by
    have h1 : E_inc.card + E_avoid.card = G.edgeFinset.card :=
      Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v ∈ e)
    have h2 : E_avoid.card = Gv.edgeFinset.card := by
      rw [← hE_avoid_map, Finset.card_map]
    omega
  rw [hE_split, hSumInc, hSumAvoid, ← add_mul]
  by_cases hzero : spanSubCount K Gv = 0
  · change (G.edgeFinset.card - K.edgeFinset.card) * spanSubCount K Gv =
      (E_inc.card + (Gv.edgeFinset.card - K.edgeFinset.card)) * spanSubCount K Gv
    simp [hzero]
  · have hKle : K.edgeFinset.card ≤ Gv.edgeFinset.card := by
      have hpos : 0 < spanSubCount K Gv := Nat.pos_of_ne_zero hzero
      rw [spanSubCount_eq_card_filter K Gv _ (fun _ => Iff.rfl)] at hpos
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      rcases (Finset.mem_filter.mp hS).2 with ⟨hSGv, ⟨ψ⟩⟩
      rw [← iso_edgeFinset_card ψ]
      exact Finset.card_le_card (fun e he => by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hSGv he)
    congr 1
    omega

/-! ## 3. Core Greenwell Theorem (Both Graphs Have No Isolated Vertices) -/

/-- Universe-polymorphic helper: for any graph `L` on `U` with `Fintype.card U = k`, there is a
canonical representative `R` in the quotient representatives on `Fin k` isomorphic to `L`. -/
private theorem exists_iso_rep {U : Type*} [Fintype U] {k : ℕ}
    [Fintype (SimpleGraph (Fin k))] [DecidableEq (SimpleGraph (Fin k))]
    (isoSetoid : Setoid (SimpleGraph (Fin k)))
    (hrep_iso : ∀ K : SimpleGraph (Fin k),
      Nonempty (Quotient.out (Quotient.mk isoSetoid K) ≃g K))
    (hU : Fintype.card U = k) (L : SimpleGraph U) :
    ∃ R ∈ Finset.univ.image (fun K : SimpleGraph (Fin k) => Quotient.out (Quotient.mk isoSetoid K)),
      Nonempty (L ≃g R) := by
  let eU : U ≃ Fin k := Fintype.equivOfCardEq (by simp [hU])
  let L' : SimpleGraph (Fin k) := mapSimpleGraph eU L
  refine ⟨Quotient.out (Quotient.mk isoSetoid L'),
    Finset.mem_image_of_mem _ (Finset.mem_univ L'), ?_⟩
  obtain ⟨e1⟩ := hrep_iso L'
  exact ⟨(mapSimpleGraphIso eU L).trans e1.symm⟩

/-- Helper: cardinality of the complement of a singleton in a `Fintype`. -/
private theorem card_compl_singleton {U : Type*} [Fintype U] [DecidableEq U] (x : U) :
    Fintype.card ({x}ᶜ : Set U) = Fintype.card U - 1 := by
  have h1 := Fintype.card_subtype_compl (fun y : U => y = x)
  have h2 : Fintype.card {y : U // y = x} = 1 := Fintype.card_unique
  have h3 : Fintype.card ({x}ᶜ : Set U) = Fintype.card {y : U // ¬ y = x} := rfl
  rw [h3, h1, h2]

/-- **Greenwell's Theorem (Core Version — both graphs have no isolated vertices, all `|E(G)| ≥ 1`)**:
if `G` and `H` have no isolated vertices, `1 ≤ |E(G)|`, and `HasSameEdgeDeck G H`, then
`HasSameVertexDeck G H`. -/
theorem greenwell_vertexDeck_of_noIsolated {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hH_noIso : NoIsolatedVertices H)
    (hE_pos : 1 ≤ G.edgeFinset.card) (hdeck : HasSameEdgeDeck G H) :
    HasSameVertexDeck G H := by
  classical
  rcases hdeck with ⟨β, hβ⟩
  have hEeq : G.edgeFinset.card = H.edgeFinset.card := by
    have := Fintype.card_congr β
    rw [Fintype.card_coe, Fintype.card_coe] at this
    exact this
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
  have hVcard : Fintype.card V = Fintype.card W :=
    Fintype.card_congr (hβ ⟨e₀, he₀⟩).some.toEquiv
  set n := Fintype.card V
  set m := G.edgeFinset.card
  have hGv_lt : ∀ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card < m := by
    intro v
    have hcard := card_edgeFinset_induce_add_degree G v
    obtain ⟨u, huv⟩ := hG_noIso v
    have hdeg_pos : 0 < G.degree v :=
      Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩
    omega
  have hHw_lt : ∀ w : W, (H.induce ({w}ᶜ : Set W)).edgeFinset.card < m := by
    intro w
    have hcard := card_edgeFinset_induce_add_degree H w
    obtain ⟨u, huw⟩ := hH_noIso w
    have hdeg_pos : 0 < H.degree w :=
      Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset w u).mpr huw⟩
    omega
  let isoSetoid : Setoid (SimpleGraph (Fin (n - 1))) :=
    { r := fun K₁ K₂ => Nonempty (K₁ ≃g K₂)
      iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩ }
  let clsRep (K : SimpleGraph (Fin (n - 1))) : SimpleGraph (Fin (n - 1)) :=
    Quotient.out (Quotient.mk isoSetoid K)
  let Reps : Finset (SimpleGraph (Fin (n - 1))) := Finset.univ.image clsRep
  have hrep_iso : ∀ K : SimpleGraph (Fin (n - 1)), Nonempty (clsRep K ≃g K) := fun K =>
    Quotient.exact (Quotient.out_eq (Quotient.mk isoSetoid K))
  have hrep_inj : ∀ R₁ ∈ Reps, ∀ R₂ ∈ Reps, Nonempty (R₁ ≃g R₂) → R₁ = R₂ := by
    intro R₁ h₁ R₂ h₂ hiso
    rcases Finset.mem_image.mp h₁ with ⟨K₁, -, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨K₂, -, rfl⟩
    have hq : Quotient.mk isoSetoid K₁ = Quotient.mk isoSetoid K₂ :=
      Quotient.sound (by
        obtain ⟨e1⟩ := hrep_iso K₁; obtain ⟨e2⟩ := hrep_iso K₂; obtain ⟨e12⟩ := hiso
        exact ⟨e1.symm.trans (e12.trans e2)⟩)
    simp [clsRep, hq]
  let vCountG (R : SimpleGraph (Fin (n - 1))) : ℕ :=
    (Finset.univ.filter (fun v : V => Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R))).card
  let vCountH (R : SimpleGraph (Fin (n - 1))) : ℕ :=
    (Finset.univ.filter (fun w : W => Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R))).card
  have hDecompG : ∀ K : SimpleGraph (Fin (n - 1)),
      vertexSubCount K G = ∑ R ∈ Reps, vCountG R * spanSubCount K R := by
    intro K
    unfold vertexSubCount
    have hpart : ∀ v : V, ∃! R, R ∈ Reps ∧ Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R) := by
      intro v
      obtain ⟨R, hR, hiso⟩ := exists_iso_rep isoSetoid hrep_iso (card_compl_singleton v)
        (G.induce ({v}ᶜ : Set V))
      exact ⟨R, ⟨hR, hiso⟩, fun R' ⟨hR', hiso'⟩ =>
        hrep_inj R' hR' R hR ⟨hiso'.some.symm.trans hiso.some⟩⟩
    have hterm : ∀ v : V,
        spanSubCount K (G.induce ({v}ᶜ : Set V)) =
          ∑ R ∈ Reps, if Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R) then spanSubCount K R else 0 := by
      intro v
      obtain ⟨R₀, ⟨hR₀, hiso₀⟩, huniq⟩ := hpart v
      rw [Finset.sum_eq_single R₀]
      · simp [hiso₀, spanSubCount_iso_eq K hiso₀.some]
      · intro R hR hne
        have hnot : ¬ Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R) := fun h => hne (huniq R ⟨hR, h⟩)
        simp [hnot]
      · intro hnot; exact absurd hR₀ hnot
    calc ∑ v : V, spanSubCount K (G.induce ({v}ᶜ : Set V))
        = ∑ v : V, ∑ R ∈ Reps,
            if Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R) then spanSubCount K R else 0 :=
          Finset.sum_congr rfl fun v _ => hterm v
      _ = ∑ R ∈ Reps, ∑ v : V,
            if Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g R) then spanSubCount K R else 0 :=
          Finset.sum_comm
      _ = ∑ R ∈ Reps, vCountG R * spanSubCount K R := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hDecompH : ∀ K : SimpleGraph (Fin (n - 1)),
      vertexSubCount K H = ∑ R ∈ Reps, vCountH R * spanSubCount K R := by
    intro K
    unfold vertexSubCount
    have hpart : ∀ w : W, ∃! R, R ∈ Reps ∧ Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R) := by
      intro w
      obtain ⟨R, hR, hiso⟩ := exists_iso_rep isoSetoid hrep_iso
        (by rw [card_compl_singleton w, ← hVcard]) (H.induce ({w}ᶜ : Set W))
      exact ⟨R, ⟨hR, hiso⟩, fun R' ⟨hR', hiso'⟩ =>
        hrep_inj R' hR' R hR ⟨hiso'.some.symm.trans hiso.some⟩⟩
    have hterm : ∀ w : W,
        spanSubCount K (H.induce ({w}ᶜ : Set W)) =
          ∑ R ∈ Reps, if Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R) then spanSubCount K R else 0 := by
      intro w
      obtain ⟨R₀, ⟨hR₀, hiso₀⟩, huniq⟩ := hpart w
      rw [Finset.sum_eq_single R₀]
      · simp [hiso₀, spanSubCount_iso_eq K hiso₀.some]
      · intro R hR hne
        have hnot : ¬ Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R) := fun h => hne (huniq R ⟨hR, h⟩)
        simp [hnot]
      · intro hnot; exact absurd hR₀ hnot
    calc ∑ w : W, spanSubCount K (H.induce ({w}ᶜ : Set W))
        = ∑ w : W, ∑ R ∈ Reps,
            if Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R) then spanSubCount K R else 0 :=
          Finset.sum_congr rfl fun w _ => hterm w
      _ = ∑ R ∈ Reps, ∑ w : W,
            if Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g R) then spanSubCount K R else 0 :=
          Finset.sum_comm
      _ = ∑ R ∈ Reps, vCountH R * spanSubCount K R := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hVsub_eq : ∀ K : SimpleGraph (Fin (n - 1)), K.edgeFinset.card < m →
      vertexSubCount K G = vertexSubCount K H := by
    intro K hKlt
    have h1 := kelly_vertexSubCount K G
    have h2 := kelly_vertexSubCount K H
    have hsum : ∑ e ∈ G.edgeFinset, vertexSubCount K (G.deleteEdges {e}) =
        ∑ e ∈ H.edgeFinset, vertexSubCount K (H.deleteEdges {e}) := by
      rw [← Finset.sum_attach G.edgeFinset, ← Finset.sum_attach H.edgeFinset]
      refine Fintype.sum_equiv β _ _ fun e => ?_
      exact vertexSubCount_iso_eq K (hβ e).some
    have hmul : (m - K.edgeFinset.card) * vertexSubCount K G =
        (m - K.edgeFinset.card) * vertexSubCount K H := by
      change (G.edgeFinset.card - K.edgeFinset.card) * vertexSubCount K G =
        (m - K.edgeFinset.card) * vertexSubCount K H
      rw [h1, hsum, ← h2, hEeq]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hDiag : ∀ K ∈ Reps, spanSubCount K K = 1 := by
    intro K _
    rw [spanSubCount_eq_card_filter K K _ (fun _ => Iff.rfl)]
    have hEq : Finset.univ.filter (fun S : SimpleGraph (Fin (n - 1)) => S ≤ K ∧ Nonempty (S ≃g K)) =
        {K} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hSK, ⟨ψ⟩⟩
        have hSub : S.edgeFinset ⊆ K.edgeFinset := fun e he => by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hSK he
        have hCard : S.edgeFinset.card = K.edgeFinset.card := iso_edgeFinset_card ψ
        have hE : S.edgeFinset = K.edgeFinset := Finset.eq_of_subset_of_card_le hSub (by omega)
        ext a b
        have := Finset.ext_iff.mp hE s(a, b)
        simpa [SimpleGraph.mem_edgeFinset] using this
      · rintro rfl
        exact ⟨le_rfl, ⟨SimpleGraph.Iso.refl⟩⟩
    rw [hEq, Finset.card_singleton]
  have hUpper : ∀ K ∈ Reps, ∀ R ∈ Reps, R.edgeFinset.card ≤ K.edgeFinset.card →
      R ≠ K → spanSubCount K R = 0 := by
    intro K hK R hR hle hne
    rw [spanSubCount_eq_card_filter K R _ (fun _ => Iff.rfl)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hSR, ⟨ψ⟩⟩
    have hSub : S.edgeFinset ⊆ R.edgeFinset := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hSR he
    have hCard : S.edgeFinset.card = K.edgeFinset.card := iso_edgeFinset_card ψ
    have hE : S.edgeFinset = R.edgeFinset := Finset.eq_of_subset_of_card_le hSub (by omega)
    have hSR_eq : S = R := by
      ext a b
      have := Finset.ext_iff.mp hE s(a, b)
      simpa [SimpleGraph.mem_edgeFinset] using this
    exact hne (hrep_inj R hR K hK ⟨hSR_eq ▸ ψ⟩)
  have hZero_ge : ∀ R ∈ Reps, m ≤ R.edgeFinset.card → vCountG R = 0 ∧ vCountH R = 0 := by
    intro R _ hge
    constructor
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ ⟨ψ⟩
      have hcard := iso_edgeFinset_card ψ
      have := hGv_lt v
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ ⟨ψ⟩
      have hcard := iso_edgeFinset_card ψ
      have := hHw_lt w
      omega
  have hvCount_eq : ∀ R ∈ Reps, vCountG R = vCountH R := by
    suffices haux : ∀ d : ℕ, ∀ K ∈ Reps, m - K.edgeFinset.card ≤ d → vCountG K = vCountH K by
      intro R hR
      exact haux (m - R.edgeFinset.card) R hR le_rfl
    intro d
    induction d with
    | zero =>
      intro K hK h0
      have ⟨h1, h2⟩ := hZero_ge K hK (by omega)
      rw [h1, h2]
    | succ d ih =>
      intro K hK hd
      by_cases hge : m ≤ K.edgeFinset.card
      · have ⟨h1, h2⟩ := hZero_ge K hK hge; rw [h1, h2]
      · have hlt : K.edgeFinset.card < m := by omega
        have hEq := hVsub_eq K hlt
        rw [hDecompG K, hDecompH K] at hEq
        rw [← Finset.add_sum_erase Reps _ hK, ← Finset.add_sum_erase Reps _ hK] at hEq
        rw [hDiag K hK, mul_one, mul_one] at hEq
        have hRest : ∑ R ∈ Reps.erase K, vCountG R * spanSubCount K R =
            ∑ R ∈ Reps.erase K, vCountH R * spanSubCount K R := by
          refine Finset.sum_congr rfl fun R hR => ?_
          have hRmem : R ∈ Reps := Finset.mem_of_mem_erase hR
          have hRne : R ≠ K := (Finset.mem_erase.mp hR).1
          by_cases hRgt : K.edgeFinset.card < R.edgeFinset.card
          · rw [ih R hRmem (by omega)]
          · rw [hUpper K hK R hRmem (by omega) hRne, mul_zero, mul_zero]
        omega
  let repV (v : V) : ↥Reps :=
    let h := exists_iso_rep isoSetoid hrep_iso (card_compl_singleton v) (G.induce ({v}ᶜ : Set V))
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let repW (w : W) : ↥Reps :=
    let h := exists_iso_rep isoSetoid hrep_iso (by rw [card_compl_singleton w, ← hVcard])
      (H.induce ({w}ᶜ : Set W))
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hrepV_iso : ∀ v : V, Nonempty ((G.induce ({v}ᶜ : Set V)) ≃g (repV v).1) := fun v =>
    (Classical.choose_spec (exists_iso_rep isoSetoid hrep_iso (card_compl_singleton v)
      (G.induce ({v}ᶜ : Set V)))).2
  have hrepW_iso : ∀ w : W, Nonempty ((H.induce ({w}ᶜ : Set W)) ≃g (repW w).1) := fun w =>
    (Classical.choose_spec (exists_iso_rep isoSetoid hrep_iso
      (by rw [card_compl_singleton w, ← hVcard]) (H.induce ({w}ᶜ : Set W)))).2
  have hfiber_card : ∀ R : ↥Reps,
      Fintype.card {v : V // repV v = R} = Fintype.card {w : W // repW w = R} := by
    intro R
    have h1 : Fintype.card {v : V // repV v = R} = vCountG R.1 := by
      rw [Fintype.card_subtype]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hEq => hEq ▸ hrepV_iso v, fun hiso =>
        Subtype.ext (hrep_inj (repV v).1 (repV v).2 R.1 R.2 ⟨(hrepV_iso v).some.symm.trans hiso.some⟩)⟩
    have h2 : Fintype.card {w : W // repW w = R} = vCountH R.1 := by
      rw [Fintype.card_subtype]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hEq => hEq ▸ hrepW_iso w, fun hiso =>
        Subtype.ext (hrep_inj (repW w).1 (repW w).2 R.1 R.2 ⟨(hrepW_iso w).some.symm.trans hiso.some⟩)⟩
    rw [h1, h2, hvCount_eq R.1 R.2]
  let fiberEquiv (R : ↥Reps) : {v : V // repV v = R} ≃ {w : W // repW w = R} :=
    Fintype.equivOfCardEq (hfiber_card R)
  let βV : V ≃ W :=
    ((Equiv.sigmaFiberEquiv repV).symm.trans
      (Equiv.sigmaCongrRight fiberEquiv)).trans (Equiv.sigmaFiberEquiv repW)
  refine ⟨βV, fun v => ?_⟩
  have hrep_eq : repW (βV v) = repV v := by
    change repW ((fiberEquiv (repV v) ⟨v, rfl⟩).1) = repV v
    exact (fiberEquiv (repV v) ⟨v, rfl⟩).2
  obtain ⟨e1⟩ := hrepV_iso v
  obtain ⟨e2⟩ := hrepW_iso (βV v)
  rw [hrep_eq] at e2
  exact ⟨e1.trans e2.symm⟩

/-! ## 4. Strong Greenwell Theorem (1971): `|E(G)| ≥ 4` Forces `NoIsolatedVertices H` -/

/-- Canonical star graph `K_{1, k}` padded with isolated vertices on `Fin n` (for `k + 1 ≤ n`). -/
def paddedStar (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ k) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ k)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> omega⟩

/-- Canonical triangle `K₃` padded with isolated vertices on `Fin n`. -/
def paddedK3 (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 < 3 ∧ j.1 < 3) ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Canonical 3-edge path `P₄` padded with isolated vertices on `Fin n`. -/
def paddedP4 (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 + 1 = j.1 ∧ j.1 ≤ 3) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ 3)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩

instance (n k : ℕ) : DecidableRel (paddedStar n k).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

instance (n : ℕ) : DecidableRel (paddedK3 n).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∧ _))

instance (n : ℕ) : DecidableRel (paddedP4 n).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem paddedK3_edgeCard {n : ℕ} (hn : 3 ≤ n) :
    (paddedK3 n).edgeFinset.card = 3 := by
  let e01 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  let e02 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨2, by omega⟩)
  let e12 : Sym2 (Fin n) := s(⟨1, by omega⟩, ⟨2, by omega⟩)
  have hEq : (paddedK3 n).edgeFinset = {e01, e02, e12} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [paddedK3, Finset.mem_insert, Finset.mem_singleton, e01, e02, e12, Sym2.eq_iff,
        Fin.ext_iff, ne_eq]
      omega
  rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [e02, e12, Fin.ext_iff]
  · simp [e01, e02, e12, Fin.ext_iff]

private theorem paddedP4_edgeCard {n : ℕ} (hn : 4 ≤ n) :
    (paddedP4 n).edgeFinset.card = 3 := by
  let e01 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  let e12 : Sym2 (Fin n) := s(⟨1, by omega⟩, ⟨2, by omega⟩)
  let e23 : Sym2 (Fin n) := s(⟨2, by omega⟩, ⟨3, by omega⟩)
  have hEq : (paddedP4 n).edgeFinset = {e01, e12, e23} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [paddedP4, Finset.mem_insert, Finset.mem_singleton, e01, e12, e23, Sym2.eq_iff,
        Fin.ext_iff]
      omega
  rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [e12, e23, Fin.ext_iff]
  · simp [e01, e12, e23, Fin.ext_iff]

private theorem paddedStar_edgeCard {n k : ℕ} (hkn : k + 1 ≤ n) :
    (paddedStar n k).edgeFinset.card = k := by
  let f : Fin k → Sym2 (Fin n) := fun i => s(⟨0, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at hab
    ext; omega
  have hEq : (paddedStar n k).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [paddedStar, Finset.mem_image, Finset.mem_univ, true_and, f, Sym2.eq_iff,
        Fin.ext_iff]
      constructor
      · rintro (⟨ha, hb1, hbk⟩ | ⟨hb, ha1, hak⟩)
        · exact ⟨⟨b.1 - 1, by omega⟩, Or.inl ⟨ha.symm, by dsimp; omega⟩⟩
        · exact ⟨⟨a.1 - 1, by omega⟩, Or.inr ⟨hb.symm, by dsimp; omega⟩⟩
      · rintro ⟨i, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
        · left; omega
        · right; omega
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A finite simple graph is a **star forest** if every edge has at least one endpoint of degree 1. -/
private def IsStarForest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1

/-- In any star forest, the sum of degrees of vertices of degree `≥ 2` is at most `|E|`. -/
private theorem starForest_sum_deg_ge2_le {U : Type*} [Fintype U] [DecidableEq U]
    (X : SimpleGraph U) [DecidableRel X.Adj] (hSF : IsStarForest X) :
    ∑ x ∈ Finset.univ.filter (fun x : U => 2 ≤ X.degree x), X.degree x ≤ X.edgeFinset.card := by
  let centers := Finset.univ.filter (fun x : U => 2 ≤ X.degree x)
  let incEdges (x : U) : Finset (Sym2 U) := X.edgeFinset.filter (fun e => x ∈ e)
  have hcard_inc : ∀ x : U, (incEdges x).card = X.degree x := fun x => by
    rw [SimpleGraph.degree]
    refine (Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_).symm
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨(X.mem_edgeFinset).mpr hy, Sym2.mem_mk_left x y⟩
    · intro y₁ hy₁ y₂ _ hEq
      rw [SimpleGraph.mem_neighborFinset] at hy₁
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h hy₁.ne.symm
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hxe⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : X.Adj a b := (X.mem_edgeFinset).mp heE
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨b, (X.mem_neighborFinset _ _).mpr hab, rfl⟩
        · exact ⟨a, (X.mem_neighborFinset _ _).mpr hab.symm, Sym2.eq_swap⟩
  have hdisj : Set.PairwiseDisjoint (centers : Set U) incEdges := by
    intro x hx y hy hne
    change Disjoint (incEdges x) (incEdges y)
    rw [Finset.disjoint_left]
    intro e hex hey
    have hdx : 2 ≤ X.degree x := (Finset.mem_filter.mp hx).2
    have hdy : 2 ≤ X.degree y := (Finset.mem_filter.mp hy).2
    have heE : e ∈ X.edgeFinset := (Finset.mem_filter.mp hex).1
    have hxe : x ∈ e := (Finset.mem_filter.mp hex).2
    have hye : y ∈ e := (Finset.mem_filter.mp hey).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : X.Adj a b := (X.mem_edgeFinset).mp heE
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact hne rfl
      · rcases hSF _ _ hab with h | h <;> omega
      · rcases hSF _ _ hab with h | h <;> omega
      · exact hne rfl
  have hbiU_sub : centers.biUnion incEdges ⊆ X.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨x, -, hxe⟩
    exact (Finset.mem_filter.mp hxe).1
  have hcard_eq : (centers.biUnion incEdges).card = ∑ x ∈ centers, X.degree x := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun x _ => hcard_inc x
  rw [← hcard_eq]
  exact Finset.card_le_card hbiU_sub

/-- Universal vertex-degree balance identity for ANY finite simple graph `X`:
`#{deg = 0} + 2 * |E(X)| = |V| + ∑_{deg ≥ 2} (deg - 1)`. -/
private theorem degree_balance_identity {U : Type*} [Fintype U] [DecidableEq U]
    (X : SimpleGraph U) [DecidableRel X.Adj] :
    (Finset.univ.filter (fun x : U => X.degree x = 0)).card + 2 * X.edgeFinset.card =
      Fintype.card U +
        ∑ x ∈ Finset.univ.filter (fun x : U => 2 ≤ X.degree x), (X.degree x - 1) := by
  have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges X
  rw [← hhs]
  have hpt : ∀ x : U,
      (if X.degree x = 0 then 1 else 0) + X.degree x =
        1 + (if 2 ≤ X.degree x then X.degree x - 1 else 0) := by
    intro x
    by_cases h0 : X.degree x = 0
    · simp [h0]
    · by_cases h2 : 2 ≤ X.degree x
      · simp only [h0, ↓reduceIte, h2]; omega
      · simp only [h0, ↓reduceIte, h2]; omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset U)) rfl (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_ite] at hsum
  exact hsum

/-- In a star forest on `n ≥ 4` vertices, `spanSubCount (paddedK3 n) G = 0` and
`spanSubCount (paddedP4 n) G = 0`. -/
private theorem starForest_no_K3_P4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hSF : IsStarForest G) (hn : 4 ≤ Fintype.card V) :
    spanSubCount (paddedK3 (Fintype.card V)) G = 0 ∧
    spanSubCount (paddedP4 (Fintype.card V)) G = 0 := by
  classical
  set n := Fintype.card V
  constructor
  · rw [spanSubCount_eq_card_filter _ G _ (fun _ => Iff.rfl),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hSG, ⟨ψ⟩⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : (paddedK3 n).Adj i0 i1 := by simp [paddedK3, i0, i1, Fin.ext_iff]
    have h02 : (paddedK3 n).Adj i0 i2 := by simp [paddedK3, i0, i2, Fin.ext_iff]
    have h12 : (paddedK3 n).Adj i1 i2 := by simp [paddedK3, i1, i2, Fin.ext_iff]
    let v0 := ψ.symm i0; let v1 := ψ.symm i1; let v2 := ψ.symm i2
    have hv01 : G.Adj v0 v1 := hSG (ψ.symm.map_rel_iff.mpr h01)
    have hv02 : G.Adj v0 v2 := hSG (ψ.symm.map_rel_iff.mpr h02)
    have hv12 : G.Adj v1 v2 := hSG (ψ.symm.map_rel_iff.mpr h12)
    have hne12 : v1 ≠ v2 := fun h => by
      have := ψ.symm.injective h; simp [i1, i2, Fin.ext_iff] at this
    have hne02 : v0 ≠ v2 := fun h => by
      have := ψ.symm.injective h; simp [i0, i2, Fin.ext_iff] at this
    have hd0 : 2 ≤ G.degree v0 := by
      have hsub : ({v1, v2} : Finset V) ⊆ G.neighborFinset v0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne12] at this
    have hd1 : 2 ≤ G.degree v1 := by
      have hsub : ({v0, v2} : Finset V) ⊆ G.neighborFinset v1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hv01.symm
        · exact (G.mem_neighborFinset _ _).mpr hv12
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne02] at this
    rcases hSF v0 v1 hv01 with h | h <;> omega
  · rw [spanSubCount_eq_card_filter _ G _ (fun _ => Iff.rfl),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hSG, ⟨ψ⟩⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    have h01 : (paddedP4 n).Adj i0 i1 := by simp [paddedP4, i0, i1]
    have h12 : (paddedP4 n).Adj i1 i2 := by simp [paddedP4, i1, i2]
    have h23 : (paddedP4 n).Adj i2 i3 := by simp [paddedP4, i2, i3]
    let v0 := ψ.symm i0; let v1 := ψ.symm i1; let v2 := ψ.symm i2; let v3 := ψ.symm i3
    have hv01 : G.Adj v0 v1 := hSG (ψ.symm.map_rel_iff.mpr h01)
    have hv12 : G.Adj v1 v2 := hSG (ψ.symm.map_rel_iff.mpr h12)
    have hv23 : G.Adj v2 v3 := hSG (ψ.symm.map_rel_iff.mpr h23)
    have hne02 : v0 ≠ v2 := fun h => by
      have := ψ.symm.injective h; simp [i0, i2, Fin.ext_iff] at this
    have hne13 : v1 ≠ v3 := fun h => by
      have := ψ.symm.injective h; simp [i1, i3, Fin.ext_iff] at this
    have hd1 : 2 ≤ G.degree v1 := by
      have hsub : ({v0, v2} : Finset V) ⊆ G.neighborFinset v1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hv01.symm
        · exact (G.mem_neighborFinset _ _).mpr hv12
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne02] at this
    have hd2 : 2 ≤ G.degree v2 := by
      have hsub : ({v1, v3} : Finset V) ⊆ G.neighborFinset v2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hv12.symm
        · exact (G.mem_neighborFinset _ _).mpr hv23
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne13] at this
    rcases hSF v1 v2 hv12 with h | h <;> omega

/-- Conversely, any finite graph on `n ≥ 4` vertices with no `K₃` and no `P₄` spanning subgraph
is a star forest. -/
private theorem isStarForest_of_no_K3_P4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hK3 : spanSubCount (paddedK3 (Fintype.card V)) G = 0)
    (hP4 : spanSubCount (paddedP4 (Fintype.card V)) G = 0) :
    IsStarForest G := by
  classical
  set n := Fintype.card V
  intro u v huv
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hdu, hdv⟩
  have hdu_pos : 1 ≤ G.degree u :=
    Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hdv_pos : 1 ≤ G.degree v :=
    Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  have hdu2 : 2 ≤ G.degree u := by omega
  have hdv2 : 2 ≤ G.degree v := by omega
  obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a ∈ G.neighborFinset u, a ≠ v := by
    have hgt : 1 < (G.neighborFinset u).card := by rw [← SimpleGraph.degree]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    by_cases hxv : x = v
    · exact ⟨y, hy, fun hyv => hxy (hxv.trans hyv.symm)⟩
    · exact ⟨x, hx, hxv⟩
  obtain ⟨b, hb_mem, hb_ne⟩ : ∃ b ∈ G.neighborFinset v, b ≠ u := by
    have hgt : 1 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    by_cases hxu : x = u
    · exact ⟨y, hy, fun hyu => hxy (hxu.trans hyu.symm)⟩
    · exact ⟨x, hx, hxu⟩
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp ha_mem
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hb_mem
  have huv_ne : u ≠ v := huv.ne
  have hau_ne : a ≠ u := hua.ne.symm
  have hbv_ne : b ≠ v := hvb.ne.symm
  by_cases hab : a = b
  · subst hab
    let T3 : Finset V := {u, v, a}
    have hT3_card : T3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ha_ne.symm]
      · simp [huv_ne, hau_ne.symm]
    let eFin3 : Fin 3 ≃ ↥T3 :=
      Equiv.ofBijective (fun k : Fin 3 =>
        match k with
        | ⟨0, _⟩ => ⟨u, by simp [T3]⟩
        | ⟨1, _⟩ => ⟨v, by simp [T3]⟩
        | ⟨2, _⟩ => ⟨a, by simp [T3]⟩)
        ⟨fun i j hij => by
          fin_cases i <;> fin_cases j <;>
            simp_all [huv_ne.symm, hau_ne.symm, ha_ne.symm],
         fun ⟨x, hx⟩ => by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩⟩
    let restV : Finset V := Finset.univ \ T3
    let restN : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 3 ≤ i.1)
    have hrest_card : Fintype.card ↥restV = Fintype.card ↥restN := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hT3_card]
      have hN3 : (Finset.univ.filter (fun i : Fin n => i.1 < 3)).card = 3 := by
        have hEq : Finset.univ.filter (fun i : Fin n => i.1 < 3) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [Fin.ext_iff]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.1 < 3)
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i.1 < 3) = restN := by
        ext i; simp [restN]
      rw [hcompl, hN3, Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    let eRest : ↥restV ≃ ↥restN := Fintype.equivOfCardEq hrest_card
    let f : V ≃ Fin n :=
      { toFun := fun x =>
          if hx : x ∈ T3 then ⟨(eFin3.symm ⟨x, hx⟩).1, by omega⟩
          else (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
        invFun := fun i =>
          if hi : i.1 < 3 then (eFin3 ⟨i.1, hi⟩).1
          else (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ T3
          · have hlt : (eFin3.symm ⟨x, hx⟩).1 < 3 := (eFin3.symm ⟨x, hx⟩).2
            dsimp only; rw [dite_eq_left hx, dite_eq_left hlt]
            change (eFin3 (eFin3.symm ⟨x, hx⟩)).1 = x; simp
          · have hge : ¬ ((eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1.1 < 3) := by
              have hm := (Finset.mem_filter.mp (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
              omega
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hge)]
            have hEq : (⟨(eRest ⟨x, _⟩).1, _⟩ : ↥restN) = eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
        right_inv := fun i => by
          by_cases hi : i.1 < 3
          · have hmem : (eFin3 ⟨i.1, hi⟩).1 ∈ T3 := (eFin3 ⟨i.1, hi⟩).2
            dsimp only; rw [dite_eq_left hi, dite_eq_left hmem]
            apply Fin.ext; dsimp only
            have hEq : (⟨(eFin3 ⟨i.1, hi⟩).1, hmem⟩ : ↥T3) = eFin3 ⟨i.1, hi⟩ := Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
          · have hnot : (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).1 ∉ T3 :=
              (Finset.mem_sdiff.mp (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).2).2
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hnot)]
            have hEq : (⟨(eRest.symm ⟨i, _⟩).1, _⟩ : ↥restV) =
                eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩ := Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply] }
    let S : SimpleGraph V := mapSimpleGraph f.symm (paddedK3 n)
    have hSG : S ≤ G := by
      intro x y hxy
      change ((f x).1 < 3 ∧ (f y).1 < 3) ∧ f x ≠ f y at hxy
      rcases hxy with ⟨⟨hxlt, hylt⟩, hne⟩
      have hxT : x ∈ T3 := by
        by_contra hnot
        have hm := (Finset.mem_filter.mp (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩⟩).2).2
        have : f x = (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩⟩).1 :=
          dite_eq_right_of_eq_false (eq_false hnot)
        rw [this] at hxlt; omega
      have hyT : y ∈ T3 := by
        by_contra hnot
        have hm := (Finset.mem_filter.mp (eRest ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩⟩).2).2
        have : f y = (eRest ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩⟩).1 :=
          dite_eq_right_of_eq_false (eq_false hnot)
        rw [this] at hylt; omega
      have hxy_ne : x ≠ y := fun h => hne (h ▸ rfl)
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hxT hyT
      rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
      · exact absurd rfl hxy_ne
      · exact huv
      · exact hua
      · exact huv.symm
      · exact absurd rfl hxy_ne
      · exact hvb
      · exact hua.symm
      · exact hvb.symm
      · exact absurd rfl hxy_ne
    have hpos : 0 < spanSubCount (paddedK3 n) G := by
      rw [spanSubCount_eq_card_filter _ G _ (fun _ => Iff.rfl)]
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSG,
        ⟨(mapSimpleGraphIso f.symm (paddedK3 n)).symm⟩⟩⟩
    omega
  · let P4 : Finset V := {a, u, v, b}
    have hP4_card : P4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbv_ne.symm]
      · simp [huv_ne, hb_ne.symm]
      · simp [hau_ne, ha_ne, hab]
    let eFin4 : Fin 4 ≃ ↥P4 :=
      Equiv.ofBijective (fun k : Fin 4 =>
        match k with
        | ⟨0, _⟩ => ⟨a, by simp [P4]⟩
        | ⟨1, _⟩ => ⟨u, by simp [P4]⟩
        | ⟨2, _⟩ => ⟨v, by simp [P4]⟩
        | ⟨3, _⟩ => ⟨b, by simp [P4]⟩)
        ⟨fun i j hij => by
          fin_cases i <;> fin_cases j <;>
            simp_all [huv_ne.symm, hau_ne.symm, ha_ne.symm, hbv_ne.symm, hb_ne.symm, Ne.symm hab],
         fun ⟨x, hx⟩ => by
          simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · exact ⟨⟨3, by omega⟩, rfl⟩⟩
    let restV : Finset V := Finset.univ \ P4
    let restN : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 4 ≤ i.1)
    have hrest_card : Fintype.card ↥restV = Fintype.card ↥restN := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hP4_card]
      have hN4 : (Finset.univ.filter (fun i : Fin n => i.1 < 4)).card = 4 := by
        have hEq : Finset.univ.filter (fun i : Fin n => i.1 < 4) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Fin.ext_iff]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.1 < 4)
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i.1 < 4) = restN := by
        ext i; simp [restN]
      rw [hcompl, hN4, Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    let eRest : ↥restV ≃ ↥restN := Fintype.equivOfCardEq hrest_card
    let f : V ≃ Fin n :=
      { toFun := fun x =>
          if hx : x ∈ P4 then ⟨(eFin4.symm ⟨x, hx⟩).1, by omega⟩
          else (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
        invFun := fun i =>
          if hi : i.1 < 4 then (eFin4 ⟨i.1, hi⟩).1
          else (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ P4
          · have hlt : (eFin4.symm ⟨x, hx⟩).1 < 4 := (eFin4.symm ⟨x, hx⟩).2
            dsimp only; rw [dite_eq_left hx, dite_eq_left hlt]
            change (eFin4 (eFin4.symm ⟨x, hx⟩)).1 = x; simp
          · have hge : ¬ ((eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1.1 < 4) := by
              have hm := (Finset.mem_filter.mp (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
              omega
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hge)]
            have hEq : (⟨(eRest ⟨x, _⟩).1, _⟩ : ↥restN) = eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ :=
              Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
        right_inv := fun i => by
          by_cases hi : i.1 < 4
          · have hmem : (eFin4 ⟨i.1, hi⟩).1 ∈ P4 := (eFin4 ⟨i.1, hi⟩).2
            dsimp only; rw [dite_eq_left hi, dite_eq_left hmem]
            apply Fin.ext; dsimp only
            have hEq : (⟨(eFin4 ⟨i.1, hi⟩).1, hmem⟩ : ↥P4) = eFin4 ⟨i.1, hi⟩ := Subtype.ext rfl
            rw [hEq, Equiv.symm_apply_apply]
          · have hnot : (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).1 ∉ P4 :=
              (Finset.mem_sdiff.mp (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).2).2
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hnot)]
            have hEq : (⟨(eRest.symm ⟨i, _⟩).1, _⟩ : ↥restV) =
                eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩ := Subtype.ext rfl
            rw [hEq, Equiv.apply_symm_apply] }
    let S : SimpleGraph V := mapSimpleGraph f.symm (paddedP4 n)
    have hSG : S ≤ G := by
      intro x y hxy
      change ((f x).1 + 1 = (f y).1 ∧ (f y).1 ≤ 3) ∨ ((f y).1 + 1 = (f x).1 ∧ (f x).1 ≤ 3) at hxy
      have hfx : f.symm (f x) = x := f.symm_apply_apply x
      have hfy : f.symm (f y) = y := f.symm_apply_apply y
      have hstep : ∀ i j : Fin n, i.1 + 1 = j.1 → j.1 ≤ 3 → G.Adj (f.symm i) (f.symm j) := by
        intro i j hij hj3
        have hi4 : i.1 < 4 := by omega
        have hj4 : j.1 < 4 := by omega
        have hfi : f.symm i = (eFin4 ⟨i.1, hi4⟩).1 := dite_eq_left hi4
        have hfj : f.symm j = (eFin4 ⟨j.1, hj4⟩).1 := dite_eq_left hj4
        rw [hfi, hfj]
        have hic : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases hic with h0 | h1 | h2
        · have hj1 : j.1 = 1 := by omega
          have h1' : (⟨i.1, hi4⟩ : Fin 4) = ⟨0, by omega⟩ := Fin.ext h0
          have h2' : (⟨j.1, hj4⟩ : Fin 4) = ⟨1, by omega⟩ := Fin.ext hj1
          rw [h1', h2']; exact hua.symm
        · have hj2 : j.1 = 2 := by omega
          have h1' : (⟨i.1, hi4⟩ : Fin 4) = ⟨1, by omega⟩ := Fin.ext h1
          have h2' : (⟨j.1, hj4⟩ : Fin 4) = ⟨2, by omega⟩ := Fin.ext hj2
          rw [h1', h2']; exact huv
        · have hj3' : j.1 = 3 := by omega
          have h1' : (⟨i.1, hi4⟩ : Fin 4) = ⟨2, by omega⟩ := Fin.ext h2
          have h2' : (⟨j.1, hj4⟩ : Fin 4) = ⟨3, by omega⟩ := Fin.ext hj3'
          rw [h1', h2']; exact hvb
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hfx, ← hfy]; exact hstep (f x) (f y) h1 h2
      · rw [← hfx, ← hfy]; exact (hstep (f y) (f x) h1 h2).symm
    have hpos : 0 < spanSubCount (paddedP4 n) G := by
      rw [spanSubCount_eq_card_filter _ G _ (fun _ => Iff.rfl)]
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSG,
        ⟨(mapSimpleGraphIso f.symm (paddedP4 n)).symm⟩⟩⟩
    omega

/-- Star counting theorem: for ANY finite graph `G` on `V` (`n = |V|`) and any `2 ≤ k`
with `k + 1 ≤ n`, `spanSubCount (paddedStar n k) G = ∑ v : V, (G.degree v).choose k`. -/
private theorem spanSubCount_paddedStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card V) :
    spanSubCount (paddedStar (Fintype.card V) k) G =
      ∑ v : V, (G.degree v).choose k := by
  classical
  set n := Fintype.card V
  let starGraph (c : V) (N : Finset V) : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ((x = c ∧ y ∈ N) ∨ (y = c ∧ x ∈ N))
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hPS_deg0 : (paddedStar n k).degree ⟨0, by omega⟩ = k := by
    have hEq : (paddedStar n k).neighborFinset ⟨0, by omega⟩ =
        Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j.1 ≤ k) := by
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp [paddedStar]
    rw [SimpleGraph.degree, hEq]
    have hImg : Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j.1 ≤ k) =
        Finset.univ.image (fun i : Fin k => (⟨i.1 + 1, by omega⟩ : Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.1 - 1, by omega⟩, by dsimp; omega⟩, fun ⟨i, hi⟩ => by omega⟩
    rw [hImg, Finset.card_image_of_injective _ (fun a b h => by
      simp only [Fin.ext_iff] at h; ext; omega), Finset.card_univ, Fintype.card_fin]
  let pairs : Finset (Σ c : V, Finset V) :=
    Finset.univ.sigma (fun c : V => (G.neighborFinset c).powersetCard k)
  have hpairs_card : pairs.card = ∑ v : V, (G.degree v).choose k := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, SimpleGraph.degree]
  rw [← hpairs_card, spanSubCount_eq_card_filter _ G _ (fun _ => Iff.rfl)]
  refine (Finset.card_bij (fun (p : Σ c : V, Finset V) _ => starGraph p.1 p.2) ?_ ?_ ?_).symm
  · rintro ⟨c, N⟩ hp
    have hNsub : N ⊆ G.neighborFinset c := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).1
    have hNcard : N.card = k := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2
    have hcnotN : c ∉ N := fun h => G.loopless.irrefl c ((G.mem_neighborFinset c c).mp (hNsub h))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun x y ⟨_, h⟩ => ?_, ?_⟩
    · rcases h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · exact (G.mem_neighborFinset _ _).mp (hNsub hy)
      · exact ((G.mem_neighborFinset _ _).mp (hNsub hx)).symm
    · let eN : ↥N ≃ Fin k := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hNcard])
      let restV : Finset V := Finset.univ \ (insert c N)
      let restN : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k < i.1)
      have hrest_card : Fintype.card ↥restV = Fintype.card ↥restN := by
        rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Finset.card_insert_of_notMem hcnotN, hNcard]
        have hle : (Finset.univ.filter (fun i : Fin n => i.1 ≤ k)).card = k + 1 := by
          have hEq : Finset.univ.filter (fun i : Fin n => i.1 ≤ k) =
              Finset.univ.image (fun j : Fin (k + 1) => (⟨j.1, by omega⟩ : Fin n)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
            exact ⟨fun h => ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨j, hj⟩ => by omega⟩
          rw [hEq, Finset.card_image_of_injective _ (fun a b h => by
            simp only [Fin.ext_iff] at h; ext; omega), Finset.card_univ, Fintype.card_fin]
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.1 ≤ k)
        have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i.1 ≤ k) = restN := by
          ext i; simp [restN]
        rw [hcompl, hle, Finset.card_univ, Fintype.card_fin] at hsplit
        omega
      let eRest : ↥restV ≃ ↥restN := Fintype.equivOfCardEq hrest_card
      let f : V ≃ Fin n :=
        { toFun := fun x =>
            if hx0 : x = c then ⟨0, by omega⟩
            else if hxN : x ∈ N then ⟨(eN ⟨x, hxN⟩).1 + 1, by omega⟩
            else (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hxN]⟩⟩).1
          invFun := fun i =>
            if hi0 : i.1 = 0 then c
            else if hik : i.1 ≤ k then (eN.symm ⟨i.1 - 1, by omega⟩).1
            else (eRest.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩).1
          left_inv := fun x => by
            by_cases hx0 : x = c
            · subst hx0; simp
            · by_cases hxN : x ∈ N
              · have h1 : ¬ ((eN ⟨x, hxN⟩).1 + 1 = 0) := by omega
                have h2 : (eN ⟨x, hxN⟩).1 + 1 ≤ k := by omega
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_left hxN,
                  dite_eq_right_of_eq_false (eq_false h1), dite_eq_left h2]
                have hfin : (⟨(eN ⟨x, hxN⟩).1 + 1 - 1, by omega⟩ : Fin k) = eN ⟨x, hxN⟩ := by
                  ext; simp
                rw [hfin, Equiv.symm_apply_apply]
              · have hmem : x ∈ restV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hxN]⟩
                have hgt : k < (eRest ⟨x, hmem⟩).1.1 := (Finset.mem_filter.mp (eRest ⟨x, hmem⟩).2).2
                have h1 : ¬ ((eRest ⟨x, hmem⟩).1.1 = 0) := by omega
                have h2 : ¬ ((eRest ⟨x, hmem⟩).1.1 ≤ k) := by omega
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_right_of_eq_false (eq_false hxN),
                  dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
                have hEq : (⟨(eRest ⟨x, hmem⟩).1, _⟩ : ↥restN) = eRest ⟨x, hmem⟩ := Subtype.ext rfl
                rw [hEq, Equiv.symm_apply_apply]
          right_inv := fun i => by
            by_cases hi0 : i.1 = 0
            · dsimp only; rw [dite_eq_left hi0, dite_eq_left rfl]; ext; exact hi0.symm
            · by_cases hik : i.1 ≤ k
              · have hmem : (eN.symm ⟨i.1 - 1, by omega⟩).1 ∈ N := (eN.symm ⟨i.1 - 1, by omega⟩).2
                have hne : (eN.symm ⟨i.1 - 1, by omega⟩).1 ≠ c := fun h => hcnotN (h ▸ hmem)
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false hi0), dite_eq_left hik,
                  dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hmem]
                apply Fin.ext; dsimp only
                have hEq : (⟨(eN.symm ⟨i.1 - 1, by omega⟩).1, hmem⟩ : ↥N) =
                    eN.symm ⟨i.1 - 1, by omega⟩ := Subtype.ext rfl
                rw [hEq, Equiv.apply_symm_apply]
                dsimp only; omega
              · have hmem : i ∈ restN := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
                have hnot : (eRest.symm ⟨i, hmem⟩).1 ∉ insert c N :=
                  (Finset.mem_sdiff.mp (eRest.symm ⟨i, hmem⟩).2).2
                have hne : (eRest.symm ⟨i, hmem⟩).1 ≠ c := fun h => hnot (h ▸ Finset.mem_insert_self c N)
                have hnotN : (eRest.symm ⟨i, hmem⟩).1 ∉ N := fun h => hnot (Finset.mem_insert_of_mem h)
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false hi0), dite_eq_right_of_eq_false (eq_false hik),
                  dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hnotN)]
                have hEq : (⟨(eRest.symm ⟨i, hmem⟩).1, _⟩ : ↥restV) = eRest.symm ⟨i, hmem⟩ :=
                  Subtype.ext rfl
                rw [hEq, Equiv.apply_symm_apply] }
      have hf0 : ∀ x : V, (f x).1 = 0 ↔ x = c := fun x => by
        constructor
        · intro h; by_contra hne
          by_cases hxN : x ∈ N
          · have : f x = ⟨(eN ⟨x, hxN⟩).1 + 1, by omega⟩ := by
              simp only [f, Equiv.coe_fn_mk]
              rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hxN]
            rw [this] at h; simp at h
          · have hmem : x ∈ restV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hne, hxN]⟩
            have hgt : k < (eRest ⟨x, hmem⟩).1.1 := (Finset.mem_filter.mp (eRest ⟨x, hmem⟩).2).2
            have : f x = (eRest ⟨x, hmem⟩).1 := by
              simp only [f, Equiv.coe_fn_mk]
              rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hxN)]
            rw [this] at h; omega
        · rintro rfl; simp [f]
      have hfN : ∀ x : V, (1 ≤ (f x).1 ∧ (f x).1 ≤ k) ↔ x ∈ N := fun x => by
        constructor
        · intro ⟨_, h2⟩
          have hne : x ≠ c := fun h => by have := (hf0 x).mpr h; omega
          by_contra hxN
          have hmem : x ∈ restV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hne, hxN]⟩
          have hgt : k < (eRest ⟨x, hmem⟩).1.1 := (Finset.mem_filter.mp (eRest ⟨x, hmem⟩).2).2
          have : f x = (eRest ⟨x, hmem⟩).1 := by
            simp only [f, Equiv.coe_fn_mk]
            rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hxN)]
          rw [this] at h2; omega
        · intro hxN
          have hne : x ≠ c := fun h => hcnotN (h ▸ hxN)
          have : f x = ⟨(eN ⟨x, hxN⟩).1 + 1, by omega⟩ := by
            simp only [f, Equiv.coe_fn_mk]
            rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_left hxN]
          rw [this]; dsimp only; omega
      refine ⟨{
        toEquiv := f
        map_rel_iff' := by
          intro x y
          change ((f x).1 = 0 ∧ 1 ≤ (f y).1 ∧ (f y).1 ≤ k) ∨
              ((f y).1 = 0 ∧ 1 ≤ (f x).1 ∧ (f x).1 ≤ k) ↔
              x ≠ y ∧ ((x = c ∧ y ∈ N) ∨ (y = c ∧ x ∈ N))
          rw [hf0 x, hf0 y, hfN x, hfN y]
          constructor
          · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
            · exact ⟨fun h => hcnotN (h ▸ hy), Or.inl ⟨rfl, hy⟩⟩
            · exact ⟨fun h => hcnotN (h ▸ hx), Or.inr ⟨rfl, hx⟩⟩
          · exact fun h => h.2 }⟩
  · rintro ⟨c₁, N₁⟩ h1 ⟨c₂, N₂⟩ h2 hEq
    have hN1sub : N₁ ⊆ G.neighborFinset c₁ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1).2).1
    have hN1card : N₁.card = k := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1).2).2
    have hN2sub : N₂ ⊆ G.neighborFinset c₂ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2).2).1
    have hc1not : c₁ ∉ N₁ := fun h => G.loopless.irrefl c₁ ((G.mem_neighborFinset c₁ c₁).mp (hN1sub h))
    have hc2not : c₂ ∉ N₂ := fun h => G.loopless.irrefl c₂ ((G.mem_neighborFinset c₂ c₂).mp (hN2sub h))
    have hdeg1 : (starGraph c₁ N₁).degree c₁ = k := by
      have hnb : (starGraph c₁ N₁).neighborFinset c₁ = N₁ := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, starGraph]
        exact ⟨fun ⟨hne, h⟩ => h.elim (fun h => h.2) (fun h => absurd h.1.symm hne),
          fun hx => ⟨fun h => hc1not (h ▸ hx), Or.inl ⟨trivial, hx⟩⟩⟩
      rw [SimpleGraph.degree, hnb, hN1card]
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      have hsub : (starGraph c₂ N₂).neighborFinset c₁ ⊆ {c₂} := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        simp only [Finset.mem_singleton]
        rcases hy.2 with ⟨h1', -⟩ | ⟨rfl, -⟩
        · exact absurd h1' hne
        · rfl
      have hle : (starGraph c₂ N₂).degree c₁ ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      have hnb_eq : (starGraph c₁ N₁).neighborFinset c₁ = (starGraph c₂ N₂).neighborFinset c₁ := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset]
        exact Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj hEq) c₁) y)
      have hdeg_eq : (starGraph c₁ N₁).degree c₁ = (starGraph c₂ N₂).degree c₁ := by
        rw [SimpleGraph.degree, SimpleGraph.degree, hnb_eq]
      omega
    subst hc_eq
    have hN_eq : N₁ = N₂ := by
      ext x
      have hAdj := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) c₁) x
      simp only [starGraph, eq_iff_iff] at hAdj
      constructor
      · intro hx
        have hne : c₁ ≠ x := fun h => hc1not (h ▸ hx)
        have h2' := hAdj.mp ⟨hne, Or.inl ⟨trivial, hx⟩⟩
        exact h2'.2.elim (fun h => h.2) (fun h => absurd h.1.symm hne)
      · intro hx
        have hne : c₁ ≠ x := fun h => hc2not (h ▸ hx)
        have h1' := hAdj.mpr ⟨hne, Or.inl ⟨trivial, hx⟩⟩
        exact h1'.2.elim (fun h => h.2) (fun h => absurd h.1.symm hne)
    subst hN_eq
    rfl
  · intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hSG, ⟨ψ⟩⟩
    let c : V := ψ.symm ⟨0, by omega⟩
    let N : Finset V := S.neighborFinset c
    have hNsub : N ⊆ G.neighborFinset c := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hSG hx
    have hNcard : N.card = k := by
      change S.degree c = k
      rw [iso_degree_eq ψ c]
      simpa [c] using hPS_deg0
    refine ⟨⟨c, N⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ c, Finset.mem_powersetCard.mpr ⟨hNsub, hNcard⟩⟩, ?_⟩
    ext x y
    simp only [starGraph, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
      · exact hy
      · exact hx.symm
    · intro hxy
      refine ⟨hxy.ne, ?_⟩
      have hPS : (paddedStar n k).Adj (ψ x) (ψ y) := ψ.map_rel_iff.mpr hxy
      rcases hPS with ⟨hx0, -⟩ | ⟨hy0, -⟩
      · left
        have hxc : x = c := ψ.injective (by simp [c, Fin.ext_iff, hx0])
        exact ⟨hxc, hxc ▸ hxy⟩
      · right
        have hyc : y = c := ψ.injective (by simp [c, Fin.ext_iff, hy0])
        exact ⟨hyc, hyc ▸ hxy.symm⟩

/-- Elementary sum-of-choose-2 bound: if `∑_{v ∈ S} a v ≤ m` and `∀ v ∈ S, a v < m`, then
`∑_{v ∈ S} (a v).choose 2 < m.choose 2` (for `2 ≤ m`). -/
private theorem sum_choose_two_lt_of_lt {V : Type*} (S : Finset V) (a : V → ℕ) {m : ℕ}
    (hm : 2 ≤ m) (hsum : ∑ v ∈ S, a v ≤ m) (hlt : ∀ v ∈ S, a v < m) :
    ∑ v ∈ S, (a v).choose 2 < m.choose 2 := by
  have h2 : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := fun x => by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
  have hle : ∑ v ∈ S, a v * (a v - 1) ≤ (m - 2) * ∑ v ∈ S, a v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hltv := hlt v hv
    have hsub : a v - 1 ≤ m - 2 := by omega
    calc a v * (a v - 1) ≤ a v * (m - 2) := Nat.mul_le_mul_left (a v) hsub
      _ = (m - 2) * a v := mul_comm _ _
  have hbound : 2 * ∑ v ∈ S, (a v).choose 2 ≤ (m - 2) * m := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => h2 (a v)]
    exact le_trans hle (Nat.mul_le_mul_left (m - 2) hsum)
  have hstrict : (m - 2) * m < m * (m - 1) := by
    rw [mul_comm (m - 2) m]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hm2 := h2 m
  omega

/-- **Greenwell's Lemma on Isolated Vertices**: if `G` has no isolated vertices, `4 ≤ |E(G)|`,
and `HasSameEdgeDeck G H`, then `H` also has no isolated vertices. -/
theorem greenwell_noIsolated_of_edgeDeck {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hdeck : HasSameEdgeDeck G H) : NoIsolatedVertices H := by
  classical
  by_contra hH_hasIso
  unfold NoIsolatedVertices at hH_hasIso
  push Not at hH_hasIso
  rcases hH_hasIso with ⟨w₀, hw₀⟩
  rcases hdeck with ⟨β, hβ⟩
  have hdeck' : HasSameEdgeDeck G H := ⟨β, hβ⟩
  have hEeq : G.edgeFinset.card = H.edgeFinset.card := by
    have := Fintype.card_congr β
    rw [Fintype.card_coe, Fintype.card_coe] at this
    exact this
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
  have hVcard : Fintype.card V = Fintype.card W :=
    Fintype.card_congr (hβ ⟨e₀, he₀⟩).some.toEquiv
  set n := Fintype.card V
  set m := G.edgeFinset.card
  -- Step 1: Every `H - e` has an isolated vertex (`w₀`), forcing `G` to be a star forest.
  have hG_SF : IsStarForest G := by
    intro u v huv
    let e : G.edgeFinset := ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩
    obtain ⟨φ⟩ := hβ e
    have hw0_iso : ∀ y : W, ¬ (H.deleteEdges {(β e).1}).Adj w₀ y := fun y h => hw₀ y h.1
    let v₀ : V := φ.symm w₀
    have hv0_iso : ∀ x : V, ¬ (G.deleteEdges {e.1}).Adj v₀ x := fun x hx =>
      hw0_iso (φ x) (by
        have h1 : (H.deleteEdges {(β e).1}).Adj (φ v₀) (φ x) := φ.map_rel_iff.mpr hx
        simpa [v₀] using h1)
    obtain ⟨u₀, hu₀⟩ := hG_noIso v₀
    have he_eq : s(v₀, u₀) = s(u, v) := by
      by_contra hne
      exact hv0_iso u₀ (SimpleGraph.deleteEdges_adj.mpr ⟨hu₀, hne⟩)
    have hv0_deg1 : G.degree v₀ = 1 := by
      have hnb : G.neighborFinset v₀ = {u₀} := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hx
          have hse : s(v₀, x) = s(u, v) := by
            by_contra hne; exact hv0_iso x (SimpleGraph.deleteEdges_adj.mpr ⟨hx, hne⟩)
          have h1 : s(v₀, x) = s(v₀, u₀) := hse.trans he_eq.symm
          rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hx.ne.symm
        · rintro rfl; exact hu₀
      rw [SimpleGraph.degree, hnb, Finset.card_singleton]
    rcases Sym2.eq_iff.mp he_eq with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl (hv ▸ hv0_deg1)
    · exact Or.inr (hv ▸ hv0_deg1)
  -- Step 2: `m + 1 ≤ n` (hence `4 ≤ n`).
  have hm_lt_n : m + 1 ≤ n := by
    have h1 := starForest_sum_deg_ge2_le G hG_SF
    have h2 := degree_balance_identity G
    have hc0 : (Finset.univ.filter (fun v : V => G.degree v = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ h0
      obtain ⟨u, huv⟩ := hG_noIso v
      have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩
      omega
    by_cases hct : (Finset.univ.filter (fun v : V => 2 ≤ G.degree v)).card = 0
    · have hempty : Finset.univ.filter (fun v : V => 2 ≤ G.degree v) = ∅ :=
        Finset.card_eq_zero.mp hct
      rw [hc0, hempty, Finset.sum_empty] at h2
      omega
    · have hsum_sub : ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), (G.degree v - 1) +
          (Finset.univ.filter (fun v : V => 2 ≤ G.degree v)).card =
          ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), G.degree v := by
        have hcard_sum : (Finset.univ.filter (fun v : V => 2 ≤ G.degree v)).card =
            ∑ _v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), 1 := by simp
        rw [hcard_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hdv := (Finset.mem_filter.mp hv).2
        omega
      omega
  have hn4 : 4 ≤ n := by omega
  have hnW4 : 4 ≤ Fintype.card W := by omega
  -- Step 3: By Kelly's Lemma (`3 < 4 ≤ m`), `H` is also a star forest.
  have hG_noK3P4 := starForest_no_K3_P4 hG_SF hn4
  have hH_noK3 : spanSubCount (paddedK3 (Fintype.card W)) H = 0 := by
    rw [← hVcard, ← spanSubCount_eq_of_edgeDeck (paddedK3 n) hdeck'
      (by rw [paddedK3_edgeCard (by omega)]; omega)]
    exact hG_noK3P4.1
  have hH_noP4 : spanSubCount (paddedP4 (Fintype.card W)) H = 0 := by
    rw [← hVcard, ← spanSubCount_eq_of_edgeDeck (paddedP4 n) hdeck'
      (by rw [paddedP4_edgeCard (by omega)]; omega)]
    exact hG_noK3P4.2
  have hH_SF : IsStarForest H := isStarForest_of_no_K3_P4 hnW4 hH_noK3 hH_noP4
  -- Step 4: Match star counts for `2 ≤ k < m`, deduce equal degree counts `c_d(G) = c_d(H)` for
  -- all `2 ≤ d ≤ m`, then deduce `c_0(G) = c_0(H)` via the universal degree balance identity!
  have hStarEq : ∀ k : ℕ, 2 ≤ k → k < m →
      ∑ v : V, (G.degree v).choose k = ∑ w : W, (H.degree w).choose k := by
    intro k hk2 hkm
    have hkn : k + 1 ≤ n := by omega
    have h1 := spanSubCount_paddedStar G hk2 hkn
    have h2 := spanSubCount_paddedStar H hk2 (by omega)
    have h3 := spanSubCount_eq_of_edgeDeck (paddedStar n k) hdeck'
      (by rw [paddedStar_edgeCard hkn]; exact hkm)
    rw [← hVcard] at h2
    rw [← h1, h3, h2]
  let cG (d : ℕ) : ℕ := (Finset.univ.filter (fun v : V => G.degree v = d)).card
  let cH (d : ℕ) : ℕ := (Finset.univ.filter (fun w : W => H.degree w = d)).card
  have hG_sum_le : ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), G.degree v ≤ m :=
    starForest_sum_deg_ge2_le G hG_SF
  have hH_sum_le : ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), H.degree w ≤ m := by
    rw [hEeq]; exact starForest_sum_deg_ge2_le H hH_SF
  have hG_deg_le : ∀ v : V, G.degree v ≤ m := fun v => by
    by_cases h2 : 2 ≤ G.degree v
    · exact le_trans (Finset.single_le_sum (f := fun x : V => G.degree x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)) hG_sum_le
    · omega
  have hH_deg_le : ∀ w : W, H.degree w ≤ m := fun w => by
    by_cases h2 : 2 ≤ H.degree w
    · exact le_trans (Finset.single_le_sum (f := fun x : W => H.degree x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩)) hH_sum_le
    · omega
  have hGroupG : ∀ f : ℕ → ℕ, f 0 = 0 → f 1 = 0 →
      ∑ v : V, f (G.degree v) = ∑ d ∈ Finset.Icc 2 m, cG d * f d := by
    intro f hf0 hf1
    have h1 : ∑ v : V, f (G.degree v) =
        ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), f (G.degree v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have : G.degree v = 0 ∨ G.degree v = 1 := by omega
      rcases this with h | h <;> simp [h, hf0, hf1]
    rw [h1]
    have h2 : ∑ d ∈ Finset.Icc 2 m, cG d * f d =
        ∑ d ∈ Finset.Icc 2 m, ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = d), f (G.degree v) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
        Finset.sum_const, smul_eq_mul]
    rw [h2, ← Finset.sum_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h2 => ⟨G.degree v, ⟨h2, hG_deg_le v⟩, rfl⟩, fun ⟨d, ⟨hd2, _⟩, hEq⟩ => hEq ▸ hd2⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hGroupH : ∀ f : ℕ → ℕ, f 0 = 0 → f 1 = 0 →
      ∑ w : W, f (H.degree w) = ∑ d ∈ Finset.Icc 2 m, cH d * f d := by
    intro f hf0 hf1
    have h1 : ∑ w : W, f (H.degree w) =
        ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), f (H.degree w) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have : H.degree w = 0 ∨ H.degree w = 1 := by omega
      rcases this with h | h <;> simp [h, hf0, hf1]
    rw [h1]
    have h2 : ∑ d ∈ Finset.Icc 2 m, cH d * f d =
        ∑ d ∈ Finset.Icc 2 m, ∑ w ∈ Finset.univ.filter (fun w : W => H.degree w = d), f (H.degree w) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
        Finset.sum_const, smul_eq_mul]
    rw [h2, ← Finset.sum_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h2 => ⟨H.degree w, ⟨h2, hH_deg_le w⟩, rfl⟩, fun ⟨d, ⟨hd2, _⟩, hEq⟩ => hEq ▸ hd2⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hcm_eq : cG m = cH m := by
    have hle1G : cG m ≤ 1 := by
      by_contra hgt
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < cG m)
      have hsub : ({v₁, v₂} : Finset V) ⊆ Finset.univ.filter (fun v : V => 2 ≤ G.degree v) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv₁).2; omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv₂).2; omega⟩
      have hle := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) hG_sum_le
      rw [Finset.sum_pair hne, (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2] at hle
      omega
    have hle1H : cH m ≤ 1 := by
      by_contra hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < cH m)
      have hsub : ({w₁, w₂} : Finset W) ⊆ Finset.univ.filter (fun w : W => 2 ≤ H.degree w) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hw₁).2; omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hw₂).2; omega⟩
      have hle := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) hH_sum_le
      rw [Finset.sum_pair hne, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2] at hle
      omega
    have hG_cm_iff : cG m = 1 ↔ ∑ v : V, (G.degree v).choose 2 = m.choose 2 := by
      have hG_split : ∑ v : V, (G.degree v).choose 2 =
          ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), (G.degree v).choose 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        have : G.degree v = 0 ∨ G.degree v = 1 := by omega
        rcases this with h | h <;> simp [h]
      constructor
      · intro h1
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < cG m)
        have hdv₀ : G.degree v₀ = m := (Finset.mem_filter.mp hv₀).2
        have hmem₀ : v₀ ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩
        have hrest0 : ∀ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), v ≠ v₀ → False := by
          intro v hv hne
          have hsub : ({v₀, v} : Finset V) ⊆ Finset.univ.filter (fun x : V => 2 ≤ G.degree x) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hmem₀; exact hv
          have hle := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) hG_sum_le
          rw [Finset.sum_pair hne.symm, hdv₀] at hle
          have := (Finset.mem_filter.mp hv).2; omega
        rw [hG_split, Finset.sum_eq_single v₀ (fun v hv hne => absurd hne (fun h => hrest0 v hv h))
          (fun h => absurd hmem₀ h), hdv₀]
      · intro hsum_eq
        by_contra hne1
        have hlt : ∀ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), G.degree v < m := by
          intro v _
          have hle := hG_deg_le v
          have hne : G.degree v ≠ m := fun heq => by
            have hpos : 0 < cG m := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩⟩
            omega
          omega
        have hstrict := sum_choose_two_lt_of_lt _ (fun v => G.degree v) (by omega) hG_sum_le hlt
        rw [← hG_split, hsum_eq] at hstrict; omega
    have hH_cm_iff : cH m = 1 ↔ ∑ w : W, (H.degree w).choose 2 = m.choose 2 := by
      have hH_split : ∑ w : W, (H.degree w).choose 2 =
          ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), (H.degree w).choose 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        have : H.degree w = 0 ∨ H.degree w = 1 := by omega
        rcases this with h | h <;> simp [h]
      constructor
      · intro h1
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < cH m)
        have hdw₁ : H.degree w₁ = m := (Finset.mem_filter.mp hw₁).2
        have hmem₁ : w₁ ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, by omega⟩
        have hrest0 : ∀ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), w ≠ w₁ → False := by
          intro w hw hne
          have hsub : ({w₁, w} : Finset W) ⊆ Finset.univ.filter (fun x : W => 2 ≤ H.degree x) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hmem₁; exact hw
          have hle := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) hH_sum_le
          rw [Finset.sum_pair hne.symm, hdw₁] at hle
          have := (Finset.mem_filter.mp hw).2; omega
        rw [hH_split, Finset.sum_eq_single w₁ (fun w hw hne => absurd hne (fun h => hrest0 w hw h))
          (fun h => absurd hmem₁ h), hdw₁]
      · intro hsum_eq
        by_contra hne1
        have hlt : ∀ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), H.degree w < m := by
          intro w _
          have hle := hH_deg_le w
          have hne : H.degree w ≠ m := fun heq => by
            have hpos : 0 < cH m := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩⟩
            omega
          omega
        have hstrict := sum_choose_two_lt_of_lt _ (fun w => H.degree w) (by omega) hH_sum_le hlt
        rw [← hH_split, hsum_eq] at hstrict; omega
    have h2eq := hStarEq 2 (by omega) (by omega)
    by_cases hG1 : cG m = 1
    · have hH1 : cH m = 1 := hH_cm_iff.mpr (h2eq ▸ hG_cm_iff.mp hG1); omega
    · have hH0 : cH m ≠ 1 := fun h1 => hG1 (hG_cm_iff.mpr (h2eq.symm ▸ hH_cm_iff.mp h1)); omega
  have hcd_eq : ∀ d : ℕ, 2 ≤ d → d ≤ m → cG d = cH d := by
    suffices haux : ∀ t : ℕ, ∀ d : ℕ, 2 ≤ d → d ≤ m → m - d ≤ t → cG d = cH d by
      intro d hd2 hdm; exact haux (m - d) d hd2 hdm le_rfl
    intro t
    induction t with
    | zero =>
      intro d _ hdm h0
      have hEqm : d = m := by omega
      rw [hEqm]
      exact hcm_eq
    | succ t ih =>
      intro d hd2 hdm ht
      by_cases hEqm : d = m
      · rw [hEqm]; exact hcm_eq
      · have hEq := hStarEq d hd2 (by omega)
        rw [hGroupG (fun x => x.choose d) (Nat.choose_eq_zero_of_lt (by omega))
          (Nat.choose_eq_zero_of_lt (by omega)),
          hGroupH (fun x => x.choose d) (Nat.choose_eq_zero_of_lt (by omega))
          (Nat.choose_eq_zero_of_lt (by omega))] at hEq
        have hd_mem : d ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨hd2, hdm⟩
        rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd_mem] at hEq
        rw [Nat.choose_self, mul_one, mul_one] at hEq
        have hRest : ∑ x ∈ (Finset.Icc 2 m).erase d, cG x * x.choose d =
            ∑ x ∈ (Finset.Icc 2 m).erase d, cH x * x.choose d := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxne : x ≠ d := (Finset.mem_erase.mp hx).1
          have hxIcc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)
          by_cases hgt : d < x
          · rw [ih x hxIcc.1 hxIcc.2 (by omega)]
          · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]
        omega
  have hBalG := degree_balance_identity G
  have hBalH := degree_balance_identity H
  have hSumSubEq :
      ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), (G.degree v - 1) =
      ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), (H.degree w - 1) := by
    let f : ℕ → ℕ := fun x => if 2 ≤ x then x - 1 else 0
    have hG1 : ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), (G.degree v - 1) =
        ∑ v : V, f (G.degree v) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => 2 ≤ G.degree v)]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), f (G.degree v) =
          ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v), (G.degree v - 1) :=
        Finset.sum_congr rfl fun v hv => by simp [f, (Finset.mem_filter.mp hv).2]
      have h2 : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ 2 ≤ G.degree v), f (G.degree v) = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [f, (Finset.mem_filter.mp hv).2]
      rw [h1, h2, add_zero]
    have hH1 : ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), (H.degree w - 1) =
        ∑ w : W, f (H.degree w) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : W => 2 ≤ H.degree w)]
      have h1 : ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), f (H.degree w) =
          ∑ w ∈ Finset.univ.filter (fun w : W => 2 ≤ H.degree w), (H.degree w - 1) :=
        Finset.sum_congr rfl fun w hw => by simp [f, (Finset.mem_filter.mp hw).2]
      have h2 : ∑ w ∈ Finset.univ.filter (fun w : W => ¬ 2 ≤ H.degree w), f (H.degree w) = 0 :=
        Finset.sum_eq_zero fun w hw => by simp [f, (Finset.mem_filter.mp hw).2]
      rw [h1, h2, add_zero]
    rw [hG1, hH1, hGroupG f (by simp [f]) (by simp [f]), hGroupH f (by simp [f]) (by simp [f])]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdI := Finset.mem_Icc.mp hd
    rw [hcd_eq d hdI.1 hdI.2]
  have hc0G : (Finset.univ.filter (fun v : V => G.degree v = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ h0
    obtain ⟨u, huv⟩ := hG_noIso v
    have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩
    omega
  have hc0H_pos : 0 < (Finset.univ.filter (fun w : W => H.degree w = 0)).card := by
    refine Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ?_⟩⟩
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    exact hw₀ y ((H.mem_neighborFinset w₀ y).mp hy)
  omega

/-- **Full Unconditional Greenwell's Theorem (1971)** (proved without Conjecture 7):
For any finite simple graph `G` with `|E(G)| ≥ 4` and no isolated vertices, every graph `H`
with the same edge-deleted deck also has no isolated vertices and has the same vertex-deleted deck. -/
theorem greenwell_1971_vertexDeck_of_edgeDeck {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG_noIso : NoIsolatedVertices G) (hE4 : 4 ≤ G.edgeFinset.card)
    (hdeck : HasSameEdgeDeck G H) :
    NoIsolatedVertices H ∧ HasSameVertexDeck G H := by
  have hH_noIso := greenwell_noIsolated_of_edgeDeck hG_noIso hE4 hdeck
  exact ⟨hH_noIso, greenwell_vertexDeck_of_noIsolated hG_noIso hH_noIso (by omega) hdeck⟩

end MatroidReconst
