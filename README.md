# A counterexample to matroid minor reconstruction

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/matroid-reconstruction-fails
- **Repository:** https://github.com/mathdiscoveries/matroid-reconstruction-fails
- **License:** Apache-2.0

## The statement

Oxley, *Matroid Theory* (2nd ed., 2011; March 2020 errata), Problem 15.4.3 asks whether every matroid `M` on at least two elements (`n ≥ 2`) is
minor-reconstructible: whether `N ≅ M` whenever `N` is a matroid on `E(M)` with
`N \ e ≅ M \ e` and `N / e ≅ M / e` for every element `e` (the `n ≥ 2` restriction rules out trivial singleton counterexamples). The counterexample starts from two non-isomorphic rank-4 sparse paving matroids `M₁` and `M₂` on `Fin 8` whose non-bases are

- `H₁ = {0123, 0145, 0246, 1247, 1356, 3467, 2357}` and
- `H₂ = {0123, 0145, 0246, 1247, 1356, 3467, 0357}`.

These two matroids do not match at the identical label `e` (for instance `M₁ \ {0}` and `M₂ \ {0}` have different numbers of bases), but they share an aligned minor deck under the permutation `sPerm : 0↦5, 1↦1, 2↦0, 3↦4, 4↦3, 5↦7, 6↦6, 7↦2` (`HasAlignedDeck M₁ M₂ sPerm`, proved in Proposition 6). In the same-label existential theorem `MatroidReconst.oxley_15_4_3_refuted`, the witnesses are `M₁` and the relabeled copy `N = M₂.mapEquiv sPerm.symm`, which satisfy `M₁ \ {e} ≅ N \ {e}` and `M₁ / {e} ≅ N / {e}` at every label `e ∈ Fin 8` while remaining non-isomorphic.

## Scope and Trust Boundary

This package proves 20 compared theorems in `Solution.lean` and the audited `MatroidReconst` library (`zero sorry` outside `Challenge.lean`, `zero native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only; `Challenge.lean` intentionally holds the Palomar Comparator `sorry` placeholders), covering all 6 main
results of the companion paper. The last two graph statements of Proposition 5 are implications
whose premise is the paper's open rank-3 Conjecture 7; Lean takes it as an explicit premise:

- **Theorem 1** (`oxley_15_4_3_refuted`): the counterexample pair, with all 16 deletion and
  contraction cards matched and the two matroids non-isomorphic.
- **Lemmas 2 and 3** (`IsSparsePaving.exchangeProperty`,
  `IsSparsePaving.iso_preserves_hasOnePtFourCycle`): sparse paving basis exchange and the
  one-point 4-cycle isomorphism invariant.
- **Proposition 4** (`paper_prop1_representability`): `M₁` is representable over every field of
  characteristic 0 by 8 explicit integer points; `M₂` is representable over no field.
- **Proposition 5** (`paper_prop2_rank2_trunc_erc`): on at least 2 elements, rank or corank at
  most 2 and loops or coloops force minor-reconstructibility, and truncation preserves aligned
  decks when the rank is at least 2; separately and unconditionally without Conjecture 7,
  Greenwell's theorem (1971) (for finite simple graphs with no isolated vertices and at least
  4 edges, the edge-deleted deck determines absence of isolated vertices and the vertex-deleted
  deck); and, assuming Conjecture 7 (`Rank3MinorReconstructible`), both the combined-deck
  reconstruction result for finite simple graphs with at least 2 edges and Harary's Edge
  Reconstruction Conjecture for finite simple graphs with no isolated vertices and at least
  4 edges.
- **Proposition 6** (`paper_prop3_min_size_and_n8_pairs`): every matroid on 2 to 7 elements is
  minor-reconstructible, and three explicit failing pairs on 8 elements are pairwise
  non-isomorphic with automorphism orders 1, 4, 32, 8, 3 and 3.

Matroids in the main theorems are Mathlib `Matroid` values with full ground set `Set.univ`. Matroid isomorphism (`MatroidIso`) is a bundled bijection of ground sets `M.E ≃ N.E` preserving independence, because Mathlib does not yet ship bundled matroid isomorphisms. The aligned minor-deck predicate `HasAlignedDeck M N s` quantifies over every ambient label `e : α` under a bijection `s : α ≃ β` of ambient types (`M \ {e} ≅ N \ {s e}` and `M / {e} ≅ N / {s e}`); this coincides with the ground-set aligned minor deck on full-ground presentations (`M.E = Set.univ`, `N.E = Set.univ`), while the unrestricted duality conjunct in Proposition 6 states equivalence for arbitrary `M : Matroid α`, `N : Matroid β` under this ambient-label predicate (where deleting an ambient label outside `M.E` leaves `M` unchanged). The companion paper's
Remark 8 (reported external computer censuses: uniqueness of the three aligned-deck failing pairs among all 1,724 matroids on 8 elements, the 170 failing pairs among all 383,172 matroids on 9 elements, and zero failures among rank-3 matroids on 3 to 12 elements)
and its open rank-3 Conjecture 7 are outside this package: on 8 elements the package proves
that the three explicit pairs fail, not that they are the only failing pairs.

## Build and Check

```bash
lake build
```

`Challenge.lean` states the 20 compared theorems (12 substantive theorems and 8 structure/definition-field proof obligations required by `Challenge.lean`: `IsSparsePaving.exchangeProperty`, `H₁_isSparsePaving`, `H₂_isSparsePaving`, `truncate_indepAxioms`, `H_A_isSparsePaving`, `H_B_isSparsePaving`, `H_C_isSparsePaving`, and `H_D_isSparsePaving`), `Solution.lean` re-exports the
`MatroidReconst` library that proves them, and `comparator.json` lists them for the Palomar
Comparator. `MatroidReconst/Sanity.lean` holds hypothesis-satisfiability witnesses and definition tests.

## Prior Work and Antecedents

- **James G. Oxley**, *Matroid Theory*, 2nd ed. (`doi:10.1093/acprof:oso/9780198566946.001.0001`), Problem 15.4.3, p. 592, and March 2020 errata — States Problem 15.4.3: are all matroids minor-reconstructible? The errata restrict it to matroids with at least two elements.
- **Thomas Brylawski**, *"Constructions"*, in *Theory of Matroids* (`doi:10.1017/cbo9780511629563.010`) — Raises the minor reconstruction question recorded by Oxley as Problem 15.4.3 (original text not read in full; only bibliographic record and Oxley's attribution checked).
- **William P. Miller**, *"Techniques in matroid reconstruction"* (`doi:10.1016/0012-365x(95)00227-n`) — States the expected affirmative answer as the Minor Reconstruction Conjecture (original text not read in full; only bibliographic record and abstract checked).
- **D. L. Greenwell**, *"Reconstructing graphs"* (`doi:10.2307/2037710`) — Proves that the edge-deleted deck of a graph with no isolated vertices and at least 4 edges determines absence of isolated vertices and the vertex-deleted deck; proved independently and unconditionally without Conjecture 7 in Lean (`greenwell_1971_vertexDeck_of_edgeDeck`, included as the Greenwell conjunct of `paper_prop2_rank2_trunc_erc`; original text not read in full, only bibliographic record and abstract checked).
- **Paul J. Kelly**, *"A congruence theorem for trees"* (`doi:10.2140/pjm.1957.7.961`, *Pacific J. Math.* 7 (1957), no. 1, 961–968) — Introduces the subgraph double-counting lemma for vertex-deleted decks. `MatroidReconst/MaxLeanGreenwell.lean` adapts Kelly's counting method to edge-deleted decks in `kelly_spanSubCount` (double-counting pairs of a spanning subgraph `S ≤ G` isomorphic to `K` and an unused edge `e ∈ E(G) \ E(S)` to give `(|E(G)| - |E(K)|) * spanSubCount K G = ∑ e ∈ E(G), spanSubCount K (G - e)`) and `kelly_vertexSubCount` (splitting edges incident to vs. avoiding each vertex `v` and applying `kelly_spanSubCount` to `G - v` to give `(|E(G)| - |E(K)|) * vertexSubCount K G = ∑ e ∈ E(G), vertexSubCount K (G - e)`), recovering both spanning and vertex-deleted subgraph counts from the edge-deleted deck whenever `|E(K)| < |E(G)|` in our unconditional proof of the Greenwell conjunct of `paper_prop2_rank2_trunc_erc` (original text not read in full; only bibliographic metadata checked).
- **Frank Harary**, *"On the reconstruction of a graph from a collection of subgraphs"* (1964, `zbmath:0161.43404`) — Poses the Edge Reconstruction Conjecture, which rank-3 minor reconstruction (Conjecture 7) is shown to imply for finite simple graphs with no isolated vertices and at least 4 edges (original text not read in full; only bibliographic record checked).
- Joseph E. Bonin, Joseph P. S. Kung, "The $\mathcal{G}$-invariant and catenary data of a matroid" ([arXiv:1510.00682](https://arxiv.org/abs/1510.00682)).
- Guillermo Pineda-Villavicencio, Benjamin Schröter, "Reconstructibility of matroid polytopes" ([arXiv:2010.10227](https://arxiv.org/abs/2010.10227)).
- Dillon Mayhew, Gordon F. Royle (2008), "Matroids with nine elements" ([arXiv:math/0702316](https://arxiv.org/abs/math/0702316), [doi:10.1016/j.jctb.2007.07.005](https://doi.org/10.1016/j.jctb.2007.07.005)).
- Yoshitake Matsumoto, Sonoko Moriyama, Hiroshi Imai, David Bremner (2012), "Matroid Enumeration for Incidence Geometry" ([doi:10.1007/s00454-011-9388-y](https://doi.org/10.1007/s00454-011-9388-y)).
- Tom Brylawski (1975), "On the nonreconstructibility of combinatorial geometries" (`doi:10.1016/0095-8956(75)90074-x`; original text not read in full, only bibliographic record and abstract checked).
- William P. Miller (2003), "Unique representability and matroid reconstruction" (`doi:10.1016/s0196-8858(02)00500-6`; original text not read in full, only bibliographic record and abstract checked).
- Allan D. Mills (1994), "A Matroid Reconstruction Result" ([doi:10.1017/s0963548300001267](https://doi.org/10.1017/s0963548300001267); original text not read in full, only bibliographic record and abstract checked).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
Independent mechanical Lean checking and automated editorial review are performed through the
Palomar submission pipeline.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
