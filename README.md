# Matroid Reconstruction Fails: Explicit Non-Isomorphic Matroids with Identical Deletion and Contraction Decks

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 6 of 6 proved main results (100%)** and **all 6 of 6 abstract claims (100%)** of the companion Draft 2 preprint (`187` compared theorems in `Challenge.lean` / `Solution.lean`; `221` axiom-audited declarations covering `202/202` public theorems in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/matroid-reconstruction-fails
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

> **Metric transparency note:** Of the `187` entries in `comparator.json`, **170** are substantive compared mathematical theorems and **17** are structure/definition-field proof obligations required by `Challenge.lean` definitions (e.g., symmetry, looplessness, or equivalence inverse fields).

## Highlights

- **Refutation of Oxley Problem 15.4.3 (`oxley_15_4_3_refuted`):** Explicit non-isomorphic rank-4 sparse paving matroids $M_1, N$ on $8$ elements ($63$ bases, $7$ non-bases) satisfying $M_1 \setminus \{e\} \cong N \setminus \{e\}$ and $M_1 / \{e\} \cong N / \{e\}$ for every $e \in \operatorname{Fin} 8$.
- **Sparse paving foundations (`IsSparsePaving.exchangeProperty`, `IsSparsePaving.iso_preserves_hasOnePtFourCycle`):** General basis exchange for sparse paving families over arbitrary finite ground sets and the $1$-point $4$-cycle isomorphism invariant separating $M_1$ (no $4$-cycle) from $M_2$ (contains a $4$-cycle).
- **Geometric representability contrast (`paper_prop1_representability`):** $M_1$ is representable over $\mathbb{Q}$ and every characteristic-$0$ field via $8$ explicit integer points in $\mathbb{Z}^3$ lying on $7$ affine planes ($\det_4 = 0$ across all $70$ quadruples precisely on $\mathcal{H}_1$), whereas $M_2$ is non-representable over every field of any characteristic.
- **Structural bounds, truncation, Greenwell (1971), and ERC (`paper_prop2_rank2_trunc_erc`):** Minor-reconstructibility on $n \ge 2$ elements for rank $\le 2$, corank $\le 2$, or matroids with a loop or coloop; truncation invariance of aligned minor decks (rank $\ge 2$, $n \ge 2$); a self-contained proof of Greenwell's 1971 theorem; and the unconditional reduction showing rank-$3$ minor-reconstructibility implies Harary's Edge Reconstruction Conjecture for finite simple graphs without isolated vertices and with $\ge 4$ edges (plus combined vertex+edge reconstructibility for $\ge 2$ edges).
- **Exact minimality $n = 8$ and three $n = 8$ failing pairs (`paper_prop3_min_size_and_n8_pairs`, `all_matroids_le_7_minor_reconstructible`, `oxley_15_4_3_min_ground_size_eq_8`):** All-rank minor-reconstructibility for every finite matroid on $2 \le n \le 7$ elements, certifying $n = 8$ as the exact minimum counterexample size ($n \ge 2$), together with all three rank-$4$ pairs $(M_1, M_2)$, point-transitive $(A, B)$, and $(C, D)$ ($6$ pairwise non-isomorphic matroids, $|\operatorname{Aut}| = 1, 4, 32, 8, 3, 3$, uniform $U_{3,8}$ truncations, and duality involution).

## Verification

```sh
lake build Challenge Solution
```

Secondary Proposition 8 (large-scale exhaustive uniqueness counts on $n = 8 \dots 12$) remains externally certified outside Lean, and Conjecture 7 (rank-$3$ minor-reconstructibility) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **D. L. Greenwell**, *"Reconstructing graphs"* ([doi:10.2307/2037710](https://doi.org/10.2307/2037710)) — Self-contained pure-kernel Lean 4 proof in MatroidReconst/MaxLeanGreenwell.lean (greenwell_1971_vertexDeck_of_edgeDeck) showing that for finite simple graphs with no isolated vertices and at least 4 edges, the edge-deleted deck determines both absence of isolated vertices and the vertex-deleted deck. Historical reference: D. L. Greenwell (1971), Proc. Amer. Math. Soc. 30, 431-433 (DOI 10.2307/2037710; Zbl 0205.28502).
- **James Oxley**, *"Matroid Theory (2nd edition)"* ([doi:10.1093/acprof:oso/9780198566946.001.0001](https://doi.org/10.1093/acprof:oso/9780198566946.001.0001)) — Source of Problem 15.4.3 (p. 592) and March 2020 errata refining the problem to matroids on at least two elements.
- **Thomas Brylawski**, *"Appendix of matroid cryptomorphisms"* ([doi:10.1017/CBO9780511629563.010](https://doi.org/10.1017/CBO9780511629563.010)) — Historical attribution cited in Oxley Problem 15.4.3 for raising the minor-reconstruction question (Brylawski 1986).
- **William P. Miller**, *"On the reconstruction of matroids"* ([doi:10.1016/0012-365X(95](https://doi.org/10.1016/0012-365X(95)) — Historical statement of the Minor Reconstruction Conjecture (M3) (Miller 1997).
