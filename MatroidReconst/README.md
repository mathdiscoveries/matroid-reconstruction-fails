# `MatroidReconst`: Formalization of the 8-Element Counterexample to Oxley Problem 15.4.3 (Matroid Minor Reconstruction)

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of an explicit 8-element rank-4 sparse paving matroid counterexample pair `(M₁, N)` on `Fin 8` refuting Oxley *Matroid Theory* Problem 15.4.3 (Brylawski 1986a; Miller 1997 Minor Reconstruction Conjecture), built directly on Mathlib's genuine `Matroid`, `Matroid.delete` (`＼`), `Matroid.contract` (`／`), and `Matroid.mapEquiv`.

## Main Results Formalized

1. **General Sparse Paving Matroid Theorem (`sparsePavingMatroid`)**:
   For any finite ground type `α`, rank `r`, and family `H : Finset (Finset α)` of `r`-subsets whose distinct members satisfy `|h₁ ∩ h₂| + 2 ≤ r` (equivalently `|h₁ ∩ h₂| ≤ r - 2` in `ℤ`, forcing `|H| ≤ 1` when `r < 2`) and which omits at least one `r`-subset (`IsSparsePaving r H`), the family `{B : Finset α | B.card = r ∧ B ∉ H}` satisfies the full matroid basis exchange axiom (`IsSparsePaving.exchangeProperty`) and defines a genuine Mathlib `Matroid α` (`sparsePavingMatroid`) of rank `r` (`sparsePavingMatroid_eRank`) with ground set `Set.univ`.
2. **Bundled Matroid Isomorphisms & Minor Criteria (`MatroidIso` / `≃i`)**:
   Because Mathlib `v4.35.0` does not yet ship bundled matroid isomorphisms (`Mathlib/Combinatorics/Matroid/Map.lean` TODO), `MatroidIso M N` (`M ≃i N`) is defined as a ground-set bijection `M.E ≃ N.E` preserving independence, proved equivalent to Mathlib's `Matroid.mapSetEquiv` (`MatroidIso.mapSetEquiv_eq`, `MatroidIso.ofMapSetEquiv`) and to ground-set bijections preserving bases (`MatroidIso.isBase_iff`, `MatroidIso.ofIsBase`). Single-element deletions `M ＼ {e}` and contractions `M ／ {e}` of sparse paving matroids are characterized cleanly via bases (`sparsePavingMatroid_deleteElem_isBase_coe`, `sparsePavingMatroid_contractElem_isBase_coe`) with general isomorphism criteria (`sparsePaving_deleteElem_iso`, `sparsePaving_contractElem_iso`).
3. **The 8-Element Counterexample Pair `M₁`, `M₂`, and Deck-Aligned Copy `N`**:
   On `Fin 8`, define the two 7-element non-basis families:
   - `H₁ = {0123, 0145, 0246, 1247, 1356, 3467, 2357}`
   - `H₂ = {0123, 0145, 0246, 1247, 1356, 3467, 0357}`
   Both satisfy `IsSparsePaving 4` (`H₁_isSparsePaving`, `H₂_isSparsePaving`), yielding genuine Mathlib `Matroid (Fin 8)` instances `M₁` and `M₂` of rank 4, with ground set `Set.univ`, 63 bases, 7 circuit-hyperplanes, and no loops or coloops. Transporting `M₂` along `sPerm.symm` (where `sPerm` is `0↦5, 1↦1, 2↦0, 3↦4, 4↦3, 5↦7, 6↦6, 7↦2`) gives `N := M₂.mapEquiv sPerm.symm` with `N.E = Set.univ` and `N ≃i M₂`.
4. **Non-Isomorphism (`M₁_not_iso_M₂`, `M₁_not_iso_N`)**:
   Proved via the isomorphism-invariant 1-point intersection 4-cycle predicate `HasOnePtFourCycle` (`IsSparsePaving.iso_preserves_hasOnePtFourCycle`): `H₂` contains the 4-cycle `0246 — 1356 — 1247 — 0357 — 0246` (`hasOnePtFourCycle_H₂`), whereas the 1-point intersection graph of `H₁` is a 7-vertex path and has no 4-cycle (`not_hasOnePtFourCycle_H₁`).
5. **Card-for-Card Minor Deck Agreement (`deck_deletions_iso`, `deck_contractions_iso`)**:
   For every `e : Fin 8`, explicit bijections witness both `(M₁ ＼ {e}) ≃i (N ＼ {e})` and `(M₁ ／ {e}) ≃i (N ／ {e})` (via `(M₁ ＼ {e}) ≃i (M₂ ＼ {sPerm e})` and `(M₁ ／ {e}) ≃i (M₂ ／ {sPerm e})`).
6. **Headline Theorem — Refutation of Oxley Problem 15.4.3 (`oxley_15_4_3_refuted`)**:
   ```lean
   ∃ (M N : Matroid (Fin 8)),
     M.E = Set.univ ∧ N.E = Set.univ ∧
     (∀ e : Fin 8, Nonempty ((M ＼ {e}) ≃i (N ＼ {e})) ∧ Nonempty ((M ／ {e}) ≃i (N ／ {e}))) ∧
     ¬ Nonempty (M ≃i N)
   ```

## File Layout

- `MatroidReconst.lean` — Root library file re-exporting all modules.
- `MatroidReconst/Defs.lean` — `MatroidIso` (`≃i`), equivalence with `Matroid.mapSetEquiv` and basis-preserving bijections, functoriality of `Matroid.mapEquiv` with deletion/duality/contraction, general `IsSparsePaving` / `sparsePavingMatroid` theorem, deletion/contraction basis characterizations and isomorphism criteria, and `HasOnePtFourCycle` invariance.
- `MatroidReconst/Counterexample.lean` — Explicit 7-element families `H₁`, `H₂`, matroids `M₁`, `M₂`, relabeled `N`, structural properties (rank 4, 63 bases, no loops/coloops), non-isomorphism proofs, all 16 explicit minor-card bijections, and `oxley_15_4_3_refuted`.
- `MatroidReconst/Verify.lean` — Kernel axiom audit (`#print axioms`) on `222` explicitly queried declarations (including all `20` compared theorems alongside definitions and constructive witnesses; additional helper definitions and isomorphism witnesses such as `sparsePaving_deleteElem_iso_equiv`, `sparsePaving_contractElem_iso_equiv`, and `MatroidIso.truncate` are checked transitively through the declarations that depend on them rather than queried directly).
- `MatroidReconst/receipt.json` — Fail-closed kernel verification receipt (axioms, sorry and native_decide audit).

## Theorem-to-Lean Mapping

| English statement | Lean declaration | Module |
|---|---|---|
| Bundled matroid isomorphism `M ≃i N` (`toEquiv : M.E ≃ N.E` preserving `Indep`), equivalence relation, equivalence with `Matroid.mapSetEquiv` and basis preservation | `MatroidIso`, `MatroidIso.refl`, `MatroidIso.symm`, `MatroidIso.trans`, `MatroidIso.mapSetEquiv_eq`, `MatroidIso.ofMapSetEquiv`, `MatroidIso.isBase_iff`, `MatroidIso.ofIsBase` | `Defs.lean` |
| `Matroid.mapEquiv` commutes with deletion `＼`, duality `✶`, and contraction `／` | `mapEquiv_delete`, `mapEquiv_dual`, `mapEquiv_contract`, `mapEquiv_deleteElem`, `mapEquiv_contractElem` | `Defs.lean` |
| **Sparse Paving Matroid Theorem**: any sparse paving family `H` of `r`-subsets on finite `α` satisfies basis exchange and yields a genuine `Matroid α` of rank `r` on `Set.univ` | `IsSparsePaving`, `IsSparsePaving.exchangeProperty`, `sparsePavingMatroid`, `sparsePavingMatroid_ground`, `sparsePavingMatroid_isBase_coe`, `sparsePavingMatroid_eRank` | `Defs.lean` |
| Deletion & contraction basis characterizations and permutation-witness isomorphism criteria for sparse paving matroids | `sparsePavingMatroid_deleteElem_isBase_coe`, `sparsePavingMatroid_contractElem_isBase_coe`, `sparsePaving_deleteElem_iso`, `sparsePaving_contractElem_iso` | `Defs.lean` |
| Invariance of 1-point intersection 4-cycles in non-bases under matroid isomorphism | `HasOnePtFourCycle`, `IsSparsePaving.iso_preserves_hasOnePtFourCycle` | `Defs.lean` |
| `H₁`, `H₂` are 7-element rank-4 sparse paving families defining `M₁, M₂ : Matroid (Fin 8)` of rank 4 with 63 bases and no loops or coloops | `H₁_card`, `H₂_card`, `H₁_isSparsePaving`, `H₂_isSparsePaving`, `M₁_ground`, `M₂_ground`, `M₁_eRank`, `M₂_eRank`, `M₁_bases_card`, `M₂_bases_card`, `M₁_no_loops`, `M₂_no_loops`, `M₁_no_coloops`, `M₂_no_coloops` | `Counterexample.lean` |
| Deck-aligning relabeling `N := M₂.mapEquiv sPerm.symm` on `Set.univ` with `N ≃i M₂` and rank 4 | `sPerm`, `N`, `N_ground`, `N_iso_M₂`, `N_eRank` | `Counterexample.lean` |
| `H₂` has a 1-point intersection 4-cycle and `H₁` does not; hence `M₁ ≄i M₂` and `M₁ ≄i N` | `hasOnePtFourCycle_H₂`, `not_hasOnePtFourCycle_H₁`, `M₁_not_iso_M₂`, `M₁_not_iso_N` | `Counterexample.lean` |
| All 16 single-element minor cards agree: `M₁ ＼ {e} ≃i N ＼ {e}` and `M₁ ／ {e} ≃i N ／ {e}` for all `e : Fin 8` | `deck_deletions_iso_M₂`, `deck_contractions_iso_M₂`, `deck_deletions_iso`, `deck_contractions_iso` | `Counterexample.lean` |
| **Refutation of Oxley Problem 15.4.3 / Minor Reconstruction Conjecture** | `MatroidReconst.oxley_15_4_3_refuted` | `Counterexample.lean` |

## Trust Boundary

- **Axioms**: Every theorem and witness in `Solution.lean` and the audited `MatroidReconst` library depends ONLY on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent); `Challenge.lean` holds the 20 intentional Palomar Comparator `sorry` placeholders.
- **Faithful mathematical objects**: `M₁`, `M₂`, and `N` are genuine Mathlib `Matroid (Fin 8)` instances on `Set.univ`, using Mathlib's genuine `Matroid.delete` (`＼`), `Matroid.contract` (`／`), `Matroid.eRank`, `Matroid.IsLoop`, `Matroid.IsColoop`, and `Matroid.mapEquiv`. All finite checks (`H₁`/`H₂` sparse paving axioms, 16 explicit minor-card permutations, and absence of a 1-point 4-cycle in `H₁`) are kernel-verified by `decide` with zero external certificates or unproved hypotheses.
- **Scope note**: The library also proves minor-reconstructibility of every matroid on `2 ≤ n ≤ 7` elements, the three explicit failing pairs on `n = 8`, the representability contrast, the rank/corank `≤ 2`, loop/coloop and truncation results, Greenwell's theorem (1971) unconditionally without Conjecture 7 (for finite simple graphs with no isolated vertices and at least 4 edges, the edge-deleted deck determines absence of isolated vertices and the vertex-deleted deck), and, assuming the open rank-3 Conjecture 7 (`Rank3MinorReconstructible`), both the combined-deck reconstruction result for finite simple graphs with at least 2 edges and Harary's Edge Reconstruction Conjecture for finite simple graphs with no isolated vertices and at least 4 edges (see `Challenge.lean` for the 20 compared statements). The companion paper's Remark 8 (reported external computer censuses: uniqueness of the three aligned-deck failing pairs among all 1,724 matroids on `n = 8` elements, the 170 failing pairs among all 383,172 matroids on `n = 9` elements, and zero failures among rank-3 matroids on `3 ≤ n ≤ 12` elements) and its open rank-3 Conjecture 7 are outside the scope of this library and are not claimed here; on `n = 8` the library proves that the three explicit pairs fail, not that they are the only failing pairs.
