import OMAStatements.S_mo_476276
import Mathlib

/-!
Lower bound: no `l`-set lies in two blocks, so the families of `l`-subsets of the blocks are
pairwise disjoint subfamilies of the `l`-subsets of `[n]`, whence `r · C(k, l) ≤ C(n, l)`.
Upper construction: the `r` disjoint blocks `{(i, t) : t < k}` of `Fin r × Fin k ≃ Fin (r k)`;
an `l`-set with `l > 0` has an element, which determines its block.
-/

open OMA.S_mo_476276

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  refine ⟨fun n B hB hT => ?_, ?_⟩
  · have hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint
        (fun i => (B i).powersetCard l) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun T hTi hTj => hij ?_
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hT T hTi.2 i j hTi.1 hTj.1
    have hsub : (Finset.univ.biUnion fun i => (B i).powersetCard l) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard l := by
      intro T hT'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hT'
      obtain ⟨i, -, hc⟩ := hT'
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
      at this
    simpa [Finset.card_powersetCard, hB] using this
  · refine ⟨fun i => (Finset.univ : Finset (Fin k)).map
      ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩, fun i => by simp, ?_⟩
    intro T hT i j hi hj
    obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.1 (hT ▸ hl)
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hi hx)
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 (hj hx)
    have := finProdFinEquiv.injective (ha.trans hb.symm)
    exact (Prod.ext_iff.1 this).1
