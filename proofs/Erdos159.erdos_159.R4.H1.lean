import OMAReductions.R_Erdos159_erdos_159_R4
import Mathlib

/-!
# Proof of Erdos159.erdos_159.R4.H1

Proves both components of `Erdos159.erdos_159.R4.H1`:
1. **Complement-clique Ramsey bridge**: If every `C₄`-free graph `G` on `Fin m` has an
   `n`-element independent set `I`, then `I` induces a copy of `completeGraph (Fin n)`
   in `Gᶜ`, yielding `graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ m`.
2. **Reiman's cherry-counting inequality**: In any `C₄`-free graph `G` on `Fin m`, the
   families `(G.neighborFinset v).powersetCard 2` (for `v : Fin m`) are pairwise disjoint
   subsets of `(Finset.univ : Finset (Fin m)).powersetCard 2` — if two distinct vertices
   `v₁ ≠ v₂` shared two distinct common neighbors `u ≠ w`, then `v₁ - u - v₂ - w - v₁`
   gives an explicit copy of `cycleGraph 4` in `G`. Summing cardinalities yields
   `∑ v : Fin m, (G.degree v).choose 2 ≤ m.choose 2`.
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4.H1 := by
  classical
  unfold OMA.R_Erdos159_erdos_159_R4.H1
  constructor
  · -- Part 1: Complement-clique Ramsey bridge.
    intro m n hindep
    apply Nat.sInf_le
    intro G
    by_cases hc4 : (cycleGraph 4).IsContained G
    · exact Or.inl hc4
    · right
      obtain ⟨I, hIc, hIind⟩ := hindep G hc4
      have hcard_eq : Fintype.card (Fin n) = Fintype.card I := by
        simp [Fintype.card_coe, hIc]
      let e : Fin n ≃ I := Fintype.equivOfCardEq hcard_eq
      refine ⟨{
        toHom := {
          toFun := fun i => (e i).val
          map_rel' := by
            intro i j hij
            have hne_ij : i ≠ j := hij
            have hne_val : (e i).val ≠ (e j).val := fun h =>
              hne_ij (e.injective (Subtype.ext h))
            exact ⟨hne_val, hIind (e i).2 (e j).2 hne_val⟩
        }
        injective' := fun i j h => e.injective (Subtype.ext h)
      }⟩
  · -- Part 2: Reiman's cherry-counting inequality for `C₄`-free graphs.
    intro m G hfree
    let cherries : Fin m → Finset (Finset (Fin m)) := fun v => (G.neighborFinset v).powersetCard 2
    have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint cherries := by
      intro v₁ _ v₂ _ hvne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      obtain ⟨hP1sub, hP1c⟩ := Finset.mem_powersetCard.mp hP1
      obtain ⟨hP2sub, _⟩ := Finset.mem_powersetCard.mp hP2
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hP1c
      have hv1u : G.Adj v₁ u := (G.mem_neighborFinset v₁ u).mp (hP1sub (Finset.mem_insert_self u {w}))
      have hv1w : G.Adj v₁ w := (G.mem_neighborFinset v₁ w).mp (hP1sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      have hv2u : G.Adj v₂ u := (G.mem_neighborFinset v₂ u).mp (hP2sub (Finset.mem_insert_self u {w}))
      have hv2w : G.Adj v₂ w := (G.mem_neighborFinset v₂ w).mp (hP2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      let f : Fin 4 → Fin m := fun i =>
        match i.val with
        | 0 => v₁
        | 1 => u
        | 2 => v₂
        | _ => w
      have hfinj : Function.Injective f := by
        intro a b hab
        have hv1u' : v₁ ≠ u := G.ne_of_adj hv1u
        have hv1w' : v₁ ≠ w := G.ne_of_adj hv1w
        have hv2u' : v₂ ≠ u := G.ne_of_adj hv2u
        have hv2w' : v₂ ≠ w := G.ne_of_adj hv2w
        fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
        all_goals first
          | rfl
          | exact absurd hab hv1u'
          | exact absurd hab hvne
          | exact absurd hab hv1w'
          | exact absurd hab.symm hv1u'
          | exact absurd hab.symm hv2u'
          | exact absurd hab huw
          | exact absurd hab.symm hvne
          | exact absurd hab hv2u'
          | exact absurd hab hv2w'
          | exact absurd hab.symm hv1w'
          | exact absurd hab.symm huw
          | exact absurd hab.symm hv2w'
      apply hfree
      refine ⟨{
        toHom := {
          toFun := f
          map_rel' := by
            intro a b hab
            fin_cases a <;> fin_cases b
            all_goals first
              | exact absurd hab (by decide)
              | exact hv1u
              | exact hv1w
              | exact hv1u.symm
              | exact hv2u.symm
              | exact hv2u
              | exact hv2w
              | exact hv1w.symm
              | exact hv2w.symm
        }
        injective' := hfinj
      }⟩
    have hsub : (Finset.univ : Finset (Fin m)).biUnion cherries ⊆
        (Finset.univ : Finset (Fin m)).powersetCard 2 := by
      intro P hP
      obtain ⟨v, _, hPv⟩ := Finset.mem_biUnion.mp hP
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hPv).2⟩
    calc ∑ v : Fin m, (G.degree v).choose 2
        = ∑ v : Fin m, (cherries v).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [cherries, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
      _ = ((Finset.univ : Finset (Fin m)).biUnion cherries).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset (Fin m)).powersetCard 2).card := Finset.card_le_card hsub
      _ = m.choose 2 := by simp [Finset.card_powersetCard, Fintype.card_fin]
