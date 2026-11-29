import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! # Finite decomposition at an even prefix -/

-- Credit: @carterleffen

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro P T hT u _ hu he
  dsimp only
  rw [Finset.sum_div]
  let S := (P.filter (· < u.min' hu)).powerset.filter fun s => u ∪ s ∈ T
  let F := T.filter fun d => u⊆d ∧ ∀ p∈u, ∀ q∈d\u, q < p
  have hdj (s : Finset ℕ) (hs : s∈S) : Disjoint u s := by
    apply Finset.disjoint_left.mpr
    intro p hpu hps
    have h := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hps)
    exact (not_lt_of_ge (u.min'_le p hpu)) h.2
  apply Finset.sum_bij' (fun d _ => d\u) (fun s _ => u∪s)
  · intro d hd
    change d ∈ F at hd
    obtain ⟨ht,hsub,hlt⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (hT ht) (Finset.mem_sdiff.mp hq).1,
        hlt _ (u.min'_mem hu) q hq⟩
    · simpa only [Finset.union_sdiff_of_subset hsub] using ht
  · intro s hs
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hs).2,Finset.subset_union_left,?_⟩
    intro p hp q hq
    rw [Finset.union_sdiff_cancel_left (hdj s hs)] at hq
    exact lt_of_lt_of_le (Finset.mem_filter.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hq)).2 (u.min'_le p hp)
  · intro d hd
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hd).2.1
  · intro s hs
    exact Finset.union_sdiff_cancel_left (hdj s hs)
  · intro d hd
    have hsub := (Finset.mem_filter.mp hd).2.1
    have hdj' : Disjoint u (d\u) := Finset.disjoint_sdiff
    have key := Finset.union_sdiff_of_subset hsub
    have hc := Finset.card_union_of_disjoint hdj'
    have hv := Finset.prod_union (f:=fun p : ℕ => (p:ℝ)) hdj'
    rw [key] at hc hv
    rw [hc, hv, pow_add, he.neg_one_pow, one_mul]
    ring
