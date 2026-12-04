import OMAStatements.S_arxiv_2508_10470
import Mathlib

/-!
Each internal distance dominates the plain distance, which gives the lower bound. For the upper bound,
p restricted to each subinterval [t i, t (i+1)] is an admissible path, so the internal distance is at most
the variation there; these variations add up to the variation on [t 0, t m], at most that on [a, b].
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_10470.main := by
  intro X _ U p a b hc hm
  unfold OMA.S_arxiv_2508_10470.internalLength
  apply le_antisymm
  · apply iSup_le
    rintro ⟨m, ⟨t, ht_mono, ht_mem⟩⟩
    have step1 : ∀ i, OMA.S_arxiv_2508_10470.internalDist U (p (t i)) (p (t (i + 1))) ≤
        eVariationOn p (Set.Icc (t i) (t (i + 1))) := by
      intro i
      have hsub : Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (ht_mem i).1 (ht_mem (i + 1)).2
      unfold OMA.S_arxiv_2508_10470.internalDist
      exact iInf_le_of_le (t i) <| iInf_le_of_le (t (i + 1)) <| iInf_le_of_le p <|
        iInf_le_of_le ⟨ht_mono (Nat.le_succ i), hc.mono hsub, hm.mono_left hsub, rfl, rfl⟩ le_rfl
    have step2 : ∀ n, ∑ i ∈ Finset.range n, eVariationOn p (Set.Icc (t i) (t (i + 1))) ≤
        eVariationOn p (Set.Icc (t 0) (t n)) := by
      intro n
      induction n with
      | zero =>
        rw [Finset.sum_range_zero]
        exact zero_le
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have e := eVariationOn.Icc_add_Icc p (s := Set.univ) (ht_mono (Nat.zero_le n))
          (ht_mono (Nat.le_succ n)) (Set.mem_univ _)
        rw [Set.univ_inter, Set.univ_inter, Set.univ_inter] at e
        rw [← e]
        exact add_le_add ih le_rfl
    exact (Finset.sum_le_sum fun i _ => step1 i).trans
      ((step2 m).trans (eVariationOn.mono p (Set.Icc_subset_Icc (ht_mem 0).1 (ht_mem m).2)))
  · have hle : ∀ x y, edist x y ≤ OMA.S_arxiv_2508_10470.internalDist U x y := by
      intro x y
      unfold OMA.S_arxiv_2508_10470.internalDist
      refine le_iInf fun a' => le_iInf fun b' => le_iInf fun γ => le_iInf fun hγ => ?_
      obtain ⟨hab, -, -, hx, hy⟩ := hγ
      subst hx hy
      exact eVariationOn.edist_le γ (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    unfold eVariationOn
    refine iSup_mono fun q => Finset.sum_le_sum fun i _ => ?_
    rw [edist_comm]
    exact hle _ _
