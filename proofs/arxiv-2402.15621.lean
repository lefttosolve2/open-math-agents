import OMAStatements.S_arxiv_2402_15621
-- Credit: @Oceanswave

/-!
In the difference of two adjacent rows `u, w` of a contracted Steiner distance tensor along
an edge `e`, every cut except `e` cancels pointwise, leaving the signed `k`-th power of the
weight sum on `v`'s side of `e`.
-/

open OMA.S_arxiv_2402_15621 (cutDistance contracted)

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w heuw hother v
  have hcut : ∀ z : Fin k → V, cutDistance c u v z - cutDistance c w v z =
      (if c e u = c e v then (-1 : K) else 1) *
        (if ∀ i, c e (z i) = c e v then (1 : K) else 0) := by
    intro z
    unfold cutDistance
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e) (fun f _ hfe => by
        rw [hother f hfe, sub_self])]
    by_cases hz : ∀ i, c e (z i) = c e v
    · simp only [hz]
      cases hu : c e u <;> cases hw : c e w <;> cases hv : c e v
      all_goals first
        | exact absurd (hu.trans hw.symm) heuw
        | simp
    · simp [hz]
  have hprod : ∀ z : Fin k → V,
      (if ∀ i, c e (z i) = c e v then (1 : K) else 0) * ∏ i, x (z i) =
        ∏ i, if c e (z i) = c e v then x (z i) else 0 := by
    intro z
    by_cases hz : ∀ i, c e (z i) = c e v
    · rw [if_pos hz, one_mul]
      exact Finset.prod_congr rfl fun i _ => (if_pos (hz i)).symm
    · rw [if_neg hz, zero_mul]
      rcases Classical.not_forall.mp hz with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  unfold contracted
  rw [← Finset.sum_sub_distrib, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← sub_mul, hcut z, mul_assoc, hprod z]
