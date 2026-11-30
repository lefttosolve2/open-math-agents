import OMAStatements.S_arxiv_1903_03998

open OMA.S_arxiv_1903_03998
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  classical
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have hnot : e ∉ ordinary.filter (fun f ↦ c f.1 < c f.2) :=
    fun h ↦ he (Finset.mem_filter.mp h).1
  have hInsert := Finset.forall_mem_insert e strict (fun f ↦ c f.1 < c f.2)
  by_cases hs : ∀ f ∈ strict, c f.1 < c f.2
  · by_cases h : c e.1 < c e.2
    · have hs' : ∀ f ∈ insert e strict, c f.1 < c f.2 :=
        hInsert.mpr ⟨h, hs⟩
      simp only [if_pos hs, if_pos hs', Finset.filter_insert, if_pos h,
        Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · have hs' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 :=
        fun hh ↦ h (hInsert.mp hh).1
      simp only [if_pos hs, if_neg hs', Finset.filter_insert, if_neg h, mul_zero, add_zero]
  · have hs' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 :=
      fun hh ↦ hs (hInsert.mp hh).2
    simp only [if_neg hs, if_neg hs', mul_zero, add_zero]
