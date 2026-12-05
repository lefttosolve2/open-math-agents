import OMAStatements.S_arxiv_1903_03998

namespace OMA.P_arxiv_1903_03998

open OMA.S_arxiv_1903_03998
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hstr : ∀ e' ∈ strict, c e'.1 < c e'.2
  · rw [if_pos hstr, if_pos hstr]
    by_cases hce : c e.1 < c e.2
    · have hall : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | h'
        · exact hce
        · exact hstr e' h'
      rw [if_pos hall]
      have hfilt : (insert e ordinary).filter (fun e' => c e'.1 < c e'.2) =
          insert e (ordinary.filter (fun e' => c e'.1 < c e'.2)) := by
        rw [Finset.filter_insert, if_pos hce]
      have hnotmem : e ∉ ordinary.filter (fun e' => c e'.1 < c e'.2) :=
        fun h => he (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ]
      ring
    · have hnotall : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
        fun h => hce (h e (Finset.mem_insert_self e strict))
      rw [if_neg hnotall, mul_zero, add_zero]
      have hfilt : (insert e ordinary).filter (fun e' => c e'.1 < c e'.2) =
          ordinary.filter (fun e' => c e'.1 < c e'.2) := by
        rw [Finset.filter_insert, if_neg hce]
      rw [hfilt]
  · have hnotall : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
      fun h => hstr fun e' he' => h e' (Finset.mem_insert_of_mem he')
    rw [if_neg hstr, if_neg hstr, if_neg hnotall, mul_zero, add_zero]

end OMA.P_arxiv_1903_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main :=
  OMA.P_arxiv_1903_03998.solution
