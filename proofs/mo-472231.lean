import OMAStatements.S_mo_472231
open OMA.S_mo_472231
private def w (j : Fin 2) (s : Fin 4) : ℝ := if j.val = 0 then (if s.val < 2 then 1 else 0) else (if s.val < 2 then 0 else if s.val = 2 then 1 else -1)
private lemma hp (s t : Fin 4) : hpow 2 s t = (if (s.val / 2 = 1 ∧ t.val / 2 = 1) then (-1:ℝ) else 1) * (if (s.val % 2 = 1 ∧ t.val % 2 = 1) then (-1:ℝ) else 1) / 2 := by
  fin_cases s <;> fin_cases t <;> norm_num [hpow,h] <;> field_simp <;> norm_num [sq, Real.mul_self_sqrt]
private lemma hm (v : Fin 4 → ℝ) (s : Fin 4) : hmul 2 v s = ∑ t : Fin 4, ((if (s.val / 2 = 1 ∧ t.val / 2 = 1) then (-1:ℝ) else 1) * (if (s.val % 2 = 1 ∧ t.val % 2 = 1) then (-1:ℝ) else 1) / 2) * v t := by
  unfold hmul
  apply Finset.sum_congr rfl
  intro t _
  rw [hp]
theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  refine ⟨1,2,w,by decide, ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    fin_cases j
    · have := congrFun hj 0
      norm_num [w] at this
    · have := congrFun hj 2
      norm_num [w] at this
  · intro j s
    change Fin 4 at s
    fin_cases j <;> fin_cases s <;> norm_num [w]
  · intro j s
    change Fin 4 at s
    change hmul 2 _ s = _ ∨ hmul 2 _ s = _ ∨ hmul 2 _ s = _
    fin_cases j <;> fin_cases s <;> norm_num [hm, Fin.sum_univ_four,w]
  · change (∑ j : Fin 2, ∑ s : Fin 4, w j s ^ 2) = 2^(2*1)
    simp only [Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num [w]
  · intro s
    change Fin 4 at s
    fin_cases s <;> norm_num [Fin.sum_univ_two,w,Pi.add_apply]
  · intro s
    change Fin 4 at s
    change hmul 2 _ s = _ ∨ hmul 2 _ s = _
    fin_cases s <;> norm_num [hm, Fin.sum_univ_two, Fin.sum_univ_four,w,Pi.add_apply]
