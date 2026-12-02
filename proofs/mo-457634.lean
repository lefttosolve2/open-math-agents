import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  open OMA.S_mo_457634 Finset in
  intro h
  let x (i : Fin 8) : ℝ := if i = 0 then -1 else 1
  have hx : x ∈ E8 := by
    refine ⟨Or.inl ?_,3,?_⟩
    · intro i
      by_cases hi : i = 0
      · exact ⟨-1,by simp [x,hi]⟩
      · exact ⟨1,by simp [x,hi]⟩
    · have he (i : Fin 8) : x i = 1 - (if i = 0 then 2 else 0) := by
        by_cases hi : i = 0 <;> norm_num [x,hi]
      simp_rw [he]
      rw [sum_sub_distrib]
      norm_num
  have hn : (∑ i, x i ^ 2) ≤ 10 := by
    have he (i : Fin 8) : x i ^ 2 = 1 := by
      by_cases hi : i = 0 <;> norm_num [x,hi]
    simp_rw [he]
    norm_num
  have he : univ.filter (fun i => x i < 0) = {0} := by
    ext i
    by_cases hi : i = 0 <;> simp [x,hi]
  simpa [he] using h x hx hn
