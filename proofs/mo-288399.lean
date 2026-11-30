import OMAStatements.S_mo_288399

open OMA.S_mo_288399 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288399.main) := by
  intro hmain
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 1 else -1 / 2
  have hpsd (x : Fin 3 → ℝ) : 0 ≤ quad A x := by
    norm_num [quad, Fin.sum_univ_three, A]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  obtain ⟨i, hi⟩ := hmain 3 (by decide) A
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (fun i => by simp [A]) hpsd 0 (fun _ => 1 / 2)
    ⟨fun x _ => by simpa using hpsd x, 1, trivial,
      by norm_num [normSq, Fin.sum_univ_three],
      by norm_num [quad, normSq, Fin.sum_univ_three, A]⟩
    (fun i => by
      let w : Fin 3 → ℝ := fun k => if k = i then 0 else 1
      refine ⟨fun x hx => ?_, w, by simp [w], ?_, ?_⟩
      · fin_cases i <;>
        [change x 0 = 0 at hx; change x 1 = 0 at hx; change x 2 = 0 at hx] <;>
        · norm_num [quad, normSq, Fin.sum_univ_three, A, hx]
          nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
      · fin_cases i <;> norm_num [normSq, Fin.sum_univ_three, w]
      · fin_cases i <;> norm_num [quad, normSq, Fin.sum_univ_three, A, w]) 0
  have hs : (∑ k : Fin 3, if k = 0 then (0 : ℝ) else (A k 0) ^ 2) = 1 / 2 := by
    norm_num [Fin.sum_univ_three, A]
  rw [hs] at hi
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    Real.sqrt_nonneg (1 / 2 : ℝ), show (1 : ℝ) ≤ Real.sqrt (1 / 2) by norm_num at hi ⊢; linarith]
