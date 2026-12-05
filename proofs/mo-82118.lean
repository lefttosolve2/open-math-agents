import OMAStatements.S_mo_82118

open MeasureTheory OMA.S_mo_82118

private theorem response_mem (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    response second r γ m ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hm : m = 0
  · simp [response, hm]
  have hmp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)
  let w := (m : ℝ) / ((m : ℝ) + 1)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hpow : 1 ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hstep : z ^ m ≤ z ^ (m - 1) := pow_le_pow_of_le_one hz0 hz1 (Nat.sub_le _ _)
  have hdiff : z ^ (m - 1) - z ^ m ≤ 1 :=
    (sub_le_self _ (pow_nonneg hz0 _)).trans (pow_le_one₀ hz0 hz1)
  rw [response, if_neg hm]
  cases second
  · exact ⟨mul_nonneg hw0 hz0, mul_le_one₀ hw1 hz0 hz1⟩
  · exact ⟨mul_nonneg hw0 (sub_nonneg.mpr hstep),
      mul_le_one₀ hw1 (sub_nonneg.mpr hstep) hdiff⟩

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  let E := ∫ m, response second r γ m ∂(PMF.binomial p hp n).toMeasure
  let f (m : Fin (n + 1)) := weight n p hp m * response second r γ m
  have hE : E = ∑ m, f m := by
    simpa [E, f, weight, smul_eq_mul] using
      (PMF.binomial p hp n).integral_eq_sum (fun m => response second r γ m)
  refine ⟨hE, ?_⟩
  change |E - ∑ m ∈ A, f m| ≤ ∑ m ∈ Aᶜ, weight n p hp m
  rw [hE, ← Finset.sum_add_sum_compl A f, add_sub_cancel_left]
  have hwt (m : Fin (n + 1)) : 0 ≤ weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (Finset.sum_nonneg fun m _ =>
    mul_nonneg (hwt m) (response_mem second r γ hr hγ m).1)]
  exact Finset.sum_le_sum fun m _ =>
    mul_le_of_le_one_right (hwt m) (response_mem second r γ hr hγ m).2
