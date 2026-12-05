import OMAStatements.S_mo_394858
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  have hli : LinearIndependent ℚ ![(1:ℝ), √2] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    apply irrational_sqrt_two
    exact ⟨a, by rw [← ha, Rat.smul_def, mul_one]⟩
  have halg : ∀ i, IsAlgebraic ℚ (![(1:ℝ), √2] i) := by
    intro i
    fin_cases i
    · exact isAlgebraic_one
    · apply IsAlgebraic.of_pow (n := 2) (by norm_num)
      have h2 : (√2 : ℝ) ^ 2 = algebraMap ℚ ℝ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; simp
      show IsAlgebraic ℚ ((√2 : ℝ) ^ 2)
      rw [h2]
      exact isAlgebraic_algebraMap _
  have hfin := h 2 (by norm_num) ![(1:ℝ), √2] (1/2) hli halg (by norm_num)
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  have hinj : Function.Injective (fun q : ℚ => (![1, q] : Fin 2 → ℚ)) := by
    intro q q' hq
    have := congrFun hq 1
    simpa using this
  refine (Set.Infinite.mono ?_ (hinf.image hinj.injOn)) hfin
  rintro _ ⟨q, hq, rfl⟩
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hexp : (1 + 1 / ((2:ℕ) : ℝ) + 1/2 : ℝ) = 2 := by norm_num
  have hq' : |√2 - (q:ℝ)| < 1 / (q.den : ℝ) ^ 2 := hq
  refine ⟨q.den, ![(q.den : ℤ), q.num], q.den_pos, ?_⟩
  intro i
  rw [hexp, Real.rpow_two]
  fin_cases i
  · refine ⟨?_, ?_⟩
    · simp [hd.ne']
    · simp
  · refine ⟨?_, ?_⟩
    · simpa using (Rat.cast_def q)
    · simpa using hq'.le
