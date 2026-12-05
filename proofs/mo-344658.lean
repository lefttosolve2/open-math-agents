import OMAStatements.S_mo_344658

open Finset Set OMA.S_mo_344658

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  classical
  have hZpos (y : ι → ℝ) : 0 < ∑ i, Real.exp (y i / ε) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hformula (y : ι → ℝ) :
      entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    let Z := ∑ i, Real.exp (y i / ε)
    have hZ : 0 < Z := hZpos y
    let q (i : ι) := Real.exp (y i / ε) / Z
    have hq (i : ι) : 0 < q i := div_pos (Real.exp_pos _) hZ
    have hqsum : ∑ i, q i = 1 := by
      simp only [q, ← Finset.sum_div]
      exact div_self hZ.ne'
    have hlog (i : ι) : Real.log (q i) = y i / ε - Real.log Z := by
      change Real.log (Real.exp (y i / ε) / Z) = _
      rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    have hqval : entropyValue ε y q = ε * Real.log Z := by
      unfold entropyValue
      calc
        _ = ∑ i, q i * (ε * Real.log Z) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hlog]
          field_simp [hε.ne']
          <;> ring
        _ = _ := by rw [← Finset.sum_mul, hqsum, one_mul]
    apply IsGreatest.csSup_eq
    refine ⟨⟨q, ⟨fun i => (hq i).le, hqsum⟩, hqval⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with ⟨hp₀, hp₁⟩
    unfold entropyValue
    calc
      _ ≤ ∑ i, ε * (p i * Real.log Z + q i - p i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : p i = 0
        · simpa [hi] using mul_nonneg hε.le (hq i).le
        · have hpi := lt_of_le_of_ne (hp₀ i) (Ne.symm hi)
          have hh := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hq i) hpi)) (hp₀ i)
          rw [Real.log_div (hq i).ne' hi, hlog] at hh
          have hc : p i * (q i / p i) = q i := by field_simp
          simp only [mul_sub, hc, mul_one] at hh
          calc
            _ = ε * (p i * (y i / ε - Real.log Z - Real.log (p i)) +
                p i * Real.log Z) := by
              field_simp [hε.ne']
              <;> ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp₁, hqsum]
        ring
  refine ⟨hformula, ?_⟩
  rw [show entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε))
    from funext hformula]
  have hsmooth : ContDiff ℝ ⊤ (fun y : ι → ℝ => ∑ i, Real.exp (y i / ε)) := by
    fun_prop
  exact contDiff_const.mul (hsmooth.log (fun y => (hZpos y).ne'))
