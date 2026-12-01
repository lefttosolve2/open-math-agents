import OMAStatements.S_mo_273697

open PowerSeries OMA.S_mo_273697

theorem OMA.disproof : ¬ (type_of% OMA.S_mo_273697.main) := by
  have nohalf : ¬ ∃ f : PowerSeries ℝ, constantCoeff f = 0 ∧ f.subst f = shiftedSine := by
    rintro ⟨f, hf, heq⟩
    have hc1 : coeff 1 (f.subst f) = (coeff 1 f)^2 := by
      rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
      rw [finsum_eq_single _ 1]
      · simp [pow_two]
      · intro n hn
        cases n with
        | zero => simp
        | succ n =>
          cases n with
          | zero => contradiction
          | succ n => simp [coeff_one_pow, hf]
    have hzero : coeff 1 f = 0 := by
      have ht : coeff 1 shiftedSine = 0 := by simp [shiftedSine, PowerSeries.coeff_rescale, PowerSeries.cos, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      have : (coeff 1 f)^2 = 0 := by rw [← hc1, heq, ht]
      nlinarith [sq_nonneg (coeff 1 f)]
    have hord : (2 : ℕ∞) ≤ f.order := by
      apply nat_le_order f 2
      intro i hi
      interval_cases i
      · simpa [coeff_zero_eq_constantCoeff_apply] using hf
      · exact hzero
    have hlower : (4 : ℕ∞) ≤ PowerSeries.order (f.subst f) := by
      have h := le_order_subst f (HasSubst.of_constantCoeff_zero' hf) f
      rw [← order_eq_order, ← order_eq_order] at h
      calc
        (4 : ℕ∞) = 2 * 2 := by norm_num
        _ ≤ f.order * f.order := mul_le_mul' hord hord
        _ ≤ PowerSeries.order (f.subst f) := h
    have hnonzero : coeff 2 shiftedSine ≠ 0 := by
      simp [shiftedSine, PowerSeries.coeff_rescale, PowerSeries.cos, PowerSeries.coeff_mk, PowerSeries.coeff_one, Real.pi_ne_zero]
    have hupper : shiftedSine.order ≤ (2 : ℕ∞) := order_le 2 hnonzero
    rw [heq] at hlower
    have := le_trans hlower hupper
    norm_num at this
  rintro ⟨F, hf, hzero, hone, hcomp⟩
  apply nohalf
  refine ⟨F (1 / 2), hf _ (by norm_num), ?_⟩
  have h := hcomp (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  rw [hone] at h
  exact h.symm
