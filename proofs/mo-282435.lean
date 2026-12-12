import OMAStatements.S_mo_282435

open OMA.S_mo_282435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro h
  obtain ⟨f, hf, hne, hfe⟩ := h (1/2) 0
  have h1 : ∀ w, f (w + 1) = f w := by
    intro w
    have h2 := hfe false w
    simpa [mult] using h2
  have hI : ∀ w, f (w + Complex.I) = - f w := by
    intro w
    have h2 : f (w + Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I * (1/2)))
        = Complex.exp (-(2 * Real.pi * Complex.I * 0)) * f w := hfe true w
    have e : Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I * (1/2))) = -1 := by
      have e' : -(2 * (Real.pi:ℂ) * Complex.I * (1/2)) = -(Real.pi * Complex.I) := by ring
      rw [e', Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have e0 : Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I * 0)) = 1 := by simp
    rw [e, e0] at h2
    linear_combination -h2
  have hg1 : Function.Periodic (fun w : ℂ => ‖f w‖) 1 := fun w => by
    show ‖f (w + 1)‖ = ‖f w‖
    rw [h1 w]
  have hgI : Function.Periodic (fun w : ℂ => ‖f w‖) Complex.I := fun w => by
    show ‖f (w + Complex.I)‖ = ‖f w‖
    rw [hI w, norm_neg]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb : ∀ w, ‖f w‖ ≤ C := by
    intro w
    have e1 : ‖f (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1 - ((⌊w.im⌋ : ℤ) : ℂ) * Complex.I)‖ = ‖f w‖ := by
      have a1 : ‖f (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1 - ((⌊w.im⌋ : ℤ) : ℂ) * Complex.I)‖
          = ‖f (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1)‖ :=
        hgI.sub_int_mul_eq (x := w - ((⌊w.re⌋ : ℤ) : ℂ) * 1) ⌊w.im⌋
      have a2 : ‖f (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1)‖ = ‖f w‖ :=
        hg1.sub_int_mul_eq (x := w) ⌊w.re⌋
      exact a1.trans a2
    rw [← e1]
    apply hC
    rw [mem_closedBall_zero_iff]
    have hre : (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1 - ((⌊w.im⌋ : ℤ) : ℂ) * Complex.I).re
        = w.re - ⌊w.re⌋ := by simp
    have him : (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1 - ((⌊w.im⌋ : ℤ) : ℂ) * Complex.I).im
        = w.im - ⌊w.im⌋ := by simp
    have b1 : |w.re - ⌊w.re⌋| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Int.floor_le w.re], by linarith [Int.lt_floor_add_one w.re]⟩
    have b2 : |w.im - ⌊w.im⌋| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Int.floor_le w.im], by linarith [Int.lt_floor_add_one w.im]⟩
    have b3 := Complex.norm_le_abs_re_add_abs_im
      (w - ((⌊w.re⌋ : ℤ) : ℂ) * 1 - ((⌊w.im⌋ : ℤ) : ℂ) * Complex.I)
    rw [hre, him] at b3
    linarith
  have hbd : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨w, rfl⟩; exact hb w⟩
  have hc := hf.apply_eq_apply_of_bounded hbd (0 + Complex.I) 0
  rw [hI 0] at hc
  have h0 : f 0 = 0 := by linear_combination (-1/2 : ℂ) * hc
  exact hne 0 h0
