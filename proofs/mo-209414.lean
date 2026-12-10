import OMAStatements.S_mo_209414

open OMA.S_mo_209414

namespace OMA.P_mo_209414

lemma green (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (b : ℝ × ℝ) : GreenIdentity g b := by
  intro f hf
  obtain ⟨hf2, -, -, h0, h1⟩ := hf
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
  have hdfd : Differentiable ℝ (deriv f) := hdf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hc1 : Continuous (deriv (deriv f)) := hdf.continuous_deriv le_rfl
  have hc2 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hc3 : Continuous (deriv f) := hdf.continuous
  have hc4 : Continuous g := hg.continuous
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y => deriv f y * g y)
      (deriv f x * deriv g x + deriv (deriv f) x * g x) x := by
    intro x _
    have := (hdfd x).hasDerivAt.mul (hgd x).hasDerivAt
    rw [add_comm]
    exact this
  have hint : IntervalIntegrable (fun x => deriv f x * deriv g x + deriv (deriv f) x * g x)
      MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [h0, h1]

end OMA.P_mo_209414

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  refine ⟨fun g hg => ⟨fun b => OMA.P_mo_209414.green g hg b,
    ⟨(0, 0), (1, 0), by simp, OMA.P_mo_209414.green g hg _,
      OMA.P_mo_209414.green g hg _⟩⟩, ?_⟩
  rintro N hN ⟨C, hC, hCu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have hu : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := contDiff_id.pow n
  have h1 := hCu _ hu
  have h2 := hN _ hu
  simp only [one_pow, abs_one] at h1
  have hI : ∫ x in (0 : ℝ)..1, ((fun x : ℝ => x ^ n) x) ^ 2 = 1 / (2 * n + 1) := by
    simp only [← pow_mul]
    rw [integral_pow]
    push_cast
    simp
    ring
  rw [hI] at h2
  set s := Real.sqrt (1 / (2 * (n : ℝ) + 1)) with hs
  have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
  have hs2 : s ^ 2 = 1 / (2 * (n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h3 : 1 ≤ C * s := le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
  have h4 : 1 ≤ C ^ 2 * s ^ 2 := by nlinarith
  rw [hs2] at h4
  rw [mul_one_div, le_div_iff₀ hpos] at h4
  nlinarith
