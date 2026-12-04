import OMAStatements.S_mo_302846

open OMA.S_mo_302846 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    unfold functional
    rw [integral_congr_ae (h.mono fun x hx => congrArg abs hx)]
  · intro u z
    unfold functional
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨F, hF, h⟩
    have h0 := h (0 : ℝ → ℝ) contDiff_const HasCompactSupport.zero
    have hzero : F (0, 0) = 0 := by
      simpa [functional, lintegral_const, Real.volume_univ, mul_eq_zero] using h0.symm
    let u : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let v : ContDiffBump (10 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    have hshift (x : ℝ) : v x = u (x - 10) := by
      simp [u, v, ContDiffBump.apply]
    have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) (u : ℝ → ℝ) := u.contDiff
    have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) (v : ℝ → ℝ) := v.contDiff
    let w : ℝ → ℝ := fun x => u x + v x
    have hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w := hu.add hv
    have hwS : HasCompactSupport w := u.hasCompactSupport.add v.hasCompactSupport
    have hdis (x : ℝ) : x ∉ tsupport u ∨ x ∉ tsupport v := by
      by_contra! hn
      rcases hn with ⟨h₁, h₂⟩
      rw [u.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h₁
      rw [v.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h₂
      change |x - 0| ≤ (2 : ℝ) at h₁
      change |x - 10| ≤ (2 : ℝ) at h₂
      linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
    have hAdd (x : ℝ) :
        F (w x, deriv w x) = F (u x, deriv u x) + F (v x, deriv v x) := by
      have hDeriv : deriv w x = deriv u x + deriv v x := by
        exact deriv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
      have hvanish (f : ℝ → ℝ) (hx : x ∉ tsupport f) : f x = 0 :=
        Function.notMem_support.mp (fun hx' => hx (subset_tsupport f hx'))
      rcases hdis x with hx | hx
      · simp [w, hDeriv, hvanish _ hx, deriv_of_notMem_tsupport hx, hzero]
      · simp [w, hDeriv, hvanish _ hx, deriv_of_notMem_tsupport hx, hzero]
    have hFu : Measurable (fun x : ℝ => F (u x, deriv u x)) :=
      hF.comp (hu.continuous.measurable.prodMk (hu.continuous_deriv (by simp)).measurable)
    have hAddF : functional w = functional u + functional v := by
      rw [h w hw hwS, h u hu u.hasCompactSupport, h v hv v.hasCompactSupport]
      simp_rw [hAdd]
      exact lintegral_add_left hFu _
    let A : ℝ := ∫ x, u x
    have hA : 0 < A := u.integral_pos
    have hI : (∫ x, v x) = A := by
      simp_rw [hshift]
      exact integral_sub_right_eq_self u 10
    have hW : (∫ x, w x) = A + A := by
      rw [integral_add u.integrable v.integrable, hI]
    have huF : functional u = ENNReal.ofReal (A ^ 2) := by
      simp [functional, abs_of_nonneg (u.nonneg' _), A]
    have hvF : functional v = ENNReal.ofReal (A ^ 2) := by
      simp [functional, abs_of_nonneg (v.nonneg' _), hI]
    have hwF : functional w = ENNReal.ofReal ((A + A) ^ 2) := by
      have hn (x : ℝ) : 0 ≤ w x := add_nonneg (u.nonneg' x) (v.nonneg' x)
      simp [functional, abs_of_nonneg (hn _), hW]
    rw [huF, hvF, hwF, ← ENNReal.ofReal_add (sq_nonneg A) (sq_nonneg A)] at hAddF
    have he := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hAddF
    nlinarith
