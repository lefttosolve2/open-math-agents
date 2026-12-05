import OMAStatements.S_mo_253004
import Mathlib

/-!
The claim is false. Take `R = D δ₀` (order 1, zeroth measure 0) and
`R' = (δ₁ - δ₀) + D (δ₀ + 1_[0,1] dx)`; by the fundamental theorem of calculus they define the
same distribution, but their zeroth measures differ. Both are normalized: `D δ₀` plus any
multiple of `δ₁ - δ₀` is not a signed Radon measure, as the test functions
`sin (n x) / n * b x` (with `b` a bump equal to 1 at 0 and supported in `[-1, 1]`) have
derivative 1 at 0, vanish at 0 and 1, and are uniformly `O(1/n)` on `[-1, 1]`.
-/

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro hmain
  have hL : ∀ (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q] (c : ℝ),
      ¬ ∀ φ, OMA.S_mo_253004.IsTest φ →
        OMA.S_mo_253004.pair p q φ + deriv φ 0 = c * (φ 1 - φ 0) := by
    intro p q _ _ c h
    obtain ⟨n, hn⟩ :=
      exists_nat_gt (p.real (Metric.closedBall (0:ℝ) 1) + q.real (Metric.closedBall (0:ℝ) 1))
    have hA : 0 ≤ p.real (Metric.closedBall (0:ℝ) 1) := measureReal_nonneg
    have hB : 0 ≤ q.real (Metric.closedBall (0:ℝ) 1) := measureReal_nonneg
    have hnpos : (0:ℝ) < n := by linarith
    let b : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hbz : ∀ x : ℝ, 1 ≤ |x| → b x = 0 := fun x hx =>
      b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
    let φ : ℝ → ℝ := fun x => Real.sin (n * x) / n * b x
    have hφT : OMA.S_mo_253004.IsTest φ :=
      ⟨((Real.contDiff_sin.comp ((contDiff_const (c := (n:ℝ))).mul contDiff_id)).div_const
        (n:ℝ)).mul b.contDiff,
        b.hasCompactSupport.mul_left (f := fun x => Real.sin (n * x) / n)⟩
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 0 := by simp only [φ, hbz 1 (by norm_num), mul_zero]
    have hd : HasDerivAt φ 1 0 := by
      have h1 := (((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).sin).div_const (n:ℝ)
      have h2 := h1.mul (((b.contDiff (n := 1)).differentiable one_ne_zero) 0).hasDerivAt
      exact h2.congr_deriv (by simp [hb0, hnpos.ne'])
    have hbd : ∀ x, ‖φ x‖ ≤ 1 / n := by
      intro x
      have ht : |Real.sin (n * x) / n| ≤ 1 / n := by
        rw [abs_div, abs_of_pos hnpos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hnpos.le
      show ‖Real.sin (n * x) / n * b x‖ ≤ 1 / n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b.nonneg]
      calc |Real.sin (n * x) / n| * b x ≤ 1 / n * 1 :=
            mul_le_mul ht b.le_one b.nonneg (by positivity)
        _ = 1 / n := mul_one _
    have hz : ∀ x, x ∉ Metric.closedBall (0:ℝ) 1 → φ x = 0 := by
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
      show Real.sin (n * x) / n * b x = 0
      rw [hbz x hx.le, mul_zero]
    have hI : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
        |∫ x, φ x ∂μ| ≤ 1 / n * μ.real (Metric.closedBall 0 1) := by
      intro μ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top (fun x _ => hbd x)
    have hp := hI p
    have hq := hI q
    have hh := h φ hφT
    rw [hφ0, hφ1, hd.deriv] at hh
    unfold OMA.S_mo_253004.pair at hh
    rw [abs_le] at hp hq
    have key : 1 / n * (p.real (Metric.closedBall (0:ℝ) 1) + q.real (Metric.closedBall (0:ℝ) 1))
        < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hnpos]
      exact hn
    linarith
  have hn1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hcd : ∀ φ, OMA.S_mo_253004.IsTest φ → Continuous (deriv φ) :=
    fun φ hφ => hφ.1.continuous_deriv hn1
  have hdf : ∀ φ, OMA.S_mo_253004.IsTest φ → Differentiable ℝ φ :=
    fun φ hφ => hφ.1.differentiable (zero_lt_one.trans_le hn1).ne'
  have hFTC : ∀ φ, OMA.S_mo_253004.IsTest φ → ∫ x in Icc (0:ℝ) 1, deriv φ x = φ 1 - φ 0 := by
    intro φ hφ
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hdf φ hφ x)
      ((hcd φ hφ).intervalIntegrable 0 1)
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hadd : ∀ φ, OMA.S_mo_253004.IsTest φ →
      ∫ x, deriv φ x ∂(Measure.dirac 0 + volume.restrict (Icc (0:ℝ) 1)) =
        deriv φ 0 + (φ 1 - φ 0) := by
    intro φ hφ
    rw [integral_add_measure ((hcd φ hφ).integrable_of_hasCompactSupport hφ.2.deriv)
      ((hcd φ hφ).integrable_of_hasCompactSupport hφ.2.deriv), integral_dirac, hFTC φ hφ]
  obtain ⟨R, hRn, hRp0, hRn0, hRp1, hRn1⟩ : ∃ R : OMA.S_mo_253004.Rep, R.n = 1 ∧
      R.pos 0 = 0 ∧ R.neg 0 = 0 ∧ R.pos 1 = Measure.dirac 0 ∧ R.neg 1 = 0 :=
    ⟨⟨1, fun k => if k = 1 then Measure.dirac 0 else 0, fun _ => 0, fun k => by
        show IsLocallyFiniteMeasure (if k = 1 then Measure.dirac (0:ℝ) else 0)
        split_ifs <;> infer_instance,
      fun _ => by show IsLocallyFiniteMeasure (0 : Measure ℝ); infer_instance⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨R', hR'n, hR'p0, hR'n0, hR'p1, hR'n1⟩ : ∃ R : OMA.S_mo_253004.Rep, R.n = 1 ∧
      R.pos 0 = Measure.dirac 1 ∧ R.neg 0 = Measure.dirac 0 ∧
      R.pos 1 = Measure.dirac 0 + volume.restrict (Icc (0:ℝ) 1) ∧ R.neg 1 = 0 :=
    ⟨⟨1, fun k => if k = 1 then Measure.dirac 0 + volume.restrict (Icc (0:ℝ) 1)
        else Measure.dirac 1, fun k => if k = 1 then 0 else Measure.dirac 0, fun k => by
        show IsLocallyFiniteMeasure (if k = 1 then Measure.dirac (0:ℝ) +
          volume.restrict (Icc (0:ℝ) 1) else Measure.dirac 1)
        split_ifs <;> infer_instance,
      fun k => by
        show IsLocallyFiniteMeasure (if k = 1 then (0 : Measure ℝ) else Measure.dirac 0)
        split_ifs <;> infer_instance⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  have hRact : ∀ φ, R.act φ = -deriv φ 0 := by
    intro φ
    rw [OMA.S_mo_253004.Rep.act, hRn, Finset.sum_range_succ, Finset.sum_range_one, hRp0, hRn0,
      hRp1, hRn1]
    simp only [OMA.S_mo_253004.pair, integral_zero_measure, integral_dirac, iteratedDeriv_one]
    ring
  have hR'act : ∀ φ, OMA.S_mo_253004.IsTest φ → R'.act φ = -deriv φ 0 := by
    intro φ hφ
    rw [OMA.S_mo_253004.Rep.act, hR'n, Finset.sum_range_succ, Finset.sum_range_one, hR'p0,
      hR'n0, hR'p1, hR'n1]
    simp only [OMA.S_mo_253004.pair, integral_zero_measure, integral_dirac, iteratedDeriv_one,
      iteratedDeriv_zero, hadd φ hφ]
    ring
  have hSame : OMA.S_mo_253004.SameDist R R' := fun φ hφ => by rw [hRact, hR'act φ hφ]
  have hMinR : OMA.S_mo_253004.MinimalOrder R := by
    intro R'' hS
    rw [hRn]
    by_contra h
    rw [not_le, Nat.lt_one_iff] at h
    have := R''.pos_lf 0
    have := R''.neg_lf 0
    apply hL (R''.pos 0) (R''.neg 0) 0
    intro φ hφ
    have e := hS φ hφ
    rw [hRact, OMA.S_mo_253004.Rep.act, h, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedDeriv_zero, pow_zero, one_mul] at e
    linarith
  have hMinR' : OMA.S_mo_253004.MinimalOrder R' := by
    intro R'' hS
    rw [hR'n, ← hRn]
    exact hMinR R'' (fun φ hφ => (hS φ hφ).trans (hSame φ hφ).symm)
  have hSumR : OMA.S_mo_253004.SummandsMinimal R := by
    intro k hk1 hkn
    rw [hRn] at hkn
    obtain rfl : k = 1 := by omega
    rintro ⟨j, p, q, hj, hp, hq, h⟩
    obtain rfl : j = 0 := by omega
    apply hL p q 0
    intro φ hφ
    have e := h φ hφ
    rw [hRp1, hRn1, iteratedDeriv_one, iteratedDeriv_zero] at e
    simp only [OMA.S_mo_253004.pair, integral_dirac, integral_zero_measure, pow_zero, pow_one,
      one_mul] at e ⊢
    linarith
  have hSumR' : OMA.S_mo_253004.SummandsMinimal R' := by
    intro k hk1 hkn
    rw [hR'n] at hkn
    obtain rfl : k = 1 := by omega
    rintro ⟨j, p, q, hj, hp, hq, h⟩
    obtain rfl : j = 0 := by omega
    apply hL p q (-1)
    intro φ hφ
    have e := h φ hφ
    rw [hR'p1, hR'n1, iteratedDeriv_one, iteratedDeriv_zero] at e
    simp only [OMA.S_mo_253004.pair, hadd φ hφ, integral_zero_measure, pow_zero, pow_one,
      one_mul] at e ⊢
    linarith
  have hm := hmain R R' hMinR hSumR hMinR' hSumR' hSame 0 (Nat.zero_le _)
  rw [hRp0, hRn0, hR'p0, hR'n0] at hm
  obtain ⟨ψ, hψT, hψ1, hψ0⟩ : ∃ ψ : ℝ → ℝ, OMA.S_mo_253004.IsTest ψ ∧ ψ 1 = 1 ∧ ψ 0 = 0 := by
    let b : ContDiffBump (1:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
    exact ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
      b.zero_of_le_dist (by show (1:ℝ) ≤ dist (0:ℝ) 1; rw [Real.dist_eq]; norm_num)⟩
  have e := hm ψ hψT
  simp only [OMA.S_mo_253004.pair, integral_zero_measure, integral_dirac, hψ1, hψ0] at e
  norm_num at e
