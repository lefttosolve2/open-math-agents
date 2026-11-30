import OMAStatements.S_mo_253004
import Mathlib

/-!
Disproof of the uniqueness claim of MathOverflow question 253004
(https://mathoverflow.net/questions/253004), as formalised in the statement: a representation
`u = Σ_{k ≤ n} D^k μ_k` of a distribution on `ℝ` by signed Radon measures is not unique, even
when the order `n` is minimal and no summand can be rewritten with fewer derivatives.

Counterexample: `u = δ'`, the derivative of the Dirac mass at `0`. Take `n = 1`, `μ_0 = 0`, and
either `μ_1 = δ` or `μ_1 = δ + λ` with `λ` Lebesgue measure. Since `D` kills constants
(`∫ φ' dλ = 0` for every test function `φ`), both represent `δ'`, but `δ ≠ δ + λ`.

Both representations satisfy the two minimality conditions because `δ'` is not a signed Radon
measure: for `φ_m(x) = sin(m x)/m · b(x)` with `b` a bump function equal to `1` near `0` one has
`φ_m'(0) = 1`, while `|φ_m| ≤ 1/m` on the fixed compact set `[-2, 2]` containing the supports, so
the pairing of `φ_m` with any signed Radon measure tends to `0`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P253004

open MeasureTheory OMA.S_mo_253004

/-- A fixed bump function, equal to `1` on `[-1, 1]` and supported in `(-2, 2)`. -/
noncomputable def b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem isTest_b : IsTest (fun x => b x) := ⟨b.contDiff, b.hasCompactSupport⟩

/-- The test functions `sin (m x) / m · b x`. -/
noncomputable def phi (m : ℝ) : ℝ → ℝ := fun x => Real.sin (m * x) / m * b x

theorem isTest_phi (m : ℝ) : IsTest (phi m) := by
  refine ⟨?_, ?_⟩
  · exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).mul b.contDiff
  · exact b.hasCompactSupport.mul_left (f := fun x => Real.sin (m * x) / m)

theorem deriv_phi (m : ℝ) (hm : 0 < m) : deriv (phi m) 0 = 1 := by
  have h0 : HasDerivAt (fun x : ℝ => Real.sin (m * x) / m) (Real.cos (m * 0) * (m * 1) / m) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul m).sin.div_const m
  have e : Real.cos (m * 0) * (m * 1) / m = 1 := by
    rw [mul_zero, Real.cos_zero]
    field_simp
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (m * x) / m) 1 0 := by rwa [e] at h0
  have h2 : HasDerivAt (fun x => b x) (deriv (fun x => b x) 0) 0 :=
    (isTest_b.1.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h3 := (h1.mul h2).deriv
  have hb : b (0 : ℝ) = 1 := b.one_of_mem_closedBall (by simp [b])
  show deriv (fun x => Real.sin (m * x) / m * b x) 0 = 1
  refine h3.trans ?_
  simp [hb]

theorem bound (p : Measure ℝ) [IsLocallyFiniteMeasure p] (m : ℝ) (hm : 0 < m) :
    |∫ x, phi m x ∂p| ≤ 1 / m * p.real (Metric.closedBall 0 2) := by
  have hsupp : ∀ x, x ∉ Metric.closedBall (0 : ℝ) 2 → phi m x = 0 := by
    intro x hx
    have hx' : (2 : ℝ) < dist x 0 := by simpa [Metric.mem_closedBall] using hx
    have : b x = 0 := b.zero_of_le_dist (show (2 : ℝ) ≤ dist x 0 from hx'.le)
    simp [phi, this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall 0 2).measure_lt_top ?_
  intro x _
  rw [Real.norm_eq_abs, phi, abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg b.nonneg]
  calc |Real.sin (m * x)| / m * b x ≤ 1 / m * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm.le) b.le_one b.nonneg
          (by positivity)
    _ = 1 / m := mul_one _

/-- `-δ'` is not a signed Radon measure. -/
theorem key (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (h : ∀ φ, IsTest φ → pair p q φ = -deriv φ 0) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.real (Metric.closedBall 0 2) + q.real (Metric.closedBall 0 2))
  have hm0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have h1 := h _ (isTest_phi n)
  rw [deriv_phi _ hm0] at h1
  have bp := bound p n hm0
  have bq := bound q n hm0
  unfold pair at h1
  have hlt : 1 / (n : ℝ) * (p.real (Metric.closedBall 0 2) + q.real (Metric.closedBall 0 2)) < 1 := by
    rw [one_div, inv_mul_lt_iff₀ hm0]
    simpa using hn
  have habs := abs_sub (∫ x, phi n x ∂p) (∫ x, phi n x ∂q)
  rw [h1] at habs
  simp only [abs_neg, abs_one] at habs
  nlinarith [mul_add (1 / (n : ℝ)) (p.real (Metric.closedBall 0 2)) (q.real (Metric.closedBall 0 2))]

theorem lf_add (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) :=
  ⟨fun x => by
    obtain ⟨s, hs, hμ⟩ := μ.finiteAt_nhds x
    obtain ⟨t, ht, hν⟩ := ν.finiteAt_nhds x
    refine ⟨s ∩ t, Filter.inter_mem hs ht, ?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_left) hμ,
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) hν⟩⟩

/-- `δ' = D δ`. -/
noncomputable def R : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 else 0
  neg := fun _ => 0
  pos_lf := fun k => by
    by_cases h : k = 1 <;> simp only [h, ↓reduceIte] <;> infer_instance
  neg_lf := fun _ => inferInstance

/-- `δ' = D (δ + λ)`. -/
noncomputable def R' : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 + volume else 0
  neg := fun _ => 0
  pos_lf := fun k => by
    by_cases h : k = 1 <;> simp only [h, ↓reduceIte]
    · exact lf_add _ _
    · infer_instance
  neg_lf := fun _ => inferInstance

theorem int_deriv (φ : ℝ → ℝ) (h : IsTest φ) : ∫ x, deriv φ x = 0 := by
  have hd : Differentiable ℝ φ := fun x => h.1.contDiffAt.differentiableAt (by simp)
  have hc : Continuous (deriv φ) := h.1.continuous_deriv (by simp)
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt)
    (hc.integrable_of_hasCompactSupport h.2.deriv)
    (h.1.continuous.integrable_of_hasCompactSupport h.2)

theorem R_summand (φ : ℝ → ℝ) :
    (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) = -deriv φ 0 := by
  simp [R, pair, iteratedDeriv_one]

theorem R'_summand (φ : ℝ → ℝ) (h : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R'.pos 1) (R'.neg 1) (iteratedDeriv 1 φ) = -deriv φ 0 := by
  have hc : Continuous (deriv φ) := h.1.continuous_deriv (by simp)
  have hd : Integrable (deriv φ) (Measure.dirac 0) :=
    hc.integrable_of_hasCompactSupport h.2.deriv
  have hv : Integrable (deriv φ) volume := hc.integrable_of_hasCompactSupport h.2.deriv
  simp [R', pair, iteratedDeriv_one, integral_add_measure hd hv, int_deriv φ h]

theorem R_act (φ : ℝ → ℝ) : R.act φ = -deriv φ 0 := by
  have := R_summand φ
  simp only [Rep.act, Finset.sum_range_succ, Finset.sum_range_zero, show R.n = 1 from rfl]
  rw [this]
  simp [R, pair]

theorem R'_act (φ : ℝ → ℝ) (h : IsTest φ) : R'.act φ = -deriv φ 0 := by
  have := R'_summand φ h
  simp only [Rep.act, Finset.sum_range_succ, Finset.sum_range_zero, show R'.n = 1 from rfl]
  rw [this]
  simp [R', pair]

theorem minOrder (S : Rep) (hn : S.n = 1) (hS : ∀ φ, IsTest φ → S.act φ = -deriv φ 0) :
    MinimalOrder S := by
  intro T hT
  rw [hn]
  by_contra hlt
  have h0 : T.n = 0 := by omega
  have := T.pos_lf 0
  have := T.neg_lf 0
  refine key (T.pos 0) (T.neg 0) fun φ hφ => ?_
  have := hT φ hφ
  rw [hS φ hφ] at this
  simpa [Rep.act, h0] using this

theorem summands (S : Rep) (hn : S.n = 1)
    (hS : ∀ φ, IsTest φ →
      (-1 : ℝ) ^ 1 * pair (S.pos 1) (S.neg 1) (iteratedDeriv 1 φ) = -deriv φ 0) :
    SummandsMinimal S := by
  intro k hk1 hkn
  rw [hn] at hkn
  obtain rfl : k = 1 := by omega
  rintro ⟨j, p, q, hj, hp, hq, h⟩
  obtain rfl : j = 0 := by omega
  refine key p q fun φ hφ => ?_
  have := h φ hφ
  rw [hS φ hφ] at this
  simpa using this.symm

end OMA.P253004

open MeasureTheory OMA.S_mo_253004 OMA.P253004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro H
  have h := H R R' (minOrder R rfl fun φ _ => R_act φ) (summands R rfl fun φ _ => R_summand φ)
    (minOrder R' rfl R'_act) (summands R' rfl R'_summand)
    (fun φ hφ => by rw [R_act φ, R'_act φ hφ]) 1 (le_refl 1) _ isTest_b
  have hc : Continuous (fun x => b x) := b.continuous
  have hd : Integrable (fun x => b x) (Measure.dirac 0) :=
    hc.integrable_of_hasCompactSupport b.hasCompactSupport
  have hv : Integrable (fun x => b x) volume :=
    hc.integrable_of_hasCompactSupport b.hasCompactSupport
  have hpos : 0 < ∫ x, b x := b.integral_pos
  simp [R, R', pair, integral_add_measure hd hv] at h
  linarith
