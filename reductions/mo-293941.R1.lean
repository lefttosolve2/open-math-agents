import OMAStatements.S_mo_293941

open OMA.S_mo_293941
namespace OMA.R_mo_293941_R1
theorem mass_bounds (k : ℕ) : 0 ≤ mass k ∧ mass k ≤ 1 := by
  induction k with
  | zero => norm_num [mass]
  | succ k ih =>
    have h : (0:ℝ) < 2*k+2 := by positivity
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (by positivity)) h.le
    · apply (div_le_iff₀ h).2
      nlinarith [mul_le_mul_of_nonneg_right ih.2 (show (0:ℝ) ≤ 2*k+1 by positivity)]

theorem top_zero (k : ℕ) : top k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [top, ih]

theorem top_deriv (k : ℕ) (z : ℝ) : HasDerivAt (top k) (OMA.S_mo_293941.slope k z) z := by
  induction k with
  | zero => exact hasDerivAt_const _ _
  | succ k ih =>
    exact ih.sub (((hasDerivAt_pow (k+1) z).const_mul (mass k / (2*k+2))) |>.congr_deriv (by push_cast; simp))

theorem diff_eq (k : ℕ) (z : ℝ) : 2*(1-z)*OMA.S_mo_293941.slope k z + top k z = mass k*z^k := by
  induction k with
  | zero => simp [OMA.S_mo_293941.slope,top,mass]
  | succ k ih =>
    simp only [OMA.S_mo_293941.slope,top,mass, pow_succ]
    have hd : (2*(k:ℝ)+2) ≠ 0 := by positivity
    field_simp [hd]
    linear_combination (2*(k:ℝ)+2)*ih

theorem compare_sqrt {g d : ℝ → ℝ} (dg : ∀ u, HasDerivAt g (d u) u)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (hs : ∀ u ∈ Set.Icc 0 z, 0 ≤ 2*(1-u)*d u + g u) :
    g 0 * Real.sqrt (1-z) ≤ g z := by
  let h := fun u => g u / Real.sqrt (1-u)
  have hd (u : ℝ) (hu : u ∈ Set.Icc 0 z) :
      HasDerivAt h ((d u * Real.sqrt (1-u) - g u * (-1 / (2*Real.sqrt (1-u)))) /
          Real.sqrt (1-u)^2) u := by
    have hpos : 0 < 1-u := by linarith [hu.2]
    have dd := (((hasDerivAt_id u).const_sub 1).sqrt hpos.ne')
    exact (dg u).div dd (Real.sqrt_pos.2 hpos).ne'
  have mono : MonotoneOn h (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hmem := interior_subset hu
      rw [(hd u hmem).deriv]
      have hv : 0 < 1-u := by linarith [hmem.2]
      have hv' := Real.sqrt_pos.2 hv
      apply div_nonneg _ (sq_nonneg _)
      field_simp
      rw [Real.sq_sqrt hv.le]
      linarith [hs u hmem]
  have hh := mono (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz
  simp [h] at hh
  exact (le_div_iff₀ (Real.sqrt_pos.2 (by linarith))).mp hh

theorem enclosure (k : ℕ) {z ρ : ℝ} (hz : 0 ≤ z) (hρ : z ≤ ρ) (h1 : ρ < 1) :
    top k z - ρ^(k+1) ≤ Real.sqrt (1-z) ∧ Real.sqrt (1-z) ≤ top k z := by
  have hz' := hρ.trans_lt h1
  have hm := mass_bounds k
  have upper := compare_sqrt (top_deriv k) hz hz' (fun u hu => by
    rw [diff_eq]; exact mul_nonneg hm.1 (pow_nonneg hu.1 _))
  rw [top_zero, one_mul] at upper
  let g := fun u : ℝ => mass k * u^(k+1) - top k u
  have dg (u : ℝ) := ((hasDerivAt_pow (k+1) u).const_mul (mass k)).sub (top_deriv k u)
  have lower := compare_sqrt dg hz hz' (fun u hu => by
    dsimp
    push_cast
    have hh : 0 ≤ (2*(k:ℝ)+1)*mass k*u^k*(1-u) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hm.1) (pow_nonneg hu.1 _)) (by linarith [hu.2])
    rw [pow_succ]
    linarith only [hh, diff_eq k u, show
      2*(1-u)*(mass k*((k+1)*u^k)-OMA.S_mo_293941.slope k u)+(mass k*(u^k*u)-top k u) =
      (2*(k:ℝ)+1)*mass k*u^k*(1-u) + mass k*u^k - (2*(1-u)*OMA.S_mo_293941.slope k u + top k u) by ring])
  simp [top_zero] at lower
  have hpow := pow_le_pow_left₀ hz hρ (k+1)
  have htail := mul_le_mul_of_nonneg_right hm.2 (pow_nonneg hz (k+1))
  exact ⟨by linarith,upper⟩


open MeasureTheory ProbabilityTheory Filter Set

private theorem bounds (n : ℕ) (hn : 2 ≤ n) (p : ℝ) :
    0 ≤ rate n p ∧ rate n p < 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp' : 0 < (n:ℝ)^(1-expn p) := Real.rpow_pos_of_pos hn' _
  have hH : 0 < high n p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : 0 < low n p := lt_min zero_lt_one hp'
  have hLH : low n p ≤ high n p := (min_le_left _ _).trans (le_max_left _ _)
  exact ⟨sub_nonneg.mpr ((div_le_one hH).2 hLH),sub_lt_self _ (div_pos hL hH)⟩

private theorem scale_nonneg (n : ℕ) (p : ℝ) (hp : 1 ≤ p) : 0 ≤ scale n p := by
  have pp : 0 < p := by linarith
  have g₁ := Real.Gamma_pos_of_pos (show 0 < 1+1/p by positivity)
  have g₂ := Real.Gamma_pos_of_pos (show 0 < 1+(n:ℝ)/p by positivity)
  unfold scale volFactor
  positivity

/-- The surface-to-cone identity, including the parallel-body interpretation of surface area. -/
def H1 : Prop := ∀ n p, 2 ≤ n → 1 ≤ p →
  HasArea n p (scale n p * ∫ z, Real.sqrt (1-z) ∂law n p)

/-- Support and finite moments of the stated normalized gamma statistic.
The raw moments use the coefficients of an explicitly given finite polynomial. -/
def H2 : Prop := ∀ n p, 2 ≤ n → 1 ≤ p →
    (∀ᵐ z ∂law n p, z ∈ Icc 0 (rate n p)) ∧
      ∀ k : ℕ, (∫ z, (1-z)^k ∂law n p) = raw n p k

theorem main : H1 → H2 → type_of% @OMA.S_mo_293941.main := by
  intro geom moments n p hn hp
  obtain ⟨hr0,hr1⟩ := bounds n hn p
  obtain ⟨hs,hmRaw⟩ := moments n p hn hp
  have pp : 0 < p := by linarith
  let _ : IsProbabilityMeasure (gammaMeasure (1/p) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  let _ : IsProbabilityMeasure (law n p) := by
    unfold law
    apply Measure.isProbabilityMeasure_map
    fun_prop
  let μ := law n p
  have pw (k : ℕ) : Integrable (fun z : ℝ => z^k) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hs] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 (hz.2.trans hr1.le)
  have rawInt (j : ℕ) : Integrable (fun z : ℝ => (1-z)^j) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hs] with z hz
    have h : 0 ≤ 1-z := by linarith [hz.2]
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h _)]
    exact pow_le_one₀ h (by linarith [hz.1])
  have hm (k : ℕ) : (∫ z, z^k ∂μ) = moment n p k := by
    have hbin (z : ℝ) : z^k = ∑ j ∈ Finset.range (k+1),
        ((-1:ℝ)^j*k.choose j)*(1-z)^j := by
      calc
        z^k = ((-1)*(1-z)+1)^k := by ring
        _ = _ := by
          rw [add_pow]
          simp only [mul_pow,one_pow,mul_one]
          exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hbin]
    rw [integral_finsetSum _ fun j _ => (rawInt j).const_mul _]
    simp only [integral_const_mul, μ, hmRaw, OMA.S_mo_293941.moment]
  have itop (k : ℕ) : Integrable (top k) μ := by
    induction k with
    | zero => exact integrable_const _
    | succ k ih => exact ih.sub ((pw (k+1)).const_mul _)
  have ev (k : ℕ) : (∫ z, top k z ∂μ) = approx n p k := by
    induction k with
    | zero => simp [top, approx, μ]
    | succ k ih =>
      simp only [top,approx]
      rw [integral_sub (itop k) ((pw (k+1)).const_mul _), integral_const_mul, ih, hm]
  have isq : Integrable (fun z : ℝ => Real.sqrt (1-z)) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hs] with z hz
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [hz.1]⟩
  refine ⟨hr0,hr1,_,geom n p hn hp,?_⟩
  intro k
  have lo := integral_mono_ae ((itop k).sub (integrable_const ((rate n p)^(k+1)))) isq
    (by filter_upwards [hs] with z hz; exact (enclosure k hz.1 hz.2 hr1).1)
  have hi := integral_mono_ae isq (itop k)
    (by filter_upwards [hs] with z hz; exact (enclosure k hz.1 hz.2 hr1).2)
  simp only [Pi.sub_apply] at lo
  rw [integral_sub (itop k) (integrable_const _), integral_const, ev] at lo
  simp only [probReal_univ, one_smul] at lo
  rw [ev] at hi
  exact ⟨mul_le_mul_of_nonneg_left lo (scale_nonneg n p hp),
    mul_le_mul_of_nonneg_left hi (scale_nonneg n p hp)⟩

end OMA.R_mo_293941_R1
