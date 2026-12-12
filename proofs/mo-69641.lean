import OMAStatements.S_mo_69641

open OMA.S_mo_69641 MeasureTheory AddCircle
open scoped ComplexConjugate

namespace BesselSum

private noncomputable def iwave (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)

private theorem fourier_real (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle period) = iwave n t := by
  rw [fourier_coe_apply, iwave]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast [period]
  field_simp

private theorem wave_real (z : ℂ) (t : ℝ) :
    wave z (t : AddCircle period) = Complex.exp (z * (Real.cos t : ℂ)) := by
  change Complex.exp (z * ((fourier 1 (t : AddCircle period)).re : ℂ)) = _
  rw [fourier_real]
  simp [iwave, Complex.exp_ofReal_mul_I_re]

private theorem cosine_integral (n : ℤ) (z : ℂ) :
    besselI n z = (1 / Real.pi) • ∫ θ in (0 : ℝ)..Real.pi,
      Complex.exp (z * (Real.cos θ : ℂ)) * (Real.cos ((n : ℝ) * θ) : ℂ) := by
  let f (t : ℝ) := iwave (-n) t * Complex.exp (z * (Real.cos t : ℂ))
  let g (t : ℝ) := Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos ((n : ℝ)*t) : ℂ)
  have fcont : Continuous f := by unfold f iwave; fun_prop
  have fper : Function.Periodic f period := by
    intro t
    unfold f
    simp_rw [← fourier_real, ← wave_real, AddCircle.coe_add_period]
  have hcoeff : besselI n z = (1 / period) • ∫ t in (0 : ℝ)..period, f t := by
    rw [besselI, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    simp_rw [fourier_real, wave_real, smul_eq_mul, f]
  have hfull : (∫ t in (0 : ℝ)..period, f t) = ∫ t in -Real.pi..Real.pi, f t := by
    simpa only [zero_add, period, show -Real.pi + 2*Real.pi = Real.pi by ring]
      using fper.intervalIntegral_add_eq 0 (-Real.pi)
  have hneg : (∫ t in -Real.pi..0, f t) = ∫ t in (0 : ℝ)..Real.pi, f (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hfold (t : ℝ) : f (-t) + f t = (2 : ℝ) • g t := by
    have hphase : iwave (-n) (-t) + iwave (-n) t =
        2 * (Real.cos ((n : ℝ) * t) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      unfold iwave
      push_cast
      rw [show -(n : ℂ) * -(t : ℂ) * Complex.I = (n : ℂ) * (t : ℂ) * Complex.I by ring,
        show -(n : ℂ) * (t : ℂ) * Complex.I = -((n : ℂ) * (t : ℂ) * Complex.I) by ring]
      ring_nf
    dsimp only [f, g]
    rw [Real.cos_neg, ← add_mul, hphase, Algebra.smul_def]
    norm_num
    ring
  have hncont : Continuous (fun t : ℝ => f (-t)) := fcont.comp continuous_neg
  rw [hcoeff, hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (fcont.intervalIntegrable _ _) (fcont.intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add (hncont.intervalIntegrable 0 Real.pi)
      (fcont.intervalIntegrable 0 Real.pi)]
  simp_rw [hfold]
  rw [intervalIntegral.integral_smul, smul_smul, show (1 / period) * 2 = 1 / Real.pi by
    unfold period; field_simp [Real.pi_ne_zero]]

private theorem bessel_conj (n : ℤ) (z : ℂ) :
    conj (besselI n (conj z)) = besselI n z := by
  rw [cosine_integral, cosine_integral]
  change RCLike.conjLIE _ = _
  rw [map_smul]
  change (1 / Real.pi : ℝ) •
    conj (∫ θ in (0 : ℝ)..Real.pi,
      Complex.exp (conj z * (Real.cos θ : ℂ)) * (Real.cos ((n : ℝ) * θ) : ℂ)) = _
  rw [← intervalIntegral.intervalIntegral_conj]
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_conj, Complex.conj_ofReal]

private noncomputable abbrev half : AddCircle period := (Real.pi : ℝ)

private theorem half_order : half + half = 0 := by
  change (Real.pi : AddCircle period) + (Real.pi : AddCircle period) = 0
  rw [← AddCircle.coe_add, ← two_mul]
  exact AddCircle.coe_period period

private theorem fourier_half (n : ℤ) : fourier n half = (-1 : ℂ)^n := by
  rw [fourier_real, iwave, mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem fourier_add_point (n : ℤ) (s t : AddCircle period) :
    fourier n (s + t) = fourier n s * fourier n t := by
  simp [toCircle_add]

private theorem fourier_twice (n : ℤ) (t : AddCircle period) :
    fourier n (t+t) = fourier (2*n) t := by
  simp only [fourier_apply, zsmul_add, ← add_zsmul, two_mul]

private noncomputable def twice : AddCircle period →+ AddCircle period where
  toFun t := t+t
  map_zero' := by simp
  map_add' s t := by abel

private theorem twice_preserving :
    MeasurePreserving twice (haarAddCircle (T := period)) (haarAddCircle (T := period)) := by
  apply AddMonoidHom.measurePreserving (f := twice) (continuous_id.add continuous_id)
  · intro t
    induction t using QuotientAddGroup.induction_on with
    | _ t =>
      refine ⟨((t/2 : ℝ) : AddCircle period), ?_⟩
      change ((t/2 : ℝ) : AddCircle period) + ((t/2 : ℝ) : AddCircle period) = _
      rw [← AddCircle.coe_add, add_halves]
  · rfl

private theorem integral_twice (f : AddCircle period → ℂ) (hf : Continuous f) :
    (∫ t, f (t+t) ∂haarAddCircle) = ∫ t, f t ∂haarAddCircle := by
  change (∫ t, f (twice t) ∂haarAddCircle) = _
  calc
    _ = ∫ t, f t ∂Measure.map twice (haarAddCircle (T := period)) :=
      (integral_map twice_preserving.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [twice_preserving.map_eq]

private noncomputable def bent (z : ℂ) : C(AddCircle period, ℂ) where
  toFun t := wave z (t+t+half)
  continuous_toFun := (wave z).continuous.comp ((continuous_id.add continuous_id).add continuous_const)

private theorem bent_even (z : ℂ) (n : ℤ) :
    fourierCoeff (bent z) (2*n) = (-1 : ℂ)^n * besselI n z := by
  let f (s : AddCircle period) := fourier (-n) s * wave z s
  have hweight (t : AddCircle period) :
      fourier (-(2*n)) t * bent z t = (-1 : ℂ)^n * f (t+t+half) := by
    unfold f
    rw [fourier_add_point, fourier_half, fourier_twice, show 2*(-n) = -(2*n) by ring]
    change _ * (wave z (t+t+half)) =
      (-1 : ℂ)^n * (fourier (-(2*n)) t * (-1 : ℂ)^(-n) * wave z (t+t+half))
    have h : (-1 : ℂ)^n * (-1 : ℂ)^(-n) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
    calc
      _ = ((-1 : ℂ)^n * (-1 : ℂ)^(-n)) *
          (fourier (-(2*n)) t * (wave z (t+t+half))) := by rw [h, one_mul]
      _ = _ := by ring
  rw [fourierCoeff, besselI, fourierCoeff]
  simp_rw [smul_eq_mul, hweight, integral_const_mul]
  congr 1
  rw [integral_twice (fun s => f (s+half)) (by unfold f; fun_prop)]
  exact integral_add_right_eq_self (μ := haarAddCircle) f half

private theorem bent_odd (z : ℂ) (n : ℤ) (hn : Odd n) :
    fourierCoeff (bent z) n = 0 := by
  let g (s : AddCircle period) := fourier (-n) s * bent z s
  have hshift (t : AddCircle period) : g (t+half) = -g t := by
    have he : (t+half)+(t+half)+half = t+t+half := by
      calc _ = (t+t+half) + (half+half) := by abel
           _ = _ := by rw [half_order, add_zero]
    unfold g
    rw [fourier_add_point, fourier_half, hn.neg.neg_one_zpow]
    change fourier (-n) t * (-1) * wave z _ = -(fourier (-n) t * wave z _)
    rw [he]
    ring
  have eq := integral_add_right_eq_self (μ := haarAddCircle) g half
  simp_rw [hshift, integral_neg] at eq
  unfold fourierCoeff
  simp only [smul_eq_mul]
  change (∫ t, g t ∂haarAddCircle) = 0
  linear_combination -(1/2 : ℂ) * eq

private noncomputable def spectralTerm (x y : ℂ) (m : ℤ) : ℂ :=
  conj (fourierCoeff (wave (conj x)) m) * fourierCoeff (bent y) m

private theorem even_term (x y : ℂ) (n : ℤ) :
    spectralTerm x y (2*n) = summand x y n := by
  rw [spectralTerm, bent_even, ← besselI, bessel_conj, summand]
  ring

private theorem support_even (x y : ℂ) :
    Function.support (spectralTerm x y) ⊆ Set.range (fun n : ℤ => 2*n) := by
  intro m hm
  rcases Int.even_or_odd m with ha | ha
  · obtain ⟨a, ha⟩ := ha
    exact ⟨a, by change 2*a = m; omega⟩
  · exact False.elim (hm (by simp [spectralTerm, bent_odd _ _ ha]))

private noncomputable abbrev asL2 (f : C(AddCircle period, ℂ)) :
    Lp ℂ 2 (haarAddCircle (T := period)) :=
  ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f

private theorem repr_eq (f : C(AddCircle period, ℂ)) (m : ℤ) :
    inner ℂ (fourierBasis (T := period) m) (asL2 f) = fourierCoeff f m := by
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp]

private theorem abs_spectrum (x y : ℂ) : Summable (fun m : ℤ => ‖spectralTerm x y m‖) := by
  let F := asL2 (wave (conj x))
  let G := asL2 (bent y)
  have hF := (hasSum_sq_fourierCoeff F).summable
  have hG := (hasSum_sq_fourierCoeff G).summable
  simp only [F, G, fourierCoeff_toLp] at hF hG
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((hF.add hG).mul_left (1/2 : ℝ))
  intro m
  simp only [spectralTerm, norm_mul, RCLike.norm_conj]
  nlinarith only [sq_nonneg (‖fourierCoeff (wave (conj x)) m‖ - ‖fourierCoeff (bent y) m‖)]

private theorem spectrum_sum (x y : ℂ) :
    HasSum (spectralTerm x y) (∫ t, conj (wave (conj x) t) * bent y t ∂haarAddCircle) := by
  let F := asL2 (wave (conj x))
  let G := asL2 (bent y)
  have h := (fourierBasis (T := period)).hasSum_inner_mul_inner F G
  have eqterm (m : ℤ) : inner ℂ F (fourierBasis m) * inner ℂ (fourierBasis m) G =
      spectralTerm x y m := by
    rw [← inner_conj_symm F (fourierBasis m), spectralTerm, repr_eq, repr_eq]
  have eqint : inner ℂ F G = ∫ t, conj (wave (conj x) t) * bent y t ∂haarAddCircle := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle (wave (conj x)),
      ContinuousMap.coeFn_toAEEqFun haarAddCircle (bent y)] with t hx hy
    dsimp [F, G]
    rw [hx, hy, mul_comm]
  simpa only [eqterm, eqint] using h

private theorem bent_real (y : ℂ) (θ : ℝ) :
    bent y (θ : AddCircle period) = Complex.exp (-y * (Real.cos (2*θ) : ℂ)) := by
  change wave y (((θ : AddCircle period) + (θ : AddCircle period)) + half) = _
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, wave_real, ← two_mul, Real.cos_add_pi]
  push_cast
  rw [mul_neg, neg_mul]

private theorem normalized_integral (x y : ℂ) :
    (∫ t, conj (wave (conj x) t) * bent y t ∂haarAddCircle) =
      (1 / period) • ∫ t in (0 : ℝ)..period,
        Complex.exp (x * (Real.cos t : ℂ) - y * (Real.cos (2*t) : ℂ)) := by
  have e := fourierCoeff_eq_intervalIntegral (fun t => conj (wave (conj x) t) * bent y t) 0 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, zero_add] at e
  rw [e]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [wave_real, bent_real, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, ← Complex.exp_add]
  congr 1
  ring

private theorem answer (x y : ℂ) : Summable (fun n : ℤ => ‖summand x y n‖) ∧
    (∑' n : ℤ, summand x y n) =
      (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (x * (Real.cos θ : ℂ) - y * (Real.cos (2 * θ) : ℂ)) := by
  let e (n : ℤ) := 2*n
  have ei : Function.Injective e := by intro m n h; dsimp [e] at h; omega
  constructor
  · simpa only [Function.comp_def, e, even_term] using (abs_spectrum x y).comp_injective ei
  · calc
      (∑' n : ℤ, summand x y n) = ∑' n : ℤ, spectralTerm x y (e n) :=
        tsum_congr (fun n => (even_term x y n).symm)
      _ = ∑' n : Set.range e, spectralTerm x y n :=
        (Equiv.ofInjective e ei).tsum_eq (fun n : Set.range e => spectralTerm x y n)
      _ = ∑' n : ℤ, spectralTerm x y n :=
        tsum_subtype_eq_of_support_subset (support_even x y)
      _ = _ := (spectrum_sum x y).tsum_eq.trans (normalized_integral x y)

end BesselSum

open BesselSum in
theorem OMA.solution : type_of% @OMA.S_mo_69641.main :=
  ⟨cosine_integral, answer⟩
