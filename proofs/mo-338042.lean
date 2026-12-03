import OMAStatements.S_mo_338042

namespace OMA.S_mo_338042

open Filter MeasureTheory Set
open scoped Topology

private lemma periodic_deriv {T : ℝ} {h : ℝ → ℝ} (hp : Function.Periodic h T) :
    Function.Periodic (deriv h) T := by
  intro x
  have heq : (fun y => h (y + T)) = h := funext hp
  have h1 : deriv (fun y => h (y + T)) x = deriv h (x + T) := by
    simpa using deriv_comp_add_const h T x
  rw [← h1, heq]

private lemma norm_coeff_eq_norm_coeff_deriv {h : ℝ → ℝ}
    (hp : Function.Periodic h (2 * Real.pi)) (hdiff : ContDiff ℝ 1 h)
    {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * ‖coeff (fun x => (h x : ℂ)) (n : ℤ)‖ =
      ‖coeff (fun x => ((deriv h x : ℝ) : ℂ)) (n : ℤ)‖ := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  have hhd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (h y : ℂ)) (((deriv h x : ℝ) : ℂ)) x := by
    intro x
    exact (hdiff.differentiable (by decide) x).hasDerivAt.ofReal_comp
  have hint : IntervalIntegrable (fun x : ℝ => ((deriv h x : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp (hdiff.continuous_deriv (by decide))).intervalIntegrable 0 (2 * Real.pi))
  have hform := fourierCoeffOn_of_hasDerivAt hpos hnZ (fun x _ => hhd x) hint
  have hper0 : (h (2 * Real.pi) : ℂ) - (h 0 : ℂ) = 0 := by
    have : h (0 + 2 * Real.pi) = h 0 := hp 0
    rw [zero_add] at this
    simp [this]
  rw [hper0, mul_zero, zero_sub] at hform
  simp only [Complex.ofReal_zero, sub_zero] at hform
  unfold coeff
  rw [hform]
  have hsimp :
      1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℤ)) *
          -(((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn hpos (fun x => ((deriv h x : ℝ) : ℂ)) n) =
        (Complex.I * (n : ℂ))⁻¹ * fourierCoeffOn hpos (fun x => ((deriv h x : ℝ) : ℂ)) n := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hpi, hnC, hI]
  rw [hsimp, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hnR]

private lemma norm_coeff_iteratedDeriv :
    ∀ (k : ℕ) (h : ℝ → ℝ),
      Function.Periodic h (2 * Real.pi) → ContDiff ℝ k h →
      ∀ n : ℕ, n ≠ 0 →
        (n : ℝ) ^ k * ‖coeff (fun x => (h x : ℂ)) (n : ℤ)‖ =
          ‖coeff (fun x => ((iteratedDeriv k h x : ℝ) : ℂ)) (n : ℤ)‖ := by
  intro k
  induction k with
  | zero =>
    intro h _ _ n _
    simp
  | succ k ih =>
    intro h hp hcd n hn
    have h1 : ContDiff ℝ 1 h := hcd.of_le (by norm_cast; omega)
    have hd_cd : ContDiff ℝ k (deriv h) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hcd
      exact hcd.2.2
    have hd_per : Function.Periodic (deriv h) (2 * Real.pi) := periodic_deriv hp
    have hstep := norm_coeff_eq_norm_coeff_deriv hp h1 hn
    have hind := ih (deriv h) hd_per hd_cd n hn
    have hit : iteratedDeriv (k + 1) h = iteratedDeriv k (deriv h) := iteratedDeriv_succ'
    rw [hit, ← hind, pow_succ, mul_assoc, hstep]

private lemma tendsto_norm_coeff_zero {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ => ‖coeff (fun x => (g x : ℂ)) (n : ℤ)‖) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hgC : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg
  have hbound : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖(g x : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgC.continuousOn
    exact ⟨C, hC⟩
  obtain ⟨C, hC⟩ := hbound
  have hL2 : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      constructor
      simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    refine MemLp.of_bound hgC.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x ⟨hx.1.le, hx.2⟩
  have hsum : Summable (fun i : ℤ => ‖fourierCoeffOn hpos (fun x => (g x : ℂ)) i‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hpos hL2).summable
  have hsumN : Summable (fun n : ℕ => ‖coeff (fun x => (g x : ℂ)) (n : ℤ)‖ ^ 2) :=
    hsum.comp_injective Int.ofNat_injective
  have ht2 : Tendsto (fun n : ℕ => ‖coeff (fun x => (g x : ℂ)) (n : ℤ)‖ ^ 2) atTop (𝓝 0) :=
    hsumN.tendsto_atTop_zero
  have ht := (Real.continuous_sqrt.tendsto 0).comp ht2
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

private theorem main_proof : type_of% @OMA.S_mo_338042.main := by
  intro k f g _hf hg hcdf hcdg
  let h : ℝ → ℝ := fun x => f (g x)
  have hper : Function.Periodic h (2 * Real.pi) := fun x => by
    show f (g (x + 2 * Real.pi)) = f (g x)
    rw [hg x]
  have hcd : ContDiff ℝ k h := hcdf.comp hcdg
  have hcont : Continuous (iteratedDeriv k h) := hcd.continuous_iteratedDeriv k le_rfl
  have ht := tendsto_norm_coeff_zero hcont
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  exact (norm_coeff_iteratedDeriv k h hper hcd n hn).symm

end OMA.S_mo_338042

theorem OMA.solution : type_of% @OMA.S_mo_338042.main :=
  OMA.S_mo_338042.main_proof
