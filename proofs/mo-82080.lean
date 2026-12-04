import OMAStatements.S_mo_82080

open AlgebraicGeometry Filter Polynomial

namespace MO82080

noncomputable section

abbrev Ambient := ℂ × (ℂ × ℂ)
abbrev YPolynomials := Polynomial ℂ
abbrev YZPolynomials := Polynomial YPolynomials
abbrev Coordinates := Polynomial YZPolynomials

instance coordinatesCommRing : CommRing Coordinates :=
  @Polynomial.commRing YZPolynomials
    (@Polynomial.commRing YPolynomials (@Polynomial.commRing ℂ inferInstance))

def center : Ambient := (0, (0, 1))

def evalYZ (y z : ℂ) : YZPolynomials →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom y) z

def evalCoordinates (q : Ambient) : Coordinates →+* ℂ :=
  Polynomial.eval₂RingHom (evalYZ q.1 q.2.2) q.2.1

private theorem continuous_eval₂ {P X : Type*} [Semiring P]
    [TopologicalSpace X] (g : X → P →+* ℂ) (f : X → ℂ)
    (hf : Continuous f) (hg : ∀ a, Continuous fun q => g q a) (p : Polynomial P) :
    Continuous fun q => Polynomial.eval₂ (g q) (f q) p := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
  exact continuous_finsetSum _ fun n _ => (hg _).mul (hf.pow n)

theorem continuous_evalCoordinates (p : Coordinates) : Continuous fun q => evalCoordinates q p := by
  apply continuous_eval₂
  · exact continuous_fst.comp continuous_snd
  · intro a
    apply continuous_eval₂
    · exact continuous_snd.comp continuous_snd
    · intro b
      exact continuous_eval₂ (fun _ => RingHom.id ℂ) Prod.fst continuous_fst
        (fun _ => continuous_const) b

private theorem analytic_eval₂ {P V : Type*} [Semiring P] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (g : V → P →+* ℂ) (f : V → ℂ) (c : V)
    (hf : AnalyticAt ℂ f c) (hg : ∀ a, AnalyticAt ℂ (fun q => g q a) c)
    (p : Polynomial P) : AnalyticAt ℂ (fun q => Polynomial.eval₂ (g q) (f q) p) c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using hp.fun_add hq
  | monomial n a => simpa only [Polynomial.eval₂_monomial] using (hg a).fun_mul (hf.fun_pow n)

theorem analyticAt_evalCoordinates (p : Coordinates) (c : Ambient) :
    AnalyticAt ℂ (fun q => evalCoordinates q p) c := by
  have sndAnalytic : AnalyticAt ℂ (fun q : Ambient => q.2) c := analyticAt_snd
  have xAnalytic : AnalyticAt ℂ (fun q : Ambient => q.2.1) c :=
    (analyticAt_fst (p := c.2)).fun_comp sndAnalytic
  have zAnalytic : AnalyticAt ℂ (fun q : Ambient => q.2.2) c :=
    (analyticAt_snd (p := c.2)).fun_comp sndAnalytic
  apply analytic_eval₂ _ _ _ xAnalytic
  intro a
  apply analytic_eval₂ _ _ _ zAnalytic
  intro b
  apply analytic_eval₂ (fun _ => RingHom.id ℂ) _ _ analyticAt_fst _ b
  intro t
  exact analyticAt_const

def pointIdeal : Ideal Coordinates := RingHom.ker (evalCoordinates center)

instance pointIdeal_isPrime : pointIdeal.IsPrime :=
  RingHom.ker_isPrime (evalCoordinates center)

abbrev AlgLocal := Localization.AtPrime pointIdeal
abbrev ComplexGerm := Filter.Germ (nhds center) ℂ

/-- The algebraic local ring of affine three-space at the point of evaluation. -/
def actualStalkIso :
    (Spec (CommRingCat.of Coordinates)).presheaf.stalk
      (⟨pointIdeal, inferInstance⟩ : PrimeSpectrum Coordinates) ≅ CommRingCat.of AlgLocal :=
  Spec.stalkIso (CommRingCat.of Coordinates) ⟨pointIdeal, inferInstance⟩

def polynomialFunctions : Coordinates →+* (Ambient → ℂ) where
  toFun a q := evalCoordinates q a
  map_zero' := funext fun q => map_zero _
  map_one' := funext fun q => map_one _
  map_add' a b := funext fun q => map_add _ _ _
  map_mul' a b := funext fun q => map_mul _ _ _

def polynomialGerm : Coordinates →+* ComplexGerm :=
  (Filter.Germ.coeRingHom (nhds center)).comp polynomialFunctions

private lemma notZeroAtCenter (s : pointIdeal.primeCompl) :
    evalCoordinates center s ≠ 0 := s.property

theorem eventually_denominator_ne_zero (s : pointIdeal.primeCompl) :
    ∀ᶠ q in nhds center, evalCoordinates q s ≠ 0 :=
  (continuous_evalCoordinates s).continuousAt.eventually_ne
    (notZeroAtCenter s)

theorem analytic_fraction_at_center (a : Coordinates) (s : pointIdeal.primeCompl) :
    AnalyticAt ℂ (fun q => evalCoordinates q a / evalCoordinates q s) center := by
  exact (analyticAt_evalCoordinates a center).div (analyticAt_evalCoordinates s center)
    (notZeroAtCenter s)

private theorem polynomialGerm_denominator_unit (s : pointIdeal.primeCompl) :
    IsUnit (polynomialGerm s) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(fun q => (evalCoordinates q s)⁻¹ : Ambient → ℂ), ?_⟩
  change (↑(fun q => evalCoordinates q s * (evalCoordinates q s)⁻¹) : ComplexGerm) =
    (↑(fun _ : Ambient => (1 : ℂ)) : ComplexGerm)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [eventually_denominator_ne_zero s] with q hq
  exact mul_inv_cancel₀ hq

/-- The canonical inclusion from the algebraic local ring into germs of complex-valued functions. -/
def algebraicGerm : AlgLocal →+* ComplexGerm :=
  IsLocalization.lift (g := polynomialGerm) polynomialGerm_denominator_unit

@[simp]
theorem algebraicGerm_polynomial (a : Coordinates) :
    algebraicGerm (algebraMap Coordinates AlgLocal a) = polynomialGerm a :=
  IsLocalization.lift_eq polynomialGerm_denominator_unit a

theorem algebraicGerm_fraction (a : Coordinates) (s : pointIdeal.primeCompl) :
    algebraicGerm (IsLocalization.mk' AlgLocal a s) =
      (↑(fun q => evalCoordinates q a / evalCoordinates q s) : ComplexGerm) := by
  have hu : IsUnit (polynomialGerm s) := polynomialGerm_denominator_unit s
  apply hu.mul_left_injective
  change algebraicGerm (IsLocalization.mk' AlgLocal a s) * polynomialGerm s =
    (↑(fun q => evalCoordinates q a / evalCoordinates q s) : ComplexGerm) * polynomialGerm s
  rw [← algebraicGerm_polynomial s, ← map_mul, IsLocalization.mk'_spec, algebraicGerm_polynomial]
  rw [algebraicGerm_polynomial]
  change (↑(fun q => evalCoordinates q a) : ComplexGerm) =
    ↑(fun q => (evalCoordinates q a / evalCoordinates q s) * evalCoordinates q s)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [eventually_denominator_ne_zero s] with q hq
  exact (div_mul_cancel₀ _ hq).symm

def xCoordinate : Coordinates := Polynomial.X
def yCoordinate : Coordinates := Polynomial.C (Polynomial.C Polynomial.X)

def witness : Coordinates := xCoordinate * yCoordinate ^ 2

@[simp] theorem eval_xCoordinate (q : Ambient) : evalCoordinates q xCoordinate = q.2.1 := by
  simp [xCoordinate, evalCoordinates]

@[simp] theorem eval_yCoordinate (q : Ambient) : evalCoordinates q yCoordinate = q.1 := by
  simp [yCoordinate, evalCoordinates, evalYZ]

@[simp] theorem eval_witness (q : Ambient) : evalCoordinates q witness = q.2.1 * q.1 ^ 2 := by
  simp [witness]

theorem witness_not_divisible :
    ¬ (algebraMap Coordinates AlgLocal xCoordinate) ^ 2 ∣
      algebraMap Coordinates AlgLocal witness := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective pointIdeal.primeCompl a
  have hinj : Function.Injective (algebraMap Coordinates AlgLocal) :=
    IsLocalization.injective AlgLocal pointIdeal.primeCompl_le_nonZeroDivisors
  have hp : witness * (s : Coordinates) = xCoordinate ^ 2 * p := by
    apply hinj
    rw [map_mul, ha, mul_assoc, IsLocalization.mk'_spec, map_mul, map_pow]
  have hp' : yCoordinate ^ 2 * (s : Coordinates) = xCoordinate * p := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := YZPolynomials))
    simpa [witness, xCoordinate, pow_two, mul_assoc] using hp
  have hc := congrArg Polynomial.constantCoeff hp'
  have ys :
      (Polynomial.C (Polynomial.X : YPolynomials) : YZPolynomials) ^ 2 *
        Polynomial.constantCoeff (s : Coordinates) = 0 := by
    simpa [xCoordinate, yCoordinate, map_mul, map_pow] using hc
  have zeroCoeff : Polynomial.constantCoeff (s : Coordinates) = 0 := by
    exact (mul_eq_zero.mp ys).resolve_left (pow_ne_zero _ (by simp [Polynomial.X_ne_zero]))
  apply notZeroAtCenter s
  change Polynomial.eval₂ (evalYZ 0 1) 0 (s : Coordinates) = 0
  rw [Polynomial.eval₂_at_zero]
  change evalYZ 0 1 (Polynomial.constantCoeff (s : Coordinates)) = 0
  rw [zeroCoeff, map_zero]

end

end MO82080

open Filter
open scoped Topology

namespace MO82080

/-- Evaluate a polynomial in `z` whose coefficients are polynomials in `t`. -/
noncomputable def evalBivariate (p : Polynomial (Polynomial ℂ)) (t z : ℂ) : ℂ :=
  p.eval₂ (Polynomial.evalRingHom t) z

private theorem eval_specialize (p : Polynomial (Polynomial ℂ))
    (q : Polynomial ℂ) (t : ℂ) :
    (p.eval q).eval t = evalBivariate p t (q.eval t) := by
  simpa only [evalBivariate, Polynomial.coe_evalRingHom] using
    (Polynomial.eval₂_at_apply (p := p) (Polynomial.evalRingHom t) q).symm

private theorem analytic_exp_graph (p : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ) :
    AnalyticOnNhd ℂ (fun t => evalBivariate p t (Complex.exp t + s.eval t)) Set.univ := by
  intro t _
  have hs : AnalyticAt ℂ (fun y => s.eval y) t :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) s) t (Set.mem_univ t)
  have hexp : AnalyticAt ℂ (fun y => Complex.exp y + s.eval y) t :=
    analyticAt_cexp.add hs
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [evalBivariate, Polynomial.eval₂_add] using hp.fun_add hq
  | monomial n a =>
    have ha : AnalyticAt ℂ (fun y => a.eval y) t :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) a) t (Set.mem_univ t)
    simpa only [evalBivariate, Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom]
      using ha.fun_mul (hexp.fun_pow n)

private theorem eq_zero_of_vanishes_on_entire_exp_graph
    (p : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ)
    (h : ∀ t : ℂ, evalBivariate p t (Complex.exp t + s.eval t) = 0) : p = 0 := by
  have hPeriod : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hspecial (a : ℂ) : p.eval (Polynomial.C (Complex.exp a) + s) = 0 := by
    let points : ℕ → ℂ := fun n => a + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hpoints : Function.Injective points := by
      intro i j hij
      have heq : (i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := add_left_cancel hij
      exact_mod_cast (mul_right_cancel₀ hPeriod heq)
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hpoints).mono
    rintro _ ⟨n, rfl⟩
    have hvalue : Complex.exp (points n) = Complex.exp a := by
      simp only [points, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    change (p.eval (Polynomial.C (Complex.exp a) + s)).eval (points n) = 0
    simpa only [eval_specialize, Polynomial.eval_add, Polynomial.eval_C, hvalue]
      using h (points n)
  have hrow (t : ℂ) : p.map (Polynomial.evalRingHom t) = 0 := by
    let values : ℝ → ℂ := fun a => Complex.exp (a : ℂ) + s.eval t
    have hvalues : Function.Injective values := by
      intro a b hab
      have heq : Complex.exp (a : ℂ) = Complex.exp (b : ℂ) := add_right_cancel hab
      apply Real.exp_injective
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_exp] using heq)
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hvalues).mono
    rintro _ ⟨a, rfl⟩
    change (p.map (Polynomial.evalRingHom t)).eval (values a) = 0
    rw [Polynomial.eval_map]
    change evalBivariate p t (values a) = 0
    have hzero := congrArg (Polynomial.eval t) (hspecial (a : ℂ))
    simpa only [values, eval_specialize,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_zero] using hzero
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply Polynomial.zero_of_eval_zero
  intro t
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff n) (hrow t)
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom] using hcoeff

/-- Adding any polynomial to the exponential still gives a Zariski dense analytic germ. -/
theorem eq_zero_of_eventually_zero_exp_graph
    (p : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ) (center : ℂ)
    (h : ∀ᶠ t in 𝓝 center, evalBivariate p t (Complex.exp t + s.eval t) = 0) : p = 0 := by
  apply eq_zero_of_vanishes_on_entire_exp_graph p s
  have hzero := (analytic_exp_graph p s).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ center) h
  intro t
  exact hzero (Set.mem_univ t)

/-- A bivariate polynomial that vanishes on an open disk of the exponential graph is zero. -/
theorem eq_zero_of_zero_on_exp_graph_ball (p : Polynomial (Polynomial ℂ))
    (center : ℂ) {radius : ℝ} (hr : 0 < radius)
    (h : ∀ t ∈ Metric.ball center radius, evalBivariate p t (Complex.exp t) = 0) : p = 0 := by
  apply eq_zero_of_eventually_zero_exp_graph p 0 center
  filter_upwards [Metric.ball_mem_nhds center hr] with t ht
  simpa only [Polynomial.eval_zero, add_zero] using h t ht

end MO82080

open MeasureTheory Set
open scoped Topology

namespace MO82080

theorem integrableOn_ball_norm_rpow_iff (r s : ℝ) (hr : 0 < r) :
    IntegrableOn (fun p : ℂ × ℂ => ‖p‖ ^ s) (Metric.ball 0 r) volume ↔ -4 < s := by
  letI : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    norm_num [Module.finrank_prod, Complex.finrank_real_complex]
  rw [MeasureTheory.integrableOn_fun_norm_addHaar
    (volume : Measure (ℂ × ℂ)) (f := fun t : ℝ => t ^ s), hdim]
  have heq : EqOn (fun t : ℝ => t ^ (4 - 1 : ℕ) • t ^ s)
      (fun t : ℝ => t ^ (3 + s)) (Ioo 0 r) := by
    intro t ht
    have htpos : 0 < t := ht.1
    change t ^ (3 : ℕ) * t ^ s = t ^ (3 + s)
    rw [Real.rpow_add htpos 3 s]
    norm_num
  rw [integrableOn_congr_fun heq measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

theorem integrableOn_ball_norm_inv_sq (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun p : ℂ × ℂ => (‖p‖ ^ (2 : ℕ))⁻¹) (Metric.ball 0 r) volume := by
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
    (integrableOn_ball_norm_rpow_iff r (-2) hr).2 (by norm_num)

theorem not_integrableOn_ball_norm_inv_fourth (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn (fun p : ℂ × ℂ => (‖p‖ ^ (4 : ℕ))⁻¹) (Metric.ball 0 r) volume := by
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
    mt (integrableOn_ball_norm_rpow_iff r (-4) hr).1 (by norm_num)

noncomputable def twoCoordinateMass (p : ℂ × ℂ) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

theorem norm_sq_le_twoCoordinateMass (p : ℂ × ℂ) : ‖p‖ ^ 2 ≤ twoCoordinateMass p := by
  rw [Prod.norm_def, twoCoordinateMass]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖p.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖p.2‖]

theorem twoCoordinateMass_le_twice_norm_sq (p : ℂ × ℂ) :
    twoCoordinateMass p ≤ 2 * ‖p‖ ^ 2 := by
  rw [Prod.norm_def, twoCoordinateMass]
  have hm : 0 ≤ max ‖p.1‖ ‖p.2‖ := (norm_nonneg _).trans (le_max_left _ _)
  have h₁ : ‖p.1‖ ^ 2 ≤ max ‖p.1‖ ‖p.2‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) hm).2 (le_max_left _ _)
  have h₂ : ‖p.2‖ ^ 2 ≤ max ‖p.1‖ ‖p.2‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) hm).2 (le_max_right _ _)
  linarith

theorem integrableOn_ball_coordinate_sq_div_mass_sq (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 / (twoCoordinateMass p) ^ 2)
      (Metric.ball 0 r) volume := by
  have hm : Measurable (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 / (twoCoordinateMass p) ^ 2) := by
    unfold twoCoordinateMass
    fun_prop
  apply (integrableOn_ball_norm_inv_sq r hr).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro p
  by_cases hp : p = 0
  · simp [hp, twoCoordinateMass]
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hmass : 0 < twoCoordinateMass p :=
    (pow_pos hpn _).trans_le (norm_sq_le_twoCoordinateMass p)
  have hnum : ‖p.1‖ ^ 2 ≤ twoCoordinateMass p := by
    unfold twoCoordinateMass
    linarith [sq_nonneg ‖p.2‖]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    ‖p.1‖ ^ 2 / twoCoordinateMass p ^ 2
        ≤ twoCoordinateMass p / twoCoordinateMass p ^ 2 :=
      (div_le_div_iff_of_pos_right (pow_pos hmass _)).mpr hnum
    _ = 1 / twoCoordinateMass p := by field_simp [hmass.ne']
    _ ≤ (‖p‖ ^ (2 : ℕ))⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hpn 2) (norm_sq_le_twoCoordinateMass p)

theorem not_integrableAtFilter_nonvanishing_sq_div_mass_sq {g : ℂ × ℂ → ℂ}
    (hg : ContinuousAt g 0) (hgz : g 0 ≠ 0) :
    ¬ IntegrableAtFilter (fun p => ‖g p‖ ^ 2 / (twoCoordinateMass p) ^ 2) (𝓝 0) volume := by
  rintro ⟨s, hs, hi⟩
  let c : ℝ := ‖g 0‖ / 2
  have hn : 0 < ‖g 0‖ := norm_pos_iff.mpr hgz
  have hc : 0 < c := by dsimp [c]; linarith
  have hless : c < ‖g 0‖ := by dsimp [c]; linarith
  have hb : {p | c < ‖g p‖} ∈ 𝓝 (0 : ℂ × ℂ) :=
    hg.norm.eventually_const_lt hless
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hb)
  have hball := hi.mono_set (hsub.trans inter_subset_left)
  have hm : Measurable (fun p : ℂ × ℂ => (‖p‖ ^ (4 : ℕ))⁻¹) := by fun_prop
  apply not_integrableOn_ball_norm_inv_fourth r hr
  apply (hball.const_mul (4 / c ^ 2)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  by_cases hzero : p = 0
  · simp [hzero, twoCoordinateMass]
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hzero
  have hmass : 0 < twoCoordinateMass p :=
    (pow_pos hpn _).trans_le (norm_sq_le_twoCoordinateMass p)
  have hnum : c ^ 2 ≤ ‖g p‖ ^ 2 := by
    exact (sq_le_sq₀ hc.le (norm_nonneg _)).2 (le_of_lt (hsub hp).2)
  have hd : twoCoordinateMass p ^ 2 ≤ 4 * ‖p‖ ^ 4 := by
    calc
      twoCoordinateMass p ^ 2 ≤ (2 * ‖p‖ ^ 2) ^ 2 := by
        exact (sq_le_sq₀ hmass.le (by positivity)).2 (twoCoordinateMass_le_twice_norm_sq p)
      _ = 4 * ‖p‖ ^ 4 := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
  calc
    (‖p‖ ^ (4 : ℕ))⁻¹ = (4 / c ^ 2) * (c ^ 2 / (4 * ‖p‖ ^ 4)) := by
      field_simp [hc.ne', hpn.ne'] <;> ring
    _ ≤ (4 / c ^ 2) * (c ^ 2 / twoCoordinateMass p ^ 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hmass _) hd) (by positivity)
    _ ≤ (4 / c ^ 2) * (‖g p‖ ^ 2 / twoCoordinateMass p ^ 2) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right (pow_pos hmass _)).mpr hnum)
        (by positivity)

end MO82080

open Set Filter Metric

namespace Mo82080

noncomputable section

variable {A : Type*}

def maxSize (f g : A → ℂ) (x : A) : ℝ := max ‖f x‖ ‖g x‖

def realLogMax (f g : A → ℂ) (x : A) : ℝ := 2 * Real.log (maxSize f g x)

/-- The logarithmic weight, including its value at a common zero. -/
def logMax (f g : A → ℂ) (x : A) : EReal :=
  if maxSize f g x = 0 then ⊥ else (realLogMax f g x : EReal)

theorem maxSize_nonneg (f g : A → ℂ) (x : A) : 0 ≤ maxSize f g x :=
  (norm_nonneg _).trans (le_max_left _ _)

@[simp] theorem logMax_ne_top (f g : A → ℂ) (x : A) : logMax f g x ≠ ⊤ := by
  unfold logMax
  split <;> simp

@[simp] theorem logMax_eq_bot_iff (f g : A → ℂ) (x : A) :
    logMax f g x = ⊥ ↔ maxSize f g x = 0 := by
  unfold logMax
  split <;> simp_all

theorem upperSemicontinuous_logMax [TopologicalSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    UpperSemicontinuous (logMax f g) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro b
  induction b using EReal.rec with
  | bot =>
    simp
  | top =>
    have h : logMax f g ⁻¹' Iio (⊤ : EReal) = univ := by
      ext z
      simp [lt_top_iff_ne_top]
    rw [h]
    exact isOpen_univ
  | coe b =>
    have hd : logMax f g ⁻¹' Iio (b : EReal) =
        maxSize f g ⁻¹' Iio (Real.exp (b / 2)) := by
      ext z
      simp only [mem_preimage, mem_Iio]
      by_cases hz : maxSize f g z = 0
      · simp [logMax, hz, Real.exp_pos]
      · have hpos := lt_of_le_of_ne (maxSize_nonneg f g z) (Ne.symm hz)
        rw [logMax, if_neg hz, EReal.coe_lt_coe_iff, realLogMax, ← Real.log_lt_iff_lt_exp hpos]
        constructor <;> intro hh <;> linarith
    rw [hd]
    exact isOpen_Iio.preimage (hf.norm.max hg.norm)

private theorem local_realLogMax_submean_left {f g : ℂ → ℂ} {c : ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hfc : f c ≠ 0) (hdominates : ‖g c‖ ≤ ‖f c‖) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      (∀ z ∈ sphere c |r|, 0 < maxSize f g z) ∧
      ContinuousOn (realLogMax f g) (sphere c |r|) ∧
      realLogMax f g c ≤ Real.circleAverage (realLogMax f g) c r := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hV : f ⁻¹' ({0} : Set ℂ)ᶜ ∈ 𝓝 c :=
    (isClosed_singleton.isOpen_compl.preimage cf).mem_nhds (by simpa using hfc)
  obtain ⟨δ, hδ, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨δ, hδ, fun r hr hsmall => ?_⟩
  have hfa : ∀ z ∈ closedBall c |r|, f z ≠ 0 := by
    intro z hz
    have hh := hclosed (closedBall_subset_closedBall (by simpa [abs_of_pos hr] using hsmall.le) hz)
    simpa using hh
  have hs : ∀ z ∈ sphere c |r|, 0 < maxSize f g z := fun z hz =>
    lt_of_lt_of_le (norm_pos_iff.mpr (hfa z (sphere_subset_closedBall hz))) (le_max_left _ _)
  have hleft : ContinuousOn (fun z => Real.log ‖f z‖) (sphere c |r|) :=
    cf.norm.continuousOn.log fun z hz => norm_ne_zero_iff.mpr (hfa z (sphere_subset_closedBall hz))
  have hright : ContinuousOn (fun z => Real.log (maxSize f g z)) (sphere c |r|) :=
    (cf.norm.max cg.norm).continuousOn.log fun z hz => (hs z hz).ne'
  have hm := Real.circleAverage_mono hleft.circleIntegrable' hright.circleIntegrable'
    (fun z hz => Real.log_le_log
      (norm_pos_iff.mpr (hfa z (sphere_subset_closedBall hz))) (le_max_left _ _))
  have han : AnalyticOnNhd ℂ f (closedBall c |r|) := fun z _ => hf z
  rw [han.circleAverage_log_norm_of_ne_zero hfa] at hm
  refine ⟨hs, continuousOn_const.mul hright, ?_⟩
  change 2 * Real.log (max ‖f c‖ ‖g c‖) ≤
    Real.circleAverage (fun z => 2 * Real.log (maxSize f g z)) c r
  rw [max_eq_left hdominates]
  change (2 : ℝ) • Real.log ‖f c‖ ≤
    Real.circleAverage (fun z => (2 : ℝ) • Real.log (maxSize f g z)) c r
  rw [Real.circleAverage_fun_smul]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

private theorem local_realLogMax_submean {f g : ℂ → ℂ} {c : ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hc : logMax f g c ≠ ⊥) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      (∀ z ∈ sphere c |r|, 0 < maxSize f g z) ∧
      ContinuousOn (realLogMax f g) (sphere c |r|) ∧
      realLogMax f g c ≤ Real.circleAverage (realLogMax f g) c r := by
  have hpos : 0 < maxSize f g c :=
    lt_of_le_of_ne (maxSize_nonneg f g c) (Ne.symm (mt (logMax_eq_bot_iff f g c).mpr hc))
  rcases le_total ‖g c‖ ‖f c‖ with h | h
  · have hfc : f c ≠ 0 := by
      intro hfzero
      have hh := hpos
      change 0 < max ‖f c‖ ‖g c‖ at hh
      rw [max_eq_left h, hfzero, norm_zero] at hh
      exact (lt_irrefl 0) hh
    exact local_realLogMax_submean_left hf hg hfc h
  · have hgc : g c ≠ 0 := by
      intro hgzero
      have hh := hpos
      change 0 < max ‖f c‖ ‖g c‖ at hh
      rw [max_eq_right h, hgzero, norm_zero] at hh
      exact (lt_irrefl 0) hh
    have hsize : maxSize g f = maxSize f g := by
      funext z
      exact max_comm _ _
    have hlog : realLogMax g f = realLogMax f g := by
      funext z
      unfold realLogMax
      rw [hsize]
    simpa only [hsize, hlog] using (local_realLogMax_submean_left hg hf hgc h)

/-- The circle mean of an extended real function bounded above, expressed via its decreasing
lower truncations. For upper semicontinuous functions on a compact circle the real truncations
are bounded measurable functions, so this agrees with the extended integral. -/
def extendedCircleAverage (u : ℂ → EReal) (c : ℂ) (r : ℝ) : EReal :=
  ⨅ n : ℕ, ((Real.circleAverage (fun z => (max (u z) ((-(n : ℝ)) : EReal)).toReal) c r : ℝ) : EReal)

/-- Local submean inequality, with genuinely extended values at the poles. -/
def LocallySubmean (u : ℂ → EReal) : Prop :=
  ∀ c, ∃ δ > 0, ∀ r, 0 < r → r < δ → u c ≤ extendedCircleAverage u c r

theorem locallySubmean_logMax {f g : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) :
    LocallySubmean (logMax f g) := by
  intro c
  by_cases hc : logMax f g c = ⊥
  · refine ⟨1, zero_lt_one, fun r _ _ => ?_⟩
    rw [hc]
    exact bot_le
  obtain ⟨δ, hδ, hmean⟩ := local_realLogMax_submean hf hg hc
  refine ⟨δ, hδ, fun r hr hs => ?_⟩
  obtain ⟨hpos, hcontinuous, hbound⟩ := hmean r hr hs
  unfold extendedCircleAverage
  apply le_iInf
  intro n
  have ht (z : ℂ) (hz : z ∈ sphere c |r|) :
      (max (logMax f g z) ((-(n : ℝ)) : EReal)).toReal =
        max (realLogMax f g z) (-(n : ℝ)) := by
    rw [logMax, if_neg (hpos z hz).ne']
    have hcoe : Monotone (fun x : ℝ => (x : EReal)) :=
      fun _ _ h => EReal.coe_le_coe_iff.mpr h
    rw [← EReal.coe_neg, ← hcoe.map_max, EReal.toReal_coe]
  have hmax : ContinuousOn (fun z : ℂ => max (realLogMax f g z) (-(n : ℝ)))
      (sphere c |r|) :=
    continuous_max.comp_continuousOn (hcontinuous.prodMk
      (show ContinuousOn (fun _ : ℂ => -(n : ℝ)) (sphere c |r|) from continuousOn_const))
  have htrunc : ContinuousOn
      (fun z => (max (logMax f g z) ((-(n : ℝ)) : EReal)).toReal) (sphere c |r|) :=
    hmax.congr ht
  have havi : Real.circleAverage (realLogMax f g) c r ≤
      Real.circleAverage (fun z => (max (logMax f g z) ((-(n : ℝ)) : EReal)).toReal) c r :=
    Real.circleAverage_mono hcontinuous.circleIntegrable' htrunc.circleIntegrable' fun z hz =>
      by rw [ht z hz]; exact le_max_left _ _
  rw [logMax, if_neg (mt (logMax_eq_bot_iff f g c).mpr hc), EReal.coe_le_coe_iff]
  exact hbound.trans havi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The characterization of plurisubharmonic functions by upper semicontinuity and the local
submean inequality on all affine complex lines. -/
def Plurisubharmonic (u : V → EReal) : Prop :=
  UpperSemicontinuous u ∧ (∀ x, u x ≠ ⊤) ∧
    ∀ p v : V, LocallySubmean (fun z : ℂ => u (p + z • v))

theorem plurisubharmonic_logMax {f g : V → ℂ}
    (hf : ∀ x, AnalyticAt ℂ f x) (hg : ∀ x, AnalyticAt ℂ g x) :
    Plurisubharmonic (logMax f g) := by
  refine ⟨upperSemicontinuous_logMax (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt), logMax_ne_top _ _, ?_⟩
  intro p v
  have hline (z : ℂ) : AnalyticAt ℂ (fun t : ℂ => p + t • v) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact locallySubmean_logMax
    (f := fun z : ℂ => f (p + z • v)) (g := fun z : ℂ => g (p + z • v))
    (fun z => AnalyticAt.comp (g := f) (f := fun t : ℂ => p + t • v) (x := z)
      (hf (p + z • v)) (hline z))
    (fun z => AnalyticAt.comp (g := g) (f := fun t : ℂ => p + t • v) (x := z)
      (hg (p + z • v)) (hline z))

end

end Mo82080

open MeasureTheory Metric Set Filter
open scoped Topology

namespace MO82080

noncomputable section

abbrev Transverse := ℂ × ℂ

/-- Change to coordinates transverse to the graph of h. -/
def shear (h : ℂ → ℂ) (hh : Continuous h) : Ambient ≃ₜ Ambient where
  toFun q := (q.1, (q.2.1, q.2.2 - h q.1))
  invFun q := (q.1, (q.2.1, q.2.2 + h q.1))
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_preserves_volume (h : ℂ → ℂ) (hh : Continuous h) :
    MeasurePreserving (shear h hh) volume volume := by
  rw [Measure.volume_eq_prod ℂ Transverse]
  let g : ℂ → Transverse → Transverse := fun y p => p + ((0 : ℂ), -h y)
  have hmeas : Measurable (Function.uncurry g) := by
    change Measurable (fun q : Ambient => q.2 + ((0 : ℂ), -h q.1))
    fun_prop
  have htrans : ∀ᵐ y ∂(volume : Measure ℂ),
      Measure.map (g y) (volume : Measure Transverse) = volume := by
    apply Filter.Eventually.of_forall
    intro y
    rw [Measure.volume_eq_prod ℂ ℂ]
    exact map_add_right_eq_self _ ((0 : ℂ), -h y)
  have heq : (fun q : Ambient => (id q.1, g q.1 q.2)) = (shear h hh : Ambient → Ambient) := by
    funext q
    rcases q with ⟨y,x,z⟩
    change (y, (x + 0, z + -h y)) = (y, (x, z - h y))
    simp [sub_eq_add_neg]
  rw [← heq]
  exact (MeasurePreserving.id (volume : Measure ℂ)).skew_product hmeas htrans

theorem localIntegrability_shear (h : ℂ → ℂ) (hh : Continuous h) (q : Ambient)
    (F : Ambient → ℝ) :
    IntegrableAtFilter (F ∘ shear h hh) (nhds q) volume ↔
      IntegrableAtFilter F (nhds (shear h hh q)) volume := by
  have hf := (shear h hh).measurableEmbedding.integrableAtFilter_map_iff
    (f := F) (l := nhds q) (μ := volume)
  rw [(shear h hh).map_nhds_eq, (shear_preserves_volume h hh).map_eq] at hf
  exact hf.symm

private theorem volume_restrict_ball_ne_zero (y : ℂ) (r : ℝ) (hr : 0 < r) :
    (volume.restrict (ball y r) : Measure ℂ) ≠ 0 := by
  intro h
  have hv : 0 < (volume : Measure ℂ) (ball y r) := measure_ball_pos _ _ hr
  have hzero := congrArg (fun μ : Measure ℂ => μ univ) h
  simpa using hv.ne' (by simpa using hzero)

private theorem locally_integrable_snd_iff (F : Transverse → ℝ) (y : ℂ) (p : Transverse) :
    IntegrableAtFilter (fun q : Ambient => F q.2) (nhds (y, p)) volume ↔
      IntegrableAtFilter F (nhds p) volume := by
  constructor
  · rintro ⟨s, hs, hi⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hs
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨r', hr', hr'v⟩ := Metric.mem_nhds_iff.mp hv
    have int := hi.mono_set
      ((Set.prod_mono hru hr'v).trans huv)
    have nonzero := volume_restrict_ball_ne_zero y r hr
    refine ⟨ball p r', ball_mem_nhds p hr', ?_⟩
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at int
    exact int.of_comp_snd nonzero
  · rintro ⟨v, hv, hi⟩
    obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨ball y 1 ×ˢ ball p r,
      mem_nhds_prod_iff.mpr ⟨_, ball_mem_nhds y zero_lt_one, _, ball_mem_nhds p hr, le_rfl⟩, ?_⟩
    have hi' := hi.mono_set hrv
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    letI : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball y 1)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact hi'.comp_snd (volume.restrict (ball y 1))

def radius (h : ℂ → ℂ) (q : Ambient) : ℝ := ‖(q.2.1, q.2.2 - h q.1)‖

def graphPoint (h : ℂ → ℂ) (y : ℂ) : Ambient := (y, (0, h y))

theorem local_radius_inv_sq (h : ℂ → ℂ) (hh : Continuous h) (y : ℂ) :
    IntegrableAtFilter (fun q => ((radius h q) ^ 2)⁻¹) (nhds (graphPoint h y)) volume := by
  apply (localIntegrability_shear h hh (graphPoint h y)
    (fun q => (‖q.2‖ ^ (2 : ℕ))⁻¹)).mpr
  have hp : shear h hh (graphPoint h y) = (y, (0 : Transverse)) := by
    simp [shear, graphPoint]
  rw [hp]
  apply (locally_integrable_snd_iff (fun p : Transverse => (‖p‖ ^ (2 : ℕ))⁻¹) y 0).mpr
  exact ⟨ball 0 1, ball_mem_nhds 0 zero_lt_one, integrableOn_ball_norm_inv_sq 1 zero_lt_one⟩

theorem local_radius_inv_fourth_not (h : ℂ → ℂ) (hh : Continuous h) (y : ℂ) :
    ¬ IntegrableAtFilter (fun q => ((radius h q) ^ 4)⁻¹) (nhds (graphPoint h y)) volume := by
  intro hI
  have int := (localIntegrability_shear h hh (graphPoint h y)
    (fun q => (‖q.2‖ ^ (4 : ℕ))⁻¹)).mp hI
  have hp : shear h hh (graphPoint h y) = (y, (0 : Transverse)) := by
    simp [shear, graphPoint]
  rw [hp] at int
  obtain ⟨v, hv, hvI⟩ :=
    (locally_integrable_snd_iff (fun p : Transverse => (‖p‖ ^ (4 : ℕ))⁻¹) y 0).mp int
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hv
  exact not_integrableOn_ball_norm_inv_fourth r hr (hvI.mono_set hsub)

theorem not_integrable_nonzero_at_graph (h : ℂ → ℂ) (hh : Continuous h) (y : ℂ)
    {f : Ambient → ℂ} (hf : ContinuousAt f (graphPoint h y)) (hn : f (graphPoint h y) ≠ 0) :
    ¬ IntegrableAtFilter (fun q => ‖f q‖ ^ 2 / radius h q ^ 4)
      (nhds (graphPoint h y)) volume := by
  rintro ⟨s, hs, hi⟩
  let c := ‖f (graphPoint h y)‖ / 2
  have hc : 0 < c := by
    exact half_pos (norm_pos_iff.mpr hn)
  have hlt : c < ‖f (graphPoint h y)‖ := half_lt_self (norm_pos_iff.mpr hn)
  have hnbr : {q | c < ‖f q‖} ∈ nhds (graphPoint h y) :=
    hf.norm.eventually_const_lt hlt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hnbr)
  have hint := hi.mono_set (hsub.trans inter_subset_left)
  have hm : Measurable (fun q => (radius h q ^ (4 : ℕ))⁻¹) := by
    unfold radius
    fun_prop
  apply local_radius_inv_fourth_not h hh y
  refine ⟨ball (graphPoint h y) r, ball_mem_nhds _ hr,
    (hint.const_mul (c ^ 2)⁻¹).mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
  have hnum : c ^ 2 ≤ ‖f q‖ ^ 2 := by
    gcongr
    exact le_of_lt (hsub hq).2
  have hden : 0 ≤ (radius h q) ^ (4 : ℕ) := pow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hden), div_eq_mul_inv, ← mul_assoc]
  have hmul : 1 ≤ (c ^ 2)⁻¹ * ‖f q‖ ^ 2 := by
    calc
      1 = (c ^ 2)⁻¹ * c ^ 2 := (inv_mul_cancel₀ (pow_ne_zero _ hc.ne')).symm
      _ ≤ (c ^ 2)⁻¹ * ‖f q‖ ^ 2 := mul_le_mul_of_nonneg_left hnum (by positivity)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hden)

end

end MO82080

open MeasureTheory
open scoped Topology

namespace MO82080

private theorem witness_div_bound_one {a b x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ 2 * b) :
    x ^ 2 * y ^ 4 / (a ^ 4 * b ^ 4) ≤ 16 * (a ^ 2)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb] <;> positivity
  have ha' : 0 < a := lt_of_le_of_ne (hx.trans hxa) (fun heq : 0 = a => ha heq.symm)
  have hb' : 0 < b := by
    have hb₀ : 0 ≤ b := by linarith
    exact lt_of_le_of_ne hb₀ (fun heq : 0 = b => hb heq.symm)
  have hden : 0 < a ^ 4 * b ^ 4 := by positivity
  have hnum : x ^ 2 * y ^ 4 ≤ a ^ 2 * (2 * b) ^ 4 :=
    mul_le_mul (pow_le_pow_left₀ hx hxa 2) (pow_le_pow_left₀ hy hyb 4)
      (pow_nonneg hy _) (sq_nonneg a)
  calc
    x ^ 2 * y ^ 4 / (a ^ 4 * b ^ 4) ≤ a ^ 2 * (2 * b) ^ 4 / (a ^ 4 * b ^ 4) :=
      (div_le_div_iff_of_pos_right hden).2 hnum
    _ = 16 * (a ^ 2)⁻¹ := by field_simp [ha, hb] <;> ring

private theorem witness_div_bound {a b x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hxb : x ≤ b)
    (hyab : y ≤ 2 * max a b) :
    x ^ 2 * y ^ 4 / (a ^ 4 * b ^ 4) ≤ 16 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹) := by
  have ha : 0 ≤ (a ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg a)
  have hb : 0 ≤ (b ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg b)
  rcases le_total a b with hab | hab
  · have hyb : y ≤ 2 * b := by simpa only [max_eq_right hab] using hyab
    exact (witness_div_bound_one hx hy hxa hyb).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (by norm_num))
  · have hya : y ≤ 2 * a := by simpa only [max_eq_left hab] using hyab
    have h := witness_div_bound_one hx hy hxb hya
    rw [mul_comm (b ^ 4) (a ^ 4)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (by norm_num))

theorem witness_kernel_pointwise (q : Ambient) :
    ‖q.2.1 * q.1 ^ 2‖ ^ 2 /
        (radius Complex.exp q ^ 4 * radius (fun y => Complex.exp y + y) q ^ 4) ≤
      16 * ((radius Complex.exp q ^ 2)⁻¹ +
        (radius (fun y => Complex.exp y + y) q ^ 2)⁻¹) := by
  let u : ℂ := q.2.2 - Complex.exp q.1
  let v : ℂ := q.2.2 - (Complex.exp q.1 + q.1)
  let a := radius Complex.exp q
  let b := radius (fun y => Complex.exp y + y) q
  have hx₁ : ‖q.2.1‖ ≤ a := by
    change ‖q.2.1‖ ≤ ‖(q.2.1, u)‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hx₂ : ‖q.2.1‖ ≤ b := by
    change ‖q.2.1‖ ≤ ‖(q.2.1, v)‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hu : ‖u‖ ≤ a := by
    change ‖u‖ ≤ ‖(q.2.1, u)‖
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hv : ‖v‖ ≤ b := by
    change ‖v‖ ≤ ‖(q.2.1, v)‖
    rw [Prod.norm_def]
    exact le_max_right _ _
  have huv : u - v = q.1 := by dsimp [u, v]; ring
  have hy : ‖q.1‖ ≤ 2 * max a b := by
    calc
      ‖q.1‖ = ‖u - v‖ := by rw [huv]
      _ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ max a b + max a b :=
        add_le_add (hu.trans (le_max_left _ _)) (hv.trans (le_max_right _ _))
      _ = 2 * max a b := by ring
  have h := witness_div_bound (norm_nonneg q.2.1) (norm_nonneg q.1) hx₁ hx₂ hy
  change ‖q.2.1 * q.1 ^ 2‖ ^ 2 / (a ^ 4 * b ^ 4) ≤ 16 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹)
  simpa only [norm_mul, norm_pow, mul_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using h

theorem local_witness_integrable :
    IntegrableAtFilter
      (fun q : Ambient => ‖q.2.1 * q.1 ^ 2‖ ^ 2 /
        (radius Complex.exp q ^ 4 * radius (fun y => Complex.exp y + y) q ^ 4))
      (𝓝 center) volume := by
  have h₁ := local_radius_inv_sq Complex.exp Complex.continuous_exp 0
  have h₂ := local_radius_inv_sq (fun y => Complex.exp y + y)
    (Complex.continuous_exp.add continuous_id) 0
  have hc₁ : graphPoint Complex.exp 0 = center := by simp [graphPoint, center]
  have hc₂ : graphPoint (fun y => Complex.exp y + y) 0 = center := by simp [graphPoint, center]
  rw [hc₁] at h₁
  rw [hc₂] at h₂
  obtain ⟨s, hs, hi⟩ := h₁.add h₂
  have hm : Measurable (fun q : Ambient => ‖q.2.1 * q.1 ^ 2‖ ^ 2 /
      (radius Complex.exp q ^ 4 * radius (fun y => Complex.exp y + y) q ^ 4)) := by
    unfold radius
    fun_prop
  refine ⟨s, hs, (hi.const_mul (16 : ℝ)).mono' hm.aestronglyMeasurable ?_⟩
  refine Filter.Eventually.of_forall fun q => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg
    (by positivity : 0 ≤ radius Complex.exp q ^ 4)
    (by positivity : 0 ≤ radius (fun y => Complex.exp y + y) q ^ 4)))]
  exact witness_kernel_pointwise q

end MO82080

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MO82080

noncomputable section

def logWeight (h : ℂ → ℂ) : Ambient → EReal :=
  Mo82080.logMax (fun q => q.2.1) (fun q => q.2.2 - h q.1)

/-- The density |F|² exp(-2u), with the usual extended-value convention. -/
def weightDensity (u : Ambient → EReal) (F : Ambient → ℂ) (q : Ambient) : ℝ≥0∞ :=
  ENNReal.ofReal (‖F q‖ ^ 2) * (EReal.exp (2 * u q))⁻¹

def multiplierIntegrable (u : Ambient → EReal) (F : Ambient → ℂ) : Prop :=
  ∃ s ∈ nhds center, (∫⁻ q in s, weightDensity u F q) ≠ ⊤

private theorem exp_logWeight (h : ℂ → ℂ) (q : Ambient) :
    EReal.exp (logWeight h q) = (ENNReal.ofReal (radius h q)) ^ 2 := by
  have hd : Mo82080.maxSize (fun q : Ambient => q.2.1) (fun q => q.2.2 - h q.1) q =
      radius h q := by rfl
  unfold logWeight Mo82080.logMax
  rw [hd]
  by_cases hr : radius h q = 0
  · simp [hr]
  · rw [if_neg hr, EReal.exp_coe]
    have hpos : 0 < radius h q := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hf : Mo82080.realLogMax (fun q : Ambient => q.2.1) (fun q => q.2.2 - h q.1) q =
        Real.log (radius h q) + Real.log (radius h q) := by
      unfold Mo82080.realLogMax
      rw [hd]
      ring
    rw [hf, Real.exp_add, Real.exp_log hpos, ← pow_two, ENNReal.ofReal_pow hpos.le]

private theorem exp_twice_logWeight (h : ℂ → ℂ) (q : Ambient) :
    EReal.exp (2 * logWeight h q) = ENNReal.ofReal (radius h q ^ 4) := by
  have hr : 0 ≤ radius h q := norm_nonneg _
  rw [show (2 : EReal) = ((2 : ℕ) : EReal) by norm_num, EReal.exp_nmul, exp_logWeight,
    ← pow_mul]
  exact (ENNReal.ofReal_pow hr 4).symm

private theorem exp_twice_add_logWeight (h k : ℂ → ℂ) (q : Ambient) :
    EReal.exp (2 * (logWeight h q + logWeight k q)) =
      ENNReal.ofReal (radius h q ^ 4 * radius k q ^ 4) := by
  have hadd (a b : EReal) :
      EReal.exp (2 * (a + b)) = EReal.exp (2 * a) * EReal.exp (2 * b) := by
    simp only [show (2 : EReal) = ((2 : ℕ) : EReal) by norm_num,
      EReal.exp_nmul, EReal.exp_add, mul_pow]
  rw [hadd, exp_twice_logWeight, exp_twice_logWeight, ENNReal.ofReal_mul (by positivity)]

private theorem x_ne_zero_ae : ∀ᵐ q : Ambient ∂volume, q.2.1 ≠ 0 := by
  rw [Measure.volume_eq_prod ℂ Transverse]
  apply (Measure.ae_prod_iff_ae_ae (p := fun q : Ambient => q.2.1 ≠ 0)
    ((isClosed_singleton.preimage (continuous_fst.comp continuous_snd)).measurableSet.compl)).mpr
  apply Filter.Eventually.of_forall
  intro y
  rw [Measure.volume_eq_prod ℂ ℂ]
  apply (Measure.ae_prod_iff_ae_ae (p := fun q : Transverse => q.1 ≠ 0)
    ((isClosed_singleton.preimage continuous_fst).measurableSet.compl)).mpr
  have hz : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := (volume : Measure ℂ).ae_ne 0
  exact hz.mono fun x hx => Filter.Eventually.of_forall fun z => hx

private theorem radius_pos_of_x_ne_zero (h : ℂ → ℂ) (q : Ambient) (hq : q.2.1 ≠ 0) :
    0 < radius h q := by
  exact norm_pos_iff.mpr fun he => hq (congrArg Prod.fst he)

private theorem multiplierIntegrable_iff_real (u : Ambient → EReal) (F : Ambient → ℂ)
    {d : Ambient → ℝ} (hd : Measurable (weightDensity u F))
    (hf : ∀ᵐ q ∂(volume : Measure Ambient), weightDensity u F q ≠ ⊤)
    (he : ∀ q, (weightDensity u F q).toReal = d q) :
    multiplierIntegrable u F ↔ IntegrableAtFilter d (nhds center) volume := by
  unfold multiplierIntegrable IntegrableAtFilter IntegrableOn
  refine exists_congr fun s => and_congr_right fun _ => ?_
  simpa only [he] using (integrable_toReal_iff hd.aemeasurable (ae_restrict_le hf)
    (μ := (volume : Measure Ambient).restrict s)).symm

theorem multiplierIntegrable_logWeight_iff (h : ℂ → ℂ) (hh : Continuous h)
    (F : Ambient → ℂ) (hF : Measurable F) :
    multiplierIntegrable (logWeight h) F ↔
      IntegrableAtFilter (fun q => ‖F q‖ ^ 2 / radius h q ^ 4) (nhds center) volume := by
  have he (q : Ambient) : weightDensity (logWeight h) F q =
      ENNReal.ofReal (‖F q‖ ^ 2) * (ENNReal.ofReal (radius h q ^ 4))⁻¹ := by
    rw [weightDensity, exp_twice_logWeight]
  apply multiplierIntegrable_iff_real
  · rw [show weightDensity (logWeight h) F = (fun q =>
        ENNReal.ofReal (‖F q‖ ^ 2) * (ENNReal.ofReal (radius h q ^ 4))⁻¹) from funext he]
    unfold radius
    fun_prop
  · filter_upwards [x_ne_zero_ae] with q hq
    rw [he]
    have hpos := pow_pos (radius_pos_of_x_ne_zero h q hq) 4
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')
  · intro q
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

theorem multiplierIntegrable_add_logWeight_iff (h k : ℂ → ℂ)
    (hh : Continuous h) (hk : Continuous k) (F : Ambient → ℂ) (hF : Measurable F) :
    multiplierIntegrable (fun q => logWeight h q + logWeight k q) F ↔
      IntegrableAtFilter (fun q => ‖F q‖ ^ 2 / (radius h q ^ 4 * radius k q ^ 4))
        (nhds center) volume := by
  have he (q : Ambient) : weightDensity (fun q => logWeight h q + logWeight k q) F q =
      ENNReal.ofReal (‖F q‖ ^ 2) * (ENNReal.ofReal (radius h q ^ 4 * radius k q ^ 4))⁻¹ := by
    rw [weightDensity, exp_twice_add_logWeight]
  apply multiplierIntegrable_iff_real
  · rw [show weightDensity (fun q => logWeight h q + logWeight k q) F = (fun q =>
        ENNReal.ofReal (‖F q‖ ^ 2) *
          (ENNReal.ofReal (radius h q ^ 4 * radius k q ^ 4))⁻¹) from funext he]
    unfold radius
    fun_prop
  · filter_upwards [x_ne_zero_ae] with q hq
    rw [he]
    have hpos := mul_pos (pow_pos (radius_pos_of_x_ne_zero h q hq) 4)
      (pow_pos (radius_pos_of_x_ne_zero k q hq) 4)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')
  · intro q
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

end

end MO82080

namespace MO82080

noncomputable section

/-- The weight defined on the actual ambient space is plurisubharmonic when the graphing
function is entire. -/
theorem logWeight_psh (h : ℂ → ℂ) (hh : ∀ w, AnalyticAt ℂ h w) :
    Mo82080.Plurisubharmonic (logWeight h) := by
  unfold logWeight
  apply Mo82080.plurisubharmonic_logMax
  · intro q
    let xProjection : Ambient →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
    exact xProjection.analyticAt q
  · intro q
    let yProjection : Ambient →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
    let zProjection : Ambient →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
    have hy : AnalyticAt ℂ (fun v : Ambient => v.1) q := yProjection.analyticAt q
    have hz : AnalyticAt ℂ (fun v : Ambient => v.2.2) q := zProjection.analyticAt q
    have hcomp : AnalyticAt ℂ (fun v : Ambient => h v.1) q :=
      AnalyticAt.comp (g := h) (f := fun v : Ambient => v.1) (x := q) (hh q.1) hy
    exact hz.sub hcomp

private theorem analyticAt_complex_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.exp_analytic z

theorem logWeight_exp_psh : Mo82080.Plurisubharmonic (logWeight Complex.exp) :=
  logWeight_psh _ analyticAt_complex_exp

theorem logWeight_exp_add_id_psh :
    Mo82080.Plurisubharmonic (logWeight (fun y : ℂ => Complex.exp y + y)) :=
  logWeight_psh _ fun y => (analyticAt_complex_exp y).add analyticAt_id

end

end MO82080

open MeasureTheory Metric Filter Set Polynomial
open scoped ENNReal Topology

namespace MO82080

noncomputable section

def admissibleAlgebraicGerms (u : Ambient → EReal) : Set AlgLocal :=
  {a | ∃ F : Ambient → ℂ, algebraicGerm a = (F : ComplexGerm) ∧ multiplierIntegrable u F}

private theorem integrable_germ_invariant (u : Ambient → EReal) {F G : Ambient → ℂ}
    (he : (F : ComplexGerm) = (G : ComplexGerm)) :
    multiplierIntegrable u F → multiplierIntegrable u G := by
  rintro ⟨s, hs, hint⟩
  have hfg : {q | F q = G q} ∈ nhds center := Filter.Germ.coe_eq.mp he
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hfg)
  refine ⟨ball center r, ball_mem_nhds _ hr, ?_⟩
  have hd : EqOn (weightDensity u F) (weightDensity u G) (ball center r) :=
    fun q hq => by
      have hv : F q = G q := (hsub hq).2
      rw [weightDensity, weightDensity, hv]
  rw [← setLIntegral_congr_fun measurableSet_ball hd]
  exact ne_top_of_le_ne_top hint (lintegral_mono_set (hsub.trans inter_subset_left))

private def fractionFunction (a : Coordinates) (d : pointIdeal.primeCompl) :
    Ambient → ℂ := fun q => evalCoordinates q a / evalCoordinates q d

private theorem measurable_fractionFunction (a : Coordinates) (d : pointIdeal.primeCompl) :
    Measurable (fractionFunction a d) :=
  (continuous_evalCoordinates a).measurable.div (continuous_evalCoordinates d).measurable

private theorem graph_vanishing (h : ℂ → ℂ) (hh : Continuous h) (h0 : h 0 = 1)
    (a : Coordinates) (d : pointIdeal.primeCompl)
    (hi : IntegrableAtFilter (fun q => ‖fractionFunction a d q‖ ^ 2 / radius h q ^ 4)
      (nhds center) volume) :
    ∀ᶠ y in nhds (0 : ℂ), evalCoordinates (graphPoint h y) a = 0 := by
  obtain ⟨s, hs, hI⟩ := hi
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have centerEq : graphPoint h 0 = center := by simp [graphPoint, center, h0]
  have gc : Continuous (graphPoint h) := by unfold graphPoint; fun_prop
  have ht : Tendsto (graphPoint h) (nhds 0) (nhds center) := by
    simpa only [centerEq] using (gc.continuousAt (x := (0 : ℂ))).tendsto
  filter_upwards [ht.eventually (ball_mem_nhds center hr),
    ht.eventually (eventually_denominator_ne_zero d)] with y hy hd
  have hcont : ContinuousAt (fractionFunction a d) (graphPoint h y) :=
    (continuous_evalCoordinates a).continuousAt.div (continuous_evalCoordinates d).continuousAt hd
  have hI' : IntegrableAtFilter (fun q => ‖fractionFunction a d q‖ ^ 2 / radius h q ^ 4)
      (nhds (graphPoint h y)) volume :=
    ⟨s, mem_of_superset (isOpen_ball.mem_nhds hy) hsub, hI⟩
  by_contra ha
  exact not_integrable_nonzero_at_graph h hh y hcont (div_ne_zero ha hd) hI'

private theorem graph_eval_constantCoeff (h : ℂ → ℂ) (y : ℂ) (a : Coordinates) :
    evalCoordinates (graphPoint h y) a =
      evalBivariate (Polynomial.constantCoeff a) y (h y) := by
  change Polynomial.eval₂ (evalYZ y (h y)) 0 a = _
  rw [Polynomial.eval₂_at_zero]
  rfl

def principalX : Ideal AlgLocal := Ideal.span {algebraMap Coordinates AlgLocal xCoordinate}

private theorem admissible_subset_principal (s : Polynomial ℂ) (hs : s.eval 0 = 0) :
    admissibleAlgebraicGerms (logWeight (fun y => Complex.exp y + s.eval y)) ⊆
      (principalX : Set AlgLocal) := by
  let h : ℂ → ℂ := fun y => Complex.exp y + s.eval y
  have hc : Continuous h := Complex.continuous_exp.add
    (continuous_iff_continuousAt.mpr fun y =>
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) s) y (mem_univ y)).continuousAt)
  have h0 : h 0 = 1 := by simp [h, hs]
  rintro a ⟨F, hF, hI⟩
  obtain ⟨⟨p, d⟩, rfl⟩ := IsLocalization.mk'_surjective (S := AlgLocal) pointIdeal.primeCompl a
  have he : (F : ComplexGerm) = (fractionFunction p d : ComplexGerm) :=
    hF.symm.trans (algebraicGerm_fraction p d)
  have hIF : multiplierIntegrable (logWeight h) (fractionFunction p d) :=
    integrable_germ_invariant (logWeight h) he hI
  have hvan := graph_vanishing h hc h0 p d
    ((multiplierIntegrable_logWeight_iff h hc _ (measurable_fractionFunction p d)).mp hIF)
  have coeff_zero : Polynomial.constantCoeff p = 0 := by
    apply eq_zero_of_eventually_zero_exp_graph _ s 0
    simpa only [graph_eval_constantCoeff, h] using hvan
  obtain ⟨b, hb⟩ := (Polynomial.X_dvd_iff).mpr
    (show p.coeff 0 = 0 from coeff_zero)
  have hu : IsUnit (algebraMap Coordinates AlgLocal (d : Coordinates)) :=
    IsLocalization.map_units AlgLocal d
  apply (principalX.unit_mul_mem_iff_mem hu).mp
  rw [IsLocalization.mk'_spec', hb, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [principalX, xCoordinate]))

private theorem principal_subset_admissible (h : ℂ → ℂ) (hh : Continuous h) (h0 : h 0 = 1) :
    (principalX : Set AlgLocal) ⊆ admissibleAlgebraicGerms (logWeight h) := by
  intro a ha
  change a ∈ Ideal.span {algebraMap Coordinates AlgLocal xCoordinate} at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨⟨p, d⟩, rfl⟩ := IsLocalization.mk'_surjective (S := AlgLocal) pointIdeal.primeCompl b
  let G := fractionFunction p d
  let F : Ambient → ℂ := fun q => q.2.1 * G q
  have hG : ContinuousAt G center :=
    (continuous_evalCoordinates p).continuousAt.div (continuous_evalCoordinates d).continuousAt
      (d.property : evalCoordinates center d ≠ 0)
  have hm : Measurable F :=
    (continuous_fst.comp continuous_snd).measurable.mul (measurable_fractionFunction p d)
  refine ⟨F, ?_, (multiplierIntegrable_logWeight_iff h hh F hm).mpr ?_⟩
  · have hx : polynomialGerm xCoordinate = ((fun q : Ambient => q.2.1) : ComplexGerm) := by
      change ((fun q => evalCoordinates q xCoordinate) : ComplexGerm) = _
      simp only [eval_xCoordinate]
    rw [map_mul, algebraicGerm_polynomial, algebraicGerm_fraction, hx]
    rfl
  · have hgraph : graphPoint h 0 = center := by simp [graphPoint, center, h0]
    obtain ⟨s, hs, hi⟩ := hgraph ▸ local_radius_inv_sq h hh 0
    let C : ℝ := ‖G center‖ + 1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hb : {q | ‖G q‖ < C} ∈ nhds center :=
      hG.norm.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hb)
    have hj := (hi.mono_set (hsub.trans inter_subset_left)).const_mul (C ^ 2)
    have hmeas : Measurable fun q => ‖F q‖ ^ 2 / radius h q ^ 4 := by
      unfold radius
      fun_prop
    refine ⟨ball center r, ball_mem_nhds _ hr, hj.mono' hmeas.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    have hGq : ‖G q‖ ≤ C := le_of_lt ((hsub hq).2 : ‖G q‖ < C)
    have hx : ‖q.2.1‖ ≤ radius h q := by
      unfold radius
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hn : ‖F q‖ ^ 2 ≤ C ^ 2 * radius h q ^ 2 := by
      rw [show F q = G q * q.2.1 by simp [F, mul_comm], norm_mul, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hGq 2)
        (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    by_cases hzero : radius h q = 0
    · simp [hzero]
    · calc
        ‖F q‖ ^ 2 / radius h q ^ 4 ≤ C ^ 2 * radius h q ^ 2 / radius h q ^ 4 :=
          (div_le_div_iff_of_pos_right (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) 4)).mpr hn
        _ = C ^ 2 * (radius h q ^ 2)⁻¹ := by field_simp [hzero] <;> ring

theorem exact_exponential_contraction (s : Polynomial ℂ) (hs : s.eval 0 = 0) :
    admissibleAlgebraicGerms (logWeight (fun y => Complex.exp y + s.eval y)) =
      (principalX : Set AlgLocal) := by
  have hc : Continuous (fun y => Complex.exp y + s.eval y) := Complex.continuous_exp.add
    (continuous_iff_continuousAt.mpr fun y =>
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) s) y (mem_univ y)).continuousAt)
  exact Subset.antisymm (admissible_subset_principal s hs)
    (principal_subset_admissible _ hc (by simp [hs]))

def firstWeight : Ambient → EReal := logWeight Complex.exp

def secondWeight : Ambient → EReal := logWeight (fun y => Complex.exp y + y)

private theorem witness_in_contraction :
    algebraMap Coordinates AlgLocal witness ∈
      admissibleAlgebraicGerms (fun q => firstWeight q + secondWeight q) := by
  let F : Ambient → ℂ := fun q => evalCoordinates q witness
  refine ⟨F, algebraicGerm_polynomial witness, ?_⟩
  apply (multiplierIntegrable_add_logWeight_iff Complex.exp (fun y => Complex.exp y + y)
    Complex.continuous_exp (Complex.continuous_exp.add continuous_id) F
    (continuous_evalCoordinates witness).measurable).mpr
  simpa only [F, eval_witness] using local_witness_integrable

/-- The counterexample uses the actual local ring and the two exact contracted ideals. -/
def Counterexample : Prop :=
  ∃ (u v : Ambient → EReal) (I J : Ideal AlgLocal),
    Mo82080.Plurisubharmonic u ∧ Mo82080.Plurisubharmonic v ∧
    admissibleAlgebraicGerms u = (I : Set AlgLocal) ∧
    admissibleAlgebraicGerms v = (J : Set AlgLocal) ∧
    ∃ a ∈ admissibleAlgebraicGerms (fun q => u q + v q), a ∉ I * J

theorem main : Counterexample := by
  refine ⟨firstWeight, secondWeight, principalX, principalX,
    logWeight_exp_psh, logWeight_exp_add_id_psh, ?_, ?_,
    algebraMap Coordinates AlgLocal witness, witness_in_contraction, ?_⟩
  · simpa only [firstWeight, Polynomial.eval_zero, add_zero] using
      exact_exponential_contraction (0 : Polynomial ℂ) (by simp)
  · simpa only [secondWeight, Polynomial.eval_X] using
      exact_exponential_contraction (Polynomial.X : Polynomial ℂ) (by simp)
  · rw [principalX, Ideal.span_singleton_mul_span_singleton, ← pow_two]
    exact fun hw => witness_not_divisible (Ideal.mem_span_singleton.mp hw)

def contractedByFractions (u : Ambient → EReal) : Set AlgLocal :=
  {a | ∃ (p : Coordinates) (d : pointIdeal.primeCompl),
    a = IsLocalization.mk' AlgLocal p d ∧
      multiplierIntegrable u (fun q => evalCoordinates q p / evalCoordinates q d)}

theorem contractedByFractions_eq (u : Ambient → EReal) :
    contractedByFractions u = admissibleAlgebraicGerms u := by
  ext a
  constructor
  · rintro ⟨p, d, rfl, h⟩
    exact ⟨fractionFunction p d, algebraicGerm_fraction p d, h⟩
  · rintro ⟨F, hF, h⟩
    obtain ⟨⟨p, d⟩, rfl⟩ := IsLocalization.mk'_surjective (S := AlgLocal) pointIdeal.primeCompl a
    exact ⟨p, d, rfl, integrable_germ_invariant u
      (hF.symm.trans (algebraicGerm_fraction p d)) h⟩

theorem mainFractions :
    ∃ (u v : Ambient → EReal) (I J : Ideal AlgLocal),
      Mo82080.Plurisubharmonic u ∧ Mo82080.Plurisubharmonic v ∧
      contractedByFractions u = (I : Set AlgLocal) ∧
      contractedByFractions v = (J : Set AlgLocal) ∧
      ∃ a ∈ contractedByFractions (fun q => u q + v q), a ∉ I * J := by
  simpa only [Counterexample, contractedByFractions_eq] using main

end

end MO82080
theorem OMA.solution : type_of% @OMA.S_mo_82080.main :=
  MO82080.mainFractions
