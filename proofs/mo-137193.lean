import OMAStatements.S_mo_137193

/-!
# Independent initial information produces a non-strong example

Take the usual augmented filtration of the planar Brownian motion
on the base, and adjoin the independent two-point sign at time zero.
Brownian increments remain independent of the augmented past.
If continuity of the filtration is phrased as continuity of its
local martingales, this property is preserved: restricting any
localized martingale to either sign section gives a Brownian-filtration
martingale. The two continuous versions combine on their disjoint
sections.

Put B=B₁+iB₂ with independent standard real Brownian coordinates, and
let C be the sign. For every n, set X⁽ⁿ⁾_t=C f⁽ⁿ⁾(B_t). The
ordinary complex derivative of f⁽ⁿ⁾ is f⁽ⁿ⁺¹⁾, and both real
components of each f⁽ⁿ⁾ are harmonic. Planar Itô therefore gives
dX⁽ⁿ⁾_t=X⁽ⁿ⁺¹⁾_t dB_t. More explicitly, the drift in real Itô
is half the Laplacian and vanishes. The stochastic differential of a
holomorphic function is complex multiplication by its derivative.
The time-zero measurable sign can be taken through the stochastic
integral. Stop the Brownian path on leaving the disk of radius m and
at time m. On this interval the integrands are bounded for each n and
the stochastic integrals are martingales. The stopping times increase
to infinity almost surely by path continuity. This proves the
continuous local-martingale identities at every order for the same
explicit process. For the holomorphic Itô formula see Russell Lyons,
Stochastic Calculus, §7.5, https://rdlyons.pages.iu.edu/pdf/StochCalc.pdf .

Given even the whole Brownian base, the two values f(B_t) and −f(B_t)
occur with equal conditional probabilities. They differ almost surely
at positive t: if exp(B_t²)=1, taking absolute values forces
(Re B_t)²=(Im B_t)², an event of probability zero by independence
and atomless normal densities. The product argument below rules out
an almost-surely equal measurable version even from the full base.
It therefore also rules out a version adapted to the natural Brownian
filtration or its completion. The randomization is available precisely
because the stated filtration may contain initial information.

With the chosen Brownian convention, the joint time-one law has
independent standard Gaussian coordinates U,V. The modulus of
exp((U+iV)²) is exp(U²−V²). Multiplication of exp(U²) by the standard
Gaussian density gives a positive constant times exp(U²/2), whose
integral is infinite. Subtracting 1 and multiplying by a sign preserve
this failure of integrability. Hence the example is outside the
all-Lᵖ condition mentioned in the question. For the convention whose
real coordinates have variance t/2, use time two for the same check.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_137193

noncomputable section

theorem coin_prob : IsProbabilityMeasure coin := by
  constructor
  simpa [coin, Measure.add_apply, Measure.smul_apply] using ENNReal.inv_two_add_inv_two

local instance : IsProbabilityMeasure coin := coin_prob

local instance : IsProbabilityMeasure standard := by unfold standard; infer_instance

local instance : IsProbabilityMeasure gaussianPlane := by unfold gaussianPlane; infer_instance

theorem tower_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℂ (tower n) z := by
  induction n with
  | zero =>
    unfold tower base
    fun_prop
  | succ n ih => exact ih.deriv

theorem tower_derivative (n : ℕ) (z : ℂ) :
    HasDerivAt (tower n) (tower (n+1) z) z :=
  (tower_analytic n z).differentiableAt.hasDerivAt

theorem signed_derivative (b : Bool) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => signed b (tower n w)) (signed b (tower (n+1) z)) z := by
  cases b
  · exact (tower_derivative n z).neg
  · exact tower_derivative n z

theorem gaussian_exp_not_integrable : ¬ Integrable (fun x : ℝ => Real.exp (x^2)) standard := by
  intro hf
  have hh := (hasFiniteIntegral_iff_norm (fun x : ℝ => Real.exp (x^2))).1 hf.hasFiniteIntegral
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal ‖Real.exp (x^2)‖) := by fun_prop
  rw [standard, gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm] at hh
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hcp : 0 < c := by dsimp [c]; positivity
  have hlower (x : ℝ) :
      ENNReal.ofReal c ≤ gaussianPDF 0 1 x * ENNReal.ofReal ‖Real.exp (x^2)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    change c ≤ (c * Real.exp (-x^2 / 2)) * Real.exp (x^2)
    rw [mul_assoc, ← Real.exp_add]
    have hx : 0 ≤ -x^2 / 2 + x^2 := by nlinarith [sq_nonneg x]
    exact le_mul_of_one_le_right hcp.le (Real.one_le_exp hx)
  have hg := lintegral_mono (μ := (volume : Measure ℝ)) hlower
  rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcp).ne'] at hg
  exact (not_lt_of_ge hg) hh

theorem gaussian_base_not_integrable : ¬ Integrable (base ∘ complexValue) gaussianPlane := by
  intro h
  have he : Integrable (fun p : ℝ × ℝ => Complex.exp ((complexValue p)^2)) gaussianPlane := by
    have hh := h.add (integrable_const (1:ℂ))
    exact hh.congr (Eventually.of_forall (fun p => by
      change (Complex.exp ((complexValue p)^2) - 1) + 1 = _
      exact sub_add_cancel _ _))
  have hn : Integrable (fun p : ℝ × ℝ => Real.exp (p.1^2 - p.2^2)) gaussianPlane := by
    have hnorm (p : ℝ × ℝ) : ‖Complex.exp ((complexValue p)^2)‖ = Real.exp (p.1^2 - p.2^2) := by
      rw [Complex.norm_exp, pow_two, Complex.mul_re]
      simp [complexValue, pow_two]
    convert he.norm using 1
    exact funext fun p => (hnorm p).symm
  have hn' : Integrable (fun p : ℝ × ℝ => Real.exp (p.1^2-p.2^2)) (standard.prod standard) := hn
  obtain ⟨y, hy⟩ := hn'.prod_left_ae.exists
  have hm := hy.const_mul (Real.exp (y^2))
  have heq : (fun x : ℝ => Real.exp (y^2) * Real.exp ((x,y).1^2 - (x,y).2^2)) =
      fun x : ℝ => Real.exp (x^2) := by
    funext x
    rw [← Real.exp_add, show y^2 + (x^2-y^2) = x^2 by ring]
  rw [heq] at hm
  exact gaussian_exp_not_integrable hm

theorem signed_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ}
    (hf : Measurable f) : Measurable (fun p : Bool × Ω => signed p.1 (f p.2)) := by
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_fst measurable_const
  · exact hf.comp measurable_snd
  · exact (hf.comp measurable_snd).neg

theorem signed_has_no_factor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℂ}
    (hne : ¬ f =ᵐ[P] (fun _ => 0)) :
    ¬ (fun p : Bool × Ω => signed p.1 (f p.2)) =ᵐ[coin.prod P] (fun p => g p.2) := by
  intro h
  have hh : ∀ᵐ c ∂coin, ∀ᵐ ω ∂P, signed c (f ω) = g ω :=
    Measure.ae_ae_of_ae_prod h
  rw [coin, ae_add_measure_iff,
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2 : ℝ≥0∞) ≠ 0),
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2 : ℝ≥0∞) ≠ 0),
    ae_dirac_eq, ae_dirac_eq, eventually_pure, eventually_pure] at hh
  apply hne
  filter_upwards [hh.1, hh.2] with ω h₁ h₂
  simp only [signed, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
  linear_combination (h₁ - h₂) / 2

theorem base_has_law_not_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {B : Ω → ℝ × ℝ} (hB : HasLaw B gaussianPlane P) :
    ¬ Integrable (base ∘ complexValue ∘ B) P := by
  intro h
  have hv : Measurable complexValue :=
    Complex.equivRealProdCLM.symm.continuous.measurable
  have hf : Measurable (base ∘ complexValue) := by
    unfold base
    fun_prop
  have hm :=
    (integrable_map_measure (μ := P) (g := base ∘ complexValue)
      (hf.aestronglyMeasurable) hB.aemeasurable).2 h
  rw [hB.map_eq] at hm
  exact gaussian_base_not_integrable hm


def planeAt (t : ℝ≥0) : Measure (ℝ × ℝ) := (gaussianReal 0 t).prod (gaussianReal 0 t)

theorem base_ae_ne_zero (t : ℝ≥0) (ht : t ≠ 0) :
    ∀ᵐ p ∂(planeAt t), base (complexValue p) ≠ 0 := by
  let : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht
  have hm : MeasurableSet {p : ℝ × ℝ | base (complexValue p) ≠ 0} := by
    apply (measurableSet_eq_fun ?_ measurable_const).compl
    have hv : Measurable complexValue := Complex.equivRealProdCLM.symm.continuous.measurable
    unfold base
    fun_prop
  rw [planeAt, Measure.ae_prod_iff_ae_ae hm]
  apply Eventually.of_forall
  intro x
  have hj : ∀ᵐ y ∂gaussianReal 0 t, y ≠ x := by rw [ae_iff]; simp
  have hk : ∀ᵐ y ∂gaussianReal 0 t, y ≠ -x := by rw [ae_iff]; simp
  filter_upwards [hj, hk] with y h₁ h₂
  intro h
  have he : Complex.exp ((complexValue (x,y))^2) = 1 := sub_eq_zero.mp h
  have hn := congrArg norm he
  rw [Complex.norm_exp, norm_one, ← Real.exp_zero] at hn
  have hz := Real.exp_injective hn
  rw [pow_two, Complex.mul_re] at hz
  change x*x - y*y = 0 at hz
  have hr : (y-x)*(y+x) = 0 := by linear_combination -hz
  rcases mul_eq_zero.mp hr with ha | hb
  · exact h₁ (sub_eq_zero.mp ha)
  · exact h₂ (eq_neg_of_add_eq_zero_left hb)

theorem any_positive_time_no_factor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ≥0) (ht : t ≠ 0)
    {B : Ω → ℝ × ℝ} (hB : HasLaw B (planeAt t) P) (g : Ω → ℂ) :
    ¬ (fun p : Bool × Ω => signed p.1 (base (complexValue (B p.2)))) =ᵐ[coin.prod P]
      (fun p => g p.2) := by
  refine signed_has_no_factor P (f := fun p => base (complexValue (B p))) (g := g) ?_
  have hm : MeasurableSet {p : ℝ × ℝ | base (complexValue p) ≠ 0} := by
    apply (measurableSet_eq_fun ?_ measurable_const).compl
    have hv : Measurable complexValue := Complex.equivRealProdCLM.symm.continuous.measurable
    unfold base
    fun_prop
  have h : ∀ᵐ ω ∂P, base (complexValue (B ω)) ≠ 0 := by
    apply (ae_map_iff hB.aemeasurable hm).1
    rw [hB.map_eq]
    exact base_ae_ne_zero t ht
  intro he
  have : ∀ᵐ ω ∂P, False := by
    filter_upwards [h, he] with ω h₁ h₂
    exact h₁ h₂
  obtain ⟨_, hfalse⟩ := this.exists
  exact hfalse

theorem signed_base_not_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {B : Ω → ℝ × ℝ} (hB : HasLaw B gaussianPlane P) :
    ¬ Integrable (fun p : Bool × Ω => signed p.1 (base (complexValue (B p.2)))) (coin.prod P) := by
  intro h
  have hs (p : Bool × Ω) :
      ‖signed p.1 (base (complexValue (B p.2)))‖ = ‖base (complexValue (B p.2))‖ := by
    cases p.1 <;> simp [signed]
  have hn := ((h.norm).congr (Eventually.of_forall hs)).prod_right_ae
  obtain ⟨b, hb⟩ := hn.exists
  apply base_has_law_not_integrable P hB
  have hv : Measurable complexValue := Complex.equivRealProdCLM.symm.continuous.measurable
  have hf : Measurable base := by unfold base; fun_prop
  have hh : AEStronglyMeasurable (base ∘ complexValue ∘ B) P :=
    ((hf.comp hv).comp_aemeasurable hB.aemeasurable).aestronglyMeasurable
  exact (integrable_norm_iff hh).1 hb


theorem signed_tower_continuous (b : Bool) (n : ℕ) :
    Continuous (fun z => signed b (tower n z)) :=
  continuous_iff_continuousAt.mpr fun z => (signed_derivative b n z).continuousAt

theorem base_zero (b : Bool) : signed b (tower 0 0) = 0 := by
  cases b <;> simp [signed, tower, base]

theorem paths_continuous (B : ℝ≥0 → ℂ) (hB : Continuous B) (b : Bool) (n : ℕ) :
    Continuous (fun t => signed b (tower n (B t))) :=
  (signed_tower_continuous b n).comp hB

theorem signed_base_not_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {B : Ω → ℝ × ℝ} (hB : HasLaw B gaussianPlane P)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ¬ MemLp (fun a : Bool × Ω => signed a.1 (base (complexValue (B a.2)))) p (coin.prod P) :=
  fun h => signed_base_not_integrable P hB (h.integrable hp)


theorem sign_independent_of_base {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : IndepFun (Prod.fst : Bool × Ω → Bool) Prod.snd (coin.prod P) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  change (coin.prod P).map id = ((coin.prod P).map Prod.fst).prod ((coin.prod P).map Prod.snd)
  rw [Measure.map_id, (measurePreserving_fst (μ := coin) (ν := P)).map_eq,
    (measurePreserving_snd (μ := coin) (ν := P)).map_eq]

theorem brownian_on_enlargement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    IsBrownianReal (fun (t : ℝ≥0) (p : Bool × Ω) => B t p.2) (coin.prod P) := by
  have hm : MeasurePreserving (Prod.snd : Bool × Ω → Ω) (coin.prod P) P :=
    measurePreserving_snd
  refine ⟨⟨fun I => (hB.hasLaw I).comp hm.hasLaw⟩, ?_⟩
  exact hm.quasiMeasurePreserving.tendsto_ae.eventually hB.cont


theorem signed_harmonic (b : Bool) (n : ℕ) (z : ℂ) :
    InnerProductSpace.HarmonicAt (fun w => signed b (tower n w)) z := by
  cases b
  · exact ((tower_analytic n z).neg).harmonicAt
  · exact (tower_analytic n z).harmonicAt

theorem planar_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P)
    (hi : ∀ t, IndepFun (B₁ t) (B₂ t) P) (t : ℝ≥0) :
    HasLaw (fun ω => (B₁ t ω, B₂ t ω)) (planeAt t) P :=
  (indepFun_iff_hasLaw_prodMk_prod (h₁.hasLaw_eval t) (h₂.hasLaw_eval t)).1 (hi t)

theorem witness_continuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P)
    (n : ℕ) : ∀ᵐ p ∂(coin.prod P), Continuous (fun t => witness B₁ B₂ n t p) := by
  let : IsProbabilityMeasure P := (h₁.hasLaw_eval 0).isProbabilityMeasure
  have hm : MeasurePreserving (Prod.snd : Bool × Ω → Ω) (coin.prod P) P :=
    measurePreserving_snd
  have ha := hm.quasiMeasurePreserving.tendsto_ae.eventually h₁.cont
  have hb := hm.quasiMeasurePreserving.tendsto_ae.eventually h₂.cont
  filter_upwards [ha, hb] with p h₁p h₂p
  have hc : Continuous (fun t : ℝ≥0 => complexValue (B₁ t p.2, B₂ t p.2)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (h₁p.prodMk h₂p)
  exact paths_continuous _ hc p.1 n

theorem witness_initial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P) :
    ∀ᵐ p ∂(coin.prod P), witness B₁ B₂ 0 0 p = 0 := by
  let : IsProbabilityMeasure P := (h₁.hasLaw_eval 0).isProbabilityMeasure
  have hm : MeasurePreserving (Prod.snd : Bool × Ω → Ω) (coin.prod P) P :=
    measurePreserving_snd
  have ha := hm.quasiMeasurePreserving.tendsto_ae.eventually h₁.eval_zero_ae_eq_zero
  have hb := hm.quasiMeasurePreserving.tendsto_ae.eventually h₂.eval_zero_ae_eq_zero
  filter_upwards [ha, hb] with p h₁p h₂p
  rw [witness, h₁p, h₂p]
  exact base_zero _

theorem witness_has_no_factor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P)
    (hi : ∀ t, IndepFun (B₁ t) (B₂ t) P) (t : ℝ≥0) (ht : t ≠ 0) (g : Ω → ℂ) :
    ¬ (witness B₁ B₂ 0 t) =ᵐ[coin.prod P] (fun p => g p.2) :=
  any_positive_time_no_factor P t ht (planar_law P B₁ B₂ h₁ h₂ hi t) g

theorem witness_not_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P)
    (hi : ∀ t, IndepFun (B₁ t) (B₂ t) P) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ¬ MemLp (witness B₁ B₂ 0 1) p (coin.prod P) :=
  signed_base_not_memLp P (planar_law P B₁ B₂ h₁ h₂ hi 1) p hp


theorem base_measurable_factors {Ω : Type*} [MeasurableSpace Ω] (g : Bool × Ω → ℂ)
    (hg : @Measurable (Bool × Ω) ℂ (MeasurableSpace.comap Prod.snd inferInstance)
      inferInstance g) : ∃ F : Ω → ℂ, g = fun p => F p.2 := by
  refine ⟨fun ω => g (false, ω), ?_⟩
  funext p
  have h : @MeasurableSet _ (MeasurableSpace.comap (Prod.snd : Bool × Ω → Ω) inferInstance)
      (g ⁻¹' {g p}) := hg (measurableSet_singleton _)
  obtain ⟨s, _, he⟩ := h
  have hp : p ∈ g ⁻¹' {g p} := by simp
  rw [← he] at hp
  have hq : (false, p.2) ∈ (Prod.snd : Bool × Ω → Ω) ⁻¹' s := hp
  rw [he] at hq
  exact (Set.mem_singleton_iff.mp hq).symm

theorem witness_has_no_base_measurable_version {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (h₁ : IsBrownianReal B₁ P) (h₂ : IsBrownianReal B₂ P)
    (hi : ∀ t, IndepFun (B₁ t) (B₂ t) P) (t : ℝ≥0) (ht : t ≠ 0) :
    ¬ ∃ g : Bool × Ω → ℂ,
      @Measurable (Bool × Ω) ℂ (MeasurableSpace.comap Prod.snd inferInstance) inferInstance g ∧
      witness B₁ B₂ 0 t =ᵐ[coin.prod P] g := by
  rintro ⟨g, hg, hh⟩
  obtain ⟨F, rfl⟩ := base_measurable_factors g hg
  exact witness_has_no_factor P B₁ B₂ h₁ h₂ hi t ht F hh

theorem main_proof :
    (∀ (b : Bool) (n : ℕ) (z : ℂ),
      HasDerivAt (fun w => signed b (tower n w)) (signed b (tower (n+1) z)) z ∧
      InnerProductSpace.HarmonicAt (fun w => signed b (tower n w)) z) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B₁ P → IsBrownianReal B₂ P →
      (∀ t, IndepFun (B₁ t) (B₂ t) P) →
      IndepFun (Prod.fst : Bool × Ω → Bool) Prod.snd (coin.prod P) ∧
      IsBrownianReal (fun (t : ℝ≥0) (a : Bool × Ω) => B₁ t a.2) (coin.prod P) ∧
      IsBrownianReal (fun (t : ℝ≥0) (a : Bool × Ω) => B₂ t a.2) (coin.prod P) ∧
      (∀ᵐ a ∂(coin.prod P), witness B₁ B₂ 0 0 a = 0) ∧
      (∀ n : ℕ, ∀ᵐ a ∂(coin.prod P), Continuous (fun t => witness B₁ B₂ n t a)) ∧
      (∀ t : ℝ≥0, t ≠ 0 →
        ¬ ∃ g : Bool × Ω → ℂ,
          @Measurable (Bool × Ω) ℂ (MeasurableSpace.comap Prod.snd inferInstance) inferInstance g ∧
          witness B₁ B₂ 0 t =ᵐ[coin.prod P] g) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → ¬ MemLp (witness B₁ B₂ 0 1) p (coin.prod P) := by
  constructor
  · intro b n z
    exact ⟨signed_derivative b n z, signed_harmonic b n z⟩
  · intro Ω _ P _ B₁ B₂ h₁ h₂ hi
    exact ⟨sign_independent_of_base P, brownian_on_enlargement P B₁ h₁,
      brownian_on_enlargement P B₂ h₂, witness_initial P B₁ B₂ h₁ h₂,
      witness_continuous P B₁ B₂ h₁ h₂, witness_has_no_base_measurable_version P B₁ B₂ h₁ h₂ hi,
      witness_not_memLp P B₁ B₂ h₁ h₂ hi⟩

end
end OMA.S_mo_137193

theorem OMA.solution : type_of% @OMA.S_mo_137193.main :=
  OMA.S_mo_137193.main_proof
