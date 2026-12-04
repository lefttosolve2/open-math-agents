import OMAStatements.S_mo_422540

/-!
# Angular continuity of the Radon transform

Source: dohmatob, https://mathoverflow.net/questions/422540 (CC BY-SA 4.0).
The compact-support result is credited to Alex M. in the statement.
Credit: @thomasharvey94.
-/
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
open OMA.S_mo_422540
noncomputable section
namespace RadonProof

private theorem continuousJac {n : ℕ} : Continuous (@jacobian n) := by
  unfold jacobian
  fun_prop

theorem chart_dominated {n : ℕ} (f : Base n × ℝ → ℝ) (hf : Continuous f)
    (p : Base n × ℝ) (g : Base n → ℝ) (hg : Integrable g)
    (hbound : ∀ᶠ q in 𝓝 p, ∀ᵐ x, ‖f (graphPoint q x)‖ ≤ g x) :
    ContinuousAt (radon f) p := by
  unfold radon
  apply (continuousJac.comp continuous_fst).continuousAt.mul
  refine continuousAt_of_dominated (bound := g) ?_ hbound hg ?_
  · filter_upwards with q
    apply Continuous.aestronglyMeasurable
    apply hf.comp
    unfold graphPoint
    fun_prop
  · filter_upwards with x
    apply Continuous.continuousAt
    apply hf.comp
    unfold graphPoint jacobian
    fun_prop

theorem chart_compact {n : ℕ} (f : Base n × ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (radon f) := by
  let K := Prod.fst '' tsupport f
  have hk : IsCompact K := hc.image continuous_fst
  have hrestrict (p : Base n × ℝ) :
      (∫ x in K, f (graphPoint p x)) = ∫ x, f (graphPoint p x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra h
    exact hx ⟨graphPoint p x, subset_tsupport f (show graphPoint p x ∈ Function.support f from h), rfl⟩
  unfold radon
  simp_rw [← hrestrict]
  apply (continuousJac.comp continuous_fst).mul
  apply continuous_parametric_integral_of_continuous _ hk
  apply hf.comp
  unfold graphPoint jacobian
  fun_prop

def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def mass : ℝ := ∫ x, cutoff x

def raw (p : ℝ × ℝ) : ℝ := (p.2^2 * cutoff p.2) * cutoff (p.1 * p.2^2)

theorem smoothRaw : ContDiff ℝ ∞ raw := by
  unfold raw
  exact ((contDiff_snd.pow 2).mul (cutoff.contDiff.comp contDiff_snd)).mul
    (cutoff.contDiff.comp (contDiff_fst.mul (contDiff_snd.pow 2)))

theorem raw_nonneg (p : ℝ × ℝ) : 0 ≤ raw p :=
  mul_nonneg (mul_nonneg (sq_nonneg _) cutoff.nonneg) cutoff.nonneg

theorem inner_integrable (y : ℝ) : Integrable (fun x : ℝ => raw (x,y)) := by
  by_cases h : y = 0
  · subst y
    simp [raw]
  · exact (cutoff.integrable.comp_mul_right' (pow_ne_zero 2 h)).const_mul (y^2 * cutoff y)

theorem inner_calc {y : ℝ} (hy : y ≠ 0) :
    ∫ x : ℝ, raw (x,y) = mass * cutoff y := by
  simp only [raw, integral_const_mul, Measure.integral_comp_mul_right, smul_eq_mul, mass,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
  field_simp

theorem inner_ae : ∀ᵐ y : ℝ, (∫ x : ℝ, raw (x,y)) = mass * cutoff y := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy using inner_calc hy

theorem raw_integrable : Integrable raw := by
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff' smoothRaw.continuous.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall inner_integrable, ?_⟩
  apply (cutoff.integrable.const_mul mass).congr
  filter_upwards [inner_ae] with y hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg (raw_nonneg _)] using hy.symm

theorem raw_mass : (∫ z, raw z) = mass^2 := by
  calc
    _ = ∫ y : ℝ, ∫ x : ℝ, raw (x,y) := integral_prod_symm _ raw_integrable
    _ = ∫ y : ℝ, mass * cutoff y := integral_congr_ae inner_ae
    _ = _ := by rw [integral_const_mul, pow_two]; rfl

theorem oblique_integrable (s c : ℝ) : Integrable (fun x : ℝ => raw (x,s*x+c)) := by
  by_cases hs : s = 0
  · simpa [hs] using inner_integrable c
  · apply Continuous.integrable_of_hasCompactSupport (smoothRaw.continuous.comp (by fun_prop))
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addRight c)
    have h : HasCompactSupport (fun x : ℝ => cutoff (s*x+c)) :=
      cutoff.hasCompactSupport.comp_homeomorph e
    exact (h.mul_left (f := fun x : ℝ => (s*x+c)^2)).mul_right

theorem vertical_integrable (x : ℝ) : Integrable (fun y : ℝ => raw (x,y)) := by
  apply Continuous.integrable_of_hasCompactSupport (smoothRaw.continuous.comp (by fun_prop))
  exact (cutoff.hasCompactSupport.mul_left (f := fun y : ℝ => y^2)).mul_right

theorem raw_zero : line raw 0 0 = 0 := by simp [line, raw]

private theorem cutoff_one {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : cutoff x = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hx, cutoff] using h1

private theorem interval_bound {k : ℝ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (k^2/2) (k^2)) :
    (1/(2*k))^2 ≤ raw (x, (1/k^3)*x) := by
  have hkpos : 0 < k := by linarith
  have hxmin : k^2/2 ≤ x := hx.1
  have hxmax : x ≤ k^2 := hx.2
  have hxpos : 0 ≤ x := by nlinarith [sq_nonneg k]
  set y := (1/k^3)*x
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1/k := by
    calc
      _ ≤ (1/k^3)*k^2 := mul_le_mul_of_nonneg_left hxmax (by positivity)
      _ = _ := by field_simp
  have hyl : 1/(2*k) ≤ y := by
    calc
      _ = (1/k^3)*(k^2/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxmin (by positivity)
  have hxy : x*y^2 ≤ 1 := by
    calc
      _ ≤ k^2*(1/k)^2 := mul_le_mul hxmax (pow_le_pow_left₀ hy0 hy1 2) (by positivity) (by positivity)
      _ = 1 := by field_simp
  have hyu : y ≤ 1 := hy1.trans ((div_le_one hkpos).2 hk)
  change _ ≤ (y^2 * cutoff y) * cutoff (x*y^2)
  rw [cutoff_one hy0 hyu, cutoff_one (by positivity) hxy, mul_one, mul_one]
  exact pow_le_pow_left₀ (by positivity) hyl 2

theorem raw_lower {k : ℝ} (hk : 1 ≤ k) : 1/8 ≤ line raw (1/k^3) 0 := by
  have hkpos : 0 < k := by linarith
  have hi := oblique_integrable (1/k^3) 0
  simp only [add_zero] at hi
  have hI : k^2/2 ≤ k^2 := by nlinarith [sq_nonneg k]
  have hl : 1/8 ≤ ∫ x : ℝ, raw (x, (1/k^3)*x) := by
    calc
      _ = ∫ _x in Icc (k^2/2) (k^2), (1/(2*k))^2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hI, smul_eq_mul]
        field_simp
        ring
      _ ≤ ∫ x in Icc (k^2/2) (k^2), raw (x, (1/k^3)*x) :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          hi.integrableOn measurableSet_Icc (fun _ hx => interval_bound hk hx)
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => raw_nonneg _)
  have hj : 1 ≤ Real.sqrt (1+(1/k^3)^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (1/k^3)]
  simpa [line] using hl.trans (le_mul_of_one_le_left (by linarith : 0 ≤ ∫ x : ℝ, raw (x, (1/k^3)*x)) hj)

theorem raw_discontinuous : ¬ ContinuousAt (fun s => line raw s 0) 0 := by
  intro h
  have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)^3) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  have hlim := h.tendsto.comp hs
  have hcontra : (1:ℝ)/8 ≤ line raw 0 0 :=
    ge_of_tendsto' hlim fun n => raw_lower (k := (n:ℝ)+1) (by simp)
  rw [raw_zero] at hcontra
  norm_num at hcontra

theorem jacobian_sq {n : ℕ} (a : Base n) :
    jacobian a ^ 2 = 1 + ∑ i, a i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem chart_gram {n : ℕ} (a : Base n) :
    (1 + Matrix.replicateCol Unit a * Matrix.replicateRow Unit a).det = jacobian a ^ 2 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow, jacobian_sq]
  simp [dotProduct, pow_two]

theorem graph_unit_equation {n : ℕ} (u : Base n) (v : ℝ) (hv : 0 < v)
    (hu : (∑ i, u i ^ 2) + v^2 = 1) (b : ℝ) (x : Base n) (y : ℝ) :
    let a : Base n := fun i => -u i/v
    (graphPoint (a,b) x).2 = y ↔ (∑ i, u i * x i) + v*y = b := by
  dsimp only
  set a : Base n := fun i => -u i/v
  have hsum : (∑ i, a i^2)*v^2 = ∑ i, u i^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a]
    field_simp
  have hsq := jacobian_sq a
  have hjp : 0 ≤ jacobian a := Real.sqrt_nonneg _
  have hj : jacobian a * v = 1 := by
    have : (jacobian a * v)^2 = 1 := by
      rw [mul_pow,hsq,add_mul,hsum,one_mul]
      linarith
    nlinarith [mul_nonneg hjp hv.le]
  have hlin : (∑ i, a i*x i)*v = -∑ i, u i*x i := by
    rw [Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a]
    field_simp
  change b * jacobian a + ∑ i, a i*x i = y ↔ _
  rw [← mul_left_inj' hv.ne', add_mul, hlin, mul_assoc, hj, mul_one]
  constructor <;> intro h <;> linarith

theorem chart_exact {n : ℕ} (f : Base n × ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ z, 0 ≤ f z) (hi : ∀ q, Integrable (traceOn f q)) (p : Base n × ℝ) :
    ContinuousAt (radon f) p ↔
      Tendsto (fun q => ∫ x, |traceOn f q x - traceOn f p x|) (𝓝 p) (𝓝 0) := by
  let F := traceOn f
  let M := fun q x => min (F q x) (F p x)
  have hpos (q : Base n × ℝ) (x : Base n) : 0 ≤ F q x :=
    mul_nonneg (Real.sqrt_nonneg _) (hn _)
  have hMpos (q : Base n × ℝ) (x : Base n) : 0 ≤ M q x := le_min (hpos _ _) (hpos _ _)
  have hmeas (q) : AEStronglyMeasurable (M q) volume :=
    ((hi q).aemeasurable.min (hi p).aemeasurable).aestronglyMeasurable
  have hb (q x) : ‖M q x‖ ≤ F p x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hMpos _ _)]
    exact min_le_right _ _
  have hint (q) : Integrable (M q) := (hi p).mono' (hmeas q) (Eventually.of_forall (hb q))
  have hcont (x : Base n) : Continuous (fun q => M q x) := by
    apply Continuous.min _ continuous_const
    unfold F traceOn graphPoint jacobian
    fun_prop
  have hm : Continuous (fun q => ∫ x, M q x) :=
    continuous_of_dominated hmeas (fun q => Eventually.of_forall (hb q)) (hi p)
      (Eventually.of_forall hcont)
  have heq (q : Base n × ℝ) : radon f q = ∫ x, F q x := by
    simp [F, traceOn, radon, integral_const_mul]
  have heqp : (∫ x, M p x) = radon f p := by simp [M, heq]
  have hformula (q : Base n × ℝ) : (∫ x, |F q x - F p x|) =
      radon f q + radon f p - 2 * ∫ x, M q x := by
    have hadd : Integrable (fun x => F q x + F p x) := (hi q).add (hi p)
    rw [heq q, heq p, ← integral_add (hi q) (hi p), ← integral_const_mul,
      ← integral_sub hadd ((hint q).const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    change |F q x - F p x| = F q x + F p x - 2 * min (F q x) (F p x)
    rcases le_total (F q x) (F p x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change ContinuousAt (radon f) p ↔ Tendsto (fun q => ∫ x, |F q x - F p x|) _ _
  constructor
  · intro hr
    have h := (hr.tendsto.add (tendsto_const_nhds (x := radon f p))).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul hm.continuousAt.tendsto)
    rw [heqp] at h
    convert h using 1
    · funext q; exact hformula q
    · congr 1; ring
  · intro hl
    have h := (hl.add ((tendsto_const_nhds (x := (2:ℝ))).mul hm.continuousAt.tendsto)).sub
      (tendsto_const_nhds (x := radon f p))
    rw [heqp] at h
    change Tendsto _ _ _
    convert h using 1
    · funext q
      simp only [hformula]
      ring
    · congr 1; ring

theorem smooth_density : ∃ f : ℝ × ℝ → ℝ,
    ContDiff ℝ ∞ f ∧ (∀ z, 0 ≤ f z) ∧ Integrable f ∧ (∫ z, f z) = 1 ∧
    (∀ s c : ℝ, Integrable (fun x : ℝ => f (x,s*x+c))) ∧
    (∀ a : ℝ, Integrable (fun y : ℝ => f (a,y))) ∧
    ¬ ContinuousAt (fun s => line f s 0) 0 := by
  have hmass : 0 < mass := cutoff.integral_pos
  let C := mass^2
  have hC : 0 < C := sq_pos_of_pos hmass
  let f := fun z : ℝ × ℝ => raw z / C
  refine ⟨f, smoothRaw.div_const _, fun z => div_nonneg (raw_nonneg z) hC.le,
    raw_integrable.div_const _, ?_, fun s c => (oblique_integrable s c).div_const _,
    fun a => (vertical_integrable a).div_const _, ?_⟩
  · simp [f, C, integral_div, raw_mass, hmass.ne']
  · intro h
    apply raw_discontinuous
    have heq : (fun s => line raw s 0) = fun s => line f s 0 * C := by
      funext s
      simp only [line, f, integral_div]
      field_simp
    rw [heq]
    exact h.mul continuousAt_const

theorem chart_tight {n : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Base n × ℝ → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (g : X → Base n × ℝ) (hg : Continuous g)
    (hi : ∀ q, Integrable (traceOn f (g q))) (p : X) :
    ContinuousAt (fun q => radon f (g q)) p ↔ tightAt f g p := by
  let K := fun R : ℕ => closedBall (0 : Base n) (R:ℝ)
  let crop := fun R : ℕ => fun q => ∫ x in K R, traceOn f (g q) x
  let tail := fun R : ℕ => fun q => ∫ x in (K R)ᶜ, traceOn f (g q) x
  have heq (R q) : crop R q + tail R q = radon f (g q) := by
    unfold crop tail
    rw [integral_add_compl measurableSet_closedBall (hi q)]
    simp [traceOn,integral_const_mul,radon]
  have htail (R q) : 0 ≤ tail R q :=
    integral_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _) (hn _)
  have cc (R) : Continuous (crop R) := by
    change Continuous ((fun r : Base n × ℝ => ∫ x in K R, traceOn f r x) ∘ g)
    apply Continuous.comp _ hg
    apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
    change Continuous (fun z : (Base n × ℝ) × Base n => traceOn f z.1 z.2)
    unfold traceOn graphPoint jacobian
    fun_prop
  have happrox : Tendsto (fun R => crop R p) atTop (𝓝 (radon f (g p))) := by
    have hU : (⋃ R : ℕ, K R) = univ := iUnion_closedBall_nat _
    have hiU : IntegrableOn (traceOn f (g p)) (⋃ R : ℕ, K R) := (hi p).integrableOn
    have ht := tendsto_setIntegral_of_monotone (s := K) (fun _ => measurableSet_closedBall)
      (fun i j hij => closedBall_subset_closedBall (by exact_mod_cast hij)) hiU
    simpa [hU, crop, traceOn, radon, integral_const_mul] using ht
  constructor
  · intro hc ε hε
    have hav := (Metric.tendsto_nhds.1 happrox ε hε).exists
    obtain ⟨R,hR⟩ := hav
    have hd : tail R p < ε := by
      rw [Real.dist_eq] at hR
      have := (abs_lt.mp hR).1
      linarith [heq R p]
    have ht : ContinuousAt (tail R) p := by
      have hid : tail R = fun q => radon f (g q) - crop R q := by
        funext q
        linarith [heq R q]
      rw [hid]
      exact hc.sub (cc R).continuousAt
    exact ⟨R, (ht.tendsto.eventually_lt_const hd)⟩
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨R,hR⟩ := h (ε/3) (by positivity)
    have hp : tail R p < ε/3 := hR.self_of_nhds
    have hu := Metric.tendsto_nhds.1 ((cc R).continuousAt (x := p)).tendsto (ε/3) (by positivity)
    filter_upwards [hR,hu] with q hq hclose
    change tail R q < ε/3 at hq
    rw [Real.dist_eq, abs_lt] at hclose ⊢
    constructor <;> linarith [heq R p,heq R q,htail R p,htail R q]

end RadonProof

namespace TraceBound

theorem normal_cone (g : ℝ → ℝ) (c L : ℝ) (hL : 0 < L) (cont : Continuous g)
    (nonneg : ∀ x, 0 ≤ g x) (intg : Integrable g)
    (lip : ∀ x, g c - g x ≤ L * |x-c|) : (g c)^2 ≤ L * ∫ x, g x := by
  let a := g c / L
  have ha : 0 ≤ a := div_nonneg (nonneg c) hL.le
  have h₁ : c-a ≤ c := by linarith
  have h₂ : c ≤ c+a := by linarith
  have left : (∫ x in c-a..c, g c - L*(c-x)) ≤ ∫ x in c-a..c, g x := by
    apply intervalIntegral.integral_mono_on h₁ (by apply Continuous.intervalIntegrable; fun_prop)
      (cont.intervalIntegrable _ _)
    intro x hx
    have h := lip x
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at h
    linarith
  have right : (∫ x in c..c+a, g c - L*(x-c)) ≤ ∫ x in c..c+a, g x := by
    apply intervalIntegral.integral_mono_on h₂ (by apply Continuous.intervalIntegrable; fun_prop)
      (cont.intervalIntegrable _ _)
    intro x hx
    have h := lip x
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    linarith
  have calc₁ : (∫ x in c-a..c, g c - L*(c-x)) =
      a*g c - L*a^2/2 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have calc₂ : (∫ x in c..c+a, g c - L*(x-c)) =
      a*g c - L*a^2/2 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  rw [calc₁] at left
  rw [calc₂] at right
  have total := add_le_add left right
  rw [intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _),
      intervalIntegral.integral_of_le (le_trans h₁ h₂)] at total
  have h := total.trans (setIntegral_le_integral intg (Eventually.of_forall nonneg))
  have he : a*g c - L*a^2/2 + (a*g c - L*a^2/2) = (g c)^2/L := by
    dsimp [a]
    field_simp
    ring
  rw [he] at h
  simpa [mul_comm] using (div_le_iff₀ hL).mp h

def tail (R : ℝ) := Set.Iic (-R) ∪ Set.Ioi R
def weight (p x : ℝ) := (1+|x|)^p
def invWeight (p x : ℝ) := (1+|x|)^(-p)

theorem weight_pos (p x : ℝ) : 0 < weight p x := by unfold weight; positivity
theorem weight_inv (p x : ℝ) : invWeight p x = (weight p x)⁻¹ := by
  unfold invWeight weight
  exact Real.rpow_neg (by positivity) _

theorem inverse_tail (p R : ℝ) (hp : 1 < p) (hR : 0 ≤ R) :
    IntegrableOn (invWeight p) (tail R) ∧
    (∫ x in tail R, invWeight p x) = 2*(1+R)^(1-p)/(p-1) := by
  let powf := fun x : ℝ => x ^ (-p)
  have hshift : (fun x : ℝ => 1+x) ⁻¹' Set.Ioi (1+R) = Set.Ioi R := by
    ext x; simp
  have mp := measurePreserving_add_left (volume : Measure ℝ) (1:ℝ)
  have mb : MeasurableEmbedding (fun x : ℝ => 1+x) := (Homeomorph.addLeft 1).measurableEmbedding
  have hi : IntegrableOn powf (Set.Ioi (1+R)) := integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
  have hi' := (mp.integrableOn_comp_preimage mb).mpr hi
  rw [hshift] at hi'
  have pos_eq (x : ℝ) (hx : x ∈ Set.Ioi R) : invWeight p x = powf (1+x) := by
    simp [invWeight, powf, abs_of_nonneg (hR.trans (le_of_lt hx))]
  have right : IntegrableOn (invWeight p) (Set.Ioi R) :=
    hi'.congr_fun (fun x hx => (pos_eq x hx).symm) measurableSet_Ioi
  have hcalc := mp.setIntegral_preimage_emb mb powf (Set.Ioi (1+R))
  rw [hshift] at hcalc
  have right_eq : (∫ x in Set.Ioi R, invWeight p x) = (1+R)^(1-p)/(p-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi pos_eq, hcalc]
    dsimp [powf]
    rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) (by linarith : 0 < 1+R)]
    rw [show -p+1=1-p by ring]
    rw [show 1-p = -(p-1) by ring, neg_div_neg_eq]
  have left : IntegrableOn (invWeight p) (Set.Iic (-R)) := by
    have hici : IntegrableOn (fun x : ℝ => (1+|x|)^(-p)) (Set.Ici R) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi right
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have emb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [emb.integrableOn_map_iff]
    simpa [Function.comp_def, invWeight, neg_preimage] using hici
  have left_eq : (∫ x in Set.Iic (-R), invWeight p x) = ∫ x in Set.Ioi R, invWeight p x := by
    rw [← integral_comp_neg_Ioi R]
    simp [invWeight]
  refine ⟨left.union right, ?_⟩
  unfold tail
  rw [setIntegral_union (Iic_disjoint_Ioi (by linarith)) measurableSet_Ioi left right, left_eq, right_eq]
  ring

theorem weighted_schwarz {E : Type*} [MeasurableSpace E] (μ : Measure E) (g w v : E → ℝ)
    (meas : AEStronglyMeasurable g μ) (hn : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x)
    (hv : ∀ x, w x * v x = 1) (iq : Integrable (fun x => (g x)^2*w x) μ)
    (iv : Integrable v μ) (pos : 0 < ∫ x, v x ∂μ) :
    Integrable g μ ∧ (∫ x, g x ∂μ)^2 ≤ (∫ x, (g x)^2*w x ∂μ) * ∫ x, v x ∂μ := by
  have point (c : ℝ) (x : E) : 2*c*g x ≤ (g x)^2*w x + c^2*v x := by
    have e : (g x-c*v x)^2*w x =
        (g x)^2*w x - 2*c*g x + c^2*v x := by
      calc
        _ = (g x)^2*w x - 2*c*g x*(w x*v x) + c^2*v x*(w x*v x) := by ring
        _ = _ := by rw [hv x]; ring
    have hh := mul_nonneg (sq_nonneg (g x-c*v x)) (hw x)
    linarith
  have ig : Integrable g μ := by
    apply (iq.add iv).mono' meas
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    change g x ≤ (g x)^2*w x + v x
    linarith [point 1 x, hn x]
  refine ⟨ig, ?_⟩
  have quad (c : ℝ) : 2*c*(∫ x, g x ∂μ) ≤
      (∫ x, (g x)^2*w x ∂μ) + c^2*(∫ x, v x ∂μ) := by
    have h := integral_mono (ig.const_mul (2*c)) (iq.add (iv.const_mul (c^2))) (point c)
    simpa only [Pi.add_apply, integral_add iq (iv.const_mul _), integral_const_mul] using h
  have h := quad ((∫ x, g x ∂μ)/(∫ x, v x ∂μ))
  field_simp [pos] at h
  nlinarith only [h]

/-- The planar density is expressed in an orthonormal tangent-normal frame.
Only its tangent-coordinate moment and normal-coordinate Lipschitz bound
are required. The estimate is independent of the detector offset. -/
theorem trace_tail (f : ℝ × ℝ → ℝ) (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (cont : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (lip : ∀ x c y : ℝ, f (x,c) - f (x,y) ≤ L*|y-c|)
    (moment : Integrable (fun z : ℝ × ℝ => weight p z.1 * f z))
    (c R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => f (x,c)) (tail R) ∧
      (∫ x in tail R, f (x,c)) ≤ Real.sqrt
        (L*(∫ z : ℝ × ℝ, weight p z.1 * f z) * (2*(1+R)^(1-p)/(p-1))) := by
  let g := fun x : ℝ => f (x,c)
  let m := fun z : ℝ × ℝ => weight p z.1 * f z
  let q := fun x : ℝ => (g x)^2 * weight p x
  let b := fun x : ℝ => L * ∫ y : ℝ, m (x,y)
  have hm : Integrable m (volume.prod volume) := by simpa [Measure.volume_eq_prod, m] using moment
  have ib : Integrable b := hm.integral_prod_left.const_mul L
  have qn (x : ℝ) : 0 ≤ q x := mul_nonneg (sq_nonneg _) (weight_pos p x).le
  have cg : Continuous g := cont.comp (continuous_id.prodMk continuous_const)
  have cw : Continuous (weight p) := by
    unfold weight
    apply Continuous.rpow_const (continuous_const.add continuous_abs)
    intro x
    right
    linarith
  have bound : ∀ᵐ x : ℝ, q x ≤ b x := by
    filter_upwards [hm.prod_right_ae] with x hix
    have hwt := weight_pos p x
    have intf : Integrable (fun y : ℝ => f (x,y)) := by
      have h := hix.const_mul ((weight p x)⁻¹)
      simpa [m, ← mul_assoc, hwt.ne'] using h
    have hc := normal_cone (fun y : ℝ => f (x,y)) c L hL
      (cont.comp (continuous_const.prodMk continuous_id)) (fun y => hn _) intf (lip x c)
    have h := mul_le_mul_of_nonneg_right hc hwt.le
    change (f (x,c))^2 * weight p x ≤ L * ∫ y : ℝ, weight p x * f (x,y)
    rw [integral_const_mul]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h
  have iq : Integrable q := ib.mono' ((cg.pow 2).mul cw).aestronglyMeasurable <|
    bound.mono fun x hx => (by simpa [Real.norm_eq_abs, abs_of_nonneg (qn x)] using hx)
  have mt : (∫ x in tail R, q x) ≤ L * ∫ z : ℝ × ℝ, m z := by
    calc
      _ ≤ ∫ x, q x := setIntegral_le_integral iq (Eventually.of_forall qn)
      _ ≤ ∫ x, b x := integral_mono_ae iq ib bound
      _ = _ := by rw [Measure.volume_eq_prod, integral_prod m hm, ← integral_const_mul]
  obtain ⟨iv, hv⟩ := inverse_tail p R hp hR
  have pos : 0 < 2*(1+R)^(1-p)/(p-1) := by positivity
  have hvpos : 0 < ∫ x in tail R, invWeight p x := hv.symm ▸ pos
  have hc := weighted_schwarz (volume.restrict (tail R)) g (weight p) (invWeight p)
    cg.aestronglyMeasurable (fun x => hn _) (fun x => (weight_pos p x).le)
    (fun x => by rw [weight_inv, mul_inv_cancel₀ (weight_pos p x).ne']) iq.integrableOn iv hvpos
  refine ⟨hc.1, ?_⟩
  apply Real.le_sqrt_of_sq_le
  refine hc.2.trans ?_
  rw [hv]
  exact mul_le_mul_of_nonneg_right mt pos.le

def frame (e : ℂ ≃ₗᵢ[ℝ] ℂ) : (ℝ × ℝ) ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans e.toMeasurableEquiv

theorem frame_apply (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℝ × ℝ) :
    frame e z = e (Complex.mk z.1 z.2) := rfl

theorem detector_tail (f : ℂ → ℝ) (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (cont : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (lip : ∀ z w : ℂ, |f z - f w| ≤ L * ‖z-w‖)
    (moment : Integrable (fun z : ℂ => (1+‖z‖)^p * f z))
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (c R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => f (frame e (t,c))) (tail R) ∧
    (∫ t in tail R, f (frame e (t,c))) ≤ Real.sqrt
      (L*(∫ z : ℂ, (1+‖z‖)^p*f z) * (2*(1+R)^(1-p)/(p-1))) := by
  have pres : MeasurePreserving (frame e) :=
    e.measurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm _)
  have cc : Continuous (frame e) :=
    e.continuous.comp Complex.equivRealProdCLM.symm.continuous
  let pull := fun z : ℝ × ℝ => (1+‖frame e z‖)^p * f (frame e z)
  have big : Integrable pull := (pres.integrable_comp_emb (frame e).measurableEmbedding).mpr moment
  have eqbig : (∫ z, pull z) = ∫ z : ℂ, (1+‖z‖)^p * f z :=
    pres.integral_comp (frame e).measurableEmbedding (fun z : ℂ => (1+‖z‖)^p * f z)
  have le (z : ℝ × ℝ) : weight p z.1 * f (frame e z) ≤ pull z := by
    apply mul_le_mul_of_nonneg_right _ (hn _)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [frame_apply, e.norm_map]
    exact add_le_add_right (Complex.abs_re_le_norm (Complex.mk z.1 z.2)) 1
  have cw : Continuous (fun z : ℝ × ℝ => weight p z.1) := by
    unfold weight
    apply Continuous.rpow_const (continuous_const.add continuous_fst.abs)
    intro x
    right
    linarith
  have im := big.mono' (cw.mul (cont.comp cc)).aestronglyMeasurable (Eventually.of_forall
    (fun z => (show ‖weight p z.1 * f (frame e z)‖ ≤ pull z by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_pos p z.1).le (hn _))]
      exact le z)))
  have normal (x c y : ℝ) : f (frame e (x,c)) - f (frame e (x,y)) ≤ L * |y-c| := by
    have hs : ‖frame e (x,c) - frame e (x,y)‖ = |y-c| := by
      rw [frame_apply, frame_apply, ← e.map_sub, e.norm_map]
      have he : Complex.mk x c - Complex.mk x y = ((c-y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_sub_comm]
    exact (le_abs_self _).trans ((lip _ _).trans_eq (congrArg (L*·) hs))
  have result := trace_tail (fun z => f (frame e z)) p L hp hL (cont.comp cc)
    (fun z => hn _) normal im c R hR
  refine ⟨result.1, result.2.trans (Real.sqrt_le_sqrt ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact (integral_mono im big le).trans_eq eqbig

end TraceBound

namespace AppliedProof

theorem moment_continuity (f : ℂ → ℝ) (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (hc : Continuous f)
    (hn : ∀ z, 0 ≤ f z) (lip : ∀ z w : ℂ, |f z - f w| ≤ L * ‖z-w‖)
    (mom : Integrable (fun z : ℂ => (1+‖z‖)^p*f z)) :
    Continuous (planeRadon f) ∧ ∀ q : Circle × ℝ, Integrable (fun t => f (planePoint q t)) ∧
      ∀ R : ℝ, 0 ≤ R → 0 ≤ planeRadon f q - crop f q R ∧
        planeRadon f q - crop f q R ≤ Real.sqrt (L*(∫ z : ℂ, (1+‖z‖)^p*f z) *
          (2*(1+R)^(1-p)/(p-1))) := by
  let M := ∫ z : ℂ, (1+‖z‖)^p*f z
  let E := fun R : ℝ => Real.sqrt (L*M*(2*(1+R)^(1-p)/(p-1)))
  have point (q : Circle × ℝ) (t : ℝ) :
      TraceBound.frame (_root_.rotation q.1) (t,q.2) = planePoint q t := by
    rw [TraceBound.frame_apply, rotation_apply]
    rfl
  have tailbound (q : Circle × ℝ) (R : ℝ) (hr : 0 ≤ R) :=
    TraceBound.detector_tail f p L hp hL hc hn lip mom (_root_.rotation q.1) q.2 R hr
  have it (q : Circle × ℝ) : Integrable (fun t => f (planePoint q t)) := by
    simpa [TraceBound.tail, point] using (tailbound q 0 le_rfl).1
  have bounds (q : Circle × ℝ) (R : ℝ) (hr : 0 ≤ R) :
      0 ≤ planeRadon f q - crop f q R ∧ planeRadon f q - crop f q R ≤ E R := by
    have h := integral_add_compl (s := Set.Ioc (-R) R) measurableSet_Ioc (it q)
    rw [← integral_Icc_eq_integral_Ioc, compl_Ioc] at h
    change crop f q R + (∫ t in TraceBound.tail R, f (planePoint q t)) = planeRadon f q at h
    have ht : planeRadon f q - crop f q R = ∫ t in TraceBound.tail R, f (planePoint q t) := by linarith
    rw [ht]
    exact ⟨integral_nonneg (fun _ => hn _), by simpa only [point] using (tailbound q R hr).2⟩
  refine ⟨?_, fun q => ⟨it q, bounds q⟩⟩
  have shifted : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have decay : Tendsto (fun R : ℝ => (1+R)^(1-p)) atTop (𝓝 0) := by
    rw [show 1-p = -(p-1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp shifted
  have lim : Tendsto E atTop (𝓝 0) := by
    have hh := ((decay.const_mul 2).div_const (p-1)).const_mul (L*M)
    simpa [E, Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hh
  have cc (R : ℝ) : Continuous (fun q => crop f q R) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply hc.comp
    unfold planePoint
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro q
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (lim.eventually_lt_const (by positivity : (0:ℝ)<ε/3))).exists
  have near := Metric.tendsto_nhds.mp ((cc R).continuousAt (x := q)).tendsto (ε/3) (by positivity)
  filter_upwards [near] with u hu
  rw [Real.dist_eq, abs_lt] at hu ⊢
  obtain ⟨a,b⟩ := bounds q R hR
  obtain ⟨c,d⟩ := bounds u R hR
  constructor <;> linarith [hu.1,hu.2]

end AppliedProof

theorem OMA.solution : type_of% @OMA.S_mo_422540.main :=
  ⟨
  ⟨fun _ f hf hn _ _ g hg hi p => RadonProof.chart_tight f hf hn g hg hi p,
   fun _ f hf hn hi p => RadonProof.chart_exact f hf hn hi p,
   fun _ f hf p g hg hb => RadonProof.chart_dominated f hf p g hg hb,
   fun _ f hf hc => RadonProof.chart_compact f hf hc, RadonProof.smooth_density⟩,
   fun f p L hp hL hc hn lip mom => AppliedProof.moment_continuity f p L hp hL hc hn lip mom⟩
