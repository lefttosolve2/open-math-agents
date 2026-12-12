import OMAReductions.R_mo_297054_R3
import Mathlib

-- The Krzyż conjecture. Existence of normalized atomic maximizers.
-- Credit: @ianchan16384-ship-it

-- Source file: Krzyz/Statement.lean
section Source_Krzyz_Statement
noncomputable section
namespace Krzyz
def disk : Set ℂ := Metric.ball 0 1
def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ ∀ z ∈ disk, f z ≠ 0 ∧ ‖f z‖ < 1
def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)
def bound : ℝ := 2 / Real.exp 1
def model (n : ℕ) (η ξ z : ℂ) : ℂ :=
  η * Complex.exp (-((1 - ξ * z ^ n) / (1 + ξ * z ^ n)))
@[simp] theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, Metric.mem_ball]
@[simp] theorem zero_mem_disk : (0 : ℂ) ∈ disk := by simp
theorem coeff_eq_of_eqOn {f g : ℂ → ℂ} (h : Set.EqOn f g disk) (n : ℕ) :
    coeff n f = coeff n g := by
  exact congrArg (fun c : ℂ => c / (n.factorial : ℂ))
    ((h.iteratedDeriv_of_isOpen Metric.isOpen_ball n) zero_mem_disk)
theorem taylor_eq {f : ℂ → ℂ} (hf : Admissible f) {z : ℂ} (hz : z ∈ disk) :
    ∑' n : ℕ, coeff n f * z ^ n = f z := by
  simpa only [coeff, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) (hz := hz) hf.1
end Krzyz
end
end Source_Krzyz_Statement

-- Source file: Krzyz/AtomMotion.lean
section Source_Krzyz_AtomMotion
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Krzyz.AtomMotion
abbrev Shape (ι : Type*) := (ι → ℝ) × (ι → ℝ)
def site (angle : ℝ) : ℂ := Complex.exp ((angle : ℂ) * Complex.I)
@[simp] theorem norm_site (angle : ℝ) : ‖site angle‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I angle
def kernel (angle : ℝ) (z : ℂ) : ℂ :=
  (site angle + z) / (site angle - z)
def exponent {ι : Type*} [Fintype ι] (p : Shape ι) (z : ℂ) : ℂ :=
  ∑ i, (p.2 i : ℂ) * kernel (p.1 i) z
def diskFunction {ι : Type*} [Fintype ι] (p : Shape ι) (z : ℂ) : ℂ :=
  Complex.exp (-exponent p z)
private theorem site_sub_ne_zero (angle : ℝ) {z : ℂ} (hz : z ∈ disk) :
    site angle - z ≠ 0 := by
  intro h
  have he : site angle = z := sub_eq_zero.mp h
  have hn := mem_disk.mp hz
  rw [← he, norm_site] at hn
  exact (lt_irrefl _) hn
private theorem kernel_re_pos (angle : ℝ) {z : ℂ} (hz : z ∈ disk) :
    0 < (kernel angle z).re := by
  have hden : 0 < Complex.normSq (site angle - z) :=
    Complex.normSq_pos.mpr (site_sub_ne_zero angle hz)
  have hs : Complex.normSq (site angle) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_site, one_pow]
  have hzsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_disk.mp hz, norm_nonneg z]
  have hformula : (kernel angle z).re =
      (Complex.normSq (site angle) - Complex.normSq z) / Complex.normSq (site angle - z) := by
    rw [kernel, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.normSq_apply]
    ring
  rw [hformula, hs]
  exact div_pos (sub_pos.mpr hzsq) hden
theorem admissible_diskFunction {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : Shape ι} (hp : ∀ i, 0 < p.2 i) : Admissible (diskFunction p) := by
  constructor
  · intro z hz
    have hterm (i : ι) : DifferentiableAt ℂ (fun w ↦ (p.2 i : ℂ) * kernel (p.1 i) w) z := by
      unfold kernel
      exact (differentiableAt_const _).mul
        (((differentiableAt_const _).add differentiableAt_id).div
          ((differentiableAt_const _).sub differentiableAt_id) (site_sub_ne_zero _ hz))
    have hsum : DifferentiableAt ℂ (exponent p) z := by
      unfold exponent
      exact DifferentiableAt.fun_sum fun i _ ↦ hterm i
    exact ((Complex.differentiableAt_exp.comp z hsum.neg)).differentiableWithinAt
  · intro z hz
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    have hpos : 0 < (exponent p z).re := by
      simp only [exponent, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (kernel_re_pos _ hz)) Finset.univ_nonempty
    rw [diskFunction, Complex.norm_exp, Complex.neg_re, ← Real.exp_zero, Real.exp_lt_exp]
    exact neg_lt_zero.mpr hpos
end Krzyz.AtomMotion
end
end Source_Krzyz_AtomMotion

-- Source file: Krzyz/CoefficientProjectionFlow.lean
section Source_Krzyz_CoefficientProjectionFlow
noncomputable section
namespace Krzyz.CoefficientProjectionFlow
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology
def extract (r : ℝ) (j : ℕ) (F : ℂ → ℂ) : ℂ :=
  (2 * (π : ℂ) * I)⁻¹ * (∮ z in C(0, r), (1 / z ^ (j + 1)) * F z)
theorem extract_eq_coeff {r : ℝ} (hr : 0 < r) (j : ℕ) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 r)) : extract r j F = coeff j F := by
  have h := hF.circleIntegral_one_div_sub_center_pow_smul hr j
  simp only [sub_zero, smul_eq_mul] at h
  rw [extract, h, coeff]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [Complex.I_ne_zero]
set_option maxHeartbeats 1200000 in
private theorem hasDerivAt_compact_setIntegral {ε t₀ a b : ℝ} (hε : 0 < ε)
    {f d : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (closedBall t₀ ε ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry d) (closedBall t₀ ε ×ˢ Icc a b))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ θ ∈ Icc a b,
      HasDerivAt (fun s => f s θ) (d t θ) t) :
    HasDerivAt (fun t => ∫ θ in Icc a b, f t θ) (∫ θ in Icc a b, d t₀ θ) t₀ := by
  let μ := volume.restrict (Icc a b)
  have ht₀ : t₀ ∈ closedBall t₀ ε := mem_closedBall_self hε.le
  have hnhds := closedBall_mem_nhds t₀ hε
  have hslice (t : ℝ) (ht : t ∈ closedBall t₀ ε) : ContinuousOn (f t) (Icc a b) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨ht, hθ⟩)
  have hsliceD : ContinuousOn (d t₀) (Icc a b) :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨ht₀, hθ⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hae : ∀ᵐ θ ∂μ, θ ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := d) (bound := fun _ => C) hnhds
    (mem_of_superset hnhds fun t ht => (hslice t ht).aestronglyMeasurable measurableSet_Icc)
    ((hslice t₀ ht₀).integrableOn_compact isCompact_Icc)
    (hsliceD.aestronglyMeasurable measurableSet_Icc)
    (hae.mono fun θ hθ t ht => hC (t, θ) ⟨ht, hθ⟩)
    (continuousOn_const.integrableOn_compact isCompact_Icc)
    (hae.mono fun θ hθ t ht => hdiff t ht θ hθ)).2
set_option maxHeartbeats 1600000 in
theorem hasDerivAt_extract {r ε t₀ : ℝ} (hr : 0 < r) (hε : 0 < ε) (j : ℕ)
    {F D : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ z ∈ sphere 0 r,
      HasDerivAt (fun s => F s z) (D t z) t) :
    HasDerivAt (fun t => extract r j (F t)) (extract r j (D t₀)) t₀ := by
  let z : ℝ → ℂ := circleMap 0 r
  let W (θ : ℝ) := (z θ * I) * (1 / (z θ) ^ (j + 1))
  let f (t θ : ℝ) := W θ * F t (z θ)
  let d (t θ : ℝ) := W θ * D t (z θ)
  let K := closedBall t₀ ε ×ˢ Icc 0 (2 * π)
  have hz (θ : ℝ) : z θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere _ hr.le _
  have hz0 (θ : ℝ) : z θ ≠ 0 := by
    intro h
    have hmem := hz θ
    rw [h, mem_sphere, dist_self] at hmem
    exact hr.ne' hmem.symm
  have hzc : Continuous z := continuous_circleMap _ _
  have hW : Continuous W := by
    unfold W
    exact (hzc.mul continuous_const).mul
      (continuous_const.div (hzc.pow _) (fun θ => pow_ne_zero _ (hz0 θ)))
  let Q (p : ℝ × ℝ) : ℝ × ℂ := (p.1, z p.2)
  have hQ : Continuous Q := continuous_fst.prodMk (hzc.comp continuous_snd)
  have hmaps : MapsTo Q K (closedBall t₀ ε ×ˢ sphere (0 : ℂ) r) :=
    fun p hp => ⟨hp.1, hz p.2⟩
  have hf : ContinuousOn (Function.uncurry f) K :=
    (hW.comp continuous_snd).continuousOn.mul (hF.comp hQ.continuousOn hmaps)
  have hd : ContinuousOn (Function.uncurry d) K :=
    (hW.comp continuous_snd).continuousOn.mul (hD.comp hQ.continuousOn hmaps)
  have hfd : ∀ t ∈ closedBall t₀ ε, ∀ θ ∈ Icc 0 (2 * π),
      HasDerivAt (fun s => f s θ) (d t θ) t := by
    intro t ht θ _
    exact (hdiff t ht (z θ) (hz θ)).const_mul (W θ)
  have h := hasDerivAt_compact_setIntegral hε hf hd hfd
  have h' := h.const_mul (2 * (π : ℂ) * I)⁻¹
  simpa only [extract, circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul,
    f, d, W, z, mul_assoc] using h'
theorem hasDerivAt_coeff_from_circle {r ε t₀ : ℝ} (hr : 0 < r) (hε : 0 < ε) (j : ℕ)
    {F D : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ z ∈ sphere 0 r,
      HasDerivAt (fun s => F s z) (D t z) t)
    (hhol : ∀ᶠ t in 𝓝 t₀, DiffContOnCl ℂ (F t) (ball 0 r)) :
    HasDerivAt (fun t => coeff j (F t)) (extract r j (D t₀)) t₀ := by
  apply (hasDerivAt_extract hr hε j hF hD hdiff).congr_of_eventuallyEq
  filter_upwards [hhol] with t ht
  exact (extract_eq_coeff hr j ht).symm
theorem hasDerivAt_realPart {t₀ : ℝ} {F : ℝ → ℂ} {d : ℂ} (h : HasDerivAt F d t₀) :
    HasDerivAt (fun t => (F t).re) d.re t₀ := by
  have hd := (Complex.reCLM.hasFDerivAt.comp t₀ h.hasFDerivAt).hasDerivAt
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Function.comp_def, Complex.reCLM_apply] using hd
end Krzyz.CoefficientProjectionFlow
end
end Source_Krzyz_CoefficientProjectionFlow

-- Source file: Krzyz/Canonical.lean
section Source_Krzyz_Canonical
namespace Krzyz
private theorem denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro he
  have hm : w = -1 := by
    calc
      w = (1 + w) - 1 := by ring
      _ = -1 := by rw [he]; simp
  simp [hm] at hw
theorem cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((1 - w) / (1 + w)).re := by
  have hpos : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mul_pos (sub_pos.mpr hw) (by linarith [norm_nonneg w] : 0 < 1 + ‖w‖)]
  have hre : ((1 - w) / (1 + w)).re = (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, zero_sub, zero_add, Complex.normSq_apply]
    ring
  rw [hre]
  exact div_pos hpos (Complex.normSq_pos.mpr (denom_ne_zero hw))
theorem model_admissible {n : ℕ} (hn : 0 < n) {η ξ : ℂ} (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    Admissible (model n η ξ) := by
  have hd {z : ℂ} (hz : z ∈ disk) : ‖ξ * z ^ n‖ < 1 := by
    rw [norm_mul, norm_pow, hξ, one_mul]
    exact pow_lt_one₀ (norm_nonneg z) (mem_disk.mp hz) hn.ne'
  constructor
  · intro z hz
    have hden := denom_ne_zero (hd hz)
    unfold model
    fun_prop (disch := exact hden)
  · intro z hz
    have hη₀ : η ≠ 0 := by
      intro h
      simp [h] at hη
    constructor
    · exact mul_ne_zero hη₀ (Complex.exp_ne_zero _)
    · rw [model, norm_mul, hη, one_mul, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      exact neg_neg_of_pos (cayley_re_pos (hd hz))
end Krzyz
end Source_Krzyz_Canonical

-- Source file: Krzyz/Sharpness.lean
section Source_Krzyz_Sharpness
open Filter
open scoped Topology
namespace Krzyz
private theorem iteratedDeriv_monomial_comp {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    {d : ℂ} (hd : HasDerivAt F d 0) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z : ℂ => F (z ^ n)) 0 = (n.factorial : ℂ) * d := by
  let R : ℂ → ℂ := fun w => F w - (F 0 + d * w)
  have hR : AnalyticAt ℂ R 0 := by
    dsimp [R]
    fun_prop
  have hL : HasDerivAt (fun w : ℂ => F 0 + d * w) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul d).const_add (F 0))
  have hRd : HasDerivAt R 0 0 := by
    simpa [R] using hd.fun_sub hL
  have hord : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt R 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mpr
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simp [R]
    · simpa using hRd.deriv
  obtain ⟨G, hG, hRG⟩ := (natCast_le_analyticOrderAt hR).mp hord
  have hp0 : (0 : ℂ) ^ n = 0 := zero_pow (Nat.ne_of_gt hn)
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ n) 0 := by fun_prop
  let S : ℂ → ℂ := fun z => R (z ^ n)
  have hS : AnalyticAt ℂ S 0 := by
    exact hR.fun_comp_of_eq hp hp0
  have ht : Tendsto (fun z : ℂ => z ^ n) (𝓝 0) (𝓝 0) := by
    simpa [hp0] using hp.continuousAt.tendsto
  have hSord : (↑(n * 2) : ℕ∞) ≤ analyticOrderAt S 0 := by
    apply (natCast_le_analyticOrderAt hS).mpr
    have hGC : AnalyticAt ℂ (fun z : ℂ => G (z ^ n)) 0 :=
      hG.fun_comp_of_eq hp hp0
    refine ⟨fun z => G (z ^ n), hGC, ?_⟩
    filter_upwards [ht.eventually hRG] with z hz
    simpa only [S, sub_zero, smul_eq_mul, pow_mul] using hz
  have hSderiv : iteratedDeriv n S 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).mp hSord n (by omega)
  have hsplit : (fun z : ℂ => F (z ^ n)) = fun z => F 0 + (d * z ^ n + S z) := by
    funext z
    dsimp [R, S]
    ring
  have hPow : AnalyticAt ℂ (fun z : ℂ => d * z ^ n) 0 := by fun_prop
  rw [hsplit, iteratedDeriv_const_add hn, iteratedDeriv_fun_add hPow.contDiffAt hS.contDiffAt,
    hSderiv, add_zero, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl,
    mul_comm]
theorem coeff_model {n : ℕ} (hn : 0 < n) (η ξ : ℂ) :
    coeff n (model n η ξ) = η * (2 * Complex.exp (-1) * ξ) := by
  let A : ℂ → ℂ := fun w => -((1 - ξ * w) / (1 + ξ * w))
  let F : ℂ → ℂ := fun w => η * Complex.exp (A w)
  have hA0 : A 0 = -1 := by simp [A]
  have hden : (1 : ℂ) + ξ * 0 ≠ 0 := by simp
  have ha : AnalyticAt ℂ A 0 := by
    dsimp [A]
    exact ((show AnalyticAt ℂ (fun w : ℂ => 1 - ξ * w) 0 by fun_prop).div
      (show AnalyticAt ℂ (fun w : ℂ => 1 + ξ * w) 0 by fun_prop) hden).neg
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    fun_prop
  have hlin : HasDerivAt (fun w : ℂ => ξ * w) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ξ
  have ha' : HasDerivAt A (2 * ξ) 0 := by
    have h := HasDerivAt.fun_neg
      (HasDerivAt.fun_div (hlin.const_sub (1 : ℂ)) (hlin.const_add (1 : ℂ)) hden)
    have he : -((-ξ * (1 + ξ * 0) - (1 - ξ * 0) * ξ) / (1 + ξ * 0) ^ 2) = 2 * ξ := by
      simp
      ring
    simpa only [A, he] using h
  have hd : HasDerivAt F (η * (2 * Complex.exp (-1) * ξ)) 0 := by
    have he : η * (Complex.exp (A 0) * (2 * ξ)) = η * (2 * Complex.exp (-1) * ξ) := by
      rw [hA0]
      ring
    simpa only [F, he] using (ha'.cexp.const_mul η)
  change iteratedDeriv n (fun z : ℂ => F (z ^ n)) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_monomial_comp hF hd hn]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_comm, mul_div_assoc, div_self hfact, mul_one]
theorem norm_coeff_model {n : ℕ} (hn : 0 < n) {η ξ : ℂ} (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    ‖coeff n (model n η ξ)‖ = bound := by
  have hexp : ‖Complex.exp (-1)‖ = Real.exp (-1) := by
    simpa using Complex.norm_exp_ofReal (-1)
  rw [coeff_model hn, norm_mul, norm_mul, norm_mul, hη, hξ, hexp]
  simp [bound, Real.exp_neg, div_eq_mul_inv]
end Krzyz
end Source_Krzyz_Sharpness

-- Source file: Krzyz/FirstCoefficient.lean
section Source_Krzyz_FirstCoefficient
open Set Filter
open scoped Topology
namespace Krzyz
theorem Admissible.exists_holomorphic_log {f : ℂ → ℂ} (hf : Admissible f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ EqOn (Complex.exp ∘ g) f disk := by
  have hOpen : IsOpen disk := Metric.isOpen_ball
  haveI : ContractibleSpace disk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem_disk⟩
  have hSimply : IsSimplyConnected disk := (inferInstance : SimplyConnectedSpace disk)
  have hne : (0 : ℂ) ∉ f '' disk := by
    rintro ⟨x, hx, hfx⟩
    exact (hf.2 x hx).1 hfx
  obtain ⟨g, hg, hexp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hSimply hOpen hf.1.continuousOn hne
  refine ⟨g, ?_, hexp⟩
  intro x hx
  have hx' := hOpen.mem_nhds hx
  have hfx := (hf.1 x hx).differentiableAt hx'
  have hfx_ne := (hf.2 x hx).1
  have hgx := (hg x hx).continuousAt hx'
  have him : ContinuousAt (fun z ↦ (g z - g x).im) x :=
    Complex.continuous_im.continuousAt.comp (hgx.sub continuousAt_const)
  have hxsmall : (g x - g x).im ∈ Ioo (-Real.pi) Real.pi := by
    simpa using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have hsmall : ∀ᶠ z in 𝓝 x, (g z - g x).im ∈ Ioo (-Real.pi) Real.pi :=
    him (isOpen_Ioo.mem_nhds hxsmall)
  have heq : (fun z ↦ Complex.log (f z / f x) + g x) =ᶠ[𝓝 x] g := by
    filter_upwards [hx', hsmall] with z hz hgz
    have hratio : f z / f x = Complex.exp (g z - g x) := by
      rw [Complex.exp_sub]
      exact congrArg₂ (· / ·) (hexp hz).symm (hexp hx).symm
    change Complex.log (f z / f x) + g x = g z
    rw [hratio, Complex.log_exp hgz.1 hgz.2.le, sub_add_cancel]
  have hslit : f x / f x ∈ Complex.slitPlane := by
    rw [div_self hfx_ne]
    exact Complex.one_mem_slitPlane
  exact ((((hfx.div_const (f x)).clog hslit).add_const (g x)).congr_of_eventuallyEq
    heq.symm).differentiableWithinAt
end Krzyz
end Source_Krzyz_FirstCoefficient

-- Source file: November28OriginalReplay.lean
section Source_November28OriginalReplay
noncomputable section Replay_Existence
open Filter Function Metric Set
open scoped ENNReal NNReal Topology
namespace Krzyz
def GlobalMaximizer (n : ℕ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ g : ℂ → ℂ, Admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖
theorem norm_coeff_le_one_of_admissible {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) :
    ‖coeff n f‖ ≤ 1 := by
  let E : Set ℝ := {r | ‖coeff n f‖ * r ^ n ≤ 1}
  have hclosed : IsClosed E :=
    isClosed_le (continuous_const.mul (continuous_id.pow n)) continuous_const
  have hcontain : Ioo (0 : ℝ) 1 ⊆ E := by
    intro r hr
    have hd := hf.1.diffContOnCl_ball
      (closedBall_subset_ball (show r < 1 from hr.2) : closedBall (0 : ℂ) r ⊆ disk)
    have hsphere (z : ℂ) (hz : z ∈ sphere 0 r) : ‖f z‖ ≤ 1 :=
      (hf.2 z ((sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)) hz)).2.le
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1 hd hsphere
    have hnc := (le_div_iff₀ (pow_pos hr.1 n)).mp hc
    change ‖coeff n f‖ * r ^ n ≤ 1
    rw [coeff, norm_div, Complex.norm_natCast]
    calc
      ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ) * r ^ n =
          (‖iteratedDeriv n f 0‖ * r ^ n) / (n.factorial : ℝ) := by ring
      _ ≤ 1 := (div_le_one₀ (by positivity : 0 < (n.factorial : ℝ))).mpr
        (by simpa only [mul_one] using hnc)
  have hone : (1 : ℝ) ∈ E := hclosed.closure_subset_iff.mpr hcontain (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact right_mem_Icc.mpr zero_le_one)
  simpa [E] using hone
private theorem exists_norm_pow_comparison {z : ℂ} (hz : z ∈ disk) :
    ∃ m : ℕ, ∀ f : ℂ → ℂ, Admissible f →
      ‖f 0‖ ^ m ≤ ‖f z‖ ∧ ‖f z‖ ^ m ≤ ‖f 0‖ := by
  let r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_disk.mp hz
  have hr : 0 < 1 - r := sub_pos.mpr hr1
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 + r) / (1 - r))
  refine ⟨m, ?_⟩
  intro f hf
  obtain ⟨g, hg, hexp⟩ := hf.exists_holomorphic_log
  have hgneg (w : ℂ) (hw : w ∈ disk) : (g w).re < 0 := by
    have hw' := (hf.2 w hw).2
    rwa [← hexp hw, Function.comp_apply, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp] at hw'
  let t := -(g 0).re
  let H : ℂ → ℂ := fun w => (t : ℂ) + g 0 - g w
  have ht : 0 < t := neg_pos.mpr (hgneg 0 zero_mem_disk)
  have hHre (w : ℂ) : (H w).re = -(g w).re := by
    simp only [H, t, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have hHpos (w : ℂ) (hw : w ∈ disk) : 0 < (H w).re := by
    rw [hHre]
    exact neg_pos.mpr (hgneg w hw)
  have hH0 : H 0 = (t : ℂ) := by simp [H]
  have hHd : DifferentiableOn ℂ H disk :=
    (differentiableOn_const ((t : ℂ) + g 0)).sub hg
  have hden (w : ℂ) (hw : w ∈ disk) : H w + (t : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith only [he, hHpos w hw, ht]
  let b : ℂ → ℂ := fun w => (H w - (t : ℂ)) / (H w + (t : ℂ))
  have hbd : DifferentiableOn ℂ b disk :=
    (hHd.sub (differentiableOn_const (t : ℂ))).div
      (hHd.add (differentiableOn_const (t : ℂ))) hden
  have hb0 : b 0 = 0 := by simp [b, hH0]
  have hbmap : MapsTo b disk (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    change ‖(H w - (t : ℂ)) / (H w + (t : ℂ))‖ ≤ 1
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr (hden w hw))]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith only [mul_nonneg (hHpos w hw).le ht.le]
  have hbz := Complex.norm_le_norm_of_mapsTo_ball hbd hbmap hb0 hr1
  have hzratio : ‖H z - (t : ℂ)‖ ≤ r * ‖H z + (t : ℂ)‖ := by
    change ‖(H z - (t : ℂ)) / (H z + (t : ℂ))‖ ≤ r at hbz
    exact (div_le_iff₀ (norm_pos_iff.mpr (hden z hz))).mp (by simpa only [norm_div] using hbz)
  have hzsq := pow_le_pow_left₀ (norm_nonneg _) hzratio 2
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero] at hzsq
  have hrsq : 0 ≤ 1 - r ^ 2 := by
    nlinarith only [mul_nonneg hr.le (show 0 ≤ 1 + r from by positivity)]
  have hre_sq : ((H z).re - t) ^ 2 ≤ (r * ((H z).re + t)) ^ 2 := by
    nlinarith only [hzsq, mul_nonneg hrsq (sq_nonneg (H z).im)]
  obtain ⟨hzlo, hzhi⟩ :=
    abs_le_of_sq_le_sq' hre_sq (mul_nonneg hr0 (add_pos (hHpos z hz) ht).le)
  have hm_sr : 1 + r ≤ (m : ℝ) * (1 - r) := ((div_lt_iff₀ hr).mp hm).le
  have hupper : (H z).re ≤ (m : ℝ) * t := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (H z).re * (1 - r) ≤ t * (1 + r) := by nlinarith only [hzhi]
      _ ≤ t * ((m : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hm_sr ht.le
      _ = ((m : ℝ) * t) * (1 - r) := by ring
  have hlower : t ≤ (m : ℝ) * (H z).re := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      t * (1 - r) ≤ (H z).re * (1 + r) := by nlinarith only [hzlo]
      _ ≤ (H z).re * ((m : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hm_sr (hHpos z hz).le
      _ = ((m : ℝ) * (H z).re) * (1 - r) := by ring
  have hfnorm (w : ℂ) (hw : w ∈ disk) : ‖f w‖ = Real.exp (-(H w).re) := by
    rw [← hexp hw, Function.comp_apply, Complex.norm_exp, hHre, neg_neg]
  constructor
  · rw [hfnorm 0 zero_mem_disk, hfnorm z hz, ← Real.exp_nat_mul, hH0, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by simpa only [mul_neg] using neg_le_neg hupper)
  · rw [hfnorm z hz, hfnorm 0 zero_mem_disk, ← Real.exp_nat_mul, hH0, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by simpa only [mul_neg] using neg_le_neg hlower)
private def taylorData : Set (ℕ → ℂ) :=
  Set.range fun f : {f : ℂ → ℂ // Admissible f} => fun k => coeff k f.val
private def coefficientBox : Set (ℕ → ℂ) :=
  Set.pi Set.univ fun _ => closedBall (0 : ℂ) 1
private theorem taylorData_subset_box : taylorData ⊆ coefficientBox := by
  rintro a ⟨f, rfl⟩ k _
  simpa only [mem_closedBall, dist_zero_right] using norm_coeff_le_one_of_admissible f.property k
private theorem isCompact_closure_taylorData : IsCompact (closure taylorData) := by
  have hbox : IsCompact coefficientBox := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact hbox.of_isClosed_subset isClosed_closure (hbox.isClosed.closure_subset_iff.mpr taylorData_subset_box)
private theorem realizes_taylorData_of_nonzero {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (ha : a ∈ closure taylorData) (haₙ : 0 < ‖a n‖) :
    ∃ f : ℂ → ℂ, Admissible f ∧ ∀ k : ℕ, coeff k f = a k := by
  have hbox : IsClosed coefficientBox :=
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _) : IsCompact coefficientBox).isClosed
  have hac : ∀ k : ℕ, ‖a k‖ ≤ 1 := fun k => by
    have h := (hbox.closure_subset_iff.mpr taylorData_subset_box ha) k (mem_univ k)
    simpa only [mem_closedBall, dist_zero_right] using h
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have hp := p.le_radius_of_bound 1 (r := (1 : ℝ≥0)) fun k => by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hac k
    simpa only [ENNReal.coe_one] using hp
  let F : ℂ → ℂ := p.sum
  have hF : HasFPowerSeriesOnBall F p 0 p.radius :=
    p.hasFPowerSeriesOnBall ((show (0 : ℝ≥0∞) < 1 by simp).trans_le hrad)
  have hFdiff : DifferentiableOn ℂ F disk := by
    refine hF.differentiableOn.mono ?_
    have hs : eball (0 : ℂ) 1 ⊆ eball 0 p.radius := eball_subset_eball hrad
    rwa [← ENNReal.coe_one, eball_coe, NNReal.coe_one] at hs
  have hFcoeff (k : ℕ) : coeff k F = a k := by
    have he : (k.factorial : ℂ) * a k = iteratedDeriv k F 0 := by
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
        nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hF.factorial_smul (1 : ℂ) k
    unfold coeff
    exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr
      (by simpa only [mul_comm] using he.symm)
  have hFsum (z : ℂ) : F z = ∑' k : ℕ, a k * z ^ k := by
    simpa only [F, p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul]
      using FormalMultilinearSeries.ofScalars_sum_eq a z
  obtain ⟨q, hq, hqlim⟩ := mem_closure_iff_seq_limit.mp ha
  have hfexists (j : ℕ) : ∃ f : {f : ℂ → ℂ // Admissible f}, (fun k => coeff k f.val) = q j :=
    hq j
  let f (j : ℕ) := Classical.choose (hfexists j)
  have hfj (j : ℕ) : (fun k => coeff k (f j).val) = q j := Classical.choose_spec (hfexists j)
  have hcoefflim (k : ℕ) : Tendsto (fun j => coeff k (f j).val) atTop (𝓝 (a k)) :=
    ((tendsto_pi_nhds.mp hqlim) k).congr fun j => (congrFun (hfj j) k).symm
  have hvals (z : ℂ) (hz : z ∈ disk) : Tendsto (fun j => (f j).val z) atTop (𝓝 (F z)) := by
    rw [hFsum]
    have hlim := tendsto_tsum_of_dominated_convergence
      (f := fun j k => coeff k (f j).val * z ^ k) (g := fun k => a k * z ^ k)
      (summable_geometric_of_lt_one (norm_nonneg z) (mem_disk.mp hz))
      (fun k => (hcoefflim k).mul_const (z ^ k))
      (Eventually.of_forall fun j k => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k)
          (norm_coeff_le_one_of_admissible (f j).property k))
    exact hlim.congr fun j => taylor_eq (f j).property hz
  have hFle (z : ℂ) (hz : z ∈ disk) : ‖F z‖ ≤ 1 :=
    le_of_tendsto' ((hvals z hz).norm) fun j => ((f j).property.2 z hz).2.le
  have hFnotconst (c : ℂ) : ¬ EqOn F (fun _ => c) disk := by
    intro he
    have hncoeff : a n = 0 := by
      rw [← hFcoeff n, coeff_eq_of_eqOn he n, coeff, iteratedDeriv_const, if_neg hn.ne', zero_div]
    exact haₙ.ne' (by simp only [hncoeff, norm_zero])
  have hFpow (z : ℂ) (hz : z ∈ disk) :
      ∃ m : ℕ, ‖F 0‖ ^ m ≤ ‖F z‖ ∧ ‖F z‖ ^ m ≤ ‖F 0‖ := by
    obtain ⟨m, hcmp⟩ := exists_norm_pow_comparison hz
    refine ⟨m, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto ((hvals 0 zero_mem_disk).norm.pow m) (hvals z hz).norm
        (Eventually.of_forall fun j => (hcmp (f j).val (f j).property).1)
    · exact le_of_tendsto_of_tendsto ((hvals z hz).norm.pow m) (hvals 0 zero_mem_disk).norm
        (Eventually.of_forall fun j => (hcmp (f j).val (f j).property).2)
  have hF0 : F 0 ≠ 0 := by
    intro hzero
    apply hFnotconst 0
    intro z hz
    obtain ⟨m, _, hcmp⟩ := hFpow z hz
    by_contra hne
    have hpos := pow_pos (norm_pos_iff.mpr hne) m
    rw [hzero, norm_zero] at hcmp
    exact (not_le_of_gt hpos) hcmp
  refine ⟨F, ⟨hFdiff, ?_⟩, hFcoeff⟩
  intro z hz
  constructor
  · obtain ⟨m, hcmp, _⟩ := hFpow z hz
    exact norm_pos_iff.mp ((pow_pos (norm_pos_iff.mpr hF0) m).trans_le hcmp)
  · refine lt_of_le_of_ne (hFle z hz) ?_
    intro he
    have hmax : IsMaxOn (norm ∘ F) disk z := isMaxOn_iff.mpr fun w hw => by
      simpa only [Function.comp_def, he] using hFle w hw
    exact hFnotconst (F z) (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      Metric.isPreconnected_ball Metric.isOpen_ball hFdiff hz hmax)
theorem exists_globalMaximizer (n : ℕ) (hn : 0 < n) : ∃ f : ℂ → ℂ, GlobalMaximizer n f := by
  let g := model n 1 1
  have hg : Admissible g := model_admissible hn (by simp) (by simp)
  have hgc : ‖coeff n g‖ = bound := norm_coeff_model hn (by simp) (by simp)
  have hb : 0 < bound := div_pos (by norm_num) (Real.exp_pos _)
  have hgdata : (fun k => coeff k g) ∈ closure taylorData :=
    subset_closure (show (fun k => coeff k g) ∈ taylorData from ⟨⟨g, hg⟩, rfl⟩)
  obtain ⟨a, ha, hmax⟩ := isCompact_closure_taylorData.exists_isMaxOn ⟨_, hgdata⟩
    ((continuous_apply n).norm.continuousOn : ContinuousOn (fun b : ℕ → ℂ => ‖b n‖) _)
  have hpos : 0 < ‖a n‖ := hb.trans_le (hgc ▸ (isMaxOn_iff.mp hmax _ hgdata))
  obtain ⟨f, hf, hcoeff⟩ := realizes_taylorData_of_nonzero hn ha hpos
  refine ⟨f, hf, ?_⟩
  intro F hF
  rw [hcoeff n]
  exact isMaxOn_iff.mp hmax _ (subset_closure
    (show (fun k => coeff k F) ∈ taylorData from ⟨⟨F, hF⟩, rfl⟩))
end Krzyz
end Replay_Existence
noncomputable section Replay_Normalization
namespace Krzyz
def rotate (η ξ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  η * f (ξ * z)
private theorem mul_mapsTo_disk {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Set.MapsTo (ξ * ·) disk disk := by
  intro z hz
  rw [mem_disk, norm_mul, hξ, one_mul]
  exact mem_disk.mp hz
theorem admissible_rotate {f : ℂ → ℂ} (hf : Admissible f) {η ξ : ℂ}
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    Admissible (rotate η ξ f) := by
  have hmaps := mul_mapsTo_disk hξ
  have hconst (a : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => a) disk := differentiableOn_const a
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) disk := differentiableOn_id
  have hd : DifferentiableOn ℂ (ξ * ·) disk := (hconst ξ).mul hid
  refine ⟨(hconst η).mul (hf.1.comp hd hmaps), ?_⟩
  intro z hz
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  have hval := hf.2 (ξ * z) (hmaps hz)
  exact ⟨mul_ne_zero hη0 hval.1, by simpa only [rotate, norm_mul, hη, one_mul] using hval.2⟩
theorem coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) (η : ℂ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    coeff n (rotate η ξ f) = ξ ^ n * (η * coeff n f) := by
  have ho : IsOpen disk := Metric.isOpen_ball
  have hc : ContDiffOn ℂ n f disk :=
    (hf.1.analyticOnNhd ho).contDiffOn_of_completeSpace
  have hscale := iteratedDerivWithin_comp_const_smul zero_mem_disk ho.uniqueDiffOn hc ξ
    (mul_mapsTo_disk hξ)
  rw [mul_zero, iteratedDerivWithin_of_isOpen ho zero_mem_disk,
    iteratedDerivWithin_of_isOpen ho zero_mem_disk, smul_eq_mul] at hscale
  unfold coeff rotate
  rw [iteratedDeriv_const_mul_field, hscale]
  simp [div_eq_mul_inv, mul_left_comm, mul_comm]
theorem norm_coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) {η ξ : ℂ}
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    ‖coeff n (rotate η ξ f)‖ = ‖coeff n f‖ := by
  rw [coeff_rotate hf n η hξ]
  simp only [norm_mul, norm_pow, hη, hξ, one_pow, one_mul]
private theorem norm_phase {a : ℂ} (ha : a ≠ 0) : ‖(‖a‖ : ℂ) / a‖ = 1 := by
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ha)]
theorem exists_rotation_normalized {f : ℂ → ℂ} (hf : Admissible f) {n : ℕ}
    (hn : 0 < n) (ha : coeff n f ≠ 0) :
    ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧
      rotate η ξ f 0 = (‖f 0‖ : ℂ) ∧
      coeff n (rotate η ξ f) = (‖coeff n f‖ : ℂ) := by
  have h0 := (hf.2 0 zero_mem_disk).1
  let η : ℂ := (‖f 0‖ : ℂ) / f 0
  have hη : ‖η‖ = 1 := norm_phase h0
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  let b := η * coeff n f
  have hb : b ≠ 0 := mul_ne_zero hη0 ha
  obtain ⟨ξ, hpow⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b‖ : ℂ) / b) hn
  have hξ : ‖ξ‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hpow, norm_phase hb]
  refine ⟨η, ξ, hη, hξ, ?_, ?_⟩
  · simpa only [rotate, mul_zero, η] using div_mul_cancel₀ (‖f 0‖ : ℂ) h0
  · rw [coeff_rotate hf n η hξ]
    change ξ ^ n * b = _
    rw [hpow, div_mul_cancel₀ _ hb]
    simp [b, hη]
end Krzyz
end Replay_Normalization
section Replay_Reduction
namespace Krzyz
def NormalizedGlobalMaximizer (n : ℕ) (f : ℂ → ℂ) : Prop :=
  GlobalMaximizer n f ∧ f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = (‖coeff n f‖ : ℂ)
theorem globalMaximizer_coeff_pos {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : GlobalMaximizer n f) : 0 < ‖coeff n f‖ := by
  have hmodel : Admissible (model n 1 1) := model_admissible hn (by simp) (by simp)
  have hsharp : ‖coeff n (model n 1 1)‖ = bound := norm_coeff_model hn (by simp) (by simp)
  have hpos : 0 < bound := div_pos (by norm_num) (Real.exp_pos _)
  rw [← hsharp] at hpos
  exact hpos.trans_le (hf.2 _ hmodel)
theorem normalize_globalMaximizer {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : GlobalMaximizer n f) :
    ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧ NormalizedGlobalMaximizer n (rotate η ξ f) := by
  obtain ⟨η, ξ, hη, hξ, hzero, hcoeff⟩ := exists_rotation_normalized hf.1 hn
    (norm_pos_iff.mp (globalMaximizer_coeff_pos hn hf))
  refine ⟨η, ξ, hη, hξ, ⟨admissible_rotate hf.1 hη hξ, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [norm_coeff_rotate hf.1 n hη hξ]
    exact hf.2 g hg
  · rw [hzero, Complex.norm_of_nonneg (norm_nonneg _)]
  · rw [norm_coeff_rotate hf.1 n hη hξ, hcoeff]
theorem NormalizedGlobalMaximizer.realPartMax {n : ℕ} {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) ⦃g : ℂ → ℂ⦄ (hg : Admissible g) :
    (coeff n g).re ≤ (coeff n f).re := by
  rw [hf.2.2, Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (hf.1.2 g hg)
end Krzyz
end Replay_Reduction
section Replay_DoubleRoots
namespace Krzyz
open Polynomial
open scoped BigOperators Polynomial Topology
theorem isRoot_and_isRoot_derivative_of_trace {P : ℂ[X]} {u : ℝ → ℂ} {V : ℝ → ℝ}
    {t : ℝ} {u' : ℂ} (n : ℕ) (hu : HasDerivAt u u' t) (hu' : u' ≠ 0)
    (hV : DifferentiableAt ℝ V t) (hVpos : ∀ s, 0 ≤ V s) (hzero : V t = 0)
    (hpolynomial : ∀ s, P.eval (u s) = u s ^ n * (V s : ℂ)) :
    P.IsRoot (u t) ∧ P.derivative.IsRoot (u t) := by
  have hmin : IsLocalMin V t := by
    apply Filter.Eventually.of_forall
    intro s
    calc
      V t = 0 := hzero
      _ ≤ V s := hVpos s
  have hV' : HasDerivAt V 0 t := hmin.deriv_eq_zero ▸ hV.hasDerivAt
  have hVC : HasDerivAt (fun s => (V s : ℂ)) 0 t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hV'
  have hprod : HasDerivAt (fun s => u s ^ n * (V s : ℂ)) 0 t := by
    simpa only [hzero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] using!
      (hu.fun_pow n).fun_mul hVC
  have hleft : HasDerivAt (fun s => P.eval (u s)) 0 t :=
    hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall hpolynomial)
  have hright : HasDerivAt (fun s => P.eval (u s)) (P.derivative.eval (u t) * u') t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (P.hasDerivAt (u t)).complexToReal_fderiv.comp_hasDerivAt t hu
  have hmul := hright.unique hleft
  exact ⟨by simp [IsRoot, hpolynomial t, hzero], (mul_eq_zero.mp hmul).resolve_right hu'⟩
theorem two_le_rootMultiplicity_of_isRoot_derivative {R : Type*} [CommRing R]
    {P : R[X]} (hP : P ≠ 0) {z : R} (hz : P.IsRoot z)
    (hd : P.derivative.IsRoot z) : 2 ≤ P.rootMultiplicity z := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hz
  have hQroot : Q.IsRoot z := by
    rw [hQ, derivative_mul] at hd
    simpa [IsRoot] using hd
  obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hQroot
  apply (le_rootMultiplicity_iff hP).mpr
  refine ⟨T, ?_⟩
  rw [hQ, hT, pow_two, mul_assoc]
theorem card_le_of_double_roots {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hP : P ≠ 0) {n : ℕ} (hdeg : P.natDegree ≤ 2 * n)
    {sites : Finset R} (hsite : ∀ z ∈ sites, P.IsRoot z ∧ P.derivative.IsRoot z) :
    sites.card ≤ n := by
  classical
  have hsubset : sites ⊆ P.roots.toFinset := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hsite z hz).1)
  have hbound : 2 * sites.card ≤ 2 * n := calc
    2 * sites.card = ∑ z ∈ sites, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ sites, P.roots.count z := Finset.sum_le_sum fun z hz => by
      rw [count_roots]
      exact two_le_rootMultiplicity_of_isRoot_derivative hP (hsite z hz).1 (hsite z hz).2
    _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun z _ _ => Nat.zero_le _
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ 2 * n := (card_roots' P).trans hdeg
  omega
end Krzyz
end Replay_DoubleRoots
noncomputable section Replay_FirstVariation
namespace Krzyz.FirstVariation
open Complex Filter Metric Set
open scoped Topology
def pointKernel (ξ z : ℂ) : ℂ := (ξ + z) / (ξ - z)
def addPointMass (f : ℂ → ℂ) (ξ : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(t : ℂ) * pointKernel ξ z)
@[simp] theorem addPointMass_zero (f : ℂ → ℂ) (ξ : ℂ) : addPointMass f ξ 0 = f := by
  funext z
  simp [addPointMass]
def V (n : ℕ) (f : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  (coeff n f + 2 * ∑ j ∈ Finset.range n, coeff j f * ξ⁻¹ ^ (n - j)).re
private theorem pointKernel_denom_ne {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ disk) :
    ξ - z ≠ 0 := by
  intro he
  have hzlt := mem_disk.mp hz
  rw [← sub_eq_zero.mp he, hξ] at hzlt
  exact (lt_irrefl _) hzlt
theorem differentiableOn_pointKernel {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    DifferentiableOn ℂ (pointKernel ξ) disk := by
  intro z hz
  exact (((differentiableAt_const ξ).add differentiableAt_id).div
    ((differentiableAt_const ξ).sub differentiableAt_id)
    (pointKernel_denom_ne hξ hz)).differentiableWithinAt
theorem pointKernel_re_pos {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ disk) :
    0 < (pointKernel ξ z).re := by
  have hden : 0 < Complex.normSq (ξ - z) := Complex.normSq_pos.mpr (pointKernel_denom_ne hξ hz)
  have hunit : Complex.normSq ξ = 1 := by rw [Complex.normSq_eq_norm_sq, hξ, one_pow]
  have hsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_disk.mp hz, norm_nonneg z]
  have hformula : (pointKernel ξ z).re =
      (Complex.normSq ξ - Complex.normSq z) / Complex.normSq (ξ - z) := by
    rw [pointKernel, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.normSq_apply]
    ring
  rw [hformula, hunit]
  exact div_pos (sub_pos.mpr hsq) hden
private theorem differentiableOn_addPointMass {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (t : ℝ) : DifferentiableOn ℂ (addPointMass f ξ t) disk :=
  hf.mul (((differentiableOn_const (-(t : ℂ))).mul (differentiableOn_pointKernel hξ)).cexp)
theorem admissible_addPointMass {f : ℂ → ℂ} (hf : Admissible f)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 ≤ t) : Admissible (addPointMass f ξ t) := by
  refine ⟨differentiableOn_addPointMass hf.1 hξ t, fun z hz => ⟨?_, ?_⟩⟩
  · exact mul_ne_zero (hf.2 z hz).1 (Complex.exp_ne_zero _)
  · have hexp : ‖Complex.exp (-(t : ℂ) * pointKernel ξ z)‖ ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
      simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero] using
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (pointKernel_re_pos hξ hz).le
    rw [addPointMass, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hexp).trans_lt (hf.2 z hz).2
private theorem iteratedDeriv_pointReciprocal (ξ : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => (ξ - z)⁻¹) 0 = (k.factorial : ℂ) * ξ⁻¹ ^ (k + 1) := by
  rw [iteratedDeriv_comp_const_sub k (fun z : ℂ => z⁻¹) ξ]
  simp only [sub_zero, smul_eq_mul]
  have h := iteratedDerivWithin_one_div (𝕜 := ℂ) (s := Set.univ) k isOpen_univ
    (Set.mem_univ ξ)
  simp only [iteratedDerivWithin_univ, one_div] at h
  rw [h, show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, ← inv_pow]
  calc
    _ = ((-1 : ℂ) * -1) ^ k * (k.factorial : ℂ) * ξ⁻¹ ^ (k + 1) := by
      rw [mul_pow]
      ring
    _ = _ := by simp
theorem coeff_pointKernel {ξ : ℂ} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    coeff k (pointKernel ξ) = if k = 0 then 1 else 2 * ξ⁻¹ ^ k := by
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hξ
    exact zero_ne_one hξ
  by_cases hk : k = 0
  · subst k
    simp [coeff, pointKernel, hξ0]
  · have he : Set.EqOn (pointKernel ξ) (fun z : ℂ => (2 * ξ) * (ξ - z)⁻¹ - 1) disk := by
      intro z hz
      change (ξ + z) / (ξ - z) = (2 * ξ) * (ξ - z)⁻¹ - 1
      field_simp [pointKernel_denom_ne hξ hz]
      ring
    have hlin : AnalyticAt ℂ (fun z : ℂ => ξ - z) 0 := analyticAt_const.sub analyticAt_id
    have hrec : AnalyticAt ℂ (fun z : ℂ => (ξ - z)⁻¹) 0 := hlin.inv (by simpa using hξ0)
    have hleft : ContDiffAt ℂ k (fun z : ℂ => (2 * ξ) * (ξ - z)⁻¹) 0 :=
      (analyticAt_const.mul hrec).contDiffAt
    have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [coeff_eq_of_eqOn he, coeff, iteratedDeriv_fun_sub hleft contDiffAt_const,
      iteratedDeriv_const, if_neg hk, sub_zero, iteratedDeriv_const_mul_field,
      iteratedDeriv_pointReciprocal, if_neg hk, pow_succ]
    calc
      _ = (ξ * ξ⁻¹) * (2 * (ξ⁻¹ ^ k)) := by field_simp [hfact]
      _ = _ := by rw [mul_inv_cancel₀ hξ0, one_mul]
theorem coeff_mul_at_zero {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff n (fun z => f z * g z) =
      ∑ j ∈ Finset.range (n + 1), coeff j f * coeff (n - j) g := by
  simp only [coeff]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_choose ℂ (by simpa using Finset.mem_range.mp hj)]
  have hk (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]
theorem coeff_mul_pointKernel (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    coeff n (fun z => f z * pointKernel ξ z) =
      coeff n f + 2 * ∑ j ∈ Finset.range n, coeff j f * ξ⁻¹ ^ (n - j) := by
  have hfA : AnalyticAt ℂ f 0 := hf.analyticOnNhd isOpen_ball 0 zero_mem_disk
  have hξA : AnalyticAt ℂ (pointKernel ξ) 0 :=
    (differentiableOn_pointKernel hξ).analyticOnNhd isOpen_ball 0 zero_mem_disk
  rw [coeff_mul_at_zero hfA hξA, Finset.sum_range_succ, Nat.sub_self, coeff_pointKernel hξ 0,
    if_pos rfl, mul_one]
  calc
    _ = (∑ j ∈ Finset.range n, (2 : ℂ) * (coeff j f * ξ⁻¹ ^ (n - j))) + coeff n f := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      rw [coeff_pointKernel hξ, if_neg (by omega : n - j ≠ 0)]
      ring
    _ = _ := by rw [← Finset.mul_sum, add_comm]
theorem hasDerivAt_coeff_addPointMass (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    HasDerivAt (fun t => coeff n (addPointMass f ξ t))
      (-coeff n (fun z => f z * pointKernel ξ z)) 0 := by
  let r : ℝ := 1 / 2
  let F := addPointMass f ξ
  let D (t : ℝ) (z : ℂ) := -(F t z * pointKernel ξ z)
  let E := closedBall (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r
  have hr : 0 < r := by norm_num [r]
  have hc : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact mem_disk.mpr (hz.trans_lt (by norm_num [r]))
  have hclosure : closure (ball (0 : ℂ) r) ⊆ disk := closure_ball_subset_closedBall.trans hc
  have hzE : MapsTo Prod.snd E disk := fun _ hp => hc (sphere_subset_closedBall hp.2)
  have hkc : ContinuousOn (fun p : ℝ × ℂ => pointKernel ξ p.2) E :=
    (differentiableOn_pointKernel hξ).continuousOn.comp continuous_snd.continuousOn hzE
  have hfc : ContinuousOn (fun p : ℝ × ℂ => f p.2) E :=
    hf.continuousOn.comp continuous_snd.continuousOn hzE
  have htc : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hFc : ContinuousOn (Function.uncurry F) E :=
    hfc.mul ((htc.neg.continuousOn.mul hkc).cexp)
  have hDc : ContinuousOn (Function.uncurry D) E := (hFc.mul hkc).neg
  have hdiff : ∀ t ∈ closedBall (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r,
      HasDerivAt (fun s => F s z) (D t z) t := by
    intro t _ z _
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hd := (ht.neg.mul_const (pointKernel ξ z)).cexp.const_mul (f z)
    refine hd.congr_deriv ?_
    change f z * (Complex.exp (-(t : ℂ) * pointKernel ξ z) * (-(1 : ℂ) * pointKernel ξ z)) =
      -(f z * Complex.exp (-(t : ℂ) * pointKernel ξ z) * pointKernel ξ z)
    ring
  have hhol : ∀ᶠ t in 𝓝 (0 : ℝ), DiffContOnCl ℂ (F t) (ball 0 r) :=
    Eventually.of_forall fun t => ((differentiableOn_addPointMass hf hξ t).mono hclosure).diffContOnCl
  have hd := CoefficientProjectionFlow.hasDerivAt_coeff_from_circle hr zero_lt_one n hFc hDc hdiff hhol
  have hDzero : D 0 = (fun z : ℂ => -(f z * pointKernel ξ z)) := by
    funext z
    simp [D, F]
  have hDhol : DiffContOnCl ℂ (fun z : ℂ => -(f z * pointKernel ξ z)) (ball 0 r) :=
    ((hf.mul (differentiableOn_pointKernel hξ)).neg.mono hclosure).diffContOnCl
  rw [hDzero, CoefficientProjectionFlow.extract_eq_coeff hr n hDhol] at hd
  simpa only [F, coeff, iteratedDeriv_fun_neg, neg_div] using hd
theorem hasDerivAt_real_coeff_addPointMass (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    HasDerivAt (fun t => (coeff n (addPointMass f ξ t)).re) (-V n f ξ) 0 := by
  simpa only [V, Complex.neg_re, coeff_mul_pointKernel n hf hξ] using
    CoefficientProjectionFlow.hasDerivAt_realPart (hasDerivAt_coeff_addPointMass n hf hξ)
theorem V_nonneg_of_max (n : ℕ) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) : 0 ≤ V n f ξ := by
  have hder := hasDerivAt_real_coeff_addPointMass n hf.1 hξ
  have hlocal : IsMaxOn (fun t => (coeff n (addPointMass f ξ t)).re) (Ici 0) 0 := by
    apply isMaxOn_iff.mpr
    intro t ht
    simpa only [addPointMass_zero] using hmax _ (admissible_addPointMass hf hξ ht)
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici 0) (0 : ℝ) := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
    exact fun _ h => h.1
  have hle := hlocal.localize.hasFDerivWithinAt_nonpos hder.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, neg_nonpos] using hle
end Krzyz.FirstVariation
end Replay_FirstVariation
noncomputable section Replay_CirclePolynomial
namespace Krzyz
open scoped BigOperators ComplexConjugate Polynomial
open Polynomial
def circlePolynomial (n : ℕ) (f : ℂ → ℂ) : ℂ[X] :=
  monomial n ((coeff n f).re : ℂ) +
    ∑ j ∈ Finset.range n,
      (monomial j (coeff j f) + monomial (2 * n - j) (conj (coeff j f)))
theorem natDegree_circlePolynomial_le (n : ℕ) (f : ℂ → ℂ) :
    (circlePolynomial n f).natDegree ≤ 2 * n := by
  unfold circlePolynomial
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_monomial_le _).trans (by omega)
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_monomial_le _).trans (by omega)
    · exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
theorem coeff_zero_circlePolynomial {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    (circlePolynomial n f).coeff 0 = coeff 0 f := by
  unfold circlePolynomial
  rw [coeff_add, coeff_monomial_of_ne _ hn.ne, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · rw [coeff_add, coeff_monomial_same, coeff_monomial_of_ne _ (by omega), add_zero]
  · intro j hj hj0
    have hj' := Finset.mem_range.mp hj
    rw [coeff_add, coeff_monomial_of_ne _ hj0.symm, coeff_monomial_of_ne _ (by omega), add_zero]
  · exact fun h0 => (h0 (Finset.mem_range.mpr hn)).elim
theorem circlePolynomial_ne_zero {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Admissible f) : circlePolynomial n f ≠ 0 := by
  intro h
  have heq := coeff_zero_circlePolynomial hn f
  rw [h, coeff_zero] at heq
  have hzero : f 0 = 0 := by simpa [Krzyz.coeff] using heq.symm
  exact (hf.2 0 zero_mem_disk).1 hzero
private theorem clear_inverse_power {z : ℂ} (hz : z ≠ 0) {j n : ℕ} (hj : j ≤ n) :
    z ^ n * z⁻¹ ^ (n - j) = z ^ j := by
  calc
    z ^ n * z⁻¹ ^ (n - j) = (z ^ j * z ^ (n - j)) * z⁻¹ ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    _ = z ^ j := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
theorem eval_circlePolynomial (n : ℕ) (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (circlePolynomial n f).eval z = z ^ n * (FirstVariation.V n f z : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let L := ∑ j ∈ Finset.range n, coeff j f * z⁻¹ ^ (n - j)
  have hconj : conj z⁻¹ = z := by rw [map_inv₀, ← Complex.inv_eq_conj hz, inv_inv]
  have hreal : (((2 : ℂ) * L).re : ℂ) = L + conj L := by
    rw [Complex.re_eq_add_conj, map_mul, map_ofNat]
    ring
  have hV : (FirstVariation.V n f z : ℂ) = ((coeff n f).re : ℂ) + L + conj L := by
    change ((coeff n f + 2 * L).re : ℂ) = _
    rw [Complex.add_re, Complex.ofReal_add, hreal]
    ring
  have hleft : z ^ n * L = ∑ j ∈ Finset.range n, coeff j f * z ^ j := by
    simp only [L, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, clear_inverse_power hz0 (Finset.mem_range.mp hj).le]
  have hright : z ^ n * conj L =
      ∑ j ∈ Finset.range n, conj (coeff j f) * z ^ (2 * n - j) := by
    simp only [L, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_mul, map_pow, hconj, mul_left_comm, ← pow_add,
      show n + (n - j) = 2 * n - j by omega]
  rw [hV, mul_add, mul_add, hleft, hright]
  simp only [circlePolynomial, eval_add, eval_finsetSum, eval_monomial, Finset.sum_add_distrib]
  ring
theorem circlePolynomial_double_root_of_variation_zero (n : ℕ) {f : ℂ → ℂ}
    (hf : Admissible f) (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    {z : ℂ} (hz : ‖z‖ = 1) (hV : FirstVariation.V n f z = 0) :
    (circlePolynomial n f).IsRoot z ∧ (circlePolynomial n f).derivative.IsRoot z := by
  let t := z.arg
  have hzparam : AtomMotion.site t = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  have hsite : HasDerivAt AtomMotion.site (AtomMotion.site t * Complex.I) t := by
    have h : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [AtomMotion.site, one_mul] using! (h.mul_const Complex.I).cexp
  have hne : AtomMotion.site t ≠ 0 := Complex.exp_ne_zero _
  have hsum : DifferentiableAt ℝ
      (fun s => ∑ j ∈ Finset.range n, coeff j f * (AtomMotion.site s)⁻¹ ^ (n - j)) t :=
    DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const _).mul ((hsite.differentiableAt.inv hne).pow _)
  have hd : DifferentiableAt ℝ (fun s => FirstVariation.V n f (AtomMotion.site s)) t :=
    Complex.reCLM.differentiableAt.comp t
      ((differentiableAt_const _).add ((differentiableAt_const _).mul hsum))
  have hnonneg (s : ℝ) : 0 ≤ FirstVariation.V n f (AtomMotion.site s) :=
    FirstVariation.V_nonneg_of_max n hf hmax (AtomMotion.norm_site s)
  have hzero : FirstVariation.V n f (AtomMotion.site t) = 0 := by
    rw [hzparam]
    exact hV
  have hroot := isRoot_and_isRoot_derivative_of_trace n hsite
    (mul_ne_zero hne Complex.I_ne_zero) hd hnonneg hzero
    (fun s => eval_circlePolynomial n f (AtomMotion.norm_site s))
  simpa only [hzparam] using hroot
theorem exists_finite_variation_zeros {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Admissible f) (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re) :
    ∃ sites : Finset ℂ, sites.card ≤ n ∧
      ∀ z : ℂ, z ∈ sites ↔ ‖z‖ = 1 ∧ FirstVariation.V n f z = 0 := by
  classical
  let sites := (circlePolynomial n f).roots.toFinset.filter
    (fun z => ‖z‖ = 1 ∧ FirstVariation.V n f z = 0)
  have hP := circlePolynomial_ne_zero hn hf
  have hs (z : ℂ) : z ∈ sites ↔ ‖z‖ = 1 ∧ FirstVariation.V n f z = 0 := by
    simp only [sites, Finset.mem_filter]
    constructor
    · exact And.right
    · rintro ⟨hz, hzero⟩
      have hroot := (circlePolynomial_double_root_of_variation_zero n hf hmax hz hzero).1
      exact ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hroot), hz, hzero⟩
  refine ⟨sites, card_le_of_double_roots hP (natDegree_circlePolynomial_le n f) ?_, hs⟩
  intro z hz
  obtain ⟨hunit, hzero⟩ := (hs z).mp hz
  exact circlePolynomial_double_root_of_variation_zero n hf hmax hunit hzero
end Krzyz
end Replay_CirclePolynomial
noncomputable section Replay_HerglotzMoments
namespace Krzyz.HerglotzMoments
open Complex MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology
def angleArc : Set ℝ := Icc 0 (2 * π)
def angularMean (G : ℝ → ℂ) : ℂ := (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in angleArc, G θ
def radialMoment (H : ℂ → ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  angularMean fun θ => ((H (circleMap 0 r θ)).re : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k
private theorem circleMap_scale (r θ : ℝ) : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp [circleMap]
private theorem circleMap_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  intro hz
  have h := norm_circleMap_zero r θ
  rw [hz, norm_zero, abs_of_pos hr] at h
  exact hr.ne' h.symm
private theorem circleMap_unit_conj (θ : ℝ) :
    conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ := by
  have hs : Complex.normSq (circleMap 0 1 θ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_one, one_pow]
  simp only [Complex.inv_def, hs, inv_one, Complex.ofReal_one, mul_one]
private theorem closedBall_subset_disk {r : ℝ} (hr₁ : r < 1) : closedBall (0 : ℂ) r ⊆ disk := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  exact mem_disk.mpr (hz.trans_lt hr₁)
private theorem angularMean_conj (G : ℝ → ℂ) :
    angularMean (fun θ => conj (G θ)) = conj (angularMean G) := by
  simp only [angularMean, integral_conj, map_mul, Complex.conj_ofReal]
private theorem angularMean_add {F G : ℝ → ℂ} (hF : IntegrableOn F angleArc)
    (hG : IntegrableOn G angleArc) :
    angularMean (fun θ => F θ + G θ) = angularMean F + angularMean G := by
  simp only [angularMean, integral_add hF hG, mul_add]
private theorem angularMean_div (F : ℝ → ℂ) (c : ℂ) :
    angularMean (fun θ => F θ / c) = angularMean F / c := by
  simp only [angularMean, div_eq_mul_inv, integral_mul_const, mul_assoc]
private theorem analyticAngularMoment_eq_coeff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) =
      (r : ℂ) ^ k * coeff k H := by
  have hD : DiffContOnCl ℂ H (ball 0 r) :=
    (hH.mono (closure_ball_subset_closedBall.trans (closedBall_subset_disk hr₁))).diffContOnCl
  have hC : (2 * (π : ℂ) * I)⁻¹ * (∫ θ in angleArc,
        (circleMap 0 r θ * I) * ((1 / (circleMap 0 r θ) ^ (k + 1)) * H (circleMap 0 r θ))) =
      coeff k H := by
    simpa only [angleArc, CoefficientProjectionFlow.extract, circleIntegral_def_Icc,
      deriv_circleMap, smul_eq_mul] using CoefficientProjectionFlow.extract_eq_coeff hr k hD
  have hI : (2 * (π : ℂ) * I)⁻¹ * I = (2 * (π : ℂ))⁻¹ := by
    rw [mul_inv_rev]
    calc
      _ = (I⁻¹ * I) * (2 * (π : ℂ))⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  calc
    _ = ∫ θ in angleArc, (2 * (π : ℂ))⁻¹ *
        (H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) := by
      rw [angularMean, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, integral_const_mul]
    _ = ∫ θ in angleArc, ((r : ℂ) ^ k * (2 * (π : ℂ) * I)⁻¹) *
        ((circleMap 0 r θ * I) * ((1 / (circleMap 0 r θ) ^ (k + 1)) * H (circleMap 0 r θ))) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      let z := circleMap 0 r θ
      let ζ := circleMap 0 1 θ
      have hz : z ≠ 0 := circleMap_ne_zero hr θ
      have heq : (r : ℂ) * ζ = z := (circleMap_scale r θ).symm
      have hweight : (r : ℂ) ^ k * z⁻¹ ^ k = ζ⁻¹ ^ k := by
        rw [← mul_pow, ← heq, mul_inv_rev]
        congr 1
        calc
          _ = ((r : ℂ) * (r : ℂ)⁻¹) * ζ⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ hr0, one_mul]
      have hrec : 1 / z ^ (k + 1) = z⁻¹ ^ k * z⁻¹ := by
        rw [one_div, ← inv_pow, pow_succ]
      have hpoint : (z * I) * ((1 / z ^ (k + 1)) * H z) = I * (z⁻¹ ^ k * H z) := by
        rw [hrec]
        calc
          _ = (z * z⁻¹) * (I * (z⁻¹ ^ k * H z)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hz, one_mul]
      change (2 * (π : ℂ))⁻¹ * (H z * ζ⁻¹ ^ k) =
        ((r : ℂ) ^ k * (2 * (π : ℂ) * I)⁻¹) * ((z * I) * ((1 / z ^ (k + 1)) * H z))
      rw [hpoint, ← hweight, ← hI]
      ring
    _ = _ := by rw [integral_const_mul, mul_assoc, hC]
private theorem positiveAngularMoment_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {k : ℕ} (hk : 0 < k) :
    angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let F (z : ℂ) := z ^ m * H z
  have hF : DiffContOnCl ℂ F (ball 0 r) :=
    (((differentiableOn_id.pow m).mul hH).mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_disk hr₁))).diffContOnCl
  have hzero : ∫ θ in angleArc, (circleMap 0 r θ * I) *
      ((circleMap 0 r θ) ^ m * H (circleMap 0 r θ)) = 0 := by
    simpa only [angleArc, F, circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul] using
      hF.circleIntegral_eq_zero hr.le
  let c : ℂ := (r : ℂ) ^ (m + 1) * I
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hr0) Complex.I_ne_zero
  have hInt : c * (∫ θ in angleArc, H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (m + 1)) = 0 := by
    calc
      _ = ∫ θ in angleArc, (circleMap 0 r θ * I) *
          ((circleMap 0 r θ) ^ m * H (circleMap 0 r θ)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro θ _
        simp only [c, circleMap_scale r θ, mul_pow, pow_succ]
        ring
      _ = 0 := hzero
  rw [angularMean, (mul_eq_zero.mp hInt).resolve_left hc, mul_zero]
private theorem radialMoment_split {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    radialMoment H r k =
      (angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) +
        conj (angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k))) / 2 := by
  let F (θ : ℝ) := H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k
  let G (θ : ℝ) := H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k
  have hHc : ContinuousOn (fun θ => H (circleMap 0 r θ)) angleArc := by
    apply hH.continuousOn.comp (continuous_circleMap 0 r).continuousOn
    intro θ _
    rw [mem_disk, norm_circleMap_zero, abs_of_pos hr]
    exact hr₁
  have hInv : ContinuousOn (fun θ => (circleMap 0 1 θ)⁻¹) angleArc :=
    (continuous_circleMap 0 1).continuousOn.inv₀ (fun θ _ => circleMap_ne_zero zero_lt_one θ)
  have hF : ContinuousOn F angleArc := hHc.mul (hInv.pow k)
  have hG : ContinuousOn G angleArc := hHc.mul ((continuous_circleMap 0 1).continuousOn.pow k)
  have hconjG : ContinuousOn (fun θ => conj (G θ)) angleArc :=
    Complex.continuous_conj.comp_continuousOn hG
  have hFint : IntegrableOn F angleArc := hF.integrableOn_compact isCompact_Icc
  have hGint : IntegrableOn (fun θ => conj (G θ)) angleArc := hconjG.integrableOn_compact isCompact_Icc
  have he (θ : ℝ) : ((H (circleMap 0 r θ)).re : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k =
      (F θ + conj (G θ)) / 2 := by
    simp only [F, G, Complex.re_eq_add_conj, map_mul, map_pow, circleMap_unit_conj]
    ring
  unfold radialMoment
  simp_rw [he]
  rw [angularMean_div, angularMean_add hFint hGint, angularMean_conj]
theorem radialMoment_pos {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {k : ℕ} (hk : 0 < k) :
    radialMoment H r k = (r : ℂ) ^ k * coeff k H / 2 := by
  rw [radialMoment_split hH hr hr₁, analyticAngularMoment_eq_coeff hH hr hr₁,
    positiveAngularMoment_eq_zero hH hr hr₁ hk, map_zero, add_zero]
theorem radialMoment_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : radialMoment H r 0 = ((H 0).re : ℂ) := by
  have hzero : angularMean (fun θ => H (circleMap 0 r θ)) = H 0 := by
    simpa only [pow_zero, mul_one, one_mul, coeff, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using analyticAngularMoment_eq_coeff hH hr hr₁ 0
  rw [radialMoment_split hH hr hr₁]
  simp only [pow_zero, mul_one, hzero]
  exact (Complex.re_eq_add_conj _).symm
theorem radialDensity_mean {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    (2 * π)⁻¹ * (∫ θ in angleArc, (H (circleMap 0 r θ)).re) = (H 0).re := by
  have h := congrArg Complex.re (radialMoment_zero hH hr hr₁)
  simpa only [radialMoment, angularMean, pow_zero, mul_one, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h
end Krzyz.HerglotzMoments
end Replay_HerglotzMoments
noncomputable section Replay_HerglotzConcentration
namespace Krzyz.HerglotzConcentration
open Complex Filter HerglotzMoments MeasureTheory Metric Set
open scoped Real Topology
private theorem exists_error_majorant {s : Set ℝ} (hs : IsCompact s) {q : ℝ → ℝ} {E : ℝ → ℂ}
    (hq : Continuous q) (hE : Continuous E) (hq0 : ∀ x ∈ s, 0 ≤ q x)
    (hzeros : ∀ x ∈ s, q x = 0 → E x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖E x‖ ≤ δ + C * q x := by
  let A := s ∩ {x | δ ≤ ‖E x‖}
  have hA : IsCompact A := hs.inter_right (isClosed_le continuous_const hE.norm)
  have hpos (x : ℝ) (hx : x ∈ A) : 0 < q x := by
    refine lt_of_le_of_ne (hq0 x hx.1) ?_
    intro h
    have hbound := hx.2
    change δ ≤ ‖E x‖ at hbound
    rw [hzeros x hx.1 h.symm, norm_zero] at hbound
    exact (not_le_of_gt hδ) hbound
  obtain ⟨m, hm, hmin⟩ := hA.exists_forall_le' hq.continuousOn hpos
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hE.continuousOn
  let C := max B 0 / m
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hm.le
  refine ⟨C, hC, fun x hx => ?_⟩
  by_cases hlarge : δ ≤ ‖E x‖
  · calc
      ‖E x‖ ≤ B := hB x hx
      _ ≤ max B 0 := le_max_left _ _
      _ = C * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ C * q x := mul_le_mul_of_nonneg_left (hmin x ⟨hx, hlarge⟩) hC
      _ ≤ δ + C * q x := by linarith
  · have hqC := mul_nonneg hC (hq0 x hx)
    linarith [lt_of_not_ge hlarge]
theorem tendsto_weighted_error {ι : Type*} {l : Filter ι} {s : Set ℝ} (hs : IsCompact s)
    {ρ : ι → ℝ → ℝ} (hρc : ∀ i, ContinuousOn (ρ i) s) (hρ0 : ∀ i, ∀ x ∈ s, 0 ≤ ρ i x)
    {M : ℝ} (hM : 0 ≤ M) (hMass : ∀ i, (∫ x in s, ρ i x) ≤ M)
    {q : ℝ → ℝ} {E : ℝ → ℂ} (hq : Continuous q) (hE : Continuous E)
    (hq0 : ∀ x ∈ s, 0 ≤ q x) (hzeros : ∀ x ∈ s, q x = 0 → E x = 0)
    (ht : Tendsto (fun i => ∫ x in s, ρ i x * q x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in s, (ρ i x : ℂ) * E x) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let δ := (ε / 2) / (M + 1)
  have hM₁ : 0 < M + 1 := by linarith
  have hδ : 0 < δ := div_pos (by linarith) hM₁
  obtain ⟨C, hC, hmaj⟩ := exists_error_majorant hs hq hE hq0 hzeros hδ
  let η := (ε / 2) / (C + 1)
  have hC₁ : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos (by linarith) hC₁
  have hsmall : ∀ᶠ i in l, (∫ x in s, ρ i x * q x) < η := ht.eventually (Iio_mem_nhds hη)
  have hae : ∀ᵐ x ∂(volume.restrict s), x ∈ s := ae_restrict_mem hs.measurableSet
  filter_upwards [hsmall] with i hi
  rw [dist_zero_right]
  have hnorm : ∀ᵐ x ∂(volume.restrict s), ‖(ρ i x : ℂ) * E x‖ ≤
      δ * ρ i x + C * (ρ i x * q x) := hae.mono fun x hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 i x hx)]
    calc
      ρ i x * ‖E x‖ ≤ ρ i x * (δ + C * q x) := mul_le_mul_of_nonneg_left (hmaj x hx) (hρ0 i x hx)
      _ = _ := by ring
  have hIntL : IntegrableOn (fun x => ‖(ρ i x : ℂ) * E x‖) s :=
    (((Complex.continuous_ofReal.comp_continuousOn (hρc i)).mul hE.continuousOn).norm).integrableOn_compact hs
  have hIntδ : IntegrableOn (fun x => δ * ρ i x) s := ((hρc i).const_mul δ).integrableOn_compact hs
  have hIntC : IntegrableOn (fun x => C * (ρ i x * q x)) s :=
    (((hρc i).mul hq.continuousOn).const_mul C).integrableOn_compact hs
  have hIq0 : 0 ≤ ∫ x in s, ρ i x * q x :=
    integral_nonneg_of_ae (hae.mono fun x hx => mul_nonneg (hρ0 i x hx) (hq0 x hx))
  have hA : δ * (∫ x in s, ρ i x) ≤ ε / 2 := by
    calc
      δ * (∫ x in s, ρ i x) ≤ δ * M := mul_le_mul_of_nonneg_left (hMass i) hδ.le
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = _ := div_mul_cancel₀ _ hM₁.ne'
  have hB : C * (∫ x in s, ρ i x * q x) < ε / 2 := by
    calc
      C * (∫ x in s, ρ i x * q x) ≤ (C + 1) * (∫ x in s, ρ i x * q x) :=
        mul_le_mul_of_nonneg_right (by linarith) hIq0
      _ < (C + 1) * η := mul_lt_mul_of_pos_left hi hC₁
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ hC₁.ne'
  calc
    ‖∫ x in s, (ρ i x : ℂ) * E x‖ ≤ ∫ x in s, ‖(ρ i x : ℂ) * E x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, δ * ρ i x + C * (ρ i x * q x) := integral_mono_ae hIntL (hIntδ.add hIntC) hnorm
    _ = δ * (∫ x in s, ρ i x) + C * (∫ x in s, ρ i x * q x) := by
      rw [integral_add hIntδ hIntC, integral_const_mul, integral_const_mul]
    _ < ε := by linarith
private def siteWeight (sites : Finset ℂ) (i x : ℂ) : ℝ := by
  classical
  exact ∏ j ∈ sites.erase i, dist x j / dist i j
private theorem continuous_siteWeight (sites : Finset ℂ) (i : ℂ) : Continuous (siteWeight sites i) := by
  classical
  unfold siteWeight
  apply continuous_finsetProd
  intro j _
  exact (continuous_id.dist continuous_const).div_const _
private theorem siteWeight_nonneg (sites : Finset ℂ) (i x : ℂ) : 0 ≤ siteWeight sites i x := by
  classical
  unfold siteWeight
  exact Finset.prod_nonneg fun _ _ => div_nonneg dist_nonneg dist_nonneg
private theorem siteWeight_at (sites : Finset ℂ) (i : ℂ) {x : ℂ} (hx : x ∈ sites) :
    siteWeight sites i x = if x = i then 1 else 0 := by
  classical
  unfold siteWeight
  by_cases h : x = i
  · subst x
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (dist_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hx⟩) (by simp)
private theorem exists_weight_subsequence {ι : Type*} [Fintype ι] (a : ℕ → ι → ℝ) (B : ι → ℝ)
    (ha : ∀ j i, a j i ∈ Icc 0 (B i)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun j => a (φ j) i) atTop (𝓝 (w i)) := by
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun i => Icc 0 (B i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hamem : ∀ j, a j ∈ K := fun j i _ => ha j i
  obtain ⟨w, hw, φ, hφ, hwlim⟩ := hK.tendsto_subseq hamem
  exact ⟨w, fun i => (hw i trivial).1, φ, hφ, fun i => (tendsto_pi_nhds.1 hwlim) i⟩
theorem exists_finite_weights {s : Set ℝ} (hs : IsCompact s) (sites : Finset ℂ)
    {ρ : ℕ → ℝ → ℝ} (hρc : ∀ j, ContinuousOn (ρ j) s) (hρ0 : ∀ j, ∀ x ∈ s, 0 ≤ ρ j x)
    {M : ℝ} (hM : 0 ≤ M) (hMass : ∀ j, (∫ x in s, ρ j x) ≤ M)
    {ζ : ℝ → ℂ} (hζ : Continuous ζ) {q : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ x ∈ s, 0 ≤ q x) (hzeros : ∀ x ∈ s, q x = 0 → ζ x ∈ sites)
    (ht : Tendsto (fun j => ∫ x in s, ρ j x * q x) atTop (𝓝 0)) :
    ∃ w : sites → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ (g : ℂ → ℂ) (L : ℂ), Continuous (g ∘ ζ) →
        Tendsto (fun j => ∫ x in s, (ρ j x : ℂ) * g (ζ x)) atTop (𝓝 L) →
        (∑ i : sites, (w i : ℂ) * g i.1) = L := by
  classical
  let W (i : sites) (x : ℝ) : ℝ := siteWeight sites i.1 (ζ x)
  let a (j : ℕ) (i : sites) : ℝ := ∫ x in s, ρ j x * W i x
  have hWc (i : sites) : Continuous (W i) := (continuous_siteWeight sites i.1).comp hζ
  have hW0 (i : sites) (x : ℝ) : 0 ≤ W i x := siteWeight_nonneg sites i.1 (ζ x)
  have hBound (i : sites) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, W i x ≤ B := by
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn (hWc i).continuousOn
    refine ⟨max D 0, le_max_right _ _, fun x hx => ?_⟩
    simpa only [Real.norm_of_nonneg (hW0 i x)] using (hD x hx).trans (le_max_left D 0)
  choose B hB0 hB using hBound
  have hae : ∀ᵐ x ∂(volume.restrict s), x ∈ s := ae_restrict_mem hs.measurableSet
  have ha (j : ℕ) (i : sites) : a j i ∈ Icc 0 (B i * M) := by
    constructor
    · exact integral_nonneg_of_ae (hae.mono fun x hx => mul_nonneg (hρ0 j x hx) (hW0 i x))
    · have hL : IntegrableOn (fun x => ρ j x * W i x) s :=
        ((hρc j).mul (hWc i).continuousOn).integrableOn_compact hs
      have hR : IntegrableOn (fun x => B i * ρ j x) s := ((hρc j).const_mul (B i)).integrableOn_compact hs
      calc
        a j i ≤ ∫ x in s, B i * ρ j x := integral_mono_ae hL hR (hae.mono fun x hx => by
          change ρ j x * W i x ≤ B i * ρ j x
          rw [mul_comm (B i)]
          exact mul_le_mul_of_nonneg_left (hB i x hx) (hρ0 j x hx))
        _ = B i * (∫ x in s, ρ j x) := integral_const_mul _ _
        _ ≤ B i * M := mul_le_mul_of_nonneg_left (hMass j) (hB0 i)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_weight_subsequence a (fun i => B i * M) ha
  refine ⟨w, hw, fun g L hg hL => ?_⟩
  let E (x : ℝ) : ℂ := g (ζ x) - ∑ i : sites, (W i x : ℂ) * g i.1
  have hEc : Continuous E := hg.sub (continuous_finsetSum Finset.univ (fun i _ =>
    (Complex.continuous_ofReal.comp (hWc i)).mul continuous_const))
  have hEzero (x : ℝ) (hx : x ∈ s) (hqx : q x = 0) : E x = 0 := by
    let b : sites := ⟨ζ x, hzeros x hx hqx⟩
    unfold E
    rw [Finset.sum_eq_single b]
    · simp [W, b, siteWeight_at sites (ζ x) (hzeros x hx hqx)]
    · intro i _ hi
      have hne : ζ x ≠ i.1 := fun he => hi (Subtype.ext he.symm)
      simp [W, siteWeight_at sites i.1 (hzeros x hx hqx), hne]
    · simp
  have hErr := tendsto_weighted_error hs hρc hρ0 hM hMass hq hEc hq0 hEzero ht
  have hEq (j : ℕ) : (∫ x in s, (ρ j x : ℂ) * E x) =
      (∫ x in s, (ρ j x : ℂ) * g (ζ x)) - ∑ i : sites, (a j i : ℂ) * g i.1 := by
    let term (i : sites) (x : ℝ) : ℂ := (ρ j x : ℂ) * (W i x : ℂ) * g i.1
    have hρcc := Complex.continuous_ofReal.comp_continuousOn (hρc j)
    have hfirst : IntegrableOn (fun x => (ρ j x : ℂ) * g (ζ x)) s :=
      (hρcc.mul hg.continuousOn).integrableOn_compact hs
    have hterm (i : sites) : ContinuousOn (term i) s :=
      (hρcc.mul (Complex.continuous_ofReal.comp (hWc i)).continuousOn).mul continuousOn_const
    have hsum : IntegrableOn (fun x => ∑ i : sites, term i x) s :=
      (continuousOn_finsetSum Finset.univ (fun i _ => hterm i)).integrableOn_compact hs
    have hTermIntegral (i : sites) : (∫ x in s, term i x) = (a j i : ℂ) * g i.1 := by
      simp only [term, integral_mul_const, ← Complex.ofReal_mul, integral_complex_ofReal, a]
    calc
      _ = ∫ x in s, ((ρ j x : ℂ) * g (ζ x) - ∑ i : sites, term i x) := by
        apply setIntegral_congr_fun hs.measurableSet
        intro x _
        simp only [E, term, mul_sub, Finset.mul_sum, mul_assoc]
      _ = _ := by
        rw [integral_sub hfirst hsum,
          integral_finsetSum Finset.univ (fun i _ => (hterm i).integrableOn_compact hs)]
        simp_rw [hTermIntegral]
  have hsumlim : Tendsto (fun j => ∑ i : sites, (a (φ j) i : ℂ) * g i.1) atTop
      (𝓝 (∑ i : sites, (w i : ℂ) * g i.1)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((Complex.continuous_ofReal.tendsto (w i)).comp (hlim i)).mul tendsto_const_nhds
  have hErrSub := hErr.comp hφ.tendsto_atTop
  have hLimSub := (hL.comp hφ.tendsto_atTop).sub hsumlim
  have hEqLimit : L - (∑ i : sites, (w i : ℂ) * g i.1) = 0 := by
    apply tendsto_nhds_unique hLimSub
    simpa only [Function.comp_def, hEq] using hErrSub
  exact (sub_eq_zero.mp hEqLimit).symm
private theorem exists_radial_sequence :
    ∃ r : ℕ → ℝ, (∀ j, r j ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝[Ioo 0 1] 1) := by
  let r (j : ℕ) : ℝ := 1 - ((j : ℝ) + 2)⁻¹
  have hr (j : ℕ) : r j ∈ Ioo 0 1 := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hgt : 1 < (j : ℝ) + 2 := by linarith
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt),
      sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hgt))⟩
  have hInv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hOrd : Tendsto r atTop (𝓝 1) := by
    simpa only [r, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  exact ⟨r, hr, tendsto_nhdsWithin_iff.mpr ⟨hOrd, Eventually.of_forall hr⟩⟩
theorem exists_radial_masses {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (hPos : ∀ z ∈ disk, 0 < (H z).re) (sites : Finset ℂ) {q : ℝ → ℝ}
    (hq : Continuous q) (hq0 : ∀ θ ∈ HerglotzMoments.angleArc, 0 ≤ q θ)
    (hzeros : ∀ θ ∈ HerglotzMoments.angleArc, q θ = 0 → circleMap 0 1 θ ∈ sites)
    (ht : Tendsto (fun r : ℝ => (2 * π)⁻¹ *
      ∫ θ in HerglotzMoments.angleArc, (H (circleMap 0 r θ)).re * q θ)
      (𝓝[Ioo 0 1] 1) (𝓝 0)) :
    ∃ w : sites → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : sites, w i) = (H 0).re ∧
      ∀ k > 0, (∑ i : sites, (w i : ℂ) * i.1⁻¹ ^ k) = coeff k H / 2 := by
  classical
  obtain ⟨r, hr, hrlim⟩ := exists_radial_sequence
  let ρ (j : ℕ) (θ : ℝ) : ℝ := (2 * π)⁻¹ * (H (circleMap 0 (r j) θ)).re
  have hz (j : ℕ) (θ : ℝ) : circleMap 0 (r j) θ ∈ disk := by
    rw [mem_disk, norm_circleMap_zero, abs_of_pos (hr j).1]
    exact (hr j).2
  have hρc (j : ℕ) : ContinuousOn (ρ j) angleArc := by
    apply ContinuousOn.const_mul
    exact Complex.continuous_re.comp_continuousOn
      (hH.continuousOn.comp (continuous_circleMap 0 (r j)).continuousOn (fun θ _ => hz j θ))
  have hρ0 (j : ℕ) (θ : ℝ) (_ : θ ∈ angleArc) : 0 ≤ ρ j θ :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)) (hPos _ (hz j θ)).le
  have hM : 0 ≤ (H 0).re := (hPos 0 (by simp [mem_disk])).le
  have hMass (j : ℕ) : (∫ θ in angleArc, ρ j θ) ≤ (H 0).re := by
    rw [show (fun θ => ρ j θ) = (fun θ => (2 * π)⁻¹ * (H (circleMap 0 (r j) θ)).re) from rfl,
      integral_const_mul, radialDensity_mean hH (hr j).1 (hr j).2]
  have hTest (j : ℕ) : (∫ θ in angleArc, ρ j θ * q θ) =
      (2 * π)⁻¹ * ∫ θ in angleArc, (H (circleMap 0 (r j) θ)).re * q θ := by
    simp only [ρ, mul_assoc, integral_const_mul]
  have htρ : Tendsto (fun j => ∫ θ in angleArc, ρ j θ * q θ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hTest] using ht.comp hrlim
  obtain ⟨w, hw, hRep⟩ := exists_finite_weights (s := angleArc) isCompact_Icc sites hρc hρ0 hM hMass
    (continuous_circleMap 0 1) hq hq0 hzeros htρ
  have hMoment (j k : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k) =
      radialMoment H (r j) k := by
    simp only [ρ, radialMoment, angularMean, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  have hMconst : Tendsto (fun j => ∫ θ in angleArc, (ρ j θ : ℂ) * (1 : ℂ)) atTop
      (𝓝 ((H 0).re : ℂ)) := by
    have he (j : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (1 : ℂ)) = ((H 0).re : ℂ) := by
      simpa only [pow_zero, radialMoment_zero hH (hr j).1 (hr j).2] using hMoment j 0
    simp only [he]
    exact tendsto_const_nhds
  have hWconst := congrArg Complex.re (hRep (fun _ => 1) ((H 0).re : ℂ) continuous_const hMconst)
  refine ⟨w, hw, ?_, fun k hk => ?_⟩
  · simpa only [mul_one, Complex.re_sum, Complex.ofReal_re] using hWconst
  · have hInv : Continuous ((fun z : ℂ => z⁻¹ ^ k) ∘ circleMap 0 1) := by
      apply Continuous.pow
      exact (continuous_circleMap 0 1).inv₀ fun θ he => by
        have hn := norm_circleMap_zero 1 θ
        simp only [he, norm_zero, abs_one, zero_ne_one] at hn
    apply hRep (fun z : ℂ => z⁻¹ ^ k) (coeff k H / 2) hInv
    have hR : Tendsto r atTop (𝓝 (1 : ℝ)) := hrlim.mono_right nhdsWithin_le_nhds
    have hRc : Tendsto (fun j => (r j : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hR
    have hL := ((hRc.pow k).mul_const (coeff k H)).div_const (2 : ℂ)
    have he (j : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k) =
        (r j : ℂ) ^ k * coeff k H / 2 :=
      (hMoment j k).trans (radialMoment_pos hH (hr j).1 (hr j).2 hk)
    simpa only [he, one_pow, one_mul] using hL
end Krzyz.HerglotzConcentration
end Replay_HerglotzConcentration
noncomputable section Replay_HerglotzReconstruction
namespace Krzyz.HerglotzReconstruction
open Set
def kernelSum {ι : Type*} [Fintype ι] (ξ : ι → ℂ) (w : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * FirstVariation.pointKernel (ξ i) z
theorem differentiableOn_kernelSum {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) : DifferentiableOn ℂ (kernelSum ξ w) disk := by
  unfold kernelSum
  exact DifferentiableOn.fun_sum fun i _ =>
    (differentiableOn_const _).mul (FirstVariation.differentiableOn_pointKernel (hξ i))
theorem coeff_kernelSum {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) (k : ℕ) :
    coeff k (kernelSum ξ w) =
      ∑ i, (w i : ℂ) * (if k = 0 then 1 else 2 * (ξ i)⁻¹ ^ k) := by
  have hterm (i : ι) : ContDiffAt ℂ k
      (fun z => (w i : ℂ) * FirstVariation.pointKernel (ξ i) z) 0 := by
    have hd : DifferentiableOn ℂ (fun z => (w i : ℂ) * FirstVariation.pointKernel (ξ i) z) disk :=
      (differentiableOn_const _).mul (FirstVariation.differentiableOn_pointKernel (hξ i))
    exact (hd.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk).contDiffAt
  unfold kernelSum
  simp only [coeff, iteratedDeriv_fun_sum (fun i _ => hterm i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  exact congrArg ((w i : ℂ) * ·) (FirstVariation.coeff_pointKernel (hξ i) k)
theorem eqOn_kernelSum_of_moments {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hmass : ∑ i, (w i : ℂ) = ((H 0).re : ℂ))
    (hmoment : ∀ k : ℕ, 0 < k →
      ∑ i, (w i : ℂ) * (ξ i)⁻¹ ^ k = coeff k H / 2) :
    EqOn H (kernelSum ξ w) disk := by
  have hc (k : ℕ) : coeff k (kernelSum ξ w) = coeff k H := by
    rw [coeff_kernelSum hξ]
    by_cases hk : k = 0
    · subst k
      simpa [coeff] using hmass.trans hcenter.symm
    · simp only [if_neg hk]
      have h := congrArg (fun c : ℂ => 2 * c) (hmoment k (Nat.pos_of_ne_zero hk))
      rw [Finset.mul_sum, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
      simpa only [mul_left_comm] using h
  intro z hz
  have htaylor (g : ℂ → ℂ) (hd : DifferentiableOn ℂ g disk) :
      ∑' k : ℕ, coeff k g * z ^ k = g z := by
    simpa only [coeff, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) (hz := hz) hd
  rw [← htaylor H hH, ← htaylor (kernelSum ξ w) (differentiableOn_kernelSum hξ w)]
  simp only [hc]
theorem exists_positive_shape_of_moments {n : ℕ} (sites : Finset ℂ) (hcard : sites.card ≤ n)
    (hξ : ∀ ξ ∈ sites, ‖ξ‖ = 1) (w : sites → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hpos : 0 < (H 0).re) (hmass : ∑ i, w i = (H 0).re)
    (hmoment : ∀ k : ℕ, 0 < k →
      ∑ i : sites, (w i : ℂ) * (i : ℂ)⁻¹ ^ k = coeff k H / 2) :
    ∃ (support : Finset sites) (p : AtomMotion.Shape support),
      support.Nonempty ∧ support.card ≤ n ∧ (∀ i, 0 < p.2 i) ∧
      (∀ i, AtomMotion.site (p.1 i) = (i.1 : ℂ)) ∧ EqOn H (AtomMotion.exponent p) disk := by
  classical
  let support : Finset sites := Finset.univ.filter fun i => 0 < w i
  let p : AtomMotion.Shape support := (fun i => (i.1 : ℂ).arg, fun i => w i.1)
  have hp (i : support) : 0 < p.2 i := (Finset.mem_filter.mp i.2).2
  have hsite (i : support) : AtomMotion.site (p.1 i) = (i.1 : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (i.1 : ℂ)
    rw [hξ i.1 i.1.2, Complex.ofReal_one, one_mul] at h
    exact h
  have hw0 (i : sites) (hi : ¬ 0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
  have hne : support.Nonempty := by
    by_contra hemp
    have hall (i : sites) : w i = 0 := hw0 i (fun hi =>
      hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hz : ∑ i, w i = 0 := by simp only [hall, Finset.sum_const_zero]
    linarith only [hmass, hz, hpos]
  have hsize : support.card ≤ n := calc
    _ ≤ (Finset.univ : Finset sites).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = sites.card := by simp
    _ ≤ n := hcard
  have hmassC : ∑ i, (w i : ℂ) = ((H 0).re : ℂ) := by
    simpa only [Complex.ofReal_sum] using congrArg Complex.ofReal hmass
  have hker := eqOn_kernelSum_of_moments (fun i : sites => hξ i i.2) w hH hcenter hmassC hmoment
  refine ⟨support, p, hne, hsize, hp, hsite, ?_⟩
  intro z hz
  rw [hker hz]
  unfold kernelSum AtomMotion.exponent
  have hsum : (∑ i : support, (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) z) =
      ∑ i : support, (w i.1 : ℂ) * FirstVariation.pointKernel (i.1 : ℂ) z := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [AtomMotion.kernel, FirstVariation.pointKernel, hsite, p]
  rw [hsum, Finset.sum_coe_sort_eq_attach (s := support),
    Finset.sum_attach support (fun i : sites => (w i : ℂ) * FirstVariation.pointKernel (i : ℂ) z)]
  unfold support
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · simp only [hw0 i hi, Complex.ofReal_zero, zero_mul]
end Krzyz.HerglotzReconstruction
end Replay_HerglotzReconstruction
noncomputable section Replay_HerglotzScale
namespace Krzyz.HerglotzScale
open Complex Filter Metric Set
open scoped Topology
def rescale (H : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((1 + t : ℝ) : ℂ) * H z)
@[simp] theorem rescale_zero (H : ℂ → ℂ) : rescale H 0 = fun z => Complex.exp (-H z) := by
  funext z
  simp [rescale]
theorem differentiableOn_rescale {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (t : ℝ) :
    DifferentiableOn ℂ (rescale H t) disk :=
  ((differentiableOn_const (-((1 + t : ℝ) : ℂ))).mul hH).cexp
theorem admissible_rescale {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (hpos : ∀ z ∈ disk, 0 < (H z).re) {t : ℝ} (ht : 0 < 1 + t) : Admissible (rescale H t) := by
  refine ⟨differentiableOn_rescale hH t, fun z hz => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [rescale, Complex.norm_exp, Real.exp_lt_one_iff]
  simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero] using
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hpos z hz)
theorem hasDerivAt_coeff_rescale (n : ℕ) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (t₀ : ℝ) :
    HasDerivAt (fun t => coeff n (rescale H t)) (-coeff n (fun z => rescale H t₀ z * H z)) t₀ := by
  let r : ℝ := 1 / 2
  let F := rescale H
  let D (t : ℝ) (z : ℂ) := -(F t z * H z)
  let E := closedBall t₀ 1 ×ˢ sphere (0 : ℂ) r
  have hr : 0 < r := by norm_num [r]
  have hsub : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact mem_disk.mpr (hz.trans_lt (by norm_num [r]))
  have hclosure : closure (ball (0 : ℂ) r) ⊆ disk := closure_ball_subset_closedBall.trans hsub
  have hzE : MapsTo Prod.snd E disk := fun _ hp => hsub (sphere_subset_closedBall hp.2)
  have hHc : ContinuousOn (fun p : ℝ × ℂ => H p.2) E :=
    hH.continuousOn.comp continuous_snd.continuousOn hzE
  have htc : Continuous (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)
  have hFc : ContinuousOn (Function.uncurry F) E := (htc.neg.continuousOn.mul hHc).cexp
  have hDc : ContinuousOn (Function.uncurry D) E := (hFc.mul hHc).neg
  have hdiff : ∀ t ∈ closedBall t₀ 1, ∀ z ∈ sphere (0 : ℂ) r,
      HasDerivAt (fun s => F s z) (D t z) t := by
    intro t _ z _
    have ht : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).const_add (1 : ℝ)).ofReal_comp
    refine (ht.neg.mul_const (H z)).cexp.congr_deriv ?_
    change Complex.exp (-((1 + t : ℝ) : ℂ) * H z) * (-(1 : ℂ) * H z) =
      -(Complex.exp (-((1 + t : ℝ) : ℂ) * H z) * H z)
    ring
  have hhol : ∀ᶠ t in 𝓝 t₀, DiffContOnCl ℂ (F t) (ball 0 r) :=
    Eventually.of_forall fun t => ((differentiableOn_rescale hH t).mono hclosure).diffContOnCl
  have hd := CoefficientProjectionFlow.hasDerivAt_coeff_from_circle hr zero_lt_one n hFc hDc hdiff hhol
  have hDhol : DiffContOnCl ℂ (D t₀) (ball 0 r) :=
    (((differentiableOn_rescale hH t₀).mul hH).neg.mono hclosure).diffContOnCl
  rw [CoefficientProjectionFlow.extract_eq_coeff hr n hDhol] at hd
  simpa only [F, D, coeff, iteratedDeriv_fun_neg, neg_div] using hd
theorem coeff_mul_re_eq_zero_at_max (n : ℕ) {f H : ℂ → ℂ}
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    (hH : DifferentiableOn ℂ H disk) (hpos : ∀ z ∈ disk, 0 < (H z).re)
    (hrep : Set.EqOn f (fun z => Complex.exp (-H z)) disk) :
    (coeff n (fun z => f z * H z)).re = 0 := by
  have hstart : Set.EqOn (rescale H 0) f disk := by
    rw [rescale_zero]
    exact hrep.symm
  have hprod : Set.EqOn (fun z => rescale H 0 z * H z) (fun z => f z * H z) disk := by
    intro z hz
    exact congrArg (fun w => w * H z) (hstart hz)
  have hder := CoefficientProjectionFlow.hasDerivAt_realPart (hasDerivAt_coeff_rescale n hH 0)
  rw [Complex.neg_re, coeff_eq_of_eqOn hprod n] at hder
  have hlocal : IsLocalMax (fun t => (coeff n (rescale H t)).re) 0 := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : -1 < t := ht
    have htime : 0 < 1 + t := by linarith
    rw [coeff_eq_of_eqOn hstart n]
    exact hmax _ (admissible_rescale hH hpos htime)
  exact neg_eq_zero.mp (hder.deriv.symm.trans hlocal.deriv_eq_zero)
end Krzyz.HerglotzScale
end Replay_HerglotzScale
noncomputable section Replay_HerglotzStationarity
namespace Krzyz.HerglotzStationarity
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology
open HerglotzMoments
theorem exists_positive_real_centered_log {f : ℂ → ℂ}
    (hf : Admissible f) (hphase : f 0 = (‖f 0‖ : ℂ)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
      (∀ z ∈ disk, 0 < (H z).re) ∧ H 0 = ((H 0).re : ℂ) ∧
      Set.EqOn f (fun z => Complex.exp (-H z)) disk := by
  obtain ⟨g, hg, he⟩ := hf.exists_holomorphic_log
  let h := Real.log ‖f 0‖
  let H (z : ℂ) := -(g z - g 0) - (h : ℂ)
  have h0 : f 0 ≠ 0 := (hf.2 0 zero_mem_disk).1
  have hlog (z : ℂ) (hz : z ∈ disk) : Complex.exp (-H z) = f z := by
    have hez : Complex.exp (g z) = f z := he hz
    have he0 : Complex.exp (g 0) = f 0 := he zero_mem_disk
    have hnorm : Complex.exp (h : ℂ) = f 0 := by
      rw [← Complex.ofReal_exp, show Real.exp h = ‖f 0‖ from
        Real.exp_log (norm_pos_iff.mpr h0), ← hphase]
    calc
      Complex.exp (-H z) = Complex.exp ((g z - g 0) + (h : ℂ)) := by
        congr 1
        simp only [H]
        ring
      _ = f z := by rw [Complex.exp_add, Complex.exp_sub, hez, he0, hnorm, div_mul_cancel₀ _ h0]
  refine ⟨H, ((hg.sub_const _).neg.sub_const _), ?_, ?_, fun z hz => (hlog z hz).symm⟩
  · intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (hlog z hz)
    rw [Complex.norm_exp, Complex.neg_re] at hn
    have hlt : Real.exp (-(H z).re) < 1 := by
      rw [hn]
      exact (hf.2 z hz).2
    exact neg_lt_zero.mp (Real.exp_lt_one_iff.mp hlt)
  · simp [H]
def weightedVariation (n : ℕ) (f H : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in angleArc,
    (H (circleMap 0 r θ)).re * FirstVariation.V n f (circleMap 0 1 θ)
private def momentPolynomial (n : ℕ) (f H : ℂ → ℂ) (r : ℝ) : ℝ :=
  (coeff n f * ((H 0).re : ℂ) +
    ∑ j ∈ Finset.range n, coeff j f * ((r : ℂ) ^ (n - j) * coeff (n - j) H)).re
theorem weightedVariation_eq {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (n : ℕ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    weightedVariation n f H r = momentPolynomial n f H r := by
  let d (θ : ℝ) : ℂ := ((H (circleMap 0 r θ)).re : ℂ)
  let z (θ : ℝ) : ℂ := circleMap 0 1 θ
  let T (j : ℕ) (θ : ℝ) : ℂ := d θ * (z θ)⁻¹ ^ (n - j)
  let a := coeff n f
  let G (θ : ℝ) := a * d θ + ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ
  have hHc : ContinuousOn (fun θ => H (circleMap 0 r θ)) angleArc := by
    apply hH.continuousOn.comp (continuous_circleMap 0 r).continuousOn
    intro θ _
    rw [mem_disk, norm_circleMap_zero, abs_of_pos hr]
    exact hr₁
  have hdc : ContinuousOn d angleArc :=
    Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hHc)
  have hzne (θ : ℝ) : z θ ≠ 0 := by
    have hz : ‖z θ‖ = 1 := by
      change ‖circleMap 0 1 θ‖ = 1
      rw [norm_circleMap_zero, abs_one]
    exact norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hzc : ContinuousOn (fun θ => (z θ)⁻¹) angleArc :=
    (continuous_circleMap 0 1).continuousOn.inv₀ (fun θ _ => hzne θ)
  have hTc (j : ℕ) : ContinuousOn (T j) angleArc := hdc.mul (hzc.pow _)
  have hTa (j : ℕ) : ContinuousOn (fun θ => (2 * coeff j f) * T j θ) angleArc :=
    continuousOn_const.mul (hTc j)
  have hAint : IntegrableOn (fun θ => a * d θ) angleArc :=
    (continuousOn_const.mul hdc).integrableOn_compact isCompact_Icc
  have hBint : IntegrableOn (fun θ => ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ) angleArc :=
    (continuousOn_finsetSum _ fun j _ => hTa j).integrableOn_compact isCompact_Icc
  have hG : IntegrableOn G angleArc := hAint.add hBint
  have he (θ : ℝ) : (G θ).re = (H (circleMap 0 r θ)).re * FirstVariation.V n f (z θ) := by
    have hGb : G θ = d θ *
        (a + 2 * ∑ j ∈ Finset.range n, coeff j f * (z θ)⁻¹ ^ (n - j)) := by
      unfold G
      rw [mul_add, ← mul_assoc, Finset.mul_sum]
      congr 1
      · exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro j _
        unfold T
        ring
    rw [hGb]
    simp [a, d, FirstVariation.V, Complex.mul_re]
  have hre : (∫ θ in angleArc, G θ).re = ∫ θ in angleArc, (G θ).re :=
    (Complex.reCLM.integral_comp_comm hG).symm
  have hW : weightedVariation n f H r = (angularMean G).re := by
    unfold weightedVariation angularMean
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    exact (he θ).symm
  have hIntSum :
      (∫ θ in angleArc, ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ) =
        ∑ j ∈ Finset.range n, ∫ θ in angleArc, (2 * coeff j f) * T j θ :=
    integral_finsetSum (μ := volume.restrict angleArc) (Finset.range n)
      (fun j _ => (hTa j).integrableOn_compact (show IsCompact angleArc from isCompact_Icc))
  have hIntA : (∫ θ in angleArc, a * d θ) = a * ∫ θ in angleArc, d θ :=
    integral_const_mul a d
  have hIntTerm (j : ℕ) :
      (∫ θ in angleArc, (2 * coeff j f) * T j θ) =
        (2 * coeff j f) * ∫ θ in angleArc, T j θ := integral_const_mul _ (T j)
  have hsum : angularMean G = a * radialMoment H r 0 +
      ∑ j ∈ Finset.range n, (2 * coeff j f) * radialMoment H r (n - j) := by
    unfold angularMean G
    rw [integral_add hAint hBint, hIntSum, mul_add, Finset.mul_sum, hIntA]
    congr 1
    · simp only [radialMoment, angularMean, pow_zero, mul_one, d]
      ring
    · apply Finset.sum_congr rfl
      intro j _
      rw [hIntTerm j]
      simp only [radialMoment, angularMean, T, z, d]
      ring
  have hterms : (∑ j ∈ Finset.range n, (2 * coeff j f) * radialMoment H r (n - j)) =
      ∑ j ∈ Finset.range n, coeff j f * ((r : ℂ) ^ (n - j) * coeff (n - j) H) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [radialMoment_pos hH hr hr₁ (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))]
    ring
  rw [hW, hsum, radialMoment_zero hH hr hr₁, hterms, momentPolynomial]
theorem weightedVariation_tendsto_zero (n : ℕ) {f H : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hpos : ∀ z ∈ disk, 0 < (H z).re) (hrep : Set.EqOn f (fun z => Complex.exp (-H z)) disk) :
    Tendsto (weightedVariation n f H) (𝓝[Ioo 0 1] 1) (𝓝 0) := by
  have hcont : Continuous (momentPolynomial n f H) := by
    unfold momentPolynomial
    exact Complex.continuous_re.comp (continuous_const.add
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((Complex.continuous_ofReal.pow _).mul continuous_const)))
  have hfA := hf.1.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hHA := hH.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hstat := HerglotzScale.coeff_mul_re_eq_zero_at_max n hmax hH hpos hrep
  have hlast : coeff 0 H = ((H 0).re : ℂ) := by simpa [coeff] using hcenter
  have hlimit : momentPolynomial n f H 1 = 0 := by
    unfold momentPolynomial
    norm_num only [Complex.ofReal_one, one_pow, one_mul]
    rw [← hstat, FirstVariation.coeff_mul_at_zero hfA hHA,
      Finset.sum_range_succ, Nat.sub_self, hlast, add_comm]
  have ht : Tendsto (momentPolynomial n f H) (𝓝[Ioo 0 1] 1) (𝓝 0) := by
    have hm := hcont.continuousAt (x := 1)
    rw [ContinuousAt, hlimit] at hm
    exact hm.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (weightedVariation_eq hH n f hr.1 hr.2).symm
end Krzyz.HerglotzStationarity
end Replay_HerglotzStationarity
noncomputable section Replay_AtomicReduction
namespace Krzyz
open Complex
theorem NormalizedGlobalMaximizer.exists_atom_shape {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) :
    ∃ (sites : Finset ℂ) (support : Finset sites) (p : AtomMotion.Shape support),
      support.Nonempty ∧ support.card ≤ n ∧ (∀ i, 0 < p.2 i) ∧
      Function.Injective (fun i => AtomMotion.site (p.1 i)) ∧
      (∀ i, FirstVariation.V n f (AtomMotion.site (p.1 i)) = 0) ∧
      Set.EqOn f (AtomMotion.diskFunction p) disk := by
  have hmax (g : ℂ → ℂ) (hg : Admissible g) : (coeff n g).re ≤ (coeff n f).re :=
    hf.realPartMax hg
  obtain ⟨H, hH, hHpos, hcenter, hrep⟩ :=
    HerglotzStationarity.exists_positive_real_centered_log hf.1.1 hf.2.1
  obtain ⟨sites, hcard, hsites⟩ := exists_finite_variation_zeros hn hf.1.1 hmax
  let q (θ : ℝ) := FirstVariation.V n f (circleMap 0 1 θ)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hInv : Continuous (fun θ => (circleMap 0 1 θ)⁻¹) :=
    (continuous_circleMap 0 1).inv₀ fun θ =>
      norm_ne_zero_iff.mp ((hz θ).trans_ne one_ne_zero)
  have hq : Continuous q := Complex.continuous_re.comp
    (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hInv.pow (n - j)))))
  have hq0 θ : 0 ≤ q θ := FirstVariation.V_nonneg_of_max n hf.1.1 hmax (hz θ)
  have hzeros (θ : ℝ) (h : q θ = 0) : circleMap 0 1 θ ∈ sites :=
    (hsites _).mpr ⟨hz θ, h⟩
  have hlim := HerglotzStationarity.weightedVariation_tendsto_zero n hf.1.1 hmax hH hcenter hHpos hrep
  obtain ⟨w, hw, hmass, hmoment⟩ := HerglotzConcentration.exists_radial_masses hH hHpos
    sites hq (fun θ _ => hq0 θ) (fun θ _ => hzeros θ) hlim
  obtain ⟨support, p, hne, hsize, hp, hsite, hker⟩ :=
    HerglotzReconstruction.exists_positive_shape_of_moments sites hcard
      (fun ξ hξ => ((hsites ξ).mp hξ).1) w hw hH hcenter (hHpos 0 zero_mem_disk) hmass hmoment
  refine ⟨sites, support, p, hne, hsize, hp, ?_, ?_, ?_⟩
  · intro i j hij
    change AtomMotion.site (p.1 i) = AtomMotion.site (p.1 j) at hij
    rw [hsite i, hsite j] at hij
    exact Subtype.ext (Subtype.ext hij)
  · intro i
    rw [hsite i]
    exact ((hsites i.1).mp i.1.2).2
  · intro z hz
    calc
      f z = Complex.exp (-H z) := hrep hz
      _ = AtomMotion.diskFunction p z := by rw [AtomMotion.diskFunction, hker hz]
end Krzyz
end Replay_AtomicReduction
end Source_November28OriginalReplay

open Krzyz Krzyz.AtomMotion

theorem OMA.solution : OMA.R_mo_297054_R3.H1 := by
  intro n hn
  obtain ⟨g,hg⟩ := exists_globalMaximizer n hn
  obtain ⟨η,ξ,_,_,hf⟩ := normalize_globalMaximizer hn hg
  obtain ⟨sites,support,p,hne,_,hMass,hSite,_,hRep⟩ := hf.exists_atom_shape hn
  letI : Nonempty support := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨⟨i,hi⟩⟩
  have hCoeff := coeff_eq_of_eqOn hRep n
  have hValue := hRep zero_mem_disk
  have hMax : NormalizedGlobalMaximizer n (diskFunction p) := by
    refine ⟨⟨admissible_diskFunction hMass, fun g hg => ?_⟩, ?_, ?_⟩
    · rw [← hCoeff]
      exact hf.1.2 g hg
    · rw [← hValue]
      exact hf.2.1
    · rw [← hCoeff]
      exact hf.2.2
  exact ⟨support, inferInstance, inferInstance, p, hMax, hMass, hSite⟩
