import OMAStatements.S_mo_207228
import Mathlib

-- Problem: mo-207228
-- Upstream: https://mathoverflow.net/questions/207228
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal Topology


namespace OMA.Aux_mo_207228

open OMA.S_mo_207228
open scoped ENNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ}

private theorem inverse_nat_limit {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [Archimedean R] [TopologicalSpace R] [OrderTopology R] :
    Tendsto (fun n : ℕ => ((n : R) + 1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

private theorem fixed_law_no_zero_limit {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, HasLaw (Z n) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  let r (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let A (k : ℕ) : Set ℝ := {x | |x| ≤ r k}
  have hr : ∀ k, 0 < r k := by intro k; dsimp [r]; positivity
  have hm : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_le continuous_abs.measurable measurable_const
  have hanti : Antitone A := by
    intro i j hij x hx
    change |x| ≤ r i
    change |x| ≤ r j at hx
    refine hx.trans (inv_anti₀ (by positivity) ?_)
    exact add_le_add_left (Nat.cast_le.mpr hij : (i : ℝ) ≤ (j : ℝ)) 1
  have hinter : (⋂ k, A k) = {0} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hn
      have hh := (Metric.tendsto_atTop.mp (inverse_nat_limit (R := ℝ))) |x|
        (abs_pos.mpr hn)
      obtain ⟨N, hN⟩ := hh
      have hsmall : r N < |x| := by
        have hNN := hN N le_rfl
        change dist (r N) 0 < |x| at hNN
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (hr N)] using hNN
      exact (not_lt_of_ge (hx N)) hsmall
    · rintro rfl k
      change |(0 : ℝ)| ≤ r k
      rw [abs_zero]
      exact (hr k).le
  rw [ae_iff]
  push Not
  apply le_antisymm _ bot_le
  calc
    _ ≤ ⨅ k, gaussianReal 0 1 (A k) := by
      refine le_iInf fun k => ?_
      let E (N : ℕ) : Set Ω := {ω | ∀ n ≥ N, Z n ω ∈ A k}
      have he : Monotone E := fun i j hij ω hw n hn => hw n (hij.trans hn)
      calc
        _ ≤ P (⋃ N, E N) := by
          apply measure_mono
          intro ω hw
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw (r k) (hr k)
          exact mem_iUnion.mpr ⟨N, fun n hn => le_of_lt (by
            simpa [Real.dist_eq] using hN n hn)⟩
        _ = ⨆ N, P (E N) := he.measure_iUnion
        _ ≤ gaussianReal 0 1 (A k) := by
          refine iSup_le fun N => ?_
          calc
            P (E N) ≤ P {ω | Z N ω ∈ A k} :=
              measure_mono fun _ hw => hw N le_rfl
            _ = gaussianReal 0 1 (A k) := (hZ N).measure_eq (hm k)
    _ = gaussianReal 0 1 (⋂ k, A k) :=
      (hanti.measure_iInter (fun k => (hm k).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩).symm
    _ = 0 := by
      rw [hinter]
      exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)

private theorem quotient_no_limit (hb : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a) := by
  let h (n : ℕ) : ℝ≥0 := (((n : ℝ≥0) + 1)⁻¹)^2
  let Z (n : ℕ) (ω : Ω) : ℝ := ((n : ℝ) + 1) * (B (t + h n) ω - B t ω)
  have hp : ∀ n, 0 < h n := by intro n; dsimp [h]; positivity
  have hZ (n : ℕ) : HasLaw (Z n) (gaussianReal 0 1) P := by
    have hl := (hb.toIsPreBrownianReal.shift t).hasLaw_eval (h n)
    have hm := gaussianReal_const_mul hl ((n : ℝ) + 1)
    have hv : (NNReal.mk (((n : ℝ) + 1)^2) (sq_nonneg _)) * h n = 1 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, h, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_mk]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simpa only [mul_zero, hv] using hm
  have hh : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hp⟩
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (inverse_nat_limit (R := ℝ≥0)).pow 2
  filter_upwards [fixed_law_no_zero_limit hZ] with ω hw
  intro a ha
  apply hw
  have hq := (ha.comp hh).sub tendsto_const_nhds (b := c)
  have hz : ∀ n, Z n ω = ((n : ℝ) + 1)⁻¹ * (quotient B c t (h n) ω - c) := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Z, quotient, X, h, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_natCast, NNReal.coe_one]
    field_simp
    ring
  simp only [hz]
  change Tendsto (fun n => quotient B c t (h n) ω - c) atTop (𝓝 (a - c)) at hq
  simpa only [zero_mul] using (inverse_nat_limit (R := ℝ)).mul hq

private theorem exp_linear_integrable :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
    Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)

private theorem exp_linear_integral :
    (∫ s : ℝ in Ioi 0, Real.exp (-s) * s) = 1 := by
  have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at h
  norm_num at h
  exact h.symm

private theorem weight_affine_integrable (a b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * (a + b * s)) (Ioi 0) := by
  simp_rw [show ∀ s : ℝ, Real.exp (-s) * (a + b * s) =
      a * Real.exp (-s) + b * (Real.exp (-s) * s) by intro s; ring]
  exact ((integrableOn_exp_neg_Ioi 0).const_mul a).add (exp_linear_integrable.const_mul b)

private theorem weight_affine_integral (a b : ℝ) :
    (∫ s : ℝ in Ioi 0, Real.exp (-s) * (a + b * s)) = a + b := by
  simp_rw [show ∀ s : ℝ, Real.exp (-s) * (a + b * s) =
      a * Real.exp (-s) + b * (Real.exp (-s) * s) by intro s; ring]
  rw [integral_add ((integrableOn_exp_neg_Ioi 0).const_mul a)
    (exp_linear_integrable.const_mul b), integral_const_mul, integral_const_mul,
    integral_exp_neg_Ioi_zero, exp_linear_integral, mul_one, mul_one]

private theorem brownian_abs_integral_le [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal B P) (u : ℝ≥0) :
    (∫ ω, |B u ω| ∂P) ≤ 1 + (u : ℝ) := by
  have hu := hb.hasLaw_eval u
  have hsq : Integrable (fun ω => (B u ω)^2) P := by
    have hm := hu.hasGaussianLaw.memLp_two
    simpa only [Real.norm_eq_abs, sq_abs] using hm.integrable_sq
  have hv := hu.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral hu.aemeasurable, hb.integral_eval] at hv
  simp only [sub_zero] at hv
  calc
    _ ≤ ∫ ω, (1 + (B u ω)^2) ∂P := by
      refine integral_mono (hb.integrable_eval u).abs ((integrable_const 1).add hsq) ?_
      intro ω
      nlinarith [sq_nonneg (|B u ω| - 1), sq_abs (B u ω)]
    _ = _ := by
      rw [integral_add (integrable_const 1) hsq, ← hv]
      simp


private theorem martingale_setIntegral (F : Filtration ℝ≥0 m) (hm : Martingale B F P)
    [IsProbabilityMeasure P] {t u : ℝ≥0} (htu : t ≤ u)
    {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫ ω in A, B u ω ∂P) = ∫ ω in A, B t ω ∂P := by
  rw [← setIntegral_condExp (F.le t) (hm.integrable u) hA]
  exact integral_congr_ae (ae_restrict_of_ae (hm.condExp_ae_eq htu))

private theorem integral_eval_add_const (μ : Measure Ω) [IsFiniteMeasure μ]
    {u : ℝ≥0} (hu : Integrable (B u) μ) (k : ℝ) :
    (∫ ω, B u ω + k ∂μ) = (∫ ω, B u ω ∂μ) + μ.real univ * k := by
  rw [integral_add hu (integrable_const k), integral_const, smul_eq_mul]

private theorem payoff_product_integrable [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal B P) (hB : Measurable (Function.uncurry B))
    (c : ℝ) (t : ℝ≥0) :
    Integrable (fun z : ℝ × Ω => Real.exp (-z.1) * (X B c (t + z.1.toNNReal) z.2 - c))
      ((volume.restrict (Ioi 0)).prod P) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f (z : ℝ × Ω) := Real.exp (-z.1) * (X B c (t + z.1.toNNReal) z.2 - c)
  have hBu : Measurable (fun z : ℝ × Ω => B (t + z.1.toNNReal) z.2) :=
    hB.comp ((measurable_const.add (continuous_real_toNNReal.measurable.comp measurable_fst)).prodMk
      measurable_snd)
  have hf : Measurable f := by
    dsimp [f, X]
    fun_prop (disch := assumption)
  have hfi (s : ℝ) :
      Integrable (fun ω => X B c (t + s.toNNReal) ω - c) P :=
    ((hb.integrable_eval _).add (integrable_const _)).sub (integrable_const _)
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun s => (hfi s).const_mul (Real.exp (-s)), ?_⟩
  refine (weight_affine_integrable (1 + (t : ℝ) + |c| * ((t : ℝ) + 1)) (1 + |c|)).mono'
    hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  let u := t + s.toNNReal
  have hu : (u : ℝ) = (t : ℝ) + s := by simp [u, Real.coe_toNNReal _ hs0]
  have hbound (ω : Ω) : |X B c u ω - c| ≤ |B u ω| + |c| * ((u : ℝ) + 1) := by
    calc
      _ ≤ |B u ω| + |c * (u : ℝ) - c| := by
        simpa only [X, add_sub_assoc] using abs_add_le (B u ω) (c * (u : ℝ) - c)
      _ ≤ _ := by
        have h := abs_sub (c * (u : ℝ)) c
        rw [abs_mul, abs_of_nonneg u.coe_nonneg] at h
        linarith
  have hint : (∫ ω, |X B c u ω - c| ∂P) ≤ 1 + (u : ℝ) + |c| * ((u : ℝ) + 1) := by
    calc
      _ ≤ ∫ ω, (|B u ω| + |c| * ((u : ℝ) + 1)) ∂P :=
        integral_mono (hfi s).abs ((hb.integrable_eval u).abs.add (integrable_const _)) hbound
      _ ≤ _ := by
        rw [integral_add (hb.integrable_eval u).abs (integrable_const _), integral_const]
        simpa using add_le_add_right (brownian_abs_integral_le hb u) (|c| * ((u : ℝ) + 1))
  have hnonneg : 0 ≤ ∫ ω, ‖f (s, ω)‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  change (∫ ω, |Real.exp (-s) * (X B c u ω - c)| ∂P) ≤ _
  simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), integral_const_mul]
  calc
    _ ≤ Real.exp (-s) * (1 + (u : ℝ) + |c| * ((u : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hint (Real.exp_nonneg (-s))
    _ = _ := by rw [hu]; ring

private theorem payoff_condExp [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal B P) (c : ℝ) (t : ℝ≥0)
    (F : Filtration ℝ≥0 m) (hm : Martingale B F P) (hB : Measurable (Function.uncurry B)) :
    Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f (z : ℝ × Ω) := Real.exp (-z.1) * (X B c (t + z.1.toNNReal) z.2 - c)
  have hf : Integrable f (ν.prod P) := payoff_product_integrable hb hB c t
  have hp : Integrable (payoff B c t) P := hf.integral_prod_right
  have hx : Integrable (X B c t) P := (hm.integrable t).add (integrable_const _)
  refine ⟨hp, EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq (F.le t)
    hp (fun _ _ _ => hx.integrableOn) ?_ ?_)⟩
  · intro A hA _
    let μ := P.restrict A
    have hfr : Integrable f (ν.prod μ) := by
      have hh := hf.integrableOn (s := univ ×ˢ A)
      change Integrable f ((ν.prod P).restrict (univ ×ˢ A)) at hh
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hh
      exact hh
    have hbr (u : ℝ≥0) : Integrable (B u) μ := (hm.integrable u).integrableOn
    let M := ∫ ω, B t ω ∂μ
    let R := μ.real univ
    change (∫ ω, (B t ω + c * t) ∂μ) = ∫ ω, (∫ s, f (s, ω) ∂ν) ∂μ
    rw [integral_eval_add_const μ (hbr t), ← integral_integral_swap (f := fun s ω => f (s, ω)) hfr]
    have hsec : (fun s => ∫ ω, f (s, ω) ∂μ) =ᵐ[ν]
        fun s => Real.exp (-s) * ((M + R * (c * (t : ℝ) - c)) + (R * c) * s) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
      have hs0 : 0 ≤ s := le_of_lt hs
      let u := t + s.toNNReal
      change (∫ ω, (Real.exp (-s) * (X B c u ω - c)) ∂μ) = _
      simp_rw [X, add_sub_assoc]
      rw [integral_const_mul, integral_eval_add_const μ (hbr u),
        martingale_setIntegral F hm (le_add_of_nonneg_right bot_le : t ≤ u) hA]
      change Real.exp (-s) * (M + R * (c * (u : ℝ) - c)) = _
      rw [show (u : ℝ) = (t : ℝ) + s by simp [u, Real.coe_toNNReal _ hs0]]
      ring
    rw [integral_congr_ae hsec, weight_affine_integral]
    change M + R * (c * (t : ℝ)) = _
    ring
  · exact ((hm.stronglyAdapted t).add stronglyMeasurable_const).aestronglyMeasurable

private theorem quotient_condExp [IsProbabilityMeasure P] (c : ℝ) (t : ℝ≥0)
    (F : Filtration ℝ≥0 m) (hm : Martingale B F P) (h : ℝ≥0) (hh : 0 < h) :
    P[quotient B c t h | F t] =ᵐ[P] fun _ => c := by
  let D := B (t + h) - B t
  have hd : Integrable D P := (hm.integrable _).sub (hm.integrable _)
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have hq : quotient B c t h = (h : ℝ)⁻¹ • D + fun _ => c := by
    ext ω
    simp [quotient, X, D, smul_eq_mul]
    field_simp
    ring
  rw [hq]
  have h1 := condExp_add (hd.smul (h : ℝ)⁻¹) (integrable_const (μ := P) c) (F t)
  have h2 := condExp_smul (μ := P) (h : ℝ)⁻¹ D (F t)
  have h3 := condExp_sub (hm.integrable (t + h)) (hm.integrable t) (F t)
  have h4 := hm.condExp_ae_eq (le_add_of_nonneg_right bot_le : t ≤ t + h)
  have h5 := hm.condExp_ae_eq (le_rfl : t ≤ t)
  rw [condExp_const (F.le t)] at h1
  filter_upwards [h1, h2, h3, h4, h5] with ω h1ω h2ω h3ω h4ω h5ω
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at *
  rw [h1ω, h2ω, h3ω, h4ω, h5ω]
  simp

end OMA.Aux_mo_207228

open OMA.S_mo_207228 OMA.Aux_mo_207228 in
theorem OMA.solution : type_of% @OMA.S_mo_207228.main := by
  intro Ω m P _ B hb c t
  refine ⟨?_, quotient_no_limit hb c t, ?_⟩
  · intro h n p h0 hn ω
    have hder (x : ℝ) : deriv (id : ℝ → ℝ) x = 1 := (hasDerivAt_id x).deriv
    simp only [hder, one_mul]
    have ht := Finset.sum_range_sub' (fun i => -(X B c (p i) ω)) n
    simpa only [neg_sub_neg, h0, hn] using ht
  · intro F hm hB
    obtain ⟨hpay, hmean⟩ := payoff_condExp hb.toIsPreBrownianReal c t F hm hB
    exact ⟨hpay, hmean, quotient_condExp c t F hm⟩
