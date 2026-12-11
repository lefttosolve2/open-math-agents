import OMAStatements.S_mo_415502
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_415502
open Complex Filter MeasureTheory Set
open scoped Topology

private theorem integrableTail (a : ℂ) (ha : a.re = -1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (a * (x : ℂ))) (Ioi 0) := by
  apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
  apply (Real.GammaIntegral_convergent (s := 2) (by norm_num)).congr_fun _ measurableSet_Ioi
  intro x hx
  have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  change Real.exp (-x) * x ^ ((2 : ℝ) - 1) = ‖(x : ℂ) * Complex.exp (a * (x : ℂ))‖
  rw [h, Real.rpow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx',
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ha]
  ring_nf

private theorem integralTail (a : ℂ) (ha : a.re = -1) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (a * (x : ℂ))) = a⁻¹ ^ 2 := by
  have ha' : a ≠ 0 := by
    intro h
    simp [h] at ha
  let E : ℝ → ℂ := fun x => Complex.exp (a * (x : ℂ))
  let G : ℝ → ℂ := fun x => ((x : ℂ) * a⁻¹ - a⁻¹ ^ 2) * E x
  let H : ℂ → ℂ := fun z => (z * a⁻¹ - a⁻¹ ^ 2) * Complex.exp (a * z)
  have hH (z : ℂ) : HasDerivAt H (z * Complex.exp (a * z)) z := by
    have hE := (hasDerivAt_const_mul (x := z) a).cexp
    have h := ((hasDerivAt_id z).mul_const a⁻¹ |>.sub_const (a⁻¹ ^ 2)).fun_mul hE
    have h' : HasDerivAt H
        (a⁻¹ * Complex.exp (a * z) + (z * a⁻¹ - a⁻¹ ^ 2) * (Complex.exp (a * z) * a)) z := by
      simpa only [H, id_eq, one_mul] using h
    have hc : a⁻¹ * Complex.exp (a * z) +
        (z * a⁻¹ - a⁻¹ ^ 2) * (Complex.exp (a * z) * a) =
        z * Complex.exp (a * z) := by
      field_simp [ha']
      ring
    rwa [hc] at h'
  have hG (x : ℝ) : HasDerivAt G ((x : ℂ) * E x) x :=
    (hH (x : ℂ)).comp_ofReal
  have hn (k : ℕ) :
      Tendsto (fun x : ℝ => (x : ℂ) ^ k * E x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change x ^ k * Real.exp (-x) = ‖(x : ℂ) ^ k * Complex.exp (a * (x : ℂ))‖
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ha]
    ring_nf
  have he : Tendsto E atTop (𝓝 0) := by simpa using hn 0
  have hx : Tendsto (fun x : ℝ => (x : ℂ) * E x) atTop (𝓝 0) := by simpa using hn 1
  have ht : Tendsto G atTop (𝓝 0) := by
    have h := (hx.mul_const a⁻¹).sub (he.mul_const (a⁻¹ ^ 2))
    simp only [zero_mul, sub_zero] at h
    refine h.congr fun x => ?_
    dsimp [G]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (fun x _ => hG x) (integrableTail a ha) ht
  simpa [G, E] using h

theorem OMA.solution : type_of% @OMA.S_mo_415502.main := by
  classical
  let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun x => (x : ℂ) * Complex.exp (-(x : ℂ)))
  let N : Set ℝ := range (fun n : ℕ => (n : ℝ))
  let g : ℝ → ℂ := Nᶜ.indicator f
  have hf : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simpa using integrableTail (-1) (by norm_num)
  have hnull : volume N = 0 := (countable_range _).measure_zero volume
  have hg : f =ᵐ[volume] g := by
    have hne : ∀ᵐ x ∂volume, x ∉ N := by
      apply ae_iff.mpr
      simpa using hnull
    filter_upwards [hne] with x hx
    simp [g, hx]
  refine ⟨f, g, hf, hf.congr hg, ?_, ?_, ?_, ?_⟩
  · intro w
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  · intro w
    let a : ℂ := Complex.I * (w : ℂ) - 1
    have ha : a.re = -1 := by simp [a, Complex.mul_re]
    have hind : (fun x : ℝ => f x * Complex.exp (Complex.I * (w : ℂ) * (x : ℂ))) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (a * (x : ℂ))) := by
      funext x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · simp only [f, indicator_of_mem hx, mul_assoc, ← Complex.exp_add]
        congr 2
        dsimp [a]
        ring
      · simp [f, indicator_of_notMem hx]
    unfold transform
    rw [hind, integral_indicator measurableSet_Ioi, integralTail a ha]
    have ha_eq : a = Complex.I * ((w : ℂ) + Complex.I) := by
      simp [a, mul_add, Complex.I_mul_I, sub_eq_add_neg]
    rw [ha_eq, mul_inv, mul_pow, inv_pow, Complex.I_sq]
    simp [div_eq_mul_inv]
  · refine ⟨1, zero_lt_one, 0, Asymptotics.isBigO_zero _ _, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [f, hx, profile, Real.rpow_one, mul_comm, Complex.ofReal_exp]
  · intro C a ν hC
    rintro ⟨μ, hμ, e, ho, he⟩
    have hl : Tendsto e atTop (𝓝 0) := ho.trans_tendsto (tendsto_rpow_neg_atTop hμ)
    have hne : ∀ᶠ x in atTop, e x ≠ -1 := hl.eventually (eventually_ne_nhds (by simp))
    have hnz : ∀ᶠ x in atTop, g x ≠ 0 := by
      filter_upwards [he, hne, eventually_gt_atTop (0 : ℝ)] with x hx hx' hxpos
      rw [hx]
      have hp : profile a ν x ≠ 0 := by
        unfold profile
        exact_mod_cast (mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hxpos _).ne')
      apply mul_ne_zero (mul_ne_zero hC hp)
      intro h
      apply hx'
      exact eq_neg_of_add_eq_zero_right h
    have hnat : ∀ᶠ n : ℕ in atTop, g (n : ℝ) ≠ 0 :=
      tendsto_natCast_atTop_atTop.eventually hnz
    obtain ⟨n, hn⟩ := eventually_atTop.1 hnat
    exact hn n le_rfl (by simp [g, N])
