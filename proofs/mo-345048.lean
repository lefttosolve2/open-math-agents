import OMAStatements.S_mo_345048
import Mathlib

/-!
Key fact: if `g`, `h` are holomorphic on the upper half plane, `‖g‖ = ‖h‖` there and `h` does not
vanish at some point `z0`, then near `z0` the quotient `g / h` is holomorphic of constant modulus
one, hence locally constant (maximum modulus principle), so `g = c * h` near `z0` with `‖c‖ = 1`,
and then on the whole (connected) half plane by the identity theorem.  We apply it to
`g = f (z + 1)`, `h = f` and to `g = f (-1 / z)`, `h = z ^ (k / 2) * f`.
-/

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_345048.main := by
  intro k Z f hf hex hZ hT hS
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have key : ∀ (g h : ℂ → ℂ), DifferentiableOn ℂ g {z : ℂ | 0 < z.im} →
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → ‖g z‖ = ‖h z‖) → (∃ z : ℂ, 0 < z.im ∧ h z ≠ 0) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, 0 < z.im → g z = c * h z := by
    intro g h hg hh hn ⟨z0, hz0, hne⟩
    have hHn : {z : ℂ | 0 < z.im} ∈ 𝓝 z0 := hHo.mem_nhds hz0
    have hcont : ContinuousAt h z0 := (hh.differentiableAt hHn).continuousAt
    have hev : ∀ᶠ z in 𝓝 z0, 0 < z.im ∧ h z ≠ 0 :=
      (Filter.eventually_mem_set.2 hHn).and (hcont.eventually_ne hne)
    have hd : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ (fun w => g w / h w) z := by
      filter_upwards [hev] with z hz
      exact (hg.differentiableAt (hHo.mem_nhds hz.1)).div
        (hh.differentiableAt (hHo.mem_nhds hz.1)) hz.2
    have hmax : ∀ᶠ z in 𝓝 z0, ‖g z / h z‖ ≤ ‖g z0 / h z0‖ := by
      filter_upwards [hev] with z hz
      exact le_of_eq (by
        rw [norm_div, norm_div, hn z hz.1, hn z0 hz0, div_self (norm_ne_zero_iff.2 hz.2),
          div_self (norm_ne_zero_iff.2 hne)])
    have hconst : ∀ᶠ y in 𝓝 z0, g y / h y = g z0 / h z0 :=
      Complex.eventually_eq_of_isLocalMax_norm hd hmax
    refine ⟨g z0 / h z0, ?_, ?_⟩
    · rw [norm_div, hn z0 hz0, div_self (norm_ne_zero_iff.2 hne)]
    · have hfg : g =ᶠ[𝓝 z0] fun z => g z0 / h z0 * h z := by
        filter_upwards [hev, hconst] with z hz hc
        rw [← hc, div_mul_cancel₀ _ hz.2]
      exact fun z hz => (hg.analyticOnNhd hHo).eqOn_of_preconnected_of_eventuallyEq
        ((hh.const_mul _).analyticOnNhd hHo) hHc hz0 hfg hz
  have hzne : ∀ z : ℂ, 0 < z.im → z ≠ 0 := by
    intro z hz h0
    rw [h0, Complex.zero_im] at hz
    exact lt_irrefl 0 hz
  -- translation
  have hg1 : DifferentiableOn ℂ (fun z => f (z + 1)) {z : ℂ | 0 < z.im} :=
    hf.comp (differentiableOn_id.add_const (1 : ℂ)) (fun z hz => by
      show 0 < (z + 1).im
      rw [Complex.add_im, Complex.one_im, add_zero]
      exact hz)
  have hn1 : ∀ z : ℂ, 0 < z.im → ‖f (z + 1)‖ = ‖f z‖ := by
    intro z hz
    have hz1 : 0 < (z + 1).im := by
      rw [Complex.add_im, Complex.one_im, add_zero]
      exact hz
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    rw [← hZ (z + 1) hz1, hT z hz, hZ z hz]
  obtain ⟨c₁, hc₁, h1⟩ := key (fun z => f (z + 1)) f hg1 hf hn1 hex
  -- inversion
  have him : ∀ z : ℂ, 0 < z.im → 0 < (-1 / z).im := by
    intro z hz
    have e : (-1 / z).im = z.im / Complex.normSq z := by
      rw [Complex.div_im, Complex.neg_im, Complex.neg_re, Complex.one_im, Complex.one_re]
      ring
    rw [e]
    exact div_pos hz (Complex.normSq_pos.2 (hzne z hz))
  have hg2 : DifferentiableOn ℂ (fun z => f (-1 / z)) {z : ℂ | 0 < z.im} :=
    hf.comp ((differentiableOn_const (-1 : ℂ)).div differentiableOn_id (fun z hz => hzne z hz))
      (fun z hz => him z hz)
  have hh2 : DifferentiableOn ℂ (fun z => z ^ ((k / 2 : ℝ) : ℂ) * f z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_id.cpow_const
      (fun z hz => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz)))).mul hf
  have h2k : k / 2 * ((2 : ℕ) : ℝ) = k := by
    rw [Nat.cast_ofNat]
    ring
  have hn2 : ∀ z : ℂ, 0 < z.im → ‖f (-1 / z)‖ = ‖z ^ ((k / 2 : ℝ) : ℂ) * f z‖ := by
    intro z hz
    have hpow : (‖z‖ ^ (k / 2)) ^ 2 = ‖z‖ ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), h2k]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    rw [← hZ (-1 / z) (him z hz), hS z hz, hZ z hz, norm_mul, Complex.norm_cpow_real, mul_pow,
      hpow]
  have hex2 : ∃ z : ℂ, 0 < z.im ∧ z ^ ((k / 2 : ℝ) : ℂ) * f z ≠ 0 := by
    obtain ⟨z0, hz0, hne⟩ := hex
    refine ⟨z0, hz0, mul_ne_zero (norm_pos_iff.1 ?_) hne⟩
    rw [Complex.norm_cpow_real]
    exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hzne z0 hz0)) _
  obtain ⟨c₂, hc₂, h2⟩ := key (fun z => f (-1 / z)) (fun z => z ^ ((k / 2 : ℝ) : ℂ) * f z)
    hg2 hh2 hn2 hex2
  refine ⟨c₁, c₂, hc₁, hc₂, fun z hz => ⟨h1 z hz, ?_⟩⟩
  rw [mul_assoc]
  exact h2 z hz
