import OMAReductions.R_oeis_a282793_R1
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CompletedPhase282793

open Complex Filter OMA.S_oeis_a282793 Set
open scoped ComplexConjugate Topology

theorem HasDerivAt.conj_both {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj d) z := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hm : map (conj : ℂ → ℂ) (𝓝[≠] z) = 𝓝[≠] (conj z) := by
    change map (conjCLE.toHomeomorph : ℂ → ℂ) (𝓝[≠] z) = 𝓝[≠] (conj z)
    rw [conjCLE.toHomeomorph.isEmbedding.map_nhdsWithin_eq]
    congr 1
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun he => hx (conjCLE.injective he)
    · intro hw
      refine ⟨conj w, ?_, by simp⟩
      exact fun he => hw (by simpa only [mem_singleton_iff, conj_conj] using congrArg conj he)
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := hm.le
  have H : Tendsto (fun w : ℂ => conj (slope f (conj z) (conj w))) (𝓝[≠] z) (𝓝 (conj d)) :=
    (Complex.continuous_conj.continuousAt (x := d)).tendsto.comp (h.tendsto_slope.comp ht)
  simpa only [slope_fun_def_field, map_div₀, map_sub, conj_conj] using H

theorem cpow_real_conj {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    (x : ℂ)^conj z = conj ((x : ℂ)^z) := by
  rw [Complex.cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm), conj_ofReal]

theorem gamma_conj (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
  have hpow := cpow_real_conj (le_of_lt Real.pi_pos) (-z/2)
  simp only [map_div₀, map_neg, map_ofNat] at hpow
  rw [Gammaℝ_def, Gammaℝ_def, hpow, map_mul, ← Gamma_conj]
  simp only [map_div₀, map_ofNat]

theorem completed_conj_of_re (z : ℂ) (hz : 1 < z.re) :
    completedRiemannZeta (conj z) = conj (completedRiemannZeta z) := by
  have hz' : 1 < (conj z).re := by simpa only [conj_re] using hz
  rw [completedZeta_eq_tsum_of_one_lt_re hz', completedZeta_eq_tsum_of_one_lt_re hz]
  change Gammaℝ (conj z) * (∑' n : ℕ, 1 / (n : ℂ) ^ conj z) =
    conj (Gammaℝ z * (∑' n : ℕ, 1 / (n : ℂ) ^ z))
  rw [map_mul, gamma_conj, conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  have h := cpow_real_conj (x := (n : ℝ)) (by positivity) z
  simp only [ofReal_natCast] at h
  rw [map_div₀, map_one, h]

theorem completed0_conj (z : ℂ) :
    completedRiemannZeta₀ (conj z) = conj (completedRiemannZeta₀ z) := by
  let F (z : ℂ) := conj (completedRiemannZeta₀ (conj z))
  have hF : Differentiable ℂ F := fun w =>
    (HasDerivAt.conj_both (differentiable_completedZeta₀ (conj w)).hasDerivAt).differentiableAt
  have h₁ : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have h₂ : AnalyticOnNhd ℂ completedRiemannZeta₀ univ :=
    differentiable_completedZeta₀.differentiableOn.analyticOnNhd isOpen_univ
  have hexpr (w : ℂ) : completedRiemannZeta₀ w = completedRiemannZeta w + 1/w + 1/(1-w) := by
    rw [completedRiemannZeta_eq]
    ring
  have he : F =ᶠ[𝓝 (2 : ℂ)] completedRiemannZeta₀ := by
    have h := (continuous_re.continuousAt (x := (2 : ℂ))).tendsto.eventually
      (lt_mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num))
    filter_upwards [h] with w hw
    change 1 < w.re at hw
    unfold F
    rw [hexpr (conj w), hexpr w, completed_conj_of_re w hw]
    simp only [map_add, map_sub, map_one, map_div₀, conj_conj]
  have hsame := congrFun (h₁.eq_of_eventuallyEq h₂ he) z
  exact (by simpa only [F, conj_conj] using congrArg conj hsame)

theorem completed_conj (z : ℂ) : completedRiemannZeta (conj z) = conj (completedRiemannZeta z) := by
  simp only [completedRiemannZeta_eq, completed0_conj, map_sub, map_one, map_div₀]

theorem deriv_completed_imaginary (t : ℝ) :
    (deriv completedRiemannZeta (criticalPoint t)).re = 0 := by
  let s := criticalPoint t
  have hhalf : s.re = 1/2 := rfl
  have hconj : conj s = 1-s := by
    apply Complex.ext <;> norm_num [hhalf]
  have h0 : conj s ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [hhalf] at this
  have h1 : conj s ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [hhalf] at this
  have hconjfun : (fun z => conj (completedRiemannZeta (conj z))) = completedRiemannZeta :=
    funext fun z => by rw [completed_conj, conj_conj]
  have hc := HasDerivAt.conj_both (differentiableAt_completedZeta h0 h1).hasDerivAt
  rw [hconjfun] at hc
  have hc' := congrArg Complex.re hc.deriv
  have hf : HasDerivAt (fun z : ℂ => 1-z) (-1) s := (hasDerivAt_id s).const_sub 1
  have hr := (differentiableAt_completedZeta (hconj ▸ h0) (hconj ▸ h1)).hasDerivAt.comp s hf
  rw [show (completedRiemannZeta ∘ fun z : ℂ => 1-z) = completedRiemannZeta from
    funext completedRiemannZeta_one_sub] at hr
  have hr' := congrArg Complex.re hr.deriv
  simp only [conj_re, hconj] at hc'
  simp only [mul_neg, mul_one, neg_re] at hr'
  change (deriv completedRiemannZeta s).re = 0
  linarith

end CompletedPhase282793

open Complex Filter OMA.S_oeis_a282793 CompletedPhase282793 Set
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a282793_R1.H1 := by
  intro t ht
  let s := criticalPoint t
  have hhalf : s.re = 1/2 := rfl
  have h0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [hhalf] at this
  have h1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [hhalf] at this
  have hn := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by rw [hhalf]; norm_num)
  have hzero : completedRiemannZeta s = 0 := by
    have hz : riemannZeta s = 0 := ht.2
    rw [riemannZeta_def_of_ne_zero h0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hn
  have he : riemannZeta =ᶠ[𝓝 s] fun w => completedRiemannZeta w * (Gammaℝ w)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show s ∈ ({0} : Set ℂ)ᶜ from h0)] with w hw
    rw [riemannZeta_def_of_ne_zero hw, div_eq_mul_inv]
  have hd := ((differentiableAt_completedZeta h0 h1).hasDerivAt.mul
    (differentiable_Gammaℝ_inv s).hasDerivAt).congr_of_eventuallyEq he
  have hf : deriv riemannZeta s = deriv completedRiemannZeta s * (Gammaℝ s)⁻¹ := by
    simpa only [hzero, zero_mul, add_zero] using hd.deriv
  change (deriv riemannZeta s).re = _
  rw [hf, Complex.mul_re, deriv_completed_imaginary t, zero_mul, Complex.inv_im]
  ring
