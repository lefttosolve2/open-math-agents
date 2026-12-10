import OMAStatements.S_mo_78093
import Mathlib

namespace OMA.Aux78093
open InnerProductSpace Laplacian OMA.S_mo_78093

theorem second_le (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (p v : ℂ) (hmax : ∀ z, u z ≤ u p) :
    iteratedFDeriv ℝ 2 u p ![v, v] ≤ 0 := by
  set ℓ : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  set u' : ℂ → ℝ := fun z => u (p + z)
  have hu' : ContDiff ℝ 2 u' := hu.comp (contDiff_const.add contDiff_id)
  set g : ℝ → ℝ := u' ∘ ℓ
  have hg : ContDiff ℝ 2 g := hu'.comp ℓ.contDiff
  have key : iteratedFDeriv ℝ 2 u p ![v, v] = deriv (deriv g) 0 := by
    have h1 := ℓ.iteratedFDeriv_comp_right hu' (0 : ℝ) (i := 2) le_rfl
    have h2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 g 0 (fun _ => 1) :=
      iteratedDeriv_eq_iteratedFDeriv
    rw [show deriv (deriv g) = iteratedDeriv 2 g by
      rw [iteratedDeriv_succ, iteratedDeriv_one], h2, h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, u',
      iteratedFDeriv_comp_add_left, add_zero, ℓ]
    congr 1
    ext i; fin_cases i <;> simp
  rw [key]
  by_contra hpos
  push Not at hpos
  have hmaxg : IsLocalMax g 0 := Filter.Eventually.of_forall fun t => by
    simp only [g, u', Function.comp, ℓ, map_zero, add_zero]; exact hmax _
  have hd : deriv g 0 = 0 := hmaxg.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hd hg.continuous.continuousAt
  have hconst : g =ᶠ[nhds 0] fun _ => g 0 := by
    filter_upwards [hmaxg, hmin] with t h1 h2 using le_antisymm h1 h2
  have hd' : deriv g =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]; simp
  rw [hd'.deriv_eq] at hpos
  simp at hpos

/-- No sphere eigenfunction for eigenvalue 1. -/
theorem not_sphere_one : (1 : ℂ) ∉ sphereEigenvalues := by
  rintro ⟨f, g, ⟨hfs, hf⟩, ⟨hgs, hg⟩, hfg, z0, hz0⟩
  -- a chart function with a global max of the norm
  have key : ∃ h : ℂ → ℂ, SolvesChartEquation 1 h ∧ ∃ p, h p ≠ 0 ∧ ∀ z, ‖h z‖ ≤ ‖h p‖ := by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
    have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
    obtain ⟨a, ha, hamax⟩ := hK.exists_isMaxOn hne (hfs.continuous.norm.continuousOn)
    obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne (hgs.continuous.norm.continuousOn)
    have hfall : ∀ z, ‖f z‖ ≤ max ‖f a‖ ‖g b‖ := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · exact le_max_of_le_left (hamax (by simpa using hz))
      · have hz0' : z ≠ 0 := by rintro rfl; simp at hz
        rw [hfg z hz0']
        refine le_max_of_le_right (hbmax ?_)
        simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz))
    have hgall : ∀ w, ‖g w‖ ≤ max ‖f a‖ ‖g b‖ := by
      intro w
      by_cases hw : ‖w‖ ≤ 1
      · exact le_max_of_le_right (hbmax (by simpa using hw))
      · have hw0 : w ≠ 0 := by rintro rfl; simp at hw
        have := hfg w⁻¹ (inv_ne_zero hw0)
        rw [inv_inv] at this
        rw [← this]
        refine le_max_of_le_left (hamax ?_)
        simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hw))
    have hpos : 0 < max ‖f a‖ ‖g b‖ := lt_of_lt_of_le (norm_pos_iff.mpr hz0) (hfall z0)
    rcases le_total ‖g b‖ ‖f a‖ with hle | hle
    · refine ⟨f, ⟨hfs, hf⟩, a, ?_, ?_⟩
      · rw [max_eq_left hle] at hpos; exact norm_pos_iff.mp hpos
      · intro z; simpa [max_eq_left hle] using hfall z
    · refine ⟨g, ⟨hgs, hg⟩, b, ?_, ?_⟩
      · rw [max_eq_right hle] at hpos; exact norm_pos_iff.mp hpos
      · intro z; simpa [max_eq_right hle] using hgall z
  obtain ⟨h, ⟨hs, heq⟩, p, hp0, hpmax⟩ := key
  set c := h p
  let l : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((starRingEnd ℂ c) • (ContinuousLinearMap.id ℝ ℂ))
  have hl : ∀ w, l w = (starRingEnd ℂ c * w).re := by intro w; simp [l]
  set u : ℂ → ℝ := l ∘ h
  have hs2 : ContDiff ℝ 2 h := hs.of_le (by simp)
  have hu : ContDiff ℝ 2 u := l.contDiff.comp hs2
  have humax : ∀ z, u z ≤ u p := by
    intro z
    simp only [u, Function.comp, hl]
    have e1 : (starRingEnd ℂ c * c).re = ‖c‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [e1]
    calc (starRingEnd ℂ c * h z).re ≤ ‖starRingEnd ℂ c * h z‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖h z‖ := by simp
      _ ≤ ‖c‖ * ‖c‖ := mul_le_mul_of_nonneg_left (hpmax z) (norm_nonneg _)
      _ = ‖c‖ ^ 2 := by ring
  have hlap : Δ u p = (1 / (1 + Complex.normSq p) ^ 2) * ‖c‖ ^ 2 := by
    have := (hs2.contDiffAt (x := p)).laplacian_CLM_comp_left (l := l)
    simp only [u]
    rw [this, Function.comp_apply, heq, hl]
    have e1 : (starRingEnd ℂ c * c).re = ‖c‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [one_mul, mul_left_comm, Complex.re_ofReal_mul, e1]
  have hlpos : 0 < Δ u p := by
    rw [hlap]
    have : 0 < ‖c‖ := norm_pos_iff.mpr hp0
    have : 0 < 1 + Complex.normSq p := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg p)
    positivity
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hlpos
  have h1 := second_le u hu p 1 humax
  have h2 := second_le u hu p Complex.I humax
  simp only at hlpos
  linarith

end OMA.Aux78093

namespace OMA.Aux78093
open InnerProductSpace Laplacian OMA.S_mo_78093

theorem line_second (F : ℂ → ℂ) (hF : ContDiff ℝ 2 F) (p v : ℂ) :
    iteratedFDeriv ℝ 2 F p ![v, v] = deriv (deriv (fun t : ℝ => F (p + (t : ℂ) * v))) 0 := by
  set ℓ : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  set u' : ℂ → ℂ := fun z => F (p + z)
  have hu' : ContDiff ℝ 2 u' := hF.comp (contDiff_const.add contDiff_id)
  have hfun : (fun t : ℝ => F (p + (t : ℂ) * v)) = u' ∘ ℓ := by
    funext t; simp [u', ℓ, Complex.real_smul]
  rw [hfun]
  have h1 := ℓ.iteratedFDeriv_comp_right hu' (0 : ℝ) (i := 2) le_rfl
  have h2 : iteratedDeriv 2 (u' ∘ ℓ) 0 = iteratedFDeriv ℝ 2 (u' ∘ ℓ) 0 (fun _ => 1) :=
    iteratedDeriv_eq_iteratedFDeriv
  rw [show deriv (deriv (u' ∘ ℓ)) = iteratedDeriv 2 (u' ∘ ℓ) by
    rw [iteratedDeriv_succ, iteratedDeriv_one], h2, h1]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, u',
    iteratedFDeriv_comp_add_left, add_zero, ℓ]
  congr 1
  ext i; fin_cases i <;> simp

noncomputable def σ (t : ℝ) : ℝ := t / (1 + t)

theorem abs_σ_lt (t : ℝ) (ht : 0 ≤ t) : |σ t| < 1 := by
  unfold σ
  have h : 0 < 1 + t := by linarith
  rw [abs_lt, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

theorem hasDerivAt_σ (t : ℝ) (ht : 0 ≤ t) : HasDerivAt σ (1 / (1 + t) ^ 2) t := by
  have h : (1 + t) ≠ 0 := by linarith
  have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h
  exact this.congr_deriv (by ring)

section Plane
variable (φ φ1 φ2 : ℝ → ℝ)

noncomputable def ψ1 (t : ℝ) : ℝ := φ1 (σ t) / (1 + t) ^ 2
noncomputable def ψ2 (t : ℝ) : ℝ := φ2 (σ t) / (1 + t) ^ 4 - 2 * φ1 (σ t) / (1 + t) ^ 3

variable {φ φ1 φ2}

theorem psi_deriv (hd : ∀ s, |s| < 1 → HasDerivAt φ (φ1 s) s) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => φ (σ t)) (ψ1 φ1 t) t := by
  have := (hd (σ t) (abs_σ_lt t ht)).comp t (hasDerivAt_σ t ht)
  rw [show ψ1 φ1 t = φ1 (σ t) * (1 / (1 + t) ^ 2) by simp only [ψ1]; ring]
  exact this

theorem psi1_deriv (hd1 : ∀ s, |s| < 1 → HasDerivAt φ1 (φ2 s) s) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (ψ1 φ1) (ψ2 φ1 φ2 t) t := by
  have h : (1 + t) ≠ 0 := by linarith
  have hA := (hd1 (σ t) (abs_σ_lt t ht)).comp t (hasDerivAt_σ t ht)
  have hB : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + t)) t := by
    have := ((hasDerivAt_id' t).const_add 1).pow 2
    exact this.congr_deriv (by norm_num)
  have := hA.div hB (pow_ne_zero 2 h)
  rw [show ψ2 φ1 φ2 t = (φ2 (σ t) * (1 / (1 + t) ^ 2) * (1 + t) ^ 2 -
      φ1 (σ t) * (2 * (1 + t))) / ((1 + t) ^ 2) ^ 2 by simp only [ψ2]; field_simp]
  exact this

theorem psi_ode (hode : ∀ s, |s| < 1 → 4 * (s * (1 - s) * φ2 s + (1 - 2 * s) * φ1 s) = φ s)
    (t : ℝ) (ht : 0 ≤ t) :
    4 * t * ψ2 φ1 φ2 t + 4 * ψ1 φ1 t = φ (σ t) / (1 + t) ^ 2 := by
  have h : (1 + t) ≠ 0 := by linarith
  have e := hode (σ t) (abs_σ_lt t ht)
  rw [← e]
  unfold ψ1 ψ2 σ
  field_simp
  ring

/-- the line second derivative of the radial function -/
theorem radial_line (hd : ∀ s, |s| < 1 → HasDerivAt φ (φ1 s) s)
    (hd1 : ∀ s, |s| < 1 → HasDerivAt φ1 (φ2 s) s) (p v : ℂ) :
    deriv (deriv (fun t : ℝ => ((φ (σ (Complex.normSq (p + (t : ℂ) * v))) : ℝ) : ℂ))) 0 =
      ((ψ2 φ1 φ2 (Complex.normSq p) * (2 * (p.re * v.re + p.im * v.im)) ^ 2
        + ψ1 φ1 (Complex.normSq p) * (2 * Complex.normSq v) : ℝ) : ℂ) := by
  set A := Complex.normSq p
  set B := 2 * (p.re * v.re + p.im * v.im)
  set C := Complex.normSq v
  have hq : ∀ t : ℝ, Complex.normSq (p + (t : ℂ) * v) = A + B * t + C * t ^ 2 := by
    intro t; simp only [A, B, C, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hq0 : ∀ t : ℝ, 0 ≤ A + B * t + C * t ^ 2 := fun t => by
    rw [← hq]; exact Complex.normSq_nonneg _
  have hqd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2) (B + 2 * C * t) t := by
    intro t
    have := (((hasDerivAt_id' t).const_mul B).const_add A).add
      ((hasDerivAt_pow 2 t).const_mul C)
    exact this.congr_deriv (by norm_num <;> ring)
  set g' : ℝ → ℝ := fun t => ψ1 φ1 (A + B * t + C * t ^ 2) * (B + 2 * C * t)
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (σ (A + B * t + C * t ^ 2))) (g' t) t := by
    intro t
    exact HasDerivAt.comp (h₂ := fun t => φ (σ t)) t (psi_deriv hd _ (hq0 t)) (hqd t)
  have hfun : (fun t : ℝ => ((φ (σ (Complex.normSq (p + (t : ℂ) * v))) : ℝ) : ℂ)) =
      fun t : ℝ => ((φ (σ (A + B * t + C * t ^ 2)) : ℝ) : ℂ) := by
    funext t; rw [hq]
  rw [hfun]
  have hD : deriv (fun t : ℝ => ((φ (σ (A + B * t + C * t ^ 2)) : ℝ) : ℂ)) =
      fun t => ((g' t : ℝ) : ℂ) := by
    funext t; exact (hg t).ofReal_comp.deriv
  rw [hD]
  have hg2 : HasDerivAt g' (ψ2 φ1 φ2 (A + B * 0 + C * 0 ^ 2) * (B + 2 * C * 0) * (B + 2 * C * 0)
      + ψ1 φ1 (A + B * 0 + C * 0 ^ 2) * (2 * C)) 0 := by
    have h1 := HasDerivAt.comp (h₂ := ψ1 φ1) (0 : ℝ) (psi1_deriv hd1 _ (hq0 0)) (hqd 0)
    have h2 : HasDerivAt (fun t : ℝ => B + 2 * C * t) (2 * C) 0 := by
      have := ((hasDerivAt_id' (0:ℝ)).const_mul (2 * C)).const_add B
      exact this.congr_deriv (by ring)
    exact h1.mul h2
  rw [hg2.ofReal_comp.deriv]
  congr 1
  simp; ring

theorem plane_one (han : ∀ s, |s| < 1 → AnalyticAt ℝ φ s)
    (hd : ∀ s, |s| < 1 → HasDerivAt φ (φ1 s) s)
    (hd1 : ∀ s, |s| < 1 → HasDerivAt φ1 (φ2 s) s)
    (hode : ∀ s, |s| < 1 → 4 * (s * (1 - s) * φ2 s + (1 - 2 * s) * φ1 s) = φ s)
    (h0 : φ 0 = 1) : (1 : ℂ) ∈ planeEigenvalues := by
  set F : ℂ → ℂ := fun z => ((φ (σ (Complex.normSq z)) : ℝ) : ℂ) with hFdef
  have hnsq : ∀ z : ℂ, AnalyticAt ℝ (fun z : ℂ => Complex.normSq z) z := by
    intro z
    have hre : AnalyticAt ℝ (fun z : ℂ => z.re) z := Complex.reCLM.analyticAt z
    have him : AnalyticAt ℝ (fun z : ℂ => z.im) z := Complex.imCLM.analyticAt z
    have e : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [e]
    exact (hre.mul hre).add (him.mul him)
  have hσa : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ σ t := by
    intro t ht
    have h : (1 + t) ≠ 0 := by linarith
    exact analyticAt_id.div (analyticAt_const.add analyticAt_id) h
  have hFa : ∀ z, AnalyticAt ℝ F z := by
    intro z
    have h1 : AnalyticAt ℝ (fun z : ℂ => σ (Complex.normSq z)) z :=
      AnalyticAt.comp (g := σ) (f := fun z : ℂ => Complex.normSq z)
        (hσa _ (Complex.normSq_nonneg z)) (hnsq z)
    have h2 : AnalyticAt ℝ (fun z : ℂ => φ (σ (Complex.normSq z))) z :=
      AnalyticAt.comp (g := φ) (f := fun z : ℂ => σ (Complex.normSq z))
        (han _ (abs_σ_lt _ (Complex.normSq_nonneg z))) h1
    exact AnalyticAt.comp (g := Complex.ofRealCLM) (f := fun z : ℂ => φ (σ (Complex.normSq z)))
      (Complex.ofRealCLM.analyticAt _) h2
  have hFc : ContDiff ℝ ⊤ F := contDiff_omega_iff_analyticOnNhd.mpr (fun z _ => hFa z)
  have hF2 : ContDiff ℝ 2 F := hFc.of_le (by simp)
  refine ⟨F, ⟨hFc, ?_⟩, 0, ?_⟩
  · intro z
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only
    rw [line_second F hF2 z 1, line_second F hF2 z Complex.I]
    have r1 := radial_line hd hd1 z 1
    have r2 := radial_line hd hd1 z Complex.I
    simp only [hFdef]
    rw [r1, r2]
    have e := psi_ode hode (Complex.normSq z) (Complex.normSq_nonneg z)
    have hn : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.normSq_one,
      Complex.normSq_I, mul_one, mul_zero, add_zero, zero_add, one_mul]
    rw [← Complex.ofReal_add]
    rw [← Complex.ofReal_mul]
    congr 1
    have hsq : (2 * z.re) ^ 2 + (2 * z.im) ^ 2 = 4 * Complex.normSq z := by rw [hn]; ring
    linear_combination e + ψ2 φ1 φ2 (Complex.normSq z) * hsq
  · simp [F, σ, h0]

end Plane
end OMA.Aux78093

namespace OMA.Aux78093

noncomputable def a : ℕ → ℝ
  | 0 => 1
  | (n+1) => ((n:ℝ) + 1/2)^2 / ((n:ℝ)+1)^2 * a n
noncomputable def φ (s : ℝ) : ℝ := ∑' n, a n * s ^ n
noncomputable def φ1 (s : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)+1) * a (n+1) * s ^ n
noncomputable def φ2 (s : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)+2) * ((n:ℝ)+1) * a (n+2) * s ^ n

theorem a_succ (n : ℕ) : a (n+1) = ((n:ℝ) + 1/2)^2 / ((n:ℝ)+1)^2 * a n := rfl

theorem a_bounds (n : ℕ) : 0 ≤ a n ∧ a n ≤ 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [a_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 ≤ ((n:ℝ) + 1/2)^2 / ((n:ℝ)+1)^2 := by positivity
    have h2 : ((n:ℝ) + 1/2)^2 / ((n:ℝ)+1)^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact ⟨mul_nonneg h1 ih.1, by nlinarith [ih.1, ih.2]⟩

theorem a_rec (n : ℕ) : ((n:ℝ)+1)^2 * a (n+1) = ((n:ℝ)^2 + n + 1/4) * a n := by
  rw [a_succ]
  have : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  field_simp
  ring

theorem summable_quad (q : ℕ → ℝ) (hq : ∀ n, |q n| ≤ ((n:ℝ)+2)^2) (s : ℝ) (hs : |s| < 1) :
    Summable fun n => q n * s ^ n := by
  have hs' : ‖|s|‖ < 1 := by simpa using hs
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hs'
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hs'
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hs'
  have hsum : Summable fun n : ℕ => ((n:ℝ)+2)^2 * |s|^n := by
    have := (h2.add (h1.mul_left 4)).add (h0.mul_left 4)
    refine this.congr fun n => ?_
    simp only [pow_one, pow_zero]; ring
  refine Summable.of_norm_bounded hsum fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hq n) (by positivity)

theorem series_deriv (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n:ℝ)+1) (s : ℝ) (hs : |s| < 1) :
    HasDerivAt (fun x => ∑' n : ℕ, c n * x ^ n) (∑' n : ℕ, ((n:ℝ)+1) * c (n+1) * s ^ n) s := by
  set ρ := (|s| + 1) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hsρ : |s| < ρ := by rw [hρ]; linarith
  have hρn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  let u : ℕ → ℝ := fun n => ((n:ℝ)+1) * n * ρ^(n-1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hρn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hρn
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hρn
    refine ((h2.add (h1.mul_left 3)).add (h0.mul_left 2)).congr fun n => ?_
    simp only [u, Nat.add_sub_cancel, pow_one, pow_zero]; push_cast; ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected (g := fun n x => c n * x ^ n)
    (g' := fun n y => c n * ((n:ℝ) * y ^ (n-1))) (t := Metric.ball 0 ρ) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n))
    (fun n y hy => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have h1 : |y| ^ (n-1) ≤ ρ ^ (n-1) := pow_le_pow_left₀ (abs_nonneg _) hy.le _
      have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      calc |c n| * ((n:ℝ) * |y| ^ (n-1)) ≤ ((n:ℝ)+1) * ((n:ℝ) * ρ ^ (n-1)) := by
            apply mul_le_mul (hc n) (mul_le_mul_of_nonneg_left h1 h2) (by positivity)
              (by positivity)
        _ = u n := by simp only [u]; ring)
    (Metric.mem_ball_self (by linarith [abs_nonneg s]))
    (by rw [← summable_nat_add_iff 1]; simp)
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hsρ)
  have hsum : Summable fun n => c n * ((n:ℝ) * s ^ (n-1)) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |s| ^ (n-1) ≤ ρ ^ (n-1) := pow_le_pow_left₀ (abs_nonneg _) hsρ.le _
    have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    calc |c n| * ((n:ℝ) * |s| ^ (n-1)) ≤ ((n:ℝ)+1) * ((n:ℝ) * ρ ^ (n-1)) := by
          apply mul_le_mul (hc n) (mul_le_mul_of_nonneg_left h1 h2) (by positivity)
            (by positivity)
      _ = u n := by simp only [u]; ring
  have e : ∑' n : ℕ, ((n:ℝ)+1) * c (n+1) * s ^ n = ∑' n : ℕ, c n * ((n:ℝ) * s ^ (n-1)) := by
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun n => ?_
    push_cast; ring
  rw [e]; exact hderiv

theorem phi_zero : φ 0 = 1 := by
  unfold φ
  rw [tsum_eq_single 0]
  · simp [a]
  · intro n hn; simp [zero_pow hn]

theorem phi_deriv (s : ℝ) (hs : |s| < 1) : HasDerivAt φ (φ1 s) s := by
  have := series_deriv a (fun n => by
    rw [abs_of_nonneg (a_bounds n).1]; have := (a_bounds n).2
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) s hs
  exact this

theorem phi1_deriv (s : ℝ) (hs : |s| < 1) : HasDerivAt φ1 (φ2 s) s := by
  have := series_deriv (fun n => ((n:ℝ)+1) * a (n+1)) (fun n => by
    have h1 := a_bounds (n+1)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg (mul_nonneg (by positivity) h1.1)]
    nlinarith) s hs
  have e : φ1 = fun x => ∑' n : ℕ, ((n:ℝ)+1) * a (n+1) * x ^ n := rfl
  have e2 : φ2 s = ∑' n : ℕ, ((n:ℝ)+1) * ((((n+1:ℕ):ℝ)+1) * a (n+1+1)) * s ^ n := by
    unfold φ2
    refine tsum_congr fun n => ?_
    push_cast; ring
  rw [e, e2]; exact this

theorem phi_analytic (s : ℝ) (hs : |s| < 1) : AnalyticAt ℝ φ s := by
  set p := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    refine p.le_radius_of_bound 1 fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (a_bounds n).1]
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have : (r:ℝ) ^ n ≤ 1 := pow_le_one₀ r.coe_nonneg hr1.le
    calc a n * (r:ℝ)^n ≤ 1 * 1 := mul_le_mul (a_bounds n).2 this (by positivity) zero_le_one
      _ = 1 := by ring
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  have heq : p.sum = φ := by
    funext x
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) a x
    simp only [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] at this
    exact this
  rw [← heq]
  refine hp.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hrad
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_lt_one.mpr hs

theorem shift (q : ℕ → ℝ) (s : ℝ) (hq0 : q 0 = 0) (hsum : Summable fun n => q n * s ^ n) :
    ∑' n : ℕ, q n * s ^ n = s * ∑' n : ℕ, q (n+1) * s ^ n := by
  rw [hsum.tsum_eq_zero_add, hq0, zero_mul, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  ring

theorem phi_ode (s : ℝ) (hs : |s| < 1) : 4 * (s * (1 - s) * φ2 s + (1 - 2 * s) * φ1 s) = φ s := by
  have ha := a_bounds
  have hc : ∀ n : ℕ, (0:ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have sP : Summable fun n : ℕ => ((n:ℝ) * ((n:ℝ)+1) * a (n+1)) * s ^ n :=
    summable_quad _ (fun n => by
      have h1 := ha (n+1); have h2 := hc n
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg h2 (by linarith)) h1.1)]; nlinarith) s hs
  have sB : Summable fun n : ℕ => (((n:ℝ)+1) * a (n+1)) * s ^ n :=
    summable_quad _ (fun n => by
      have h1 := ha (n+1); have h2 := hc n
      rw [abs_of_nonneg (mul_nonneg (by linarith) h1.1)]; nlinarith) s hs
  have sQ : Summable fun n : ℕ => ((n:ℝ) * ((n:ℝ)+1) * a n) * s ^ n :=
    summable_quad _ (fun n => by
      have h1 := ha n; have h2 := hc n
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg h2 (by linarith)) h1.1)]; nlinarith) s hs
  have sA : Summable fun n : ℕ => a n * s ^ n :=
    summable_quad _ (fun n => by
      have h1 := ha n; have h2 := hc n
      rw [abs_of_nonneg h1.1]; nlinarith) s hs
  have hP : (∑' n : ℕ, ((n:ℝ) * ((n:ℝ)+1) * a (n+1)) * s ^ n) = s * φ2 s := by
    rw [shift _ s (by simp) sP]
    congr 1
    unfold φ2
    refine tsum_congr fun n => ?_
    push_cast; ring_nf
  have hQ : (∑' n : ℕ, ((n:ℝ) * ((n:ℝ)+1) * a n) * s ^ n) =
      s * ((∑' n : ℕ, ((n:ℝ) * ((n:ℝ)+1) * a (n+1)) * s ^ n) +
        2 * ∑' n : ℕ, (((n:ℝ)+1) * a (n+1)) * s ^ n) := by
    rw [shift _ s (by simp) sQ]
    congr 1
    rw [← tsum_mul_left, ← sP.tsum_add (sB.mul_left 2)]
    refine tsum_congr fun n => ?_
    push_cast; ring
  have hR : (∑' n : ℕ, ((n:ℝ) * ((n:ℝ)+1) * a (n+1)) * s ^ n) +
      (∑' n : ℕ, (((n:ℝ)+1) * a (n+1)) * s ^ n) =
      (∑' n : ℕ, ((n:ℝ) * ((n:ℝ)+1) * a n) * s ^ n) + (∑' n : ℕ, a n * s ^ n) / 4 := by
    rw [← sP.tsum_add sB, div_eq_mul_inv, ← tsum_mul_right, ← sQ.tsum_add (sA.mul_right _)]
    refine tsum_congr fun n => ?_
    have := a_rec n
    linear_combination s ^ n * this
  have hB : φ1 s = ∑' n : ℕ, (((n:ℝ)+1) * a (n+1)) * s ^ n := rfl
  have hA : φ s = ∑' n : ℕ, a n * s ^ n := rfl
  rw [hA, hB]
  linear_combination 4 * hR + 4 * hQ - 4 * (1 - s) * hP

end OMA.Aux78093

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78093.main) := by
  intro h
  have h1 := OMA.Aux78093.plane_one OMA.Aux78093.phi_analytic OMA.Aux78093.phi_deriv
    OMA.Aux78093.phi1_deriv OMA.Aux78093.phi_ode OMA.Aux78093.phi_zero
  rw [h] at h1
  exact OMA.Aux78093.not_sphere_one h1
