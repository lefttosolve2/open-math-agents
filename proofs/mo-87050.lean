import OMAStatements.S_mo_87050
import Mathlib

/-!
# Counterexample to Smooth Orbital Linearization of Planar Singular Foliations (MO 87050)

We refute `OMA.S_mo_87050.main` using the explicit polynomial 1-form
`β = (-2y - x^2) dx + x dy`, whose kernel is spanned by `X = x ∂_x + (2y + x^2) ∂_y`.
At `(0, 0)`, `a(0, 0) = b(0, 0) = 0`, the linearization matrix is `diag(1, 2)` (nonzero
determinant `2` and real nonzero eigenvalues `1, 2`, so no purely imaginary eigenvalues),
and `dβ(0, 0) = 3 dx ∧ dy ≠ 0`.

If a local smooth diffeomorphism `Φ(x, y) = (u(x, y), v(x, y))` mapped `ker β` onto
`ker β_lin = ker(-2y dx + x dy)`, then `Φ(0, 0) = (0, 0)` and
`G(x, y) := -2 v(x,y) (x u_x(x,y) + (2y + x^2) u_y(x,y)) + u(x,y) (x v_x(x,y) + (2y + x^2) v_y(x,y))`
vanishes near `(0, 0)`. Evaluating `lim_{t → 0+} G(γ(t)) / t^2` along `(t, 0)`, `(0, t)`, and
`(t, t)` forces `u_y(0, 0) = v_x(0, 0) = 0` and `u_x(0, 0) v_y(0, 0) ≠ 0`, after which
`lim_{t → 0+} G(t, 0) / t^3 = u_x(0, 0) v_y(0, 0) = 0`, a contradiction.
-/

namespace OMA.P_mo_87050

open OMA.S_mo_87050
open Filter Topology Metric
open scoped ContDiff

/-- First coefficient of `β = (-2y - x^2) dx + x dy`. -/
private def a0 (p : ℝ × ℝ) : ℝ := -2 * p.2 - p.1 ^ 2

/-- Second coefficient of `β = (-2y - x^2) dx + x dy`. -/
private def b0 (p : ℝ × ℝ) : ℝ := p.1

private lemma contDiff_a0 : ContDiff ℝ ∞ a0 := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (-2 : ℝ) * p.2) :=
    contDiff_const.mul contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2) :=
    contDiff_fst.pow 2
  exact h1.sub h2

private lemma contDiff_b0 : ContDiff ℝ ∞ b0 := contDiff_fst

private lemma hasFDerivAt_a0 (p : ℝ × ℝ) :
    HasFDerivAt a0
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ - (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (-2 : ℝ) * q.2)
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (-2)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [pow_two, smul_smul, mul_comm] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  exact h1.sub h2

private lemma fderiv_a0_zero (w : ℝ × ℝ) : fderiv ℝ a0 (0, 0) w = -2 * w.2 := by
  rw [(hasFDerivAt_a0 (0, 0)).fderiv]
  simp

private lemma fderiv_b0_zero (w : ℝ × ℝ) : fderiv ℝ b0 (0, 0) w = w.1 := by
  have hb : HasFDerivAt b0 (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [hb.fderiv]
  rfl

private lemma linMatrix_a0_b0 : linMatrix a0 b0 = !![(1 : ℝ), 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linMatrix, fderiv_a0_zero, fderiv_b0_zero]

private lemma det_linMatrix_a0_b0 : (linMatrix a0 b0).det ≠ 0 := by
  rw [linMatrix_a0_b0, Matrix.det_fin_two]
  norm_num

private lemma dBeta_a0_b0 : fderiv ℝ b0 (0, 0) (1, 0) - fderiv ℝ a0 (0, 0) (0, 1) ≠ 0 := by
  simp [fderiv_a0_zero, fderiv_b0_zero]
  norm_num

private lemma hasNoPurelyImaginaryEigenvalue_a0_b0 :
    HasNoPurelyImaginaryEigenvalue (linMatrix a0 b0) := by
  intro μ hdet
  rw [linMatrix_a0_b0] at hdet
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, map_one, map_zero, map_ofNat] at hdet
  have hfac : ((1 : ℂ) - μ) * ((2 : ℂ) - μ) = 0 := by
    simpa using hdet
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hμ : μ = 1 := (sub_eq_zero.mp h1).symm
    rw [hμ]
    norm_num
  · have hμ : μ = 2 := (sub_eq_zero.mp h2).symm
    rw [hμ]
    norm_num

/-- Limit of `h t / t^2` as `t → 0+` when `h 0 = 0` and `h' t / t → L`. -/
private lemma tendsto_div_sq_of_deriv_div {h h' : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hh0 : h 0 = 0)
    (hh_cont : ∀ t ∈ Set.Icc 0 δ, ContinuousAt h t)
    (hh_deriv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt h (h' t) t)
    (hh'_lim : Tendsto (fun t => h' t / t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => h t / t ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) := by
  have hlim2 : Tendsto (fun c => h' c / c / 2) (𝓝[>] 0) (𝓝 (L / 2)) :=
    hh'_lim.div_const 2
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim2 ε hε
  refine ⟨min δ η, lt_min hδ hη, fun t ht_mem ht_dist => ?_⟩
  have ht_pos : 0 < t := ht_mem
  have ht_lt : t < min δ η := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_lt_η : t < η := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hcont_h : ContinuousOn h (Set.Icc 0 t) := fun s hs =>
    (hh_cont s ⟨hs.1, le_trans hs.2 (le_of_lt ht_lt_δ)⟩).continuousWithinAt
  have hderiv_h : ∀ s ∈ Set.Ioo 0 t, HasDerivAt h (h' s) s := fun s hs =>
    hh_deriv s ⟨hs.1, lt_trans hs.2 ht_lt_δ⟩
  have hcont_sq : ContinuousOn (fun s : ℝ => s ^ 2) (Set.Icc 0 t) :=
    (continuous_pow 2).continuousOn
  have hderiv_sq : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := fun s _ => by
    simpa using (hasDerivAt_pow 2 s)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h'
    ht_pos hcont_h hderiv_h (fun x => x ^ 2) (fun x => 2 * x) hcont_sq hderiv_sq
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt_η : c < η := lt_trans hc_mem.2 ht_lt_η
  have hratio : h t / t ^ 2 = h' c / c / 2 := by
    rw [hh0, sub_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hc_eq
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp [hc_ne, ht_ne] at hc_eq ⊢
    linarith
  rw [hratio]
  exact hη_bound hc_pos (by simpa [Real.dist_eq, abs_of_pos hc_pos] using hc_lt_η)

private lemma linearMap_inj_det_and_surj {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hinj : Function.Injective L) :
    (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0 ∧ Function.Surjective L := by
  set a1 := (L (1, 0)).1
  set a2 := (L (0, 1)).1
  set b1 := (L (1, 0)).2
  set b2 := (L (0, 1)).2
  have hL_eval : ∀ x y : ℝ, L (x, y) = (x * a1 + y * a2, x * b1 + y * b2) := fun x y => by
    have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hxy, map_add, map_smul, map_smul]
    ext <;> simp [a1, a2, b1, b2]
  have hdet : a1 * b2 - a2 * b1 ≠ 0 := by
    intro h0
    by_cases ha : a1 = 0 ∧ a2 = 0
    · rcases ha with ⟨ha1, ha2⟩
      have hker : L (b2, -b1) = L (0, 0) := by
        rw [hL_eval, hL_eval, ha1, ha2]
        ext <;> ring
      have hp0 := hinj hker
      have hb2 : b2 = 0 := congrArg Prod.fst hp0
      have hb1 : b1 = 0 := by
        have := congrArg Prod.snd hp0
        simpa using this
      have hk1 : L (1, 0) = L (0, 0) := by
        rw [hL_eval, hL_eval, ha1, ha2, hb1, hb2]
        ext <;> ring
      have h10 := hinj hk1
      have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h10
      norm_num at h1
    · have hker : L (a2, -a1) = L (0, 0) := by
        rw [hL_eval, hL_eval]
        ext <;> linarith
      have hp0 := hinj hker
      have ha2' : a2 = 0 := congrArg Prod.fst hp0
      have ha1' : a1 = 0 := by
        have := congrArg Prod.snd hp0
        simpa using this
      exact ha ⟨ha1', ha2'⟩
  refine ⟨hdet, fun w => ?_⟩
  let d := a1 * b2 - a2 * b1
  have hd : d ≠ 0 := hdet
  refine ⟨((b2 * w.1 - a2 * w.2) / d, (-b1 * w.1 + a1 * w.2) / d), ?_⟩
  rw [hL_eval]
  ext
  · calc ((b2 * w.1 - a2 * w.2) / d) * a1 + ((-b1 * w.1 + a1 * w.2) / d) * a2
        = (d * w.1) / d := by dsimp [d]; ring
      _ = w.1 := by simp [hd]
  · calc ((b2 * w.1 - a2 * w.2) / d) * b1 + ((-b1 * w.1 + a1 * w.2) / d) * b2
        = (d * w.2) / d := by dsimp [d]; ring
      _ = w.2 := by simp [hd]

private lemma prod_norm_eval_fderiv {Φ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ Φ p) (w : ℝ × ℝ) :
    fderiv ℝ (fun q => (Φ q).1) p w = (fderiv ℝ Φ p w).1 ∧
    fderiv ℝ (fun q => (Φ q).2) p w = (fderiv ℝ Φ p w).2 := by
  have h1 : fderiv ℝ (fun q => (Φ q).1) p = ContinuousLinearMap.fst ℝ ℝ ℝ ∘L fderiv ℝ Φ p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hΦ.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun q => (Φ q).2) p = ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ Φ p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hΦ.hasFDerivAt).fderiv
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- Main disproof of `OMA.S_mo_87050.main`. -/
private theorem mo_87050_disproof :
    ¬ (∀ (a b : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ b →
      a (0, 0) = 0 →
      b (0, 0) = 0 →
      (linMatrix a b).det ≠ 0 →
      fderiv ℝ b (0, 0) (1, 0) - fderiv ℝ a (0, 0) (0, 1) ≠ 0 →
      HasNoPurelyImaginaryEigenvalue (linMatrix a b) →
      ∃ Φ : ℝ × ℝ → ℝ × ℝ, IsLocalFoliationDiffeo a b Φ) := by
  intro hall
  obtain ⟨Φ, U, V, hU, hV, h0U, hΦU, ⟨Ψ, hΨV, hΦ_mem, _⟩, hfol⟩ :=
    hall a0 b0 contDiff_a0 contDiff_b0 (by simp [a0]) (by simp [b0]) det_linMatrix_a0_b0 dBeta_a0_b0
      hasNoPurelyImaginaryEigenvalue_a0_b0
  let u : ℝ × ℝ → ℝ := fun p => (Φ p).1
  let v : ℝ × ℝ → ℝ := fun p => (Φ p).2
  have hΦ0 : ContDiffAt ℝ ∞ Φ (0, 0) := hΦU.contDiffAt (hU.mem_nhds h0U)
  have hu0 : ContDiffAt ℝ ∞ u (0, 0) := contDiffAt_fst.comp (0, 0) hΦ0
  have hv0 : ContDiffAt ℝ ∞ v (0, 0) := contDiffAt_snd.comp (0, 0) hΦ0
  have hΦ_diff0 : DifferentiableAt ℝ Φ (0, 0) := hΦ0.differentiableAt (by simp)
  have hΨ_diff0 : DifferentiableAt ℝ Ψ (Φ (0, 0)) :=
    (hΨV.contDiffAt (hV.mem_nhds (hΦ_mem (0, 0) h0U).1)).differentiableAt (by simp)
  have hcomp_eq : Ψ ∘ Φ =ᶠ[𝓝 (0, 0)] id := by
    filter_upwards [hU.mem_nhds h0U] with p hp
    exact (hΦ_mem p hp).2
  have hchain : fderiv ℝ Ψ (Φ (0, 0)) ∘L fderiv ℝ Φ (0, 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hfd := (hΨ_diff0.hasFDerivAt.comp (0, 0) hΦ_diff0.hasFDerivAt).fderiv
    rw [hcomp_eq.fderiv_eq, fderiv_id] at hfd
    exact hfd.symm
  have hΦ_inj : Function.Injective (fderiv ℝ Φ (0, 0)) := by
    intro w₁ w₂ hw
    have hc1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L w₁) hchain
    have hc2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L w₂) hchain
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc1 hc2
    rw [← hc1, ← hc2, hw]
  obtain ⟨hdet_Φ, hΦ_surj⟩ := linearMap_inj_det_and_surj hΦ_inj
  have hΦ_zero : Φ (0, 0) = (0, 0) := by
    have hfol0 : ∀ q : ℝ × ℝ,
        fderiv ℝ a0 (0, 0) (Φ (0, 0)) * q.1 + fderiv ℝ b0 (0, 0) (Φ (0, 0)) * q.2 = 0 := by
      intro q
      obtain ⟨w, hw⟩ := hΦ_surj q
      have hker0 : a0 (0, 0) * w.1 + b0 (0, 0) * w.2 = 0 := by simp [a0, b0]
      have hker := (hfol (0, 0) h0U w).mp hker0
      rwa [hw] at hker
    have h1 := hfol0 (1, 0)
    have h2 := hfol0 (0, 1)
    simp only [fderiv_a0_zero, fderiv_b0_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    ext <;> linarith
  have hu_zero : u (0, 0) = 0 := congrArg Prod.fst hΦ_zero
  have hv_zero : v (0, 0) = 0 := congrArg Prod.snd hΦ_zero
  set a1 := fderiv ℝ u (0, 0) (1, 0)
  set a2 := fderiv ℝ u (0, 0) (0, 1)
  set b1 := fderiv ℝ v (0, 0) (1, 0)
  set b2 := fderiv ℝ v (0, 0) (0, 1)
  have hdet_uv : a1 * b2 - a2 * b1 ≠ 0 := by
    have hp := prod_norm_eval_fderiv hΦ_diff0
    have ha1 : a1 = (fderiv ℝ Φ (0, 0) (1, 0)).1 := (hp (1, 0)).1
    have ha2 : a2 = (fderiv ℝ Φ (0, 0) (0, 1)).1 := (hp (0, 1)).1
    have hb1 : b1 = (fderiv ℝ Φ (0, 0) (1, 0)).2 := (hp (1, 0)).2
    have hb2 : b2 = (fderiv ℝ Φ (0, 0) (0, 1)).2 := (hp (0, 1)).2
    rw [ha1, ha2, hb1, hb2]
    exact hdet_Φ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0U
  have hG_eq : ∀ p ∈ U,
      -2 * v p * (p.1 * fderiv ℝ u p (1, 0) + (2 * p.2 + p.1 ^ 2) * fderiv ℝ u p (0, 1)) +
        u p * (p.1 * fderiv ℝ v p (1, 0) + (2 * p.2 + p.1 ^ 2) * fderiv ℝ v p (0, 1)) = 0 := by
    intro p hp
    have hΦp : DifferentiableAt ℝ Φ p := (hΦU.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hp_eval := prod_norm_eval_fderiv hΦp
    have hker0 : a0 p * b0 p + b0 p * (-a0 p) = 0 := by ring
    have hker := (hfol p hp (b0 p, -a0 p)).mp hker0
    have ha_lin : fderiv ℝ a0 (0, 0) (Φ p) = -2 * v p := fderiv_a0_zero (Φ p)
    have hb_lin : fderiv ℝ b0 (0, 0) (Φ p) = u p := fderiv_b0_zero (Φ p)
    have hw : (b0 p, -a0 p) = p.1 • (1, 0) + (2 * p.2 + p.1 ^ 2) • (0, 1) := by
      ext
      · simp [b0]
      · simp [a0]; ring
    have hdu : (fderiv ℝ Φ p (b0 p, -a0 p)).1 =
        p.1 * fderiv ℝ u p (1, 0) + (2 * p.2 + p.1 ^ 2) * fderiv ℝ u p (0, 1) := by
      rw [← (hp_eval (b0 p, -a0 p)).1, hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hdv : (fderiv ℝ Φ p (b0 p, -a0 p)).2 =
        p.1 * fderiv ℝ v p (1, 0) + (2 * p.2 + p.1 ^ 2) * fderiv ℝ v p (0, 1) := by
      rw [← (hp_eval (b0 p, -a0 p)).2, hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [ha_lin, hb_lin, hdu, hdv] at hker
    exact hker
  have hcurve_div : ∀ {γ : ℝ → ℝ × ℝ} {w0 : ℝ × ℝ},
      γ 0 = (0, 0) → HasDerivAt γ w0 0 →
      Tendsto (fun t => u (γ t) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u (0, 0) w0)) ∧
      Tendsto (fun t => v (γ t) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ v (0, 0) w0)) := by
    intro γ w0 hγ0 hγd
    have hdu : HasDerivAt (fun t => u (γ t)) (fderiv ℝ u (0, 0) w0) 0 := by
      have h := (hu0.differentiableAt (by simp)).hasFDerivAt
      rw [← hγ0] at h
      have hc : HasDerivAt (fun t => u (γ t)) (fderiv ℝ u (γ 0) w0) 0 := h.comp_hasDerivAt 0 hγd
      rw [hγ0] at hc
      exact hc
    have hdv : HasDerivAt (fun t => v (γ t)) (fderiv ℝ v (0, 0) w0) 0 := by
      have h := (hv0.differentiableAt (by simp)).hasFDerivAt
      rw [← hγ0] at h
      have hc : HasDerivAt (fun t => v (γ t)) (fderiv ℝ v (γ 0) w0) 0 := h.comp_hasDerivAt 0 hγd
      rw [hγ0] at hc
      exact hc
    refine ⟨?_, ?_⟩
    · simpa [hγ0, hu_zero, smul_eq_mul, inv_mul_eq_div] using hdu.tendsto_slope_zero_right
    · simpa [hγ0, hv_zero, smul_eq_mul, inv_mul_eq_div] using hdv.tendsto_slope_zero_right
  have hfderiv_lim : ∀ {γ : ℝ → ℝ × ℝ} (e : ℝ × ℝ),
      γ 0 = (0, 0) → ContinuousAt γ 0 →
      Tendsto (fun t => fderiv ℝ u (γ t) e) (𝓝[>] 0) (𝓝 (fderiv ℝ u (0, 0) e)) ∧
      Tendsto (fun t => fderiv ℝ v (γ t) e) (𝓝[>] 0) (𝓝 (fderiv ℝ v (0, 0) e)) := by
    intro γ e hγ0 hγc
    have hcu : ContinuousAt (fun p => fderiv ℝ u p e) (0, 0) :=
      (hu0.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.clm_apply
        continuousAt_const
    have hcv : ContinuousAt (fun p => fderiv ℝ v p e) (0, 0) :=
      (hv0.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.clm_apply
        continuousAt_const
    have hcu' : ContinuousAt (fun t => fderiv ℝ u (γ t) e) 0 := by
      rw [← hγ0] at hcu
      exact hcu.comp hγc
    have hcv' : ContinuousAt (fun t => fderiv ℝ v (γ t) e) 0 := by
      rw [← hγ0] at hcv
      exact hcv.comp hγc
    refine ⟨?_, ?_⟩
    · simpa [hγ0] using hcu'.tendsto.mono_left nhdsWithin_le_nhds
    · simpa [hγ0] using hcv'.tendsto.mono_left nhdsWithin_le_nhds
  have ha1b1 : a1 * b1 = 0 := by
    let γ : ℝ → ℝ × ℝ := fun t => (t, 0)
    have hγ0 : γ 0 = (0, 0) := rfl
    have hγd : HasDerivAt γ (1, 0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
    have hγc : ContinuousAt γ 0 := (continuous_id.prodMk continuous_const).continuousAt
    obtain ⟨hdu, hdv⟩ := hcurve_div hγ0 hγd
    obtain ⟨hux, hvx⟩ := hfderiv_lim (γ := γ) (1, 0) hγ0 hγc
    obtain ⟨huy, hvy⟩ := hfderiv_lim (γ := γ) (0, 1) hγ0 hγc
    have hlin : fderiv ℝ u (0, 0) (1, 0) = a1 ∧ fderiv ℝ v (0, 0) (1, 0) = b1 := ⟨rfl, rfl⟩
    rw [hlin.1] at hdu; rw [hlin.2] at hdv
    have ht_lim : Tendsto (fun t : ℝ =>
        -2 * (v (γ t) / t) * (fderiv ℝ u (γ t) (1, 0) + t * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (fderiv ℝ v (γ t) (1, 0) + t * fderiv ℝ v (γ t) (0, 1)))
        (𝓝[>] 0) (𝓝 (-2 * b1 * (a1 + 0 * a2) + a1 * (b1 + 0 * b2))) := by
      refine Tendsto.add ?_ ?_
      · refine ((tendsto_const_nhds.mul hdv).mul ?_)
        exact hux.add ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul huy)
      · exact hdu.mul (hvx.add ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hvy))
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        -2 * (v (γ t) / t) * (fderiv ℝ u (γ t) (1, 0) + t * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (fderiv ℝ v (γ t) (1, 0) + t * fderiv ℝ v (γ t) (0, 1)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      have hpU : γ t ∈ U := hball (by
        simp [γ, mem_ball, abs_of_pos ht.1, ht.2])
      have hG := hG_eq (γ t) hpU
      have ht_ne : t ≠ 0 := ne_of_gt ht.1
      dsimp [γ] at hG ⊢
      have hmul : -2 * (v (t, 0) / t) * (fderiv ℝ u (t, 0) (1, 0) + t * fderiv ℝ u (t, 0) (0, 1)) +
          (u (t, 0) / t) * (fderiv ℝ v (t, 0) (1, 0) + t * fderiv ℝ v (t, 0) (0, 1)) =
          (-2 * v (t, 0) * (t * fderiv ℝ u (t, 0) (1, 0) + (2 * 0 + t ^ 2) * fderiv ℝ u (t, 0) (0, 1)) +
            u (t, 0) * (t * fderiv ℝ v (t, 0) (1, 0) + (2 * 0 + t ^ 2) * fderiv ℝ v (t, 0) (0, 1))) /
            t ^ 2 := by
        field_simp [ht_ne]
        ring
      rw [hmul, hG, zero_div]
    have heq0 := tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    linarith
  have ha2b2 : a2 * b2 = 0 := by
    let γ : ℝ → ℝ × ℝ := fun t => (0, t)
    have hγ0 : γ 0 = (0, 0) := rfl
    have hγd : HasDerivAt γ (0, 1) 0 := (hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)
    have hγc : ContinuousAt γ 0 := (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨hdu, hdv⟩ := hcurve_div hγ0 hγd
    obtain ⟨huy, hvy⟩ := hfderiv_lim (γ := γ) (0, 1) hγ0 hγc
    have hlin : fderiv ℝ u (0, 0) (0, 1) = a2 ∧ fderiv ℝ v (0, 0) (0, 1) = b2 := ⟨rfl, rfl⟩
    rw [hlin.1] at hdu; rw [hlin.2] at hdv
    have ht_lim : Tendsto (fun t : ℝ =>
        -2 * (v (γ t) / t) * (2 * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (2 * fderiv ℝ v (γ t) (0, 1)))
        (𝓝[>] 0) (𝓝 (-2 * b2 * (2 * a2) + a2 * (2 * b2))) := by
      refine Tendsto.add ?_ ?_
      · exact (tendsto_const_nhds.mul hdv).mul (tendsto_const_nhds.mul huy)
      · exact hdu.mul (tendsto_const_nhds.mul hvy)
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        -2 * (v (γ t) / t) * (2 * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (2 * fderiv ℝ v (γ t) (0, 1)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      have hpU : γ t ∈ U := hball (by
        simp [γ, mem_ball, abs_of_pos ht.1, ht.2])
      have hG := hG_eq (γ t) hpU
      have ht_ne : t ≠ 0 := ne_of_gt ht.1
      dsimp [γ] at hG ⊢
      have hmul : -2 * (v (0, t) / t) * (2 * fderiv ℝ u (0, t) (0, 1)) +
          (u (0, t) / t) * (2 * fderiv ℝ v (0, t) (0, 1)) =
          (-2 * v (0, t) * (0 * fderiv ℝ u (0, t) (1, 0) + (2 * t + 0 ^ 2) * fderiv ℝ u (0, t) (0, 1)) +
            u (0, t) * (0 * fderiv ℝ v (0, t) (1, 0) + (2 * t + 0 ^ 2) * fderiv ℝ v (0, t) (0, 1))) /
            t ^ 2 := by
        field_simp [ht_ne]
        ring
      rw [hmul, hG, zero_div]
    have heq0 := tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    linarith
  have ha2b1 : a2 * b1 = 0 := by
    let γ : ℝ → ℝ × ℝ := fun t => (t, t)
    have hγ0 : γ 0 = (0, 0) := rfl
    have hγd : HasDerivAt γ (1, 1) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_id 0)
    have hγc : ContinuousAt γ 0 := (continuous_id.prodMk continuous_id).continuousAt
    obtain ⟨hdu, hdv⟩ := hcurve_div hγ0 hγd
    obtain ⟨hux, hvx⟩ := hfderiv_lim (γ := γ) (1, 0) hγ0 hγc
    obtain ⟨huy, hvy⟩ := hfderiv_lim (γ := γ) (0, 1) hγ0 hγc
    have h11 : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by ext <;> simp
    have hdu_val : fderiv ℝ u (0, 0) (1, 1) = a1 + a2 := by
      rw [h11, map_add]
    have hdv_val : fderiv ℝ v (0, 0) (1, 1) = b1 + b2 := by
      rw [h11, map_add]
    rw [hdu_val] at hdu; rw [hdv_val] at hdv
    have ht_lim : Tendsto (fun t : ℝ =>
        -2 * (v (γ t) / t) * (fderiv ℝ u (γ t) (1, 0) + (2 + t) * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (fderiv ℝ v (γ t) (1, 0) + (2 + t) * fderiv ℝ v (γ t) (0, 1)))
        (𝓝[>] 0) (𝓝 (-2 * (b1 + b2) * (a1 + (2 + 0) * a2) + (a1 + a2) * (b1 + (2 + 0) * b2))) := by
      refine Tendsto.add ?_ ?_
      · refine (tendsto_const_nhds.mul hdv).mul ?_
        exact hux.add ((tendsto_const_nhds.add (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul huy)
      · exact hdu.mul (hvx.add ((tendsto_const_nhds.add (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul hvy))
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        -2 * (v (γ t) / t) * (fderiv ℝ u (γ t) (1, 0) + (2 + t) * fderiv ℝ u (γ t) (0, 1)) +
        (u (γ t) / t) * (fderiv ℝ v (γ t) (1, 0) + (2 + t) * fderiv ℝ v (γ t) (0, 1)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      have hpU : γ t ∈ U := hball (by
        simp [γ, mem_ball, Prod.dist_eq, abs_of_pos ht.1, ht.2])
      have hG := hG_eq (γ t) hpU
      have ht_ne : t ≠ 0 := ne_of_gt ht.1
      dsimp [γ] at hG ⊢
      have hmul : -2 * (v (t, t) / t) * (fderiv ℝ u (t, t) (1, 0) + (2 + t) * fderiv ℝ u (t, t) (0, 1)) +
          (u (t, t) / t) * (fderiv ℝ v (t, t) (1, 0) + (2 + t) * fderiv ℝ v (t, t) (0, 1)) =
          (-2 * v (t, t) * (t * fderiv ℝ u (t, t) (1, 0) + (2 * t + t ^ 2) * fderiv ℝ u (t, t) (0, 1)) +
            u (t, t) * (t * fderiv ℝ v (t, t) (1, 0) + (2 * t + t ^ 2) * fderiv ℝ v (t, t) (0, 1))) /
            t ^ 2 := by
        field_simp [ht_ne]
      rw [hmul, hG, zero_div]
    have heq0 := tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    linarith
  have ha1b2 : a1 * b2 ≠ 0 := by
    intro h0
    apply hdet_uv
    rw [h0, ha2b1, sub_zero]
  have ha1_ne : a1 ≠ 0 := left_ne_zero_of_mul ha1b2
  have hb2_ne : b2 ≠ 0 := right_ne_zero_of_mul ha1b2
  have hb1_zero : b1 = 0 := (mul_eq_zero.mp ha1b1).resolve_left ha1_ne
  have ha2_zero : a2 = 0 := (mul_eq_zero.mp ha2b2).resolve_right hb2_ne
  let γ₁ : ℝ → ℝ × ℝ := fun t => (t, 0)
  have hγ₁0 : γ₁ 0 = (0, 0) := rfl
  have hγ₁d : HasDerivAt γ₁ (1, 0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have hγ₁c : ContinuousAt γ₁ 0 := (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨hdu₁, _⟩ := hcurve_div hγ₁0 hγ₁d
  obtain ⟨hux₁, _⟩ := hfderiv_lim (γ := γ₁) (1, 0) hγ₁0 hγ₁c
  obtain ⟨huy₁, hvy₁⟩ := hfderiv_lim (γ := γ₁) (0, 1) hγ₁0 hγ₁c
  have hdu_val1 : fderiv ℝ u (0, 0) (1, 0) = a1 := rfl
  rw [hdu_val1] at hdu₁
  let vx₁ : ℝ → ℝ := fun t => fderiv ℝ v (t, 0) (1, 0)
  have hvx_cd : ContDiffAt ℝ ∞ vx₁ 0 := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ v) (0, 0) :=
      hv0.fderiv_right ENat.coe_top_add_one.le
    have hpair : ContDiffAt ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcomp : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ v (t, 0)) 0 :=
      ContDiffAt.comp (g := fderiv ℝ v) (f := fun t : ℝ => (t, (0 : ℝ))) 0 hfd hpair
    exact hcomp.clm_apply (contDiffAt_const (c := (1, 0)))
  have hvx_diff : DifferentiableAt ℝ vx₁ 0 := hvx_cd.differentiableAt (by simp)
  have hvx_lim : Tendsto (fun t => vx₁ t / t) (𝓝[>] 0) (𝓝 (deriv vx₁ 0)) := by
    have h0 : vx₁ 0 = 0 := hb1_zero
    simpa [h0, smul_eq_mul, inv_mul_eq_div] using hvx_diff.hasDerivAt.tendsto_slope_zero_right
  have hv_sq_lim : Tendsto (fun t => v (t, 0) / t ^ 2) (𝓝[>] 0) (𝓝 (deriv vx₁ 0 / 2)) := by
    refine tendsto_div_sq_of_deriv_div (half_pos hδ_pos) hv_zero ?_ ?_ hvx_lim
    · intro t ht
      have hpU : (t, 0) ∈ U := hball (by
        simp [mem_ball, Prod.dist_eq, abs_of_nonneg ht.1, lt_of_le_of_lt ht.2 (half_lt_self hδ_pos), hδ_pos])
      have hvt : DifferentiableAt ℝ v (t, 0) :=
        (contDiffAt_snd.comp (t, 0) (hΦU.contDiffAt (hU.mem_nhds hpU))).differentiableAt (by simp)
      have hpath_c : ContinuousAt (fun x : ℝ => (x, (0 : ℝ))) t :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (g := v) (f := fun x : ℝ => (x, (0 : ℝ))) hvt.continuousAt hpath_c
    · intro t ht
      have hpU : (t, 0) ∈ U := hball (by
        simp [mem_ball, Prod.dist_eq, abs_of_pos ht.1, lt_trans ht.2 (half_lt_self hδ_pos), hδ_pos])
      have hvt : DifferentiableAt ℝ v (t, 0) :=
        (contDiffAt_snd.comp (t, 0) (hΦU.contDiffAt (hU.mem_nhds hpU))).differentiableAt (by simp)
      have hpath : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      exact (HasFDerivAt.comp_hasDerivAt (l := v) (f := fun x : ℝ => (x, (0 : ℝ)))
        t hvt.hasFDerivAt hpath : HasDerivAt (fun x => v (x, 0)) (vx₁ t) t)
  have ht3_lim : Tendsto (fun t : ℝ =>
      -2 * (v (t, 0) / t ^ 2) * (fderiv ℝ u (t, 0) (1, 0) + t * fderiv ℝ u (t, 0) (0, 1)) +
      (u (t, 0) / t) * (vx₁ t / t + fderiv ℝ v (t, 0) (0, 1)))
      (𝓝[>] 0) (𝓝 (-2 * (deriv vx₁ 0 / 2) * (a1 + 0 * a2) + a1 * (deriv vx₁ 0 + b2))) := by
    refine Tendsto.add ?_ ?_
    · refine (tendsto_const_nhds.mul hv_sq_lim).mul ?_
      exact hux₁.add ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul huy₁)
    · exact hdu₁.mul (hvx_lim.add hvy₁)
  have hzero3 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -2 * (v (t, 0) / t ^ 2) * (fderiv ℝ u (t, 0) (1, 0) + t * fderiv ℝ u (t, 0) (0, 1)) +
      (u (t, 0) / t) * (vx₁ t / t + fderiv ℝ v (t, 0) (0, 1)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have hpU : (t, 0) ∈ U := hball (by
      simp [mem_ball, abs_of_pos ht.1, ht.2])
    have hG := hG_eq (t, 0) hpU
    have ht_ne : t ≠ 0 := ne_of_gt ht.1
    have hmul : -2 * (v (t, 0) / t ^ 2) * (fderiv ℝ u (t, 0) (1, 0) + t * fderiv ℝ u (t, 0) (0, 1)) +
        (u (t, 0) / t) * (vx₁ t / t + fderiv ℝ v (t, 0) (0, 1)) =
        (-2 * v (t, 0) * (t * fderiv ℝ u (t, 0) (1, 0) + (2 * 0 + t ^ 2) * fderiv ℝ u (t, 0) (0, 1)) +
          u (t, 0) * (t * fderiv ℝ v (t, 0) (1, 0) + (2 * 0 + t ^ 2) * fderiv ℝ v (t, 0) (0, 1))) /
          t ^ 3 := by
      dsimp [vx₁]
      field_simp [ht_ne]
      ring
    rw [hmul, hG, zero_div]
  have heq3 := tendsto_nhds_unique ht3_lim (tendsto_const_nhds.congr' (hzero3.mono fun _ h => h.symm))
  have hfin : a1 * b2 = 0 := by linarith
  exact ha1b2 hfin

end OMA.P_mo_87050

open OMA.P_mo_87050

theorem OMA.solution : type_of% @OMA.S_mo_87050.main := mo_87050_disproof
