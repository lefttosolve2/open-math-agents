import OMAStatements.S_mo_73015

/-!
# Proof of quadratic Taylor remainder bound for expectations

For a smooth function `g : ℝ → ℝ` and a random variable `X` with finite third moment (`MemLp X 3 μ`)
and mean `m = ∫ z, X z ∂μ`, we prove the pointwise integral Taylor remainder identity
`g x - quadraticTaylor g m x = ∫ t in m..x, iteratedDeriv 3 g t * (x - t) ^ 2 / 2`,
deduce the pointwise bound `|g (X ω) - quadraticTaylor g m (X ω)| ≤ (M / 6) * |X ω - m| ^ 3`
almost everywhere, verify integrability of `g ∘ X` and `quadraticTaylor g m ∘ X`, and integrate.
-/

namespace OMA.S_mo_73015_proof

open MeasureTheory
open OMA.S_mo_73015

private lemma sub_diffAt (x t : ℝ) : DifferentiableAt ℝ (fun s : ℝ => x - s) t :=
  (differentiableAt_const x).sub differentiableAt_id

private lemma sub_deriv (x t : ℝ) : deriv (fun s : ℝ => x - s) t = -1 := by
  rw [show (fun s : ℝ => x - s) = (fun _ => x) - id by rfl]
  rw [deriv_sub (differentiableAt_const x) differentiableAt_id,
    deriv_const, deriv_id, zero_sub]

private lemma taylor_rem_eq (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x : ℝ) :
    g x - quadraticTaylor g m x =
      ∫ t in m..x, iteratedDeriv 3 g t * (x - t) ^ 2 / 2 := by
  have hg4 : ContDiff ℝ (4 : ℕ) g := hg.of_le le_top
  have hd0 : ∀ t : ℝ, DifferentiableAt ℝ g t := hg4.differentiable (by norm_cast)
  have hd1 : ∀ t : ℝ, DifferentiableAt ℝ (deriv g) t := by
    rw [← iteratedDeriv_one]
    exact hg4.differentiable_iteratedDeriv 1 (by norm_cast)
  have hd2 : ∀ t : ℝ, DifferentiableAt ℝ (iteratedDeriv 2 g) t :=
    hg4.differentiable_iteratedDeriv 2 (by norm_cast)
  let F : ℝ → ℝ := fun t =>
    g t + deriv g t * (x - t) + iteratedDeriv 2 g t * (1 / 2 : ℝ) * ((x - t) * (x - t))
  have hF : ∀ t ∈ Set.uIcc m x,
      HasDerivAt F (iteratedDeriv 3 g t * (x - t) ^ 2 / 2) t := by
    intro t _
    have hs := sub_diffAt x t
    have hsq : DifferentiableAt ℝ (fun s : ℝ => (x - s) * (x - s)) t := hs.mul hs
    have ht1 : DifferentiableAt ℝ (fun s : ℝ => deriv g s * (x - s)) t := (hd1 t).mul hs
    have ht2a : DifferentiableAt ℝ (fun s : ℝ => iteratedDeriv 2 g s * (1 / 2 : ℝ)) t :=
      (hd2 t).mul (differentiableAt_const (1 / 2 : ℝ))
    have ht2 : DifferentiableAt ℝ
        (fun s : ℝ => iteratedDeriv 2 g s * (1 / 2 : ℝ) * ((x - s) * (x - s))) t :=
      ht2a.mul hsq
    have hFd : DifferentiableAt ℝ F t := ((hd0 t).add ht1).add ht2
    have hderiv : deriv F t = iteratedDeriv 3 g t * (x - t) ^ 2 / 2 := by
      change deriv ((g + fun s => deriv g s * (x - s)) +
        fun s => iteratedDeriv 2 g s * (1 / 2 : ℝ) * ((x - s) * (x - s))) t = _
      rw [deriv_add ((hd0 t).add ht1) ht2, deriv_add (hd0 t) ht1]
      rw [show (fun s => deriv g s * (x - s)) = deriv g * (fun s => x - s) from rfl]
      rw [deriv_mul (hd1 t) hs]
      rw [show (fun s => iteratedDeriv 2 g s * (1 / 2 : ℝ) * ((x - s) * (x - s))) =
        (fun s => iteratedDeriv 2 g s * (1 / 2 : ℝ)) * (fun s => (x - s) * (x - s)) from rfl]
      rw [deriv_mul ht2a hsq]
      rw [show (fun s => iteratedDeriv 2 g s * (1 / 2 : ℝ)) =
        iteratedDeriv 2 g * (fun _ => (1 / 2 : ℝ)) from rfl]
      rw [deriv_mul (hd2 t) (differentiableAt_const (1 / 2 : ℝ)), deriv_const]
      rw [show (fun s : ℝ => (x - s) * (x - s)) =
        (fun s : ℝ => x - s) * (fun s : ℝ => x - s) from rfl]
      rw [deriv_mul hs hs, sub_deriv x t]
      have hd_d1 : deriv (deriv g) t = iteratedDeriv 2 g t := by
        rw [show deriv g = iteratedDeriv 1 g from iteratedDeriv_one.symm, ← iteratedDeriv_succ]
      have hd_d2 : deriv (iteratedDeriv 2 g) t = iteratedDeriv 3 g t := by
        rw [← iteratedDeriv_succ]
      rw [hd_d1, hd_d2]
      ring
    have h := hFd.hasDerivAt
    rwa [hderiv] at h
  have hint : IntervalIntegrable (fun t => iteratedDeriv 3 g t * (x - t) ^ 2 / 2) volume m x := by
    have hc3 : Continuous (iteratedDeriv 3 g) :=
      (hg4.differentiable_iteratedDeriv 3 (by norm_cast)).continuous
    exact ((hc3.mul ((continuous_const.sub continuous_id).pow 2)).div_const 2).intervalIntegrable m x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hftc]
  dsimp [F, quadraticTaylor]
  ring

private lemma taylor_rem_bound (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  rw [taylor_rem_eq g hg m x]
  have hg4 : ContDiff ℝ (4 : ℕ) g := hg.of_le le_top
  have hC : Continuous (fun t => iteratedDeriv 3 g t * (x - t) ^ 2 / 2) :=
    ((hg4.differentiable_iteratedDeriv 3 (by norm_cast)).continuous.mul
      ((continuous_const.sub continuous_id).pow 2)).div_const 2
  have hC_rhs : Continuous (fun t => M * (x - t) ^ 2 / 2) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const 2
  have h_eval : ∀ a b : ℝ,
      ∫ t in a..b, M * (x - t) ^ 2 / 2 = M / 6 * ((x - a) ^ 3 - (x - b) ^ 3) := by
    intro a b
    let G : ℝ → ℝ := fun s => -M * (1 / 6 : ℝ) * ((x - s) * ((x - s) * (x - s)))
    have hprim : ∀ t ∈ Set.uIcc a b,
        HasDerivAt G (M * (x - t) ^ 2 / 2) t := by
      intro t _
      have hs := sub_diffAt x t
      have hsq : DifferentiableAt ℝ (fun s : ℝ => (x - s) * (x - s)) t := hs.mul hs
      have hcube : DifferentiableAt ℝ (fun s : ℝ => (x - s) * ((x - s) * (x - s))) t := hs.mul hsq
      have hc : DifferentiableAt ℝ (fun _ : ℝ => -M * (1 / 6 : ℝ)) t := differentiableAt_const _
      have hGd : DifferentiableAt ℝ G t := hc.mul hcube
      have hderiv : deriv G t = M * (x - t) ^ 2 / 2 := by
        dsimp [G]
        rw [show (fun s => -M * (1 / 6 : ℝ) * ((x - s) * ((x - s) * (x - s)))) =
          (fun _ : ℝ => -M * (1 / 6 : ℝ)) * (fun s : ℝ => (x - s) * ((x - s) * (x - s))) from rfl]
        rw [deriv_mul hc hcube, deriv_const]
        rw [show (fun s : ℝ => (x - s) * ((x - s) * (x - s))) =
          (fun s : ℝ => x - s) * (fun s : ℝ => (x - s) * (x - s)) from rfl]
        rw [deriv_mul hs hsq]
        rw [show (fun s : ℝ => (x - s) * (x - s)) =
          (fun s : ℝ => x - s) * (fun s : ℝ => x - s) from rfl]
        rw [deriv_mul hs hs, sub_deriv x t]
        ring
      have h := hGd.hasDerivAt
      rwa [hderiv] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hC_rhs.intervalIntegrable a b)]
    dsimp [G]
    ring
  have hpt : ∀ t ∈ Set.uIcc m x,
      |iteratedDeriv 3 g t * (x - t) ^ 2 / 2| ≤ M * (x - t) ^ 2 / 2 := by
    intro t ht
    have hsq : 0 ≤ (x - t) ^ 2 / 2 := by positivity
    rw [mul_div_assoc, abs_mul, abs_of_nonneg hsq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM t ht) (sq_nonneg _)) (by norm_num)
  rcases le_total m x with hmx | hxm
  · rw [← Real.norm_eq_abs]
    calc
      ‖∫ t in m..x, iteratedDeriv 3 g t * (x - t) ^ 2 / 2‖
        ≤ ∫ t in m..x, ‖iteratedDeriv 3 g t * (x - t) ^ 2 / 2‖ :=
          intervalIntegral.norm_integral_le_integral_norm hmx
      _ = ∫ t in m..x, |iteratedDeriv 3 g t * (x - t) ^ 2 / 2| := by
          simp only [Real.norm_eq_abs]
      _ ≤ ∫ t in m..x, M * (x - t) ^ 2 / 2 :=
          intervalIntegral.integral_mono_on hmx (hC.abs.intervalIntegrable m x)
            (hC_rhs.intervalIntegrable m x) (fun t ht => hpt t (Set.uIcc_of_le hmx ▸ ht))
      _ = M / 6 * (x - m) ^ 3 := by
          rw [h_eval m x]
          ring
      _ = M / 6 * |x - m| ^ 3 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
  · rw [intervalIntegral.integral_symm, abs_neg, ← Real.norm_eq_abs]
    calc
      ‖∫ t in x..m, iteratedDeriv 3 g t * (x - t) ^ 2 / 2‖
        ≤ ∫ t in x..m, ‖iteratedDeriv 3 g t * (x - t) ^ 2 / 2‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxm
      _ = ∫ t in x..m, |iteratedDeriv 3 g t * (x - t) ^ 2 / 2| := by
          simp only [Real.norm_eq_abs]
      _ ≤ ∫ t in x..m, M * (x - t) ^ 2 / 2 :=
          intervalIntegral.integral_mono_on hxm (hC.abs.intervalIntegrable x m)
            (hC_rhs.intervalIntegrable x m) (fun t ht => hpt t (Set.uIcc_of_ge hxm ▸ ht))
      _ = M / 6 * (m - x) ^ 3 := by
          rw [h_eval x m]
          ring
      _ = M / 6 * |x - m| ^ 3 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxm)]

end OMA.S_mo_73015_proof

open MeasureTheory OMA.S_mo_73015 OMA.S_mo_73015_proof in
theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM m
  have hM_nonneg : 0 ≤ M := by
    rcases hM.exists with ⟨ω₀, hω₀⟩
    exact (abs_nonneg _).trans (hω₀ m Set.left_mem_uIcc)
  have hY : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hY1 : Integrable (fun ω => X ω - m) μ :=
    memLp_one_iff_integrable.mp (hY.mono_exponent (by norm_num))
  have hY2 : Integrable (fun ω => (X ω - m) ^ 2) μ :=
    (hY.mono_exponent (by norm_num)).integrable_sq
  have hY3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have hnorm := hY.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using hnorm
  have hQ_int : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    unfold quadraticTaylor
    exact ((integrable_const (g m)).add (hY1.const_mul (deriv g m))).add
      (hY2.const_mul (iteratedDeriv 2 g m / 2))
  have hgX_meas : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hae_rem : ∀ᵐ ω ∂μ,
      |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 :=
    hM.mono fun ω hω => taylor_rem_bound g hg m (X ω) M hω
  have hgX_int : Integrable (fun ω => g (X ω)) μ := by
    refine Integrable.mono' (hQ_int.norm.add (hY3.const_mul (M / 6))) hgX_meas ?_
    filter_upwards [hae_rem] with ω hω
    calc
      ‖g (X ω)‖ = |quadraticTaylor g m (X ω) + (g (X ω) - quadraticTaylor g m (X ω))| := by
        rw [Real.norm_eq_abs, add_sub_cancel]
      _ ≤ |quadraticTaylor g m (X ω)| + |g (X ω) - quadraticTaylor g m (X ω)| := abs_add_le _ _
      _ ≤ ‖quadraticTaylor g m (X ω)‖ + M / 6 * |X ω - m| ^ 3 := by
        rw [Real.norm_eq_abs]
        linarith
  rw [← integral_sub hgX_int hQ_int, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, g (X ω) - quadraticTaylor g m (X ω) ∂μ‖
      ≤ ∫ ω, ‖g (X ω) - quadraticTaylor g m (X ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ :=
        integral_mono_ae (hgX_int.sub hQ_int).norm (hY3.const_mul (M / 6)) hae_rem
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ :=
        integral_const_mul _ _
