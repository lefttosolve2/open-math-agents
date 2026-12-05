import OMAStatements.S_mo_443835

/-!
# Proof of mo-443835 (Weak maximum principle for weighted Laplacian with weight |x|^2)

We use the fundamental solution barrier `phi n x = (weight x) ^ (-(n : ℝ) / 2)` and the
strictly subharmonic perturbation `weight x = ∑ i, x i ^ 2`. On `ℝ^n \ {0}`:
- `div (weight * ∇(phi n)) = 0` identically;
- `div (weight * ∇(weight)) = (2 * n + 4) * weight > 0`.

For `v x = u x - ε * phi n x + δ * weight x` (`ε, δ > 0`), `v → -∞` as `x → 0`, so `v`
must attain its maximum on `closure Ω \ ball 0 r` (for sufficiently small `r > 0`) either
on `frontier Ω` or on `sphere 0 r`, since any interior maximum in `Ω \ closedBall 0 r`
forces `deriv (coordLine (flux v i) x₀ i) (x₀ i) ≤ 0` for each `i`, contradicting
`0 < ∑ i, deriv (coordLine (flux v i) x₀ i) (x₀ i)`. Sending `ε → 0⁺` then `δ → 0⁺`
yields `u x ≤ 0` on `Ω \ {0}`, and continuity gives `u 0 ≤ 0` if `0 ∈ Ω`.
-/

namespace OMA.P_mo_443835

open OMA.S_mo_443835 Topology Filter

private theorem weight_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ weight x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private theorem weight_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  exact lt_of_lt_of_le (sq_pos_iff.mpr hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private theorem weight_le_nat_mul_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    weight x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
  calc
    weight x = ∑ i : Fin n, (x i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hle : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) hle 2
    _ = (n : ℝ) * ‖x‖ ^ 2 := by simp

private theorem coordLine_update {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    coordLine f (Function.update x i t) i = coordLine f x i := by
  ext s
  dsimp [coordLine]
  rw [Function.update_idem]

private theorem continuous_update_coord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (Function.update x i) := by
  refine continuous_pi (fun j => ?_)
  by_cases hj : j = i
  · subst hj
    convert (continuous_id : Continuous (fun a : ℝ => a)) using 1
    ext a
    simp
  · convert (continuous_const : Continuous (fun _ : ℝ => x j)) using 1
    ext a
    simp [Function.update_of_ne hj]

private theorem coordLine_weight_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    coordLine weight x i t = t ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
  dsimp [coordLine, weight]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

private theorem hasDerivAt_coordLine_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordLine weight x i) (2 * t) t := by
  have heq : coordLine weight x i = fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    funext (coordLine_weight_eq x i)
  rw [heq]
  simpa using (hasDerivAt_pow 2 t).add_const (∑ j ∈ Finset.univ.erase i, x j ^ 2)

private theorem deriv_coordLine_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (coordLine weight x i) t = 2 * t :=
  (hasDerivAt_coordLine_weight x i t).deriv

private theorem continuous_coordLine_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (coordLine weight x i) := by
  have heq : coordLine weight x i = fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    funext (coordLine_weight_eq x i)
  rw [heq]
  exact (continuous_pow 2).add continuous_const

private theorem hasDerivAt_coordLine_flux_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (coordLine (flux weight i) x i) (4 * x i ^ 2 + 2 * weight x) (x i) := by
  have heq : coordLine (flux weight i) x i = fun t => coordLine weight x i t * (2 * t) := by
    ext t
    dsimp [coordLine, flux]
    rw [coordLine_update, Function.update_self, deriv_coordLine_weight]
  rw [heq]
  have hw := hasDerivAt_coordLine_weight x i (x i)
  have ht : HasDerivAt (fun t : ℝ => 2 * t) 2 (x i) := by
    simpa using (hasDerivAt_id' (x i)).const_mul 2
  have hval : coordLine weight x i (x i) = weight x := by
    simp [coordLine]
  have hderiv : 2 * x i * (2 * x i) + coordLine weight x i (x i) * 2 = 4 * x i ^ 2 + 2 * weight x := by
    rw [hval]
    ring
  rw [← hderiv]
  exact hw.mul ht

private theorem flux_weight_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, deriv (coordLine (flux weight i) x i) (x i)) =
      (2 * (n : ℝ) + 4) * weight x := by
  have hterm : ∀ i : Fin n,
      deriv (coordLine (flux weight i) x i) (x i) = 4 * x i ^ 2 + 2 * weight x := fun i =>
    (hasDerivAt_coordLine_flux_weight x i).deriv
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold weight
  ring

private noncomputable def phi (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (weight x) ^ (-(n : ℝ) / 2)

private theorem continuousOn_phi {n : ℕ} :
    ContinuousOn (phi n) {x : Fin n → ℝ | x ≠ 0} := by
  intro x hx
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hw_cont : Continuous (weight : (Fin n → ℝ) → ℝ) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  exact (hw_cont.continuousAt.rpow continuousAt_const (Or.inl hw_pos.ne')).continuousWithinAt

private theorem hasDerivAt_coordLine_phi_of_pos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (ht : 0 < coordLine weight x i t) :
    HasDerivAt (coordLine (phi n) x i)
      ((-(n : ℝ) / 2) * coordLine weight x i t ^ (-(n : ℝ) / 2 - 1) * (2 * t)) t := by
  change HasDerivAt (fun s => coordLine weight x i s ^ (-(n : ℝ) / 2)) _ t
  convert (hasDerivAt_coordLine_weight x i t).rpow_const (Or.inl ht.ne') using 1
  ring

private theorem hasDerivAt_coordLine_flux_phi {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine (flux (phi n) i) x i)
      (-(n : ℝ) * weight x ^ (-(n : ℝ) / 2) +
        (n : ℝ) ^ 2 * weight x ^ (-(n : ℝ) / 2 - 1) * x i ^ 2) (x i) := by
  set α : ℝ := -(n : ℝ) / 2
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hcont : ContinuousAt (coordLine weight x i) (x i) :=
    (continuous_coordLine_weight x i).continuousAt
  have hval0 : coordLine weight x i (x i) = weight x := by simp [coordLine]
  have hev_pos : ∀ᶠ t in 𝓝 (x i), 0 < coordLine weight x i t :=
    hcont.eventually (Ioi_mem_nhds (by simpa [hval0] using hw_pos))
  let model : ℝ → ℝ := fun t => (-(n : ℝ)) * (coordLine weight x i t) ^ α * t
  have hev_eq : coordLine (flux (phi n) i) x i =ᶠ[𝓝 (x i)] model := by
    filter_upwards [hev_pos] with t ht
    dsimp [coordLine, flux, model]
    rw [Function.update_self, coordLine_update]
    have hd : deriv (coordLine (phi n) x i) t =
        α * coordLine weight x i t ^ (α - 1) * (2 * t) :=
      (hasDerivAt_coordLine_phi_of_pos x i t ht).deriv
    have hwt_eq : weight (Function.update x i t) = coordLine weight x i t := rfl
    rw [hwt_eq, hd]
    have hpow : coordLine weight x i t * coordLine weight x i t ^ (α - 1) =
        coordLine weight x i t ^ α := by
      calc
        coordLine weight x i t * coordLine weight x i t ^ (α - 1)
            = coordLine weight x i t ^ (1 : ℝ) * coordLine weight x i t ^ (α - 1) := by
                rw [Real.rpow_one]
        _ = coordLine weight x i t ^ (1 + (α - 1)) :=
                (Real.rpow_add ht 1 (α - 1)).symm
        _ = coordLine weight x i t ^ α := by rw [show (1 : ℝ) + (α - 1) = α by ring]
    calc
      coordLine weight x i t * (α * coordLine weight x i t ^ (α - 1) * (2 * t))
          = (2 * α) * (coordLine weight x i t * coordLine weight x i t ^ (α - 1)) * t := by ring
      _ = (2 * α) * coordLine weight x i t ^ α * t := by rw [hpow]
      _ = (-(n : ℝ)) * coordLine weight x i t ^ α * t := by
            dsimp [α]
            ring
  have hpow_deriv : HasDerivAt (fun t => coordLine weight x i t ^ α)
      (α * weight x ^ (α - 1) * (2 * x i)) (x i) := by
    convert (hasDerivAt_coordLine_weight x i (x i)).rpow_const
      (Or.inl (by simpa [hval0] using hw_pos.ne')) using 1
    · rw [hval0]
      ring
  have hmodel_deriv : HasDerivAt model
      (-(n : ℝ) * weight x ^ α + (n : ℝ) ^ 2 * weight x ^ (α - 1) * x i ^ 2) (x i) := by
    have hprod := (hpow_deriv.const_mul (-(n : ℝ))).mul (hasDerivAt_id' (x i))
    rw [hval0] at hprod
    have hderiv : -(n : ℝ) * (α * weight x ^ (α - 1) * (2 * x i)) * x i + -(n : ℝ) * weight x ^ α * 1 =
        -(n : ℝ) * weight x ^ α + (n : ℝ) ^ 2 * weight x ^ (α - 1) * x i ^ 2 := by
      dsimp [α]
      ring
    rw [← hderiv]
    exact hprod
  exact hmodel_deriv.congr_of_eventuallyEq hev_eq

private theorem flux_phi_sum {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (∑ i : Fin n, deriv (coordLine (flux (phi n) i) x i) (x i)) = 0 := by
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hterm : ∀ i : Fin n,
      deriv (coordLine (flux (phi n) i) x i) (x i) =
        -(n : ℝ) * weight x ^ (-(n : ℝ) / 2) +
          (n : ℝ) ^ 2 * weight x ^ (-(n : ℝ) / 2 - 1) * x i ^ 2 := fun i =>
    (hasDerivAt_coordLine_flux_phi hx i).deriv
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hpow : weight x ^ (-(n : ℝ) / 2 - 1) * weight x = weight x ^ (-(n : ℝ) / 2) := by
    calc
      weight x ^ (-(n : ℝ) / 2 - 1) * weight x
          = weight x ^ (-(n : ℝ) / 2 - 1) * weight x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = weight x ^ (-(n : ℝ) / 2 - 1 + 1) := (Real.rpow_add hw_pos _ _).symm
      _ = weight x ^ (-(n : ℝ) / 2) := by rw [show -(n : ℝ) / 2 - 1 + 1 = -(n : ℝ) / 2 by ring]
  have hsum_w : (∑ i : Fin n, x i ^ 2) = weight x := rfl
  have hpow' : (n : ℝ) ^ 2 * weight x ^ (-(n : ℝ) / 2 - 1) * weight x =
      (n : ℝ) ^ 2 * weight x ^ (-(n : ℝ) / 2) := by
    rw [mul_assoc, hpow]
  rw [hsum_w, hpow']
  ring

private theorem flux_lincomb_eventuallyEq
    {n : ℕ} {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_nz : ∀ y ∈ U, y ≠ 0)
    {u : (Fin n → ℝ) → ℝ}
    (hu_diff : ∀ y ∈ U, ∀ i, DifferentiableAt ℝ (coordLine u y i) (y i))
    (ε δ : ℝ) {z : Fin n → ℝ} (hz : z ∈ U) (i : Fin n) :
    coordLine (flux (fun y => u y - ε * phi n y + δ * weight y) i) z i =ᶠ[𝓝 (z i)]
      fun t => coordLine (flux u i) z i t - ε * coordLine (flux (phi n) i) z i t +
        δ * coordLine (flux weight i) z i t := by
  let v : (Fin n → ℝ) → ℝ := fun y => u y - ε * phi n y + δ * weight y
  have hev_U : ∀ᶠ t in 𝓝 (z i), Function.update z i t ∈ U :=
    (continuous_update_coord z i).continuousAt.eventually (hU_open.mem_nhds (by simpa using hz))
  filter_upwards [hev_U] with t htU
  have hzt_nz : Function.update z i t ≠ 0 := hU_nz _ htU
  have hzt_wpos : 0 < weight (Function.update z i t) := weight_pos_of_ne_zero hzt_nz
  have hu_zt : DifferentiableAt ℝ (coordLine u z i) t := by
    simpa [Function.update_self, coordLine_update] using hu_diff _ htU i
  have hphi_zt : DifferentiableAt ℝ (coordLine (phi n) z i) t :=
    (hasDerivAt_coordLine_phi_of_pos z i t (by simpa [coordLine] using hzt_wpos)).differentiableAt
  have hw_zt : DifferentiableAt ℝ (coordLine weight z i) t :=
    (hasDerivAt_coordLine_weight z i t).differentiableAt
  dsimp [coordLine, flux, v]
  simp only [Function.update_self, coordLine_update]
  have hd_v : deriv (fun s => coordLine u z i s - ε * coordLine (phi n) z i s +
      δ * coordLine weight z i s) t =
      deriv (coordLine u z i) t - ε * deriv (coordLine (phi n) z i) t +
        δ * deriv (coordLine weight z i) t :=
    ((hu_zt.hasDerivAt.sub (hphi_zt.hasDerivAt.const_mul ε)).add
      (hw_zt.hasDerivAt.const_mul δ)).deriv
  change weight (Function.update z i t) *
      deriv (fun s => coordLine u z i s - ε * coordLine (phi n) z i s +
        δ * coordLine weight z i s) t = _
  rw [hd_v]
  ring

private theorem deriv_coordLine_flux_nonpos_of_localMax
    {n : ℕ} {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_nz : ∀ y ∈ U, y ≠ 0)
    {v : (Fin n → ℝ) → ℝ}
    (hv_diff : ∀ y ∈ U, ∀ i, DifferentiableAt ℝ (coordLine v y i) (y i) ∧
      DifferentiableAt ℝ (coordLine (flux v i) y i) (y i))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U)
    (hmax : ∀ y ∈ U, v y ≤ v x₀) (i : Fin n) :
    deriv (coordLine (flux v i) x₀ i) (x₀ i) ≤ 0 := by
  let g : ℝ → ℝ := coordLine v x₀ i
  let h : ℝ → ℝ := coordLine (flux v i) x₀ i
  have hh_diff0 : DifferentiableAt ℝ h (x₀ i) := (hv_diff x₀ hx₀ i).2
  have hcont_upd : ContinuousAt (Function.update x₀ i) (x₀ i) :=
    (continuous_update_coord x₀ i).continuousAt
  have hmem0 : Function.update x₀ i (x₀ i) ∈ U := by simpa using hx₀
  have hev_U : ∀ᶠ t in 𝓝 (x₀ i), Function.update x₀ i t ∈ U :=
    hcont_upd.eventually (hU_open.mem_nhds hmem0)
  rw [Metric.eventually_nhds_iff] at hev_U
  obtain ⟨η, hη_pos, hη_sub⟩ := hev_U
  have hg_localMax : IsLocalMax g (x₀ i) := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (x₀ i) hη_pos] with t ht
    simpa [g, coordLine] using hmax (Function.update x₀ i t) (hη_sub ht)
  have hg_deriv0 : deriv g (x₀ i) = 0 := hg_localMax.deriv_eq_zero
  have hh0 : h (x₀ i) = 0 := by
    dsimp [h, coordLine, flux]
    rw [Function.update_self, coordLine_update]
    change weight (Function.update x₀ i (x₀ i)) * deriv g (x₀ i) = 0
    rw [hg_deriv0, mul_zero]
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (fun t => (h t - h (x₀ i)) / (t - x₀ i)) (𝓝[≠] (x₀ i))
      (𝓝 (deriv h (x₀ i))) := by
    have hs0 := hasDerivAt_iff_tendsto_slope.mp hh_diff0.hasDerivAt
    have hseq : slope h (x₀ i) = fun t => (h t - h (x₀ i)) / (t - x₀ i) := by
      ext t
      exact slope_def_field h (x₀ i) t
    rwa [hseq] at hs0
  have hev_pos : ∀ᶠ t in 𝓝[≠] (x₀ i), 0 < (h t - h (x₀ i)) / (t - x₀ i) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [nhdsWithin, eventually_inf_principal, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_pos
  let ρ : ℝ := min η δ / 2
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_η : ρ < η := by
    dsimp [ρ]
    linarith [min_le_left η δ]
  have hρ_lt_δ : ρ < δ := by
    dsimp [ρ]
    linarith [min_le_right η δ]
  have hg_diff_on : ∀ t ∈ Set.Icc (x₀ i) (x₀ i + ρ), DifferentiableAt ℝ g t := by
    intro t ht
    have ht_ball : dist t (x₀ i) < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, hρ_lt_η]
    have hyU : Function.update x₀ i t ∈ U := hη_sub ht_ball
    simpa [g, Function.update_self, coordLine_update] using (hv_diff _ hyU i).1
  have hg_cont : ContinuousOn g (Set.Icc (x₀ i) (x₀ i + ρ)) :=
    fun t ht => (hg_diff_on t ht).continuousAt.continuousWithinAt
  have hg_diff_Ioo : DifferentiableOn ℝ g (Set.Ioo (x₀ i) (x₀ i + ρ)) :=
    fun t ht => (hg_diff_on t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g (by linarith) hg_cont hg_diff_Ioo
  have hc_ball_η : dist c (x₀ i) < η := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2, hρ_lt_η]
  have hc_ball_δ : dist c (x₀ i) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2, hρ_lt_δ]
  have hc_slope_pos : 0 < (h c - h (x₀ i)) / (c - x₀ i) :=
    hδ_prop hc_ball_δ (ne_of_gt hc.1)
  rw [hh0, sub_zero] at hc_slope_pos
  have hc_h_pos : 0 < h c := by
    have hc_sub_pos : 0 < c - x₀ i := sub_pos.mpr hc.1
    exact (div_pos_iff_of_pos_right hc_sub_pos).mp hc_slope_pos
  have hcyU : Function.update x₀ i c ∈ U := hη_sub hc_ball_η
  have hcw_pos : 0 < weight (Function.update x₀ i c) := weight_pos_of_ne_zero (hU_nz _ hcyU)
  have hcg_deriv : h c = weight (Function.update x₀ i c) * deriv g c := by
    dsimp [h, g, coordLine, flux]
    rw [coordLine_update, Function.update_self]
  have hderiv_c_pos : 0 < deriv g c := by
    rw [hcg_deriv] at hc_h_pos
    exact pos_of_mul_pos_right hc_h_pos hcw_pos.le
  rw [hc_eq] at hderiv_c_pos
  have hg_gt : g (x₀ i) < g (x₀ i + ρ) := by
    have hρ' : 0 < (x₀ i + ρ) - x₀ i := by linarith
    have := (div_pos_iff_of_pos_right hρ').mp hderiv_c_pos
    linarith
  have hρ_ball : dist (x₀ i + ρ) (x₀ i) < η := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hρ_pos]
    exact hρ_lt_η
  have hle : g (x₀ i + ρ) ≤ g (x₀ i) := by
    have hyU := hη_sub hρ_ball
    simpa [g, coordLine] using hmax (Function.update x₀ i (x₀ i + ρ)) hyU
  linarith

theorem main_proof : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hopen hbdd hu_cont hu_diff hu_sub hu_bdry x hxΩ
  have hpt_bound : ∀ y ∈ Ω, y ≠ 0 → u y ≤ 0 := by
    intro y hyΩ hy_nz
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
    obtain ⟨B, hB⟩ := (hcl_compact.image_of_continuousOn hu_cont).bddAbove
    obtain ⟨R, hR⟩ := hbdd.closure.subset_closedBall (0 : Fin n → ℝ)
    have hR0 : 0 ≤ R := by
      have hy_cl : y ∈ closure Ω := subset_closure hyΩ
      have := mem_closedBall_zero_iff.mp (hR hy_cl)
      exact (norm_nonneg y).trans this
    let W : ℝ := (n : ℝ) * R ^ 2
    have hW_bound : ∀ z ∈ closure Ω, weight z ≤ W := by
      intro z hz
      have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
      calc
        weight z ≤ (n : ℝ) * ‖z‖ ^ 2 := weight_le_nat_mul_norm_sq z
        _ ≤ (n : ℝ) * R ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn 2) hn_pos.le
    have h_eps_delta : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        u y - ε * phi n y + δ * weight y ≤ δ * W := by
      intro ε hε δ hδ
      let B₀ : ℝ := max B 0
      let r : ℝ := min (‖y‖ / 2) (min (1 / Real.sqrt n) (ε / (Real.sqrt n * (B₀ + δ * W + 1))))
      have hynorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_nz
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hW0 : 0 ≤ W := mul_nonneg hn_pos.le (sq_nonneg R)
      have hB₀0 : 0 ≤ B₀ := le_max_right B 0
      have hden_pos : 0 < Real.sqrt n * (B₀ + δ * W + 1) := by positivity
      have hr_pos : 0 < r := lt_min (half_pos hynorm_pos) (lt_min (div_pos one_pos hsqrt_pos) (div_pos hε hden_pos))
      have hr_lt_y : r < ‖y‖ :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hynorm_pos)
      have hr_sqrt_le : r ≤ 1 / Real.sqrt n :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hr_eps_le : r ≤ ε / (Real.sqrt n * (B₀ + δ * W + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hnr2_le_one : (n : ℝ) * r ^ 2 ≤ 1 := by
        have h1 : Real.sqrt n * r ≤ 1 := by
          calc
            Real.sqrt n * r ≤ Real.sqrt n * (1 / Real.sqrt n) :=
                mul_le_mul_of_nonneg_left hr_sqrt_le hsqrt_pos.le
            _ = 1 := mul_one_div_cancel hsqrt_pos.ne'
        calc
          (n : ℝ) * r ^ 2 = (Real.sqrt n * r) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hn_pos.le]
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hsqrt_pos.le hr_pos.le) h1 2
          _ = 1 := one_pow 2
      let v : (Fin n → ℝ) → ℝ := fun z => u z - ε * phi n z + δ * weight z
      have hv_small : ∀ z ∈ closure Ω, z ≠ 0 → ‖z‖ ≤ r → v z ≤ 0 := by
        intro z hzcl hz_nz hz_le
        have hzw_pos : 0 < weight z := weight_pos_of_ne_zero hz_nz
        have hzw_le : weight z ≤ (n : ℝ) * r ^ 2 := by
          calc
            weight z ≤ (n : ℝ) * ‖z‖ ^ 2 := weight_le_nat_mul_norm_sq z
            _ ≤ (n : ℝ) * r ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le 2) hn_pos.le
        have halpha_le : -(n : ℝ) / 2 ≤ (-1 / 2 : ℝ) := by
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.one_le)
          linarith
        have hphi_ge : 1 / (Real.sqrt n * r) ≤ phi n z := by
          have h1 : (n * r ^ 2 : ℝ) ^ (-(n : ℝ) / 2) ≤ weight z ^ (-(n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos hzw_pos hzw_le (by linarith)
          have h2 : (n * r ^ 2 : ℝ) ^ (-1 / 2 : ℝ) ≤ (n * r ^ 2 : ℝ) ^ (-(n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (mul_pos hn_pos (sq_pos_iff.mpr hr_pos.ne')) hnr2_le_one halpha_le
          have h3 : (n * r ^ 2 : ℝ) ^ (-1 / 2 : ℝ) = 1 / (Real.sqrt n * r) := by
            rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
              ← Real.sqrt_eq_rpow, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hr_pos.le, one_div]
          exact h3 ▸ h2.trans h1
        have h_eps_phi : B₀ + δ * W + 1 ≤ ε * phi n z := by
          have hmul : B₀ + δ * W + 1 ≤ ε / (Real.sqrt n * r) := by
            rw [le_div_iff₀ (mul_pos hsqrt_pos hr_pos)]
            calc
              (B₀ + δ * W + 1) * (Real.sqrt n * r)
                  = (Real.sqrt n * (B₀ + δ * W + 1)) * r := by ring
              _ ≤ (Real.sqrt n * (B₀ + δ * W + 1)) * (ε / (Real.sqrt n * (B₀ + δ * W + 1))) :=
                  mul_le_mul_of_nonneg_left hr_eps_le hden_pos.le
              _ = ε := mul_div_cancel₀ _ hden_pos.ne'
          calc
            B₀ + δ * W + 1 ≤ ε / (Real.sqrt n * r) := hmul
            _ = ε * (1 / (Real.sqrt n * r)) := by ring
            _ ≤ ε * phi n z := mul_le_mul_of_nonneg_left hphi_ge hε.le
        have hu_le_B : u z ≤ B := hB ⟨z, hzcl, rfl⟩
        have hu_le_B0 : u z ≤ B₀ := hu_le_B.trans (le_max_left B 0)
        have hzw_W : weight z ≤ W := hW_bound z hzcl
        dsimp [v]
        linarith [mul_le_mul_of_nonneg_left hzw_W hδ.le]
      let K : Set (Fin n → ℝ) := closure Ω \ Metric.ball 0 r
      have hK_compact : IsCompact K := hcl_compact.diff Metric.isOpen_ball
      have hyK : y ∈ K := by
        refine ⟨subset_closure hyΩ, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hK_nz : ∀ z ∈ K, z ≠ 0 := by
        intro z hz h0
        have : z ∈ Metric.ball (0 : Fin n → ℝ) r := by simp [h0, hr_pos]
        exact hz.2 this
      have hv_cont : ContinuousOn v K := by
        have hw_cont : Continuous (weight : (Fin n → ℝ) → ℝ) :=
          continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
        have hu_on_K : ContinuousOn u K := hu_cont.mono (fun _ hz => hz.1)
        have hphi_on_K : ContinuousOn (phi n) K := continuousOn_phi.mono hK_nz
        exact (hu_on_K.sub (continuousOn_const.mul hphi_on_K)).add
          (continuousOn_const.mul hw_cont.continuousOn)
      obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_compact.exists_isMaxOn ⟨y, hyK⟩ hv_cont
      have hx₀_bd : v x₀ ≤ δ * W := by
        by_cases hx₀_in_cb : x₀ ∈ Metric.closedBall (0 : Fin n → ℝ) r
        · have hx₀_le_r : ‖x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_in_cb
          have hx₀_v0 : v x₀ ≤ 0 := hv_small x₀ hx₀K.1 (hK_nz x₀ hx₀K) hx₀_le_r
          linarith [mul_nonneg hδ.le hW0]
        · have hx₀_cl : x₀ ∈ closure Ω := hx₀K.1
          rw [closure_eq_interior_union_frontier, hopen.interior_eq] at hx₀_cl
          rcases hx₀_cl with hx₀Ω | hx₀fr
          · exfalso
            let U : Set (Fin n → ℝ) := Ω \ Metric.closedBall 0 r
            have hU_open : IsOpen U := hopen.sdiff Metric.isClosed_closedBall
            have hx₀U : x₀ ∈ U := ⟨hx₀Ω, hx₀_in_cb⟩
            have hU_sub_K : U ⊆ K := by
              intro z hz
              exact ⟨subset_closure hz.1, fun hball => hz.2 (Metric.ball_subset_closedBall hball)⟩
            have hU_nz : ∀ z ∈ U, z ≠ 0 := fun z hz => hK_nz z (hU_sub_K hz)
            have hU_diff1 : ∀ z ∈ U, ∀ i, DifferentiableAt ℝ (coordLine u z i) (z i) :=
              fun z hz i => (hu_diff z hz.1 (hU_nz z hz) i).1
            have hv_diff : ∀ z ∈ U, ∀ i,
                DifferentiableAt ℝ (coordLine v z i) (z i) ∧
                DifferentiableAt ℝ (coordLine (flux v i) z i) (z i) := by
              intro z hz i
              have hz_nz : z ≠ 0 := hU_nz z hz
              have hzw_pos : 0 < weight z := weight_pos_of_ne_zero hz_nz
              have hu_z := hu_diff z hz.1 hz_nz i
              have hphi_z : DifferentiableAt ℝ (coordLine (phi n) z i) (z i) :=
                (hasDerivAt_coordLine_phi_of_pos z i (z i) (by simpa [coordLine] using hzw_pos)).differentiableAt
              have hw_z : DifferentiableAt ℝ (coordLine weight z i) (z i) :=
                (hasDerivAt_coordLine_weight z i (z i)).differentiableAt
              have hv_z : DifferentiableAt ℝ (coordLine v z i) (z i) :=
                (hu_z.1.sub (hphi_z.const_mul ε)).add (hw_z.const_mul δ)
              have hflux_ev := flux_lincomb_eventuallyEq hU_open hU_nz hU_diff1 ε δ hz i
              have hflux_phi_z : DifferentiableAt ℝ (coordLine (flux (phi n) i) z i) (z i) :=
                (hasDerivAt_coordLine_flux_phi hz_nz i).differentiableAt
              have hflux_w_z : DifferentiableAt ℝ (coordLine (flux weight i) z i) (z i) :=
                (hasDerivAt_coordLine_flux_weight z i).differentiableAt
              have hflux_lin_z : DifferentiableAt ℝ
                  (fun t => coordLine (flux u i) z i t - ε * coordLine (flux (phi n) i) z i t +
                    δ * coordLine (flux weight i) z i t) (z i) :=
                (hu_z.2.sub (hflux_phi_z.const_mul ε)).add (hflux_w_z.const_mul δ)
              exact ⟨hv_z, hflux_lin_z.congr_of_eventuallyEq hflux_ev⟩
            have h_div_le : ∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i) ≤ 0 :=
              Finset.sum_nonpos (fun i _ =>
                deriv_coordLine_flux_nonpos_of_localMax hU_open hU_nz hv_diff hx₀U
                  (fun z hz => hx₀_max (hU_sub_K hz)) i)
            have hx₀_Ω : x₀ ∈ Ω := hx₀Ω
            have hx₀_nz : x₀ ≠ 0 := hU_nz x₀ hx₀U
            have h_div_eq :
                (∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i)) =
                  (∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i)) -
                    ε * (∑ i : Fin n, deriv (coordLine (flux (phi n) i) x₀ i) (x₀ i)) +
                    δ * (∑ i : Fin n, deriv (coordLine (flux weight i) x₀ i) (x₀ i)) := by
              have hterm : ∀ i : Fin n,
                  deriv (coordLine (flux v i) x₀ i) (x₀ i) =
                    deriv (coordLine (flux u i) x₀ i) (x₀ i) -
                      ε * deriv (coordLine (flux (phi n) i) x₀ i) (x₀ i) +
                      δ * deriv (coordLine (flux weight i) x₀ i) (x₀ i) := by
                intro i
                have hflux_ev := flux_lincomb_eventuallyEq hU_open hU_nz hU_diff1 ε δ hx₀U i
                rw [hflux_ev.deriv_eq]
                have hflux_u0 := (hu_diff x₀ hx₀_Ω hx₀_nz i).2
                have hflux_phi0 : DifferentiableAt ℝ (coordLine (flux (phi n) i) x₀ i) (x₀ i) :=
                  (hasDerivAt_coordLine_flux_phi hx₀_nz i).differentiableAt
                have hflux_w0 : DifferentiableAt ℝ (coordLine (flux weight i) x₀ i) (x₀ i) :=
                  (hasDerivAt_coordLine_flux_weight x₀ i).differentiableAt
                exact ((hflux_u0.hasDerivAt.sub (hflux_phi0.hasDerivAt.const_mul ε)).add
                  (hflux_w0.hasDerivAt.const_mul δ)).deriv
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hu_sum_ge : 0 ≤ ∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i) := by
              have hsub0 := hu_sub x₀ hx₀_Ω hx₀_nz
              have hwx₀_pos : 0 < weight x₀ := weight_pos_of_ne_zero hx₀_nz
              have hdiv : 0 ≤ (∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i)) / weight x₀ := by
                linarith [show -(∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i)) / weight x₀ =
                  -((∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i)) / weight x₀) by ring]
              exact (div_nonneg_iff.mp hdiv).elim (fun h => h.1) (fun h => by linarith)
            have h_div_pos : 0 < ∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i) := by
              rw [h_div_eq, flux_phi_sum hx₀_nz, flux_weight_sum]
              have hwx₀_pos : 0 < weight x₀ := weight_pos_of_ne_zero hx₀_nz
              have hwt_term_pos : 0 < δ * ((2 * (n : ℝ) + 4) * weight x₀) := by positivity
              linarith
            linarith
          · have hx₀_u0 : u x₀ = 0 := hu_bdry x₀ hx₀fr
            have hx₀_phi0 : 0 ≤ phi n x₀ := Real.rpow_nonneg (weight_nonneg x₀) _
            have hx₀_w : weight x₀ ≤ W := hW_bound x₀ hx₀K.1
            dsimp [v]
            linarith [mul_nonneg hε.le hx₀_phi0, mul_le_mul_of_nonneg_left hx₀_w hδ.le]
      exact (hx₀_max hyK).trans hx₀_bd
    have h_delta : ∀ δ : ℝ, 0 < δ → u y + δ * weight y ≤ δ * W := by
      intro δ hδ
      have h_eps : ∀ ε : ℝ, 0 < ε → u y + δ * weight y - δ * W ≤ ε * phi n y := by
        intro ε hε
        linarith [h_eps_delta ε hε δ hδ]
      by_cases hphi0 : phi n y = 0
      · have := h_eps 1 one_pos
        linarith
      · have hphi_pos : 0 < phi n y :=
          lt_of_le_of_ne (Real.rpow_nonneg (weight_nonneg y) _) (Ne.symm hphi0)
        by_contra hgt
        push Not at hgt
        set ε₀ : ℝ := (u y + δ * weight y - δ * W) / (2 * phi n y)
        have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hgt) (mul_pos two_pos hphi_pos)
        have h1 := h_eps ε₀ hε₀_pos
        have h2 : ε₀ * phi n y = (u y + δ * weight y - δ * W) / 2 := by
          dsimp [ε₀]
          field_simp
        linarith
    by_contra hpos
    push Not at hpos
    have hW0 : 0 ≤ W := mul_nonneg hn_pos.le (sq_nonneg R)
    set δ₀ : ℝ := u y / (2 * (W + 1))
    have hδ₀_pos : 0 < δ₀ := div_pos hpos (by positivity)
    have h1 := h_delta δ₀ hδ₀_pos
    have hyw_nonneg : 0 ≤ δ₀ * weight y := mul_nonneg hδ₀_pos.le (weight_nonneg y)
    have h2 : δ₀ * W < u y := by
      have : δ₀ * W ≤ δ₀ * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₀_pos.le
      have h3 : δ₀ * (W + 1) = u y / 2 := by
        dsimp [δ₀]
        field_simp
      linarith
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    have hmem_cl : (0 : Fin n → ℝ) ∈ closure (Ω \ {0}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen 0 hxΩ
      let t : ℝ := min r ε / 2
      have ht_pos : 0 < t := by positivity
      let z : Fin n → ℝ := fun _ => t
      have hz_nz : z ≠ 0 := by
        intro hz
        have : t = 0 := congrFun hz ⟨0, NeZero.pos n⟩
        linarith
      have hdist_z : dist z 0 = t := by
        have h1 : ∀ i : Fin n, ‖z i‖ ≤ t := fun _ => by
          rw [Real.norm_eq_abs, abs_of_pos ht_pos]
        have hnorm_le : ‖z‖ ≤ t := (pi_norm_le_iff_of_nonneg ht_pos.le).mpr h1
        have hnorm_ge : t ≤ ‖z‖ := by
          have := norm_le_pi_norm z ⟨0, NeZero.pos n⟩
          dsimp [z] at this
          rwa [abs_of_pos ht_pos] at this
        simpa [dist_zero_right] using le_antisymm hnorm_le hnorm_ge
      have hz_r : z ∈ Metric.ball (0 : Fin n → ℝ) r := by
        rw [Metric.mem_ball, hdist_z]
        dsimp [t]
        linarith [min_le_left r ε]
      have hz_ε : dist (0 : Fin n → ℝ) z < ε := by
        rw [dist_comm, hdist_z]
        dsimp [t]
        linarith [min_le_right r ε]
      exact ⟨z, ⟨hr_sub hz_r, hz_nz⟩, hz_ε⟩
    have hu0_cont : ContinuousWithinAt u (Ω \ {0}) 0 :=
      (hu_cont 0 (subset_closure hxΩ)).mono (fun _ hz => subset_closure hz.1)
    have htend : Tendsto u (𝓝[Ω \ {0}] 0) (𝓝 (u 0)) := hu0_cont.tendsto
    have hev : ∀ᶠ z in 𝓝[Ω \ {0}] (0 : Fin n → ℝ), u z ≤ 0 :=
      eventually_nhdsWithin_of_forall (fun z hz => hpt_bound z hz.1 hz.2)
    have : NeBot (𝓝[Ω \ {0}] (0 : Fin n → ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact isClosed_Iic.mem_of_tendsto htend hev
  · exact hpt_bound x hxΩ hx0

end OMA.P_mo_443835

theorem OMA.solution : type_of% @OMA.S_mo_443835.main :=
  OMA.P_mo_443835.main_proof
