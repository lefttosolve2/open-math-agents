import OMAStatements.S_mo_304445

namespace OMA.P_mo_304445

open Filter Topology

private lemma deriv_zeta_comp_eq :
    deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0 = 4 * deriv riemannZeta 0 := by
  have hdiff0 : DifferentiableAt ℂ riemannZeta 0 := differentiableAt_riemannZeta (by norm_num)
  have hdiff20 : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * (0 : ℂ)) := by
    simpa using hdiff0.hasDerivAt
  have hlin : HasDerivAt (fun s : ℂ => 2 * s) 2 (0 : ℂ) := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hcomp : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (deriv riemannZeta 0 * 2) 0 :=
    hdiff20.comp 0 hlin
  have h2 : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s)) (2 * (deriv riemannZeta 0 * 2)) 0 :=
    hcomp.const_mul 2
  rw [h2.deriv]
  ring

private lemma tendsto_sinc_sub_one_div :
    Tendsto (fun x : ℝ => ((Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) - 1 : ℝ) : ℂ) / (x : ℂ))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
  have hreal :
      Tendsto (fun x : ℝ => (Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) - 1) / x)
        (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hlo : Tendsto (fun x : ℝ => -(Real.pi ^ 2 / 24) * x) (𝓝[>] (0 : ℝ)) (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => (-(Real.pi ^ 2 / 24)) * x) (𝓝[>] (0 : ℝ))
          (nhds (-(Real.pi ^ 2 / 24) * 0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (-(Real.pi ^ 2 / 24))
      simpa using h0
    have hhi : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (nhds 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have hy : 0 < Real.pi * x / 2 := by positivity
      have hgt := Real.sin_gt_sub_cube hy
      have hdiv : 1 - (Real.pi * x / 2) ^ 2 / 6 < Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) := by
        rw [lt_div_iff₀ hy]
        linarith
      rw [le_div_iff₀ hx0]
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have hy : 0 < Real.pi * x / 2 := by positivity
      have hle := Real.sin_le hy.le
      have hdiv : Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) ≤ 1 :=
        (div_le_one hy).mpr hle
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv) hx0.le
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun x => ?_
  simp only [Function.comp_apply, Complex.ofReal_div]

private lemma deriv_zeta_zero :
    deriv riemannZeta 0 = -(((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  have hdiff0 : DifferentiableAt ℂ riemannZeta 0 := differentiableAt_riemannZeta (by norm_num)
  have hreal_diff : HasDerivAt (fun x : ℝ => riemannZeta (x : ℂ)) (deriv riemannZeta 0) 0 :=
    hdiff0.hasDerivAt.comp_ofReal
  have hslope : Tendsto (fun x : ℝ => (riemannZeta (x : ℂ) - (-1 / 2 : ℂ)) / (x : ℂ))
      (𝓝[>] (0 : ℝ)) (nhds (deriv riemannZeta 0)) := by
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
    refine (hreal_diff.tendsto_slope.mono_left hle).congr fun x => ?_
    rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_zero, riemannZeta_zero,
      Complex.ofReal_inv, inv_mul_eq_div]
  let E : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * (Real.log (2 * Real.pi) : ℂ))
  let G : ℝ → ℝ := fun x => Real.Gamma (1 - x)
  let q : ℝ → ℝ := fun x => Real.sin (Real.pi * x / 2) / (Real.pi * x / 2)
  let g : ℝ → ℂ := fun x => riemannZeta ((1 - x : ℝ) : ℂ) + 1 / (x : ℂ)
  have hE_deriv : HasDerivAt E (Real.log (2 * Real.pi) : ℂ) 0 := by
    have hl : HasDerivAt (fun z : ℂ => z * (Real.log (2 * Real.pi) : ℂ))
        (Real.log (2 * Real.pi) : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (Real.log (2 * Real.pi) : ℂ)
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * (Real.log (2 * Real.pi) : ℂ)))
        (Complex.exp ((0 : ℂ) * (Real.log (2 * Real.pi) : ℂ)) * (Real.log (2 * Real.pi) : ℂ)) 0 :=
      (Complex.hasDerivAt_exp _).comp 0 hl
    simpa [E] using h1.comp_ofReal
  have hEd : Tendsto (fun x : ℝ => (E x - 1) / (x : ℂ)) (𝓝[>] (0 : ℝ))
      (nhds (Real.log (2 * Real.pi) : ℂ)) := by
    have hs := hE_deriv.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
    refine hs.congr fun x => ?_
    rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    simp [E]
  have hE0 : Tendsto E (𝓝[>] (0 : ℝ)) (nhds 1) := by
    simpa [E] using (hE_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hG_deriv : HasDerivAt G Real.eulerMascheroniConstant 0 := by
    have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have hG1 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (1 - (0 : ℝ)) := by
      simpa using Real.hasDerivAt_Gamma_one
    have hc : HasDerivAt (fun x : ℝ => Real.Gamma (1 - x))
        ((-Real.eulerMascheroniConstant) * (-1)) 0 := hG1.comp 0 hsub
    simpa [G] using hc
  have hGd : Tendsto (fun x : ℝ => ((G x - 1 : ℝ) : ℂ) / (x : ℂ)) (𝓝[>] (0 : ℝ))
      (nhds (Real.eulerMascheroniConstant : ℂ)) := by
    have hs : Tendsto (fun x : ℝ => (G x - 1) / x) (𝓝[>] (0 : ℝ))
        (nhds Real.eulerMascheroniConstant) := by
      have hs0 := hG_deriv.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
      refine hs0.congr fun x => ?_
      rw [slope_def_field, sub_zero]
      simp [G]
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hs).congr fun x => ?_
    simp only [Function.comp_apply, Complex.ofReal_div]
  have hG0 : Tendsto (fun x : ℝ => (G x : ℂ)) (𝓝[>] (0 : ℝ)) (nhds 1) := by
    have hg0 : Tendsto G (𝓝[>] (0 : ℝ)) (nhds (G 0)) :=
      hG_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg1 : Tendsto (fun x : ℝ => (G x : ℂ)) (𝓝[>] (0 : ℝ)) (nhds ((G 0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hg0
    simpa [G] using hg1
  have hqd : Tendsto (fun x : ℝ => ((q x - 1 : ℝ) : ℂ) / (x : ℂ)) (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_sinc_sub_one_div
  have hq0 : Tendsto (fun x : ℝ => (q x : ℂ)) (𝓝[>] (0 : ℝ)) (nhds 1) := by
    have hx0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (nhds 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := (hx0.mul hqd).add_const (1 : ℂ)
    rw [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp [hxc]
    push_cast
    ring
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (nhds (Real.eulerMascheroniConstant : ℂ)) := by
    have hto1 : Tendsto (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1r : Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[>] (0 : ℝ)) (nhds 1) := by
          have h0 : Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[>] (0 : ℝ)) (nhds (1 - 0)) :=
            (tendsto_id.mono_left nhdsWithin_le_nhds).const_sub (1 : ℝ)
          simpa using h0
        have h1c := Complex.continuous_ofReal.continuousAt.tendsto.comp h1r
        simpa [Function.comp_def] using h1c
      · filter_upwards [self_mem_nhdsWithin] with x hx
        intro h1
        have h1' : (1 - x : ℝ) = 1 := Complex.ofReal_inj.mp h1
        linarith [show 0 < x from hx]
    have hlim := tendsto_riemannZeta_sub_one_div.comp hto1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp [g]
    push_cast
    ring_nf
  have heq : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      (riemannZeta (x : ℂ) - (-1 / 2 : ℂ)) / (x : ℂ) =
      (1 / 2 : ℂ) * (E x * (G x : ℂ) * (q x : ℂ) * g x -
        ((E x - 1) / (x : ℂ) * (G x : ℂ) * (q x : ℂ) +
         ((G x - 1 : ℝ) : ℂ) / (x : ℂ) * (q x : ℂ) +
         ((q x - 1 : ℝ) : ℂ) / (x : ℂ))) := by
    have hhalf : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hhalf] with x hx hx2
    have hx0 : 0 < x := hx
    have hs_neg : ∀ n : ℕ, ((1 - x : ℝ) : ℂ) ≠ -(n : ℂ) := by
      intro n hn
      have hn' : (1 - x : ℝ) = -(n : ℝ) := Complex.ofReal_inj.mp (by simpa using hn)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs_one : ((1 - x : ℝ) : ℂ) ≠ 1 := by
      intro h1
      have h1' : (1 - x : ℝ) = 1 := Complex.ofReal_inj.mp h1
      linarith
    have hfe := riemannZeta_one_sub hs_neg hs_one
    rw [show (1 : ℂ) - ((1 - x : ℝ) : ℂ) = (x : ℂ) by push_cast; ring] at hfe
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ne : (2 * ↑Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hlog2pi : Complex.log (2 * ↑Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log h2pi_pos.le]
    have hcpow : (2 * ↑Real.pi : ℂ) ^ (-((1 - x : ℝ) : ℂ)) = (2 * ↑Real.pi : ℂ)⁻¹ * E x := by
      rw [Complex.cpow_def_of_ne_zero h2pi_ne, hlog2pi]
      rw [show (Real.log (2 * Real.pi) : ℂ) * -((1 - x : ℝ) : ℂ) =
          (-(Real.log (2 * Real.pi) : ℂ)) + (x : ℂ) * (Real.log (2 * Real.pi) : ℂ) by
        push_cast; ring]
      rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log h2pi_pos]
      simp [E]
    have hcos : Complex.cos (↑Real.pi * ((1 - x : ℝ) : ℂ) / 2) =
        (q x : ℂ) * (↑Real.pi * (x : ℂ) / 2) := by
      rw [show ↑Real.pi * ((1 - x : ℝ) : ℂ) / 2 = ↑Real.pi / 2 - ↑Real.pi * (x : ℂ) / 2 by
        push_cast; ring]
      rw [Complex.cos_pi_div_two_sub]
      have hsin : Complex.sin (↑Real.pi * (x : ℂ) / 2) = (Real.sin (Real.pi * x / 2) : ℂ) := by
        rw [show ↑Real.pi * (x : ℂ) / 2 = ((Real.pi * x / 2 : ℝ) : ℂ) by push_cast; ring]
        exact (Complex.ofReal_sin _).symm
      rw [hsin]
      have hpi_x : (Real.pi * x / 2 : ℝ) ≠ 0 := by positivity
      have hq_def : Real.sin (Real.pi * x / 2) = q x * (Real.pi * x / 2) :=
        (div_mul_cancel₀ _ hpi_x).symm
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using
        congr_arg (fun r : ℝ => (r : ℂ)) hq_def
    have hGamma : Complex.Gamma ((1 - x : ℝ) : ℂ) = (G x : ℂ) := Complex.Gamma_ofReal (1 - x)
    have hzeta1 : riemannZeta ((1 - x : ℝ) : ℂ) = g x - 1 / (x : ℂ) := by
      dsimp [g]; ring
    rw [hcpow, hcos, hGamma, hzeta1] at hfe
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hfe]
    field_simp [hxc, hpic]
    push_cast
    ring
  have hlim_rhs : Tendsto (fun x : ℝ => (1 / 2 : ℂ) * (E x * (G x : ℂ) * (q x : ℂ) * g x -
        ((E x - 1) / (x : ℂ) * (G x : ℂ) * (q x : ℂ) +
         ((G x - 1 : ℝ) : ℂ) / (x : ℂ) * (q x : ℂ) +
         ((q x - 1 : ℝ) : ℂ) / (x : ℂ)))) (𝓝[>] (0 : ℝ))
      (nhds (-(((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ))) := by
    have hterm1 := (((hE0.mul hG0).mul hq0).mul hg)
    have hterm2 := ((hEd.mul hG0).mul hq0).add (hGd.mul hq0) |>.add hqd
    have hcomb := (hterm1.sub hterm2).const_mul (1 / 2 : ℂ)
    have hlim_eq : (1 / 2 : ℂ) * (1 * 1 * 1 * (Real.eulerMascheroniConstant : ℂ) -
        ((Real.log (2 * Real.pi) : ℂ) * 1 * 1 + (Real.eulerMascheroniConstant : ℂ) * 1 + 0)) =
        -(((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; ring
    rwa [hlim_eq] at hcomb
  exact tendsto_nhds_unique (hslope.congr' heq) hlim_rhs

end OMA.P_mo_304445

open OMA.S_mo_304445 OMA.P_mo_304445 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro hmain
  rw [deriv_zeta_comp_eq, deriv_zeta_zero] at hmain
  have hexp_arg : -(4 * -(((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ)) =
      ((2 * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp_arg, ← Complex.ofReal_exp] at hmain
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_val : Real.exp (2 * Real.log (2 * Real.pi)) = (2 * Real.pi) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (2 * Real.pi) = Real.log (2 * Real.pi) + Real.log (2 * Real.pi) by ring,
      Real.exp_add, Real.exp_log h2pi_pos, sq]
  rw [hexp_val] at hmain
  have hreal : (2 * Real.pi) ^ 2 = 2 * Real.pi := Complex.ofReal_inj.mp (by simpa using hmain)
  nlinarith [Real.pi_gt_three]
