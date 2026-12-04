import OMAStatements.S_arxiv_2010_02981

namespace OMA.X_arxiv_2010_02981

open MeasureTheory Set Real OMA.S_arxiv_2010_02981

private theorem integral_open_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioo (0:ℝ) 1)) :
    (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, g x := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private theorem beta_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in (0:ℝ)..1, t^(u-1) * (1-t)^(v-1)) = Gamma u * Gamma v / Gamma (u+v) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hu) (by simpa using hv)]
  unfold Complex.betaIntegral
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht₁ : 0 ≤ t := ht.1.le
  have ht₂ : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht₁, Complex.ofReal_cpow ht₂,
    Complex.ofReal_sub, Complex.ofReal_one]

private theorem radial_open (d : ℕ) (γ : ℝ) :
    (∫ r in Ioi (0:ℝ), r^(d-1) * negativeMoment γ (r^2)) =
    ∫ r in (0:ℝ)..1, r^(d-1) * (1-r^2)^γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext r
  by_cases hr : 0 < r
  · by_cases hr' : r < 1
    · have hsq : r^2 < 1 := (sq_lt_sq₀ hr.le zero_le_one).mpr hr' |>.trans_eq (one_pow 2)
      simp [hr,hr',negativeMoment,hsq,abs_of_pos hr]
    · have hsq : 1 ≤ r^2 := (by norm_num : (1:ℝ)^2 = 1) ▸
        (sq_le_sq₀ zero_le_one hr.le).mpr (le_of_not_gt hr')
      simp [hr,hr',negativeMoment,not_lt.mpr hsq,abs_of_pos hr]
  · simp [hr]

private theorem radial_beta (d : ℕ) (hd : 0 < d) (γ : ℝ) :
    2 * (∫ r in (0:ℝ)..1, r^(d-1) * (1-r^2)^γ) =
      ∫ t in (0:ℝ)..1, t^((d:ℝ)/2-1) * (1-t)^γ := by
  let G : ℝ → ℝ := fun t => t ^ ((d:ℝ)/2-1) * (1-t)^γ
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := fun r => r^2) (f' := fun r => 2*r) (g := G)
    ((continuous_id.pow 2).continuousOn)
    (fun r _ => by
      have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
      convert hi.mul hi using 1 <;> first | rfl | (funext x; exact pow_two x) | ring)
    (fun r hr => by
      have hh : 0 < r := by simpa using hr.1
      exact mul_nonneg zero_le_two hh.le)
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), one_pow] at hsub
  change _ = ∫ r in (0:ℝ)..1, G r
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply integral_open_congr
  intro r hr
  have h₁ : (r^2)^((d:ℝ)/2-1) = r^((d:ℝ)-2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
    congr 1
    push_cast
    ring
  have h₂ : r^((d:ℝ)-2) * r = r^(d-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    calc
      _ = r^((d:ℝ)-2) * r^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr.1]; congr 1; ring
  change 2*(r^(d-1) * (1-r^2)^γ) = ((r^2)^((d:ℝ)/2-1) * (1-r^2)^γ)*(2*r)
  rw [h₁, ← h₂]
  ring

private theorem pi_scale (d : ℕ) : (√π)^d = π^((d:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_nonneg]
  congr 1
  ring

theorem result : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let u : ℝ := (d:ℝ)/2
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < γ+1 := by linarith
  have hr : volume.real (Metric.ball (0:E) 1) = π^u / Gamma (u+1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity [Real.Gamma_pos_of_pos (show 0 < u+1 by positivity)]),
      pi_scale]
  have hI := radial_beta d hd γ
  have hb := beta_real hu hv
  rw [show γ+1-1 = γ by ring] at hb
  change 2 * (∫ r in (0:ℝ)..1, r^(d-1) * (1-r^2)^γ) =
    ∫ t in (0:ℝ)..1, t^(u-1) * (1-t)^γ at hI
  rw [hb] at hI
  have hval : (∫ r in (0:ℝ)..1, r^(d-1) * (1-r^2)^γ) =
      (Gamma u * Gamma (γ+1) / Gamma (u+(γ+1))) / 2 := by linarith
  rw [integral_fun_norm_addHaar (volume : Measure E) (fun r => negativeMoment γ (r^2))]
  have hdim : Module.finrank ℝ E = d := by simp [E]
  simp only [hdim, nsmul_eq_mul, smul_eq_mul]
  rw [hr, radial_open, hval, Real.Gamma_add_one hu.ne']
  have hπ : 0 < π^u := by positivity [Real.pi_pos]
  have hπd : π^d = (π^u)^2 := by
    rw [← Real.rpow_mul_natCast Real.pi_nonneg, ← Real.rpow_natCast]
    congr 1
    dsimp [u]
    push_cast
    ring
  rw [mul_pow, hπd, show u+(γ+1) = γ+(d:ℝ)/2+1 by dsimp [u]; ring]
  have hΓ : 0 < Gamma u := Real.Gamma_pos_of_pos hu
  have hΓ' : 0 < Gamma (γ+(d:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  have hn : (d:ℝ) = 2*u := by dsimp [u]; ring
  field_simp [hu.ne',hπ.ne',hΓ.ne',hΓ'.ne']
  linear_combination hn * (Gamma u * Gamma (γ+1) * π^u * 2^d)

end OMA.X_arxiv_2010_02981

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := OMA.X_arxiv_2010_02981.result
