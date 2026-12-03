import OMAStatements.S_mo_164803

namespace OMA.X_mo_164803
open Filter Asymptotics MeasureTheory Set OMA.S_mo_164803

noncomputable def S : ℝ → ℝ := fun t => Real.log t + 1 + t ^ (-(1/4:ℝ))

theorem pos_on {x t : ℝ} (hx : 3 ≤ x) (ht : t ∈ uIcc 3 x) :
    0 < t ∧ 0 < 1 + Real.log x - Real.log t := by
  rw [uIcc_of_le hx] at ht
  have h3 : 0 < t := by linarith [ht.1]
  have : Real.log t ≤ Real.log x := Real.log_le_log h3 ht.2
  exact ⟨h3, by linarith⟩

theorem D_cont {x : ℝ} (hx : 3 ≤ x) :
    ContinuousOn (fun t : ℝ => t * (1 + Real.log x - Real.log t)) (uIcc 3 x) :=
  continuousOn_id.mul (continuousOn_const.sub (Real.continuousOn_log.mono (fun t ht => by
    simp only [mem_compl_iff, mem_singleton_iff]; exact (pos_on hx ht).1.ne')))

theorem D_ne {x : ℝ} (hx : 3 ≤ x) : ∀ t ∈ uIcc 3 x, t * (1 + Real.log x - Real.log t) ≠ 0 :=
  fun t ht => (mul_pos (pos_on hx ht).1 (pos_on hx ht).2).ne'

theorem rp_cont {x : ℝ} (hx : 3 ≤ x) : ContinuousOn (fun t : ℝ => t ^ (-(1/4:ℝ))) (uIcc 3 x) :=
  continuousOn_id.rpow_const (fun t ht => Or.inl (pos_on hx ht).1.ne')

theorem key (x : ℝ) (hx : 3 ≤ x) : I S x - claimed 1 1 x =
    ∫ t in (3:ℝ)..x, t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  unfold I claimed
  have e : EqOn (fun t => S t / (t * (1 + Real.log x - Real.log t)))
      (fun t => -1 * (1 / t) + (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t)))
        + t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t))) (uIcc 3 x) := by
    intro t ht
    obtain ⟨h1, h2⟩ := pos_on hx ht
    simp only [S]
    field_simp
    ring
  have i1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x :=
    (continuousOn_const.div continuousOn_id (fun t ht => (pos_on hx ht).1.ne')).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (continuousOn_const.div (D_cont hx) (D_ne hx)).intervalIntegrable
  have i3 : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    ((rp_cont hx).div (D_cont hx) (D_ne hx)).intervalIntegrable
  rw [intervalIntegral.integral_congr e,
    intervalIntegral.integral_add ((i1.const_mul (-1)).add (i2.const_mul _)) i3,
    intervalIntegral.integral_add (i1.const_mul (-1)) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem low (x : ℝ) (hx : 4 ≤ x) : 1 / (16 * (1 + Real.log x)) ≤
    ∫ t in (3:ℝ)..x, t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  have hx3 : (3:ℝ) ≤ x := by linarith
  have i3 : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    ((rp_cont hx3).div (D_cont hx3) (D_ne hx3)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (le_refl (3:ℝ))
    (show (3:ℝ) ≤ 4 by norm_num) hx
    (f := fun t : ℝ => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)))
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => by
      have ht' : t ∈ uIcc 3 x := by rw [uIcc_of_le hx3]; exact Ioc_subset_Icc_self ht
      obtain ⟨h1, h2⟩ := pos_on hx3 ht'
      exact div_nonneg (Real.rpow_nonneg h1.le _) (mul_pos h1 h2).le)) i3
  refine le_trans ?_ hmono
  have i3' : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 4 :=
    i3.mono_set (by rw [uIcc_of_le (by norm_num : (3:ℝ) ≤ 4), uIcc_of_le hx3]; exact Icc_subset_Icc le_rfl hx)
  have hc := intervalIntegral.integral_mono_on (μ := volume) (show (3:ℝ) ≤ 4 by norm_num)
    (intervalIntegrable_const (c := 1 / (16 * (1 + Real.log x)))) i3' (fun t ht => by
      have hlx : Real.log t ≤ Real.log x := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : t ^ (-1:ℝ) ≤ t ^ (-(1/4):ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by norm_num)
      rw [Real.rpow_neg_one] at h1
      have h2 : (1:ℝ) / 4 ≤ t⁻¹ := by
        rw [one_div]; exact inv_anti₀ ht0 ht.2
      have hD : 0 < t * (1 + Real.log x - Real.log t) := mul_pos ht0 (by linarith)
      have hD4 : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) := by
        have : 1 + Real.log x - Real.log t ≤ 1 + Real.log x := by linarith
        have h0 : 0 ≤ 1 + Real.log x - Real.log t := by linarith
        calc t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x - Real.log t) :=
              mul_le_mul_of_nonneg_right ht.2 h0
          _ ≤ 4 * (1 + Real.log x) := by linarith
      have hLx : 0 < 1 + Real.log x := by linarith
      calc 1 / (16 * (1 + Real.log x)) = (1/4) / (4 * (1 + Real.log x)) := by
            field_simp; ring
        _ ≤ t ^ (-(1/4):ℝ) / (t * (1 + Real.log x - Real.log t)) :=
          div_le_div₀ (Real.rpow_nonneg ht0.le _) (h2.trans h1) hD hD4)
  refine le_trans ?_ hc
  rw [intervalIntegral.integral_const]; norm_num

end OMA.X_mo_164803

open Filter Asymptotics MeasureTheory Set OMA.S_mo_164803 OMA.X_mo_164803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro H
  have hSint : ∀ x : ℝ, 3 ≤ x → IntervalIntegrable S volume 3 x := fun x hx =>
    (((Real.continuousOn_log.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; exact (pos_on hx ht).1.ne')).add
      continuousOn_const).add (rp_cont hx)).intervalIntegrable
  have hbd : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |S t - (1 * Real.log t + 1)| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
    refine ⟨1, fun t ht => ?_⟩
    have : S t - (1 * Real.log t + 1) = t ^ (-(1/4:ℝ)) := by simp only [S]; ring
    rw [this, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  have hO := H 1 1 one_pos one_pos S hSint hbd
  obtain ⟨c, hc⟩ := hO.bound
  have hlo := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).def
    (c := 1 / (64 * (|c| + 1))) (by positivity)
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    (hc.and (hlo.and (eventually_ge_atTop (max 4 (Real.exp 1))))).exists
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx3
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx3
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set Lx := Real.log x
  set y := x ^ (1/4:ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hyinv : x ^ (-(1/4:ℝ)) = y⁻¹ := Real.rpow_neg hx0.le _
  rw [key x (by linarith)] at hx1
  have hlowx := low x hx4
  have hpos : 0 < 1 / (16 * (1 + Lx)) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hpos hlowx), Real.norm_eq_abs, hyinv,
    abs_of_pos (inv_pos.mpr hy)] at hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < Lx),
    abs_of_pos hy] at hx2
  have h1 : 1 / (16 * (1 + Lx)) ≤ c * y⁻¹ := le_trans hlowx hx1
  have h2 : y ≤ 16 * c * (1 + Lx) := by
    have hA : 0 < 16 * (1 + Lx) := by positivity
    rw [div_le_iff₀ hA] at h1
    have := mul_le_mul_of_nonneg_left h1 hy.le
    rw [mul_one] at this
    calc y ≤ y * (c * y⁻¹ * (16 * (1 + Lx))) := this
      _ = 16 * c * (1 + Lx) := by field_simp
  have h3 : y ≤ 32 * |c| * Lx := by
    have hcc : c * (1 + Lx) ≤ |c| * (1 + Lx) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    have hm := mul_nonneg (abs_nonneg c) (sub_nonneg.2 hL1)
    nlinarith
  have h4 : 32 * |c| * Lx ≤ 32 * |c| * (1 / (64 * (|c| + 1)) * y) := by
    have : 0 ≤ 32 * |c| := by positivity
    exact mul_le_mul_of_nonneg_left hx2 this
  have h5 : 32 * |c| * (1 / (64 * (|c| + 1)) * y) ≤ y / 2 := by
    have hc0 : 0 ≤ |c| := abs_nonneg c
    rw [show 32 * |c| * (1 / (64 * (|c| + 1)) * y) = (|c| / (|c| + 1)) * (y / 2) by
      field_simp; ring]
    have : |c| / (|c| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  linarith
