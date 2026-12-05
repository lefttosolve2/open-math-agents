import OMAStatements.S_mo_164803
import Mathlib

open Filter Asymptotics MeasureTheory

namespace OMA.D164803

theorem aux_pos {x t : ℝ} (ht : t ∈ Set.Icc (3 : ℝ) x) :
    0 < t ∧ 0 < 1 + Real.log x - Real.log t := by
  have h3 : (3 : ℝ) ≤ t := ht.1
  have htx : t ≤ x := ht.2
  have ht0 : 0 < t := by linarith
  have hlog : Real.log t ≤ Real.log x := Real.log_le_log ht0 htx
  exact ⟨ht0, by linarith⟩

theorem cont_log (x : ℝ) : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc (3 : ℝ) x) :=
  Real.continuousOn_log.mono (fun _ ht => (aux_pos ht).1.ne')

theorem cont_den (x : ℝ) :
    ContinuousOn (fun t : ℝ => t * (1 + Real.log x - Real.log t)) (Set.Icc (3 : ℝ) x) :=
  continuousOn_id.mul (continuousOn_const.sub (cont_log x))

theorem cont_f1 (x : ℝ) : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc (3 : ℝ) x) :=
  continuousOn_const.div continuousOn_id (fun _ ht => (aux_pos ht).1.ne')

theorem cont_f2 (x : ℝ) :
    ContinuousOn (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) (Set.Icc (3 : ℝ) x) :=
  continuousOn_const.div (cont_den x)
    (fun _ ht => (mul_pos (aux_pos ht).1 (aux_pos ht).2).ne')

theorem cont_rpow (x : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Icc (3 : ℝ) x) :=
  continuousOn_id.rpow_const (fun _ ht => Or.inl (aux_pos ht).1.ne')

theorem cont_f3 (x : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)))
      (Set.Icc (3 : ℝ) x) :=
  (cont_rpow x).div (cont_den x)
    (fun _ ht => (mul_pos (aux_pos ht).1 (aux_pos ht).2).ne')

/-- Exact identity: for the chosen `S`, the difference is the integral of the error term. -/
theorem key_identity {x : ℝ} (hx : 3 ≤ x) :
    OMA.S_mo_164803.I (fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) x
        - OMA.S_mo_164803.claimed 1 1 x
      = ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x :=
    (cont_f1 x).intervalIntegrable_of_Icc hx
  have h2 : IntervalIntegrable
      (fun t : ℝ => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (cont_f2 x).intervalIntegrable_of_Icc hx
  have h3 : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (cont_f3 x).intervalIntegrable_of_Icc hx
  have key : ∫ t in (3 : ℝ)..x,
        (Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) / (t * (1 + Real.log x - Real.log t))
      = ∫ t in (3 : ℝ)..x,
        (((-1 : ℝ) * (1 / t)
          + (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t))))
          + t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    obtain ⟨ht0, hD⟩ := aux_pos ht
    have ht0' : t ≠ 0 := ht0.ne'
    have hD' : 1 + Real.log x - Real.log t ≠ 0 := hD.ne'
    simp only
    field_simp
    ring
  have e1 : OMA.S_mo_164803.I (fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) x
      = ∫ t in (3 : ℝ)..x,
        (Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) / (t * (1 + Real.log x - Real.log t)) := rfl
  have e2 : OMA.S_mo_164803.claimed 1 1 x
      = -1 * (∫ t in (3 : ℝ)..x, 1 / t)
        + (1 * Real.log x + 1 + 1)
          * ∫ t in (3 : ℝ)..x, 1 / (t * (1 + Real.log x - Real.log t)) := rfl
  rw [e1, e2, key, intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) h3,
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Lower bound for the error integral: it is at least `1 / (16 (1 + log x))`. -/
theorem lower_bound {x : ℝ} (hx : 4 ≤ x) :
    1 / (16 * (1 + Real.log x))
      ≤ ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
  have hc := cont_f3 x
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have i34 : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 4 :=
    (hc.mono (Set.Icc_subset_Icc le_rfl hx)).intervalIntegrable_of_Icc (by norm_num)
  have i4x : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 4 x :=
    (hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc hx
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i34 i4x
  have hnn : 0 ≤ ∫ t in (4 : ℝ)..x,
      t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    apply intervalIntegral.integral_nonneg hx
    intro t ht
    obtain ⟨ht0, hD⟩ := aux_pos (x := x) (t := t) ⟨by linarith [ht.1], ht.2⟩
    have hr : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht0.le _
    exact div_nonneg hr (mul_pos ht0 hD).le
  have hlow : 1 / (16 * (1 + Real.log x))
      ≤ ∫ t in (3 : ℝ)..4, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    have hconst : ∫ _t in (3 : ℝ)..4, (1 / (16 * (1 + Real.log x)) : ℝ)
        = 1 / (16 * (1 + Real.log x)) := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const i34
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := ht.1
    have ht4 : t ≤ 4 := ht.2
    obtain ⟨ht0, hD⟩ := aux_pos (x := x) (t := t) ⟨ht3, by linarith⟩
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hr : (1 / 4 : ℝ) ≤ t ^ (-(1 / 4 : ℝ)) := by
      have a1 : t ^ (-1 : ℝ) ≤ t ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have a2 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
      have a3 : (4 : ℝ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht4
      have a4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
      linarith
    have hden : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) :=
      mul_le_mul ht4 (by linarith) hD.le (by norm_num)
    have hpos1 : (0 : ℝ) < 4 * (1 + Real.log x) := by linarith
    have hpos2 : 0 < t * (1 + Real.log x - Real.log t) := mul_pos ht0 hD
    have e : 1 / (16 * (1 + Real.log x)) = (1 / 4) / (4 * (1 + Real.log x)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ hpos1 hpos2]
    exact mul_le_mul hr hden hpos2.le (le_trans (by norm_num) hr)
  linarith

end OMA.D164803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hint : ∀ x : ℝ, 3 ≤ x →
      IntervalIntegrable (fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) volume 3 x :=
    fun x hx => (((OMA.D164803.cont_log x).add continuousOn_const).add
      (OMA.D164803.cont_rpow x)).intervalIntegrable_of_Icc hx
  have hbound : ∀ t : ℝ, 1 ≤ t →
      |(Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) - (1 * Real.log t + 1)|
        ≤ 1 * t ^ (-(1 / 4 : ℝ)) := by
    intro t ht
    have h0 : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have e : (Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) - (1 * Real.log t + 1)
        = t ^ (-(1 / 4 : ℝ)) := by ring
    rw [e, abs_of_nonneg h0, one_mul]
  have hO := h 1 1 one_pos one_pos (fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ)))
    hint ⟨1, hbound⟩
  obtain ⟨K, hKpos, hK⟩ := hO.exists_pos
  have hK' := hK.bound
  have hcpos : (0 : ℝ) < 1 / (32 * K) := by positivity
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound hcpos
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_gt_atTop (32 * K)
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ :=
    (((hK'.and hlog).and hbig).and (eventually_ge_atTop (4 : ℝ))).exists
  have hx0 : (0 : ℝ) < x := by linarith
  have hy : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hE := OMA.D164803.lower_bound hx4
  rw [OMA.D164803.key_identity (by linarith : (3 : ℝ) ≤ x)] at hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg hx0.le,
    abs_of_pos (inv_pos.mpr hy)] at hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL, abs_of_pos hy] at hx2
  have h1 : 1 / (16 * (1 + Real.log x)) ≤ K / x ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv]
    exact le_trans hE (le_trans (le_abs_self _) hx1)
  have hpos : (0 : ℝ) < 16 * (1 + Real.log x) := by linarith
  rw [div_le_div_iff₀ hpos hy] at h1
  have h3 : 16 * K * Real.log x ≤ 16 * K * (1 / (32 * K) * x ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hx2 (by linarith)
  have h4 : 16 * K * (1 / (32 * K) * x ^ (1 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) / 2 := by
    field_simp
    ring
  have hx3' : 32 * K < x ^ (1 / 4 : ℝ) := hx3
  linarith
