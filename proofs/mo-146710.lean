import OMAStatements.S_mo_146710
import Mathlib.Tactic

/-!
# Disproof of mo-146710

Refutes `OMA.S_mo_146710.main` using `A s = -(1 / 2)` (average `-1 / 2`) and
`B s = 2 * Real.cos s` (average `0`): `2 * (-1 / 2) + 0^2 = -1 < 0`, yet
`2 * A (s / e) + B (s / e)^2 = 1 + 2 * Real.cos (2 * s / e)` integrates on `[0, t]` to
`t + e * Real.sin (2 * t / e) ≥ t - e`, which is positive for `t > e` and cannot tend to `-∞`.
-/

namespace OMA.Proof.mo_146710

open OMA.S_mo_146710 Filter MeasureTheory Topology

end OMA.Proof.mo_146710

open OMA.Proof.mo_146710 OMA.S_mo_146710 Filter MeasureTheory Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146710.main) := by
  intro hmain
  let A : ℝ → ℝ := fun _ => -(1 / 2 : ℝ)
  let B : ℝ → ℝ := fun s => 2 * Real.cos s
  have hAc : Continuous A := continuous_const
  have hBc : Continuous B := continuous_const.mul Real.continuous_cos
  have hAa : Average A (-(1 / 2 : ℝ)) := by
    unfold Average
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [A, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ ht.ne']
  have hBb : Average B 0 := by
    unfold Average
    have hbd : ∀ t : ℝ, 0 < t → ‖(∫ s in (0 : ℝ)..t, B s) / t‖ ≤ 2 / t := by
      intro t ht
      have hint : ∫ s in (0 : ℝ)..t, B s = 2 * Real.sin t := by
        simp [B, intervalIntegral.integral_const_mul, integral_cos]
      rw [hint, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    refine squeeze_zero_norm' (a := fun t : ℝ => 2 / t) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact hbd t ht
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
  obtain ⟨d, hd, hres⟩ := hmain A B hAc hBc (-(1 / 2)) 0 hAa hBb (by norm_num)
  let e : ℝ := d / 2
  have he_mem : e ∈ Set.Ioo 0 d := ⟨by dsimp [e]; positivity, by dsimp [e]; linarith⟩
  have he_pos : 0 < e := he_mem.1
  have htend := hres e he_mem
  rw [tendsto_atBot] at htend
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend (-e - 1))
  let t : ℝ := max M 0 + 1
  have ht_ge : M ≤ t := le_trans (le_max_left M 0) (by linarith)
  have ht_pos : 0 < t := by have := le_max_right M 0; linarith
  have hle := hM t ht_ge
  have hid : ∀ s : ℝ, 2 * A (s / e) + B (s / e) ^ 2 = 1 + 2 * Real.cos (2 * s / e) := by
    intro s
    have hcos := Real.cos_sq' (s / e)
    dsimp [A, B]
    have h2 : 2 * (s / e) = 2 * s / e := by ring
    have hcos2 : Real.cos (2 * s / e) = 2 * Real.cos (s / e) ^ 2 - 1 := by
      rw [← h2, Real.cos_two_mul]
    linarith
  have hint_cos : ∫ s in (0 : ℝ)..t, (1 + 2 * Real.cos (2 * s / e)) =
      t + e * Real.sin (2 * t / e) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ => u + e * Real.sin (2 * u / e))
          (1 + 2 * Real.cos (2 * s / e)) s := by
      intro s _
      have hu : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
      have hin : HasDerivAt (fun u : ℝ => 2 * u / e) (2 / e) s := by
        have h' := ((hasDerivAt_id' s).const_mul (2 : ℝ)).div_const e
        rwa [mul_one] at h'
      -- use Real.hasDerivAt_sin.comp directly!
      have hs2 := ((Real.hasDerivAt_sin (2 * s / e)).comp s hin).const_mul e
      have heq : e * (Real.cos (2 * s / e) * (2 / e)) = 2 * Real.cos (2 * s / e) := by
        field_simp [he_pos.ne']
      rw [heq] at hs2
      exact hu.add hs2
    have hcont : Continuous (fun u : ℝ => 1 + 2 * Real.cos (2 * u / e)) :=
      continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
    simpa [sub_zero] using hftc
  have hint_eq : ∫ s in (0 : ℝ)..t, (2 * A (s / e) + B (s / e) ^ 2) =
      t + e * Real.sin (2 * t / e) := by
    rw [intervalIntegral.integral_congr (fun s _ => hid s), hint_cos]
  rw [hint_eq] at hle
  have hsin : -e ≤ e * Real.sin (2 * t / e) := by
    have := Real.neg_one_le_sin (2 * t / e)
    nlinarith
  linarith
