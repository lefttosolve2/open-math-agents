import OMAStatements.S_mo_381331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  have hcont : Continuous (fun r : ℝ => Real.sin r + r * Real.cos r) :=
    Real.continuous_sin.add (continuous_id.mul Real.continuous_cos)
  have hle : Real.pi / 2 ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hfleft :
      Real.sin (Real.pi / 2) + (Real.pi / 2) * Real.cos (Real.pi / 2) = 1 := by
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hfright : Real.sin Real.pi + Real.pi * Real.cos Real.pi = -Real.pi := by
    rw [Real.sin_pi, Real.cos_pi]
    ring
  have hmem : (0 : ℝ) ∈ Set.Icc
      (Real.sin Real.pi + Real.pi * Real.cos Real.pi)
      (Real.sin (Real.pi / 2) + (Real.pi / 2) * Real.cos (Real.pi / 2)) := by
    rw [Set.mem_Icc, hfright, hfleft]
    exact ⟨by linarith [Real.pi_pos], by norm_num⟩
  have hz : (0 : ℝ) ∈
      (fun r : ℝ => Real.sin r + r * Real.cos r) ''
        Set.Icc (Real.pi / 2) Real.pi :=
    intermediate_value_Icc' hle hcont.continuousOn hmem
  obtain ⟨r0, hr0mem, hr0⟩ := hz
  change Real.sin r0 + r0 * Real.cos r0 = 0 at hr0
  have hr0pos : 0 < r0 := by
    have hlo := hr0mem.1
    linarith [Real.pi_pos]
  have hr0ne : r0 ≠ Real.pi := by
    intro h
    rw [h, Real.sin_pi, Real.cos_pi] at hr0
    nlinarith [Real.pi_pos]
  have hr0lt : r0 < Real.pi := lt_of_le_of_ne hr0mem.2 hr0ne
  have hsin : 0 < Real.sin r0 :=
    Real.sin_pos_of_pos_of_lt_pi hr0pos hr0lt
  have hden : r0 + Real.sin r0 * Real.cos r0 = r0 * (Real.sin r0) ^ 2 := by
    linear_combination Real.cos r0 * hr0 - r0 * Real.sin_sq_add_cos_sq r0
  have hdenpos : 0 < r0 + Real.sin r0 * Real.cos r0 := by
    rw [hden]
    exact mul_pos hr0pos (pow_pos hsin 2)
  obtain ⟨b, hb⟩ :
      ∃ b : ℝ, b = Real.sin r0 / (r0 + Real.sin r0 * Real.cos r0) := ⟨_, rfl⟩
  have hbpos : 0 < b := by
    rw [hb]
    exact div_pos hsin hdenpos
  have hbne : b ≠ 0 := ne_of_gt hbpos
  refine ⟨fun t : ℝ =>
      (r0 * Real.cos (b * t), r0 * Real.sin (b * t), (0 : ℝ)),
    2 * Real.pi / b,
    div_pos (mul_pos (by norm_num) Real.pi_pos) hbpos, ?_, ?_, ?_⟩
  · intro t
    have hsqrt :
        Real.sqrt ((r0 * Real.cos (b * t)) ^ 2 + (r0 * Real.sin (b * t)) ^ 2) =
          r0 := by
      have hsum :
          (r0 * Real.cos (b * t)) ^ 2 + (r0 * Real.sin (b * t)) ^ 2 = r0 ^ 2 := by
        linear_combination r0 ^ 2 * Real.sin_sq_add_cos_sq (b * t)
      rw [hsum, Real.sqrt_sq hr0pos.le]
    have hcoef (a : ℝ) :
        a * Real.sin r0 / (r0 + Real.sin r0 * Real.cos r0) = a * b := by
      calc
        a * Real.sin r0 / (r0 + Real.sin r0 * Real.cos r0) =
            a * (Real.sin r0 / (r0 + Real.sin r0 * Real.cos r0)) := by ring
        _ = a * b := by rw [← hb]
    have hfirst :
        -(r0 * Real.sin (b * t) * Real.sin r0) /
            (r0 + Real.sin r0 * Real.cos r0) =
          -(r0 * b) * Real.sin (b * t) := by
      calc
        -(r0 * Real.sin (b * t) * Real.sin r0) /
            (r0 + Real.sin r0 * Real.cos r0) =
            -((r0 * Real.sin (b * t)) * Real.sin r0 /
              (r0 + Real.sin r0 * Real.cos r0)) := by ring
        _ = -((r0 * Real.sin (b * t)) * b) := by rw [hcoef]
        _ = -(r0 * b) * Real.sin (b * t) := by ring
    have hsecond :
        r0 * Real.cos (b * t) * Real.sin r0 /
            (r0 + Real.sin r0 * Real.cos r0) =
          (r0 * b) * Real.cos (b * t) := by
      calc
        r0 * Real.cos (b * t) * Real.sin r0 /
            (r0 + Real.sin r0 * Real.cos r0) =
            (r0 * Real.cos (b * t)) * b := hcoef _
        _ = (r0 * b) * Real.cos (b * t) := by ring
    have hR :
        OMA.S_mo_381331.R
            (r0 * Real.cos (b * t), r0 * Real.sin (b * t), (0 : ℝ)) =
          (-(r0 * b) * Real.sin (b * t),
            (r0 * b) * Real.cos (b * t), (0 : ℝ)) := by
      simp only [OMA.S_mo_381331.R, hsqrt]
      split_ifs with h
      · exact (hr0pos.ne' h).elim
      · rw [hr0, zero_div, hfirst, hsecond]
    rw [hR]
    have hbt : HasDerivAt (fun s : ℝ => b * s) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have hc : HasDerivAt (fun s : ℝ => r0 * Real.cos (b * s))
        (r0 * (-Real.sin (b * t) * b)) t :=
      ((Real.hasDerivAt_cos (b * t)).comp t hbt).const_mul r0
    have hs : HasDerivAt (fun s : ℝ => r0 * Real.sin (b * s))
        (r0 * (Real.cos (b * t) * b)) t :=
      ((Real.hasDerivAt_sin (b * t)).comp t hbt).const_mul r0
    have hp := hc.prodMk (hs.prodMk (hasDerivAt_const t (0 : ℝ)))
    convert hp using 1 <;> ring
  · intro t
    have hper : b * (t + 2 * Real.pi / b) = b * t + 2 * Real.pi := by
      field_simp [hbne]
      <;> ring
    dsimp only
    rw [hper, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨Real.pi / b, ?_⟩
    have hbarg : b * (Real.pi / b) = Real.pi := by
      field_simp [hbne]
      <;> ring
    intro h
    have hx := congrArg Prod.fst h
    simp [hbarg] at hx
    linarith
