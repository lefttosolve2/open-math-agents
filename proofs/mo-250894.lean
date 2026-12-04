import OMAStatements.S_mo_250894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, h⟩
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbc : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hbcont : Continuous (b : ℝ → ℝ) := b.continuous
  have hApos : 0 < ∫ x, (b x) ^ 2 := by
    have hc : Continuous (fun x : ℝ => (b x) ^ 2) := hbcont.pow 2
    have hs : HasCompactSupport (fun x : ℝ => (b x) ^ 2) := by
      have : (fun x : ℝ => (b x) ^ 2) = (fun x : ℝ => b x * b x) := by
        funext x; ring
      rw [this]
      exact hbc.mul_left
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => sq_nonneg _) (x := 0) ?_
    have : b (0:ℝ) = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [this]
  have hBnn : 0 ≤ ∫ x, (deriv b x) ^ 2 := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  set A : ℝ := ∫ x, (b x) ^ 2 with hA
  set B : ℝ := ∫ x, (deriv b x) ^ 2 with hB
  have key : ∀ c : ℝ, 0 < c → c⁻¹ * A + c * B ≤ C * (c * B) := by
    intro c hc
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => b (c * x)) :=
      b.contDiff.comp (contDiff_const.mul contDiff_id)
    have hcs : HasCompactSupport (fun x : ℝ => b (c * x)) :=
      hbc.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne')
    have h1 := h (fun x => b (c * x)) hsm hcs
    have e1 : ∫ x, (b (c * x)) ^ 2 = c⁻¹ * A := by
      have := MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => (b y) ^ 2) c
      simp only [smul_eq_mul] at this
      rw [this, abs_of_pos (inv_pos.mpr hc)]
    have e2 : ∫ x, (deriv (fun x => b (c * x)) x) ^ 2 = c * B := by
      have hd : ∀ x : ℝ, (deriv (fun x => b (c * x)) x) ^ 2 = c ^ 2 * (deriv b (c * x)) ^ 2 := by
        intro x
        rw [deriv_comp_mul_left c (b : ℝ → ℝ) x, smul_eq_mul, mul_pow]
      simp_rw [hd]
      rw [MeasureTheory.integral_const_mul]
      have := MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => (deriv b y) ^ 2) c
      simp only [smul_eq_mul] at this
      rw [this, abs_of_pos (inv_pos.mpr hc), ← hB]
      field_simp
    rw [e1, e2] at h1
    exact h1
  -- choose c
  set M : ℝ := |C - 1| * B + 1 with hM
  have hMpos : 0 < M := by positivity
  set c : ℝ := min 1 (A / (2 * M)) with hcdef
  have hcpos : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ A / (2 * M) := min_le_right _ _
  have hk := key c hcpos
  -- c⁻¹ * A ≤ (C - 1) * c * B
  have h3 : A ≤ (C - 1) * c ^ 2 * B := by
    have : c * (c⁻¹ * A + c * B) ≤ c * (C * (c * B)) := mul_le_mul_of_nonneg_left hk hcpos.le
    have e : c * (c⁻¹ * A + c * B) = A + c ^ 2 * B := by
      field_simp
    nlinarith [this, e]
  have h4 : (C - 1) * c ^ 2 * B ≤ M * c := by
    have h5 : (C - 1) * B ≤ |C - 1| * B := mul_le_mul_of_nonneg_right (le_abs_self _) hBnn
    have h6 : |C - 1| * B ≤ M := by rw [hM]; linarith
    have h7 : 0 ≤ |C - 1| * B := by positivity
    have h8 : c ^ 2 ≤ c := by nlinarith
    calc (C - 1) * c ^ 2 * B = ((C - 1) * B) * c ^ 2 := by ring
      _ ≤ (|C - 1| * B) * c ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ ≤ (|C - 1| * B) * c := mul_le_mul_of_nonneg_left h8 h7
      _ ≤ M * c := mul_le_mul_of_nonneg_right h6 hcpos.le
  have h9 : M * c ≤ A / 2 := by
    have : M * c ≤ M * (A / (2 * M)) := mul_le_mul_of_nonneg_left hc2 hMpos.le
    have e : M * (A / (2 * M)) = A / 2 := by
      field_simp
    linarith
  linarith
