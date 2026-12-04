import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1

-- Step opg-the-crossing-number-of-the-hypercube.R1.H2.R1.H1: hypothesis H1 of reduction opg-the-crossing-number-of-the-hypercube.R1.H2.R1

/-! see research11 note -/

namespace OMA.P3Hypercube

/-- Generic form: the bridge holds for any `ℕ`-valued sequence `c`. -/
theorem bridge (c : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 5 * k * 4 ^ d ≤ 32 * (k * c d + 4 ^ d)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (5 / 32 - ε) * 4 ^ d ≤ (c d : ℝ) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨D, hD⟩ := h (m + 1) (by omega)
  refine Filter.eventually_atTop.2 ⟨D, fun d hd => ?_⟩
  have h' : (5 : ℝ) * ((m + 1 : ℕ) : ℝ) * 4 ^ d ≤ 32 * (((m + 1 : ℕ) : ℝ) * (c d : ℝ) + 4 ^ d) := by
    exact_mod_cast hD d hd
  set k : ℝ := ((m + 1 : ℕ) : ℝ) with hkdef
  have hkpos : 0 < k := by rw [hkdef]; positivity
  have hkm : k = (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
  set x : ℝ := 1 / k with hxdef
  have hx : x * k = 1 := by rw [hxdef]; field_simp
  have hxε : x < ε := by rw [hxdef, hkm]; exact hm
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  have step1 : (5 / 32 - ε) * 4 ^ d ≤ (5 / 32 - x) * 4 ^ d :=
    mul_le_mul_of_nonneg_right (by linarith) h4.le
  have step2 : (5 / 32 - x) * 4 ^ d ≤ (c d : ℝ) := by
    have hpos : (0 : ℝ) < 32 * k := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e : ((5 / 32 - x) * 4 ^ d) * (32 * k) = 5 * k * 4 ^ d - 32 * 4 ^ d * (x * k) := by ring
    rw [e, hx]
    nlinarith
  linarith

end OMA.P3Hypercube

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1.H1 := by
  intro h
  exact OMA.P3Hypercube.bridge
    (fun d => OMA.S_opg_the_crossing_number_of_the_hypercube.cr
      (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d)) h
