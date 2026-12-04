import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h V G hlt
  cases hd : G.emaxDegree with
  | top => simp
  | coe d =>
    rw [hd] at hlt
    cases hω : G.ecliqueNum with
    | top => simp [hω] at hlt
    | coe ω =>
      rw [hω] at hlt
      have hωd : ω < d := Nat.cast_lt.mp hlt
      have hc : G.Colorable ((ω + d + 2) / 2) := h G ω d hω hd hωd
      have hchr : G.chromaticNumber ≤ (((ω + d + 2) / 2 : ℕ) : ℕ∞) := hc.chromaticNumber_le
      calc
        2 * G.chromaticNumber ≤ 2 * (((ω + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
        _ = ((2 * ((ω + d + 2) / 2) : ℕ) : ℕ∞) := by norm_cast
        _ ≤ ((ω + d + 2 : ℕ) : ℕ∞) := by
          exact Nat.cast_le.mpr (Nat.mul_div_le (ω + d + 2) 2)
        _ = (ω : ℕ∞) + (d : ℕ∞) + 2 := by norm_cast
