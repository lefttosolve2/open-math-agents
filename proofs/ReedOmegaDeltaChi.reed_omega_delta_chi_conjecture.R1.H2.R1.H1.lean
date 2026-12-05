import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

/-!
Bridge for Reed's conjecture in the case `ω < Δ`: finite-parameter colorability with
`(ω + d + 2) / 2` colours implies `2 * χ ≤ ω + Δ + 2` in `ℕ∞`. If `Δ = ⊤` the right side is `⊤`;
otherwise `ω < Δ` forces both to be finite naturals, the hypothesis bounds `χ`, and
`2 * (n / 2) ≤ n` finishes.
-/

namespace ReedBridgeH1

end ReedBridgeH1

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h2 V G hlt
  cases hΔ : G.emaxDegree with
  | top => simp
  | coe d =>
    rw [hΔ] at hlt
    have hω : G.ecliqueNum ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨ω, hω'⟩ := WithTop.ne_top_iff_exists.mp hω
    rw [← hω'] at hlt ⊢
    have hc := h2 G ω d hω'.symm hΔ (WithTop.coe_lt_coe.mp hlt)
    have hχ := hc.chromaticNumber_le
    calc 2 * G.chromaticNumber ≤ 2 * (((ω + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * ((ω + d + 2) / 2) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((ω + d + 2 : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_div_le (ω + d + 2) 2
      _ = (ω : ℕ∞) + (d : ℕ∞) + 2 := by push_cast; rfl
