import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1
-- Credit: @ryanchard

open SimpleGraph

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro H V G hlt
  have hw : G.ecliqueNum ≠ ⊤ := hlt.ne_top
  obtain ⟨ω, hω⟩ := WithTop.ne_top_iff_exists.1 hw
  -- infinite maximum degree: the right-hand side is ⊤
  rcases eq_or_ne G.emaxDegree ⊤ with hd | hd
  · rw [hd]; simp
  obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.1 hd
  have hω' : G.ecliqueNum = (ω : ℕ∞) := hω.symm
  have hd'' : G.emaxDegree = (d : ℕ∞) := hd'.symm
  rw [hω', hd''] at hlt ⊢
  have hlt' : ω < d := by exact_mod_cast hlt
  have hc := (H G ω d hω' hd'' hlt').chromaticNumber_le
  calc 2 * G.chromaticNumber ≤ 2 * (((ω + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
    _ ≤ (ω : ℕ∞) + d + 2 := by
      have : 2 * ((ω + d + 2) / 2) ≤ ω + d + 2 := Nat.mul_div_le _ _
      exact_mod_cast this
