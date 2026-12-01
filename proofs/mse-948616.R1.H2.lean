import OMAReductions.R_mse_948616_R1
import Mathlib

-- READY step mse-948616.R1.H2 | PR 107022 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mse_948616_R1.H2 := by
  intro d hsf n hdvd hne hv
  obtain ⟨hle, hall⟩ := hv
  rw [Nat.squarefree_iff_prime_squarefree] at hsf
  push Not at hsf
  obtain ⟨q, hq, hqq⟩ := hsf
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hle
    · simp at hne
    · omega
  have hkk : 2 * (d + 1) ≤ (d + 1) * k := by nlinarith
  have h2 : 2 ≤ (d + 1) * k - d := by omega
  have hmod := hall (q : ℤ)
  have hqn' : q ^ 2 ∣ (d + 1) * k := (by rw [sq]; exact hqq : q ^ 2 ∣ d + 1).trans (dvd_mul_right _ _)
  have hqn : ((q ^ 2 : ℕ) : ℤ) ∣ (((d + 1) * k : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hqn'
  have h3 := Int.ModEq.of_dvd hqn hmod
  have h4 : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) ^ ((d + 1) * k - d) := by
    push_cast; exact pow_dvd_pow _ h2
  have h5 : (q : ℤ) ≡ 0 [ZMOD ((q ^ 2 : ℕ) : ℤ)] :=
    h3.symm.trans ((Int.modEq_zero_iff_dvd).2 h4)
  have h6 : q ^ 2 ∣ q := by
    have := (Int.modEq_zero_iff_dvd).1 h5
    exact_mod_cast this
  have hq2 := hq.two_le
  have := Nat.le_of_dvd (by omega) h6
  nlinarith
