import OMAReductions.R_Erdos933_erdos_933_R2
import Mathlib

-- Proof of Erdos933.erdos_933.R2.H2
-- Credit: @vubui

/-! The exponents from @Wrosoly's reduction are bounded by the valuations of
the whole consecutive product, once the exceptional input n = 0 is removed. -/

open Filter

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2.H2 := by
  intro supply C
  refine ((supply C).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨a, b, ha, hb, bound⟩, hn⟩
  have nonzero : n * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have exponent {p e : ℕ} (hp : p ≠ 1) (h : p^e ∣ n ∨ p^e ∣ n+1) :
      e ≤ padicValNat p (n*(n+1)) := by
    apply (padicValNat_dvd_iff_le_of_ne_one hp nonzero).mp
    rcases h with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h2 : a ≤ Erdos933.k n := exponent (by decide : 2 ≠ 1) ha
  have h3 : b ≤ Erdos933.l n := exponent (by decide : 3 ≠ 1) hb
  apply lt_of_lt_of_le bound
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) h3)
