import OMAReductions.R_oeis_a098472_R2
import Mathlib

namespace OMA.P_a098472_cover96

private def moduli : Finset ℕ := {3, 5, 7, 17, 257, 65537}

private lemma covering : ∀ k : Fin 96, k.val ≠ 1 → k.val ≠ 65 →
    ∃ q ∈ moduli, (2 : ZMod q) ^ 96 = 1 ∧
      ((2 : ZMod q) ^ 31 - 1) * 2 ^ k.val = 1 := by
  decide +kernel

private lemma moduli_bounds : ∀ q ∈ moduli, 1 < q ∧ q ≤ 65537 := by
  decide

private lemma pow_period {q : ℕ} (h : (2 : ZMod q) ^ 96 = 1) (x : ℕ) :
    (2 : ZMod q) ^ x = 2 ^ (x % 96) := by
  conv_lhs => rw [← Nat.mod_add_div x 96]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem excluded (p k : ℕ) (hp : 127 ≤ p) (hc : p % 96 = 31)
    (h1 : k % 96 ≠ 1) (h65 : k % 96 ≠ 65) :
    ¬ Nat.Prime ((2 ^ p - 1) * 2 ^ k - 1) := by
  obtain ⟨q, hq, hperiod, hcover⟩ :=
    covering ⟨k % 96, Nat.mod_lt k (by decide)⟩ h1 h65
  obtain ⟨hq₁, hq₂⟩ := moduli_bounds q hq
  have hb : (65540 : ℕ) ≤ 2 ^ p := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hp)
  have haux : 2 ^ p - 1 ≤ (2 ^ p - 1) * 2 ^ k := by
    exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have hlarge : q < (2 ^ p - 1) * 2 ^ k - 1 := by omega
  have hdvd : q ∣ (2 ^ p - 1) * 2 ^ k - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_period hperiod p, pow_period hperiod k, hc]
    exact sub_eq_zero.mpr hcover
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega

end OMA.P_a098472_cover96

theorem OMA.solution : OMA.R_oeis_a098472_R2.H1 := OMA.P_a098472_cover96.excluded
