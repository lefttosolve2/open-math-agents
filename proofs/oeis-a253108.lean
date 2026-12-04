import OMAStatements.S_oeis_a253108
import Mathlib

namespace OMA.X_oeis_a253108

theorem not_prime_of_dvd {q n : ℕ} (hq : q ∣ n) (h1 : q ≠ 1) (h2 : q < n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hq with h | h <;> omega

end OMA.X_oeis_a253108

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have hbig : 49 ≤ OMA.S_oeis_a253108.P k := by
    unfold OMA.S_oeis_a253108.P
    have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply OMA.X_oeis_a253108.not_prime_of_dvd (q := 5) _ (by norm_num) (by omega) hp
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold OMA.S_oeis_a253108.P
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  · intro h
    apply OMA.X_oeis_a253108.not_prime_of_dvd (q := 7) _ (by norm_num) (by omega) hp
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold OMA.S_oeis_a253108.P
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  · intro h
    apply OMA.X_oeis_a253108.not_prime_of_dvd (q := 11) _ (by norm_num) (by omega) hp
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold OMA.S_oeis_a253108.P
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
