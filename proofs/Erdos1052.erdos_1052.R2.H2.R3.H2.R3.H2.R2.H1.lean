import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2
import Mathlib

namespace E1052P51238

lemma step_le {a b : ℕ} (hb : 3 ≤ b) (h32 : 32 ∣ 1 + a) (hord : ordCompl[2] (1 + a) = b) :
    31 * b ≤ a ∧ b < a := by
  have hne : 1 + a ≠ 0 := by positivity
  have h5 : 5 ≤ (1 + a).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (by simpa using h32)
  have hpow : 32 ≤ 2 ^ (1 + a).factorization 2 := calc
    32 = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ (1 + a).factorization 2 := Nat.pow_le_pow_right (by decide) h5
  have hmul : 2 ^ (1 + a).factorization 2 * b = 1 + a := by
    rw [← hord]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + a) 2
  have hle : 32 * b ≤ 1 + a := by
    nlinarith
  omega

end E1052P51238

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro L
  induction L with
  | zero =>
    intro f _ _
    simp
  | succ k ih =>
    intro f hf3 hstep
    obtain ⟨hdec, hmono⟩ := ih f (fun i hi => hf3 i (by omega)) (fun i hi => hstep i (by omega))
    obtain ⟨h32, hord⟩ := hstep k (Nat.lt_succ_self k)
    obtain ⟨hk31, hklt⟩ := E1052P51238.step_le (hf3 (k + 1) (le_refl _)) h32 hord
    refine ⟨?_, ?_⟩
    · calc 31 ^ (k + 1) * f (k + 1)
          = 31 ^ k * (31 * f (k + 1)) := by ring
        _ ≤ 31 ^ k * f k := Nat.mul_le_mul_left _ hk31
        _ ≤ f 0 := hdec
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact hmono i hik
      · exact hklt
