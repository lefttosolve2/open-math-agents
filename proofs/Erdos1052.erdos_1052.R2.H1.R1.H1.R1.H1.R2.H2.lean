import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2
-- Credit: @alecsadl3r-eng

namespace W3Aux

lemma two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
    omega

theorem three_count (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne]
  have h3 : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 ∣ 1 + p ^ e p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, h2, k, hk⟩ := hp
    have hp3 : p ^ e p % 3 = 2 := by
      rw [Nat.pow_mod, h2, hk]
      exact two_pow_odd_mod_three k
    omega
  calc 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∏ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 := by rw [Finset.prod_const]
    _ ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_dvd _ _ h3
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

end W3Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro P e
  convert W3Aux.three_count P e
