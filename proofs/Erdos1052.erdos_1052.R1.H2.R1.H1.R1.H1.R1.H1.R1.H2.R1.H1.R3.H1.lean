import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up77548_H1

open Finset
open scoped BigOperators

private lemma three_dvd_two_pow_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hmod : (2 ^ (2 * k + 1)) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  intro P m hm h547 heq
  obtain ⟨q, hq⟩ := three_dvd_two_pow_add_one hm
  have h137 : 1 + 3 ^ 7 = 547 * 4 := by norm_num
  have hprodP : ∏ p ∈ P, p = 547 * ∏ p ∈ P.erase 547, p :=
    (Finset.mul_prod_erase P (fun p => p) h547).symm
  have h37 : (3 : ℕ) ^ 7 = 3 * 3 ^ 6 := by norm_num
  have hmul : (3 * 547) * ((4 * q) * ∏ p ∈ P, (p + 1)) =
      (3 * 547) * (2 ^ (m + 1) * 3 ^ 6 * ∏ p ∈ P.erase 547, p) := by
    calc (3 * 547) * ((4 * q) * ∏ p ∈ P, (p + 1))
        = (3 * q) * (547 * 4) * ∏ p ∈ P, (p + 1) := by ring
      _ = (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by rw [← hq, ← h137]
      _ = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := heq
      _ = 2 ^ (m + 1) * (3 * 3 ^ 6) * (547 * ∏ p ∈ P.erase 547, p) := by rw [h37, hprodP]
      _ = (3 * 547) * (2 ^ (m + 1) * 3 ^ 6 * ∏ p ∈ P.erase 547, p) := by ring
  have hcancel := Nat.mul_left_cancel (by norm_num : 0 < 3 * 547) hmul
  exact ⟨4 * q, by rw [← hcancel]; ring⟩

end OMA.Proof_Erdos1052_Up77548_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 :=
  OMA.Proof_Erdos1052_Up77548_H1.solution_aux
