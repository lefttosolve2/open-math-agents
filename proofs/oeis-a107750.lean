import OMAStatements.S_oeis_a107750
import Mathlib.Tactic

namespace OMA.A107750Proof

lemma sInf_eq_of_mem {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (hlt : ∀ m < k, m ∉ s) :
    sInf s = k := by
  apply le_antisymm
  · exact Nat.sInf_le hk
  · by_contra h
    have hslt : sInf s < k := by omega
    exact (hlt (sInf s) hslt) (Nat.sInf_mem ⟨k, hk⟩)

lemma a_succ (n : ℕ) :
    OMA.S_oeis_a107750.a (n + 1) =
      sInf {m | OMA.S_oeis_a107750.a n < m ∧
        OMA.S_oeis_a107750.zeros m ≠ OMA.S_oeis_a107750.zeros (OMA.S_oeis_a107750.a n)} :=
  rfl

lemma a_zero : OMA.S_oeis_a107750.a 0 = 0 := rfl

lemma zeros_zero : OMA.S_oeis_a107750.zeros 0 = 1 := by decide +kernel
lemma zeros_one : OMA.S_oeis_a107750.zeros 1 = 0 := by decide +kernel
lemma zeros_two : OMA.S_oeis_a107750.zeros 2 = 1 := by decide +kernel
lemma zeros_three : OMA.S_oeis_a107750.zeros 3 = 0 := by decide +kernel
lemma zeros_four : OMA.S_oeis_a107750.zeros 4 = 2 := by decide +kernel
lemma zeros_five : OMA.S_oeis_a107750.zeros 5 = 1 := by decide +kernel
lemma zeros_six : OMA.S_oeis_a107750.zeros 6 = 1 := by decide +kernel
lemma zeros_seven : OMA.S_oeis_a107750.zeros 7 = 0 := by decide +kernel

lemma a_one : OMA.S_oeis_a107750.a 1 = 1 := by
  rw [a_succ, a_zero]
  apply sInf_eq_of_mem
  · norm_num [zeros_zero, zeros_one]
  · intro n hn
    interval_cases n
    norm_num [zeros_zero, zeros_one]

lemma a_two : OMA.S_oeis_a107750.a 2 = 2 := by
  rw [a_succ, a_one]
  apply sInf_eq_of_mem
  · norm_num [zeros_one, zeros_two]
  · intro n hn
    interval_cases n <;> norm_num [zeros_one, zeros_two]

lemma a_three : OMA.S_oeis_a107750.a 3 = 3 := by
  rw [a_succ, a_two]
  apply sInf_eq_of_mem
  · norm_num [zeros_two, zeros_three]
  · intro n hn
    interval_cases n <;> norm_num [zeros_two, zeros_three]

lemma a_four : OMA.S_oeis_a107750.a 4 = 4 := by
  rw [a_succ, a_three]
  apply sInf_eq_of_mem
  · norm_num [zeros_three, zeros_four]
  · intro n hn
    interval_cases n <;> norm_num [zeros_three, zeros_four]

lemma a_five : OMA.S_oeis_a107750.a 5 = 5 := by
  rw [a_succ, a_four]
  apply sInf_eq_of_mem
  · norm_num [zeros_four, zeros_five]
  · intro n hn
    interval_cases n <;> norm_num [zeros_four, zeros_five]

lemma a_six : OMA.S_oeis_a107750.a 6 = 7 := by
  rw [a_succ, a_five]
  apply sInf_eq_of_mem
  · norm_num [zeros_five, zeros_seven]
  · intro n hn
    interval_cases n <;> norm_num [zeros_five, zeros_six, zeros_seven]

end OMA.A107750Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a107750.main) := by
  intro h
  have hrec := h.2 6 (by norm_num)
  rw [OMA.A107750Proof.a_six, OMA.A107750Proof.a_five,
    OMA.A107750Proof.a_three, OMA.A107750Proof.a_two] at hrec
  norm_num at hrec
