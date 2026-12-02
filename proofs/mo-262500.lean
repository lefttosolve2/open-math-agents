import OMAStatements.S_mo_262500
import Mathlib

namespace OMA.P_mo_262500

theorem sq_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) :
    ∑ i ∈ s, m i ^ 2 ≤ (∑ i ∈ s, m i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [Nat.zero_le (m a * ∑ i ∈ s, m i)]

theorem two_choose (k : ℕ) : (k + 1).choose 2 * 2 = (k + 1) * k := by
  have h2 : 2 ∣ (k + 1) * k := by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.div_mul_cancel h2

end OMA.P_mo_262500

open OMA.P_mo_262500 in
theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hn
  set m : Fin q → ℕ := fun j => i j - 1 with hm
  have him : ∀ j, i j = m j + 1 := fun j => by simp only [hm]; have := hi j; omega
  have hsum : ∑ j, i j = ∑ j, m j + q := by
    simp only [him, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hM : n - q + 1 = ∑ j, m j + 1 := by omega
  rw [hM]
  simp only [him]
  have key : (∑ j, (m j + 1).choose 2) * 2 ≤ (∑ j, m j + 1).choose 2 * 2 := by
    rw [two_choose, Finset.sum_mul]
    simp only [two_choose]
    have e : ∀ j, (m j + 1) * m j = m j ^ 2 + m j := fun j => by ring
    simp only [e, Finset.sum_add_distrib]
    have := sq_sum Finset.univ m
    nlinarith
  omega
