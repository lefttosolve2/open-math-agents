import OMAReductions.R_oeis_a094709_R1
import Mathlib.Tactic

namespace A094709H1Proof

private lemma nth0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma nth1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private lemma nth2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five

private lemma p1 : OMA.S_oeis_a094709.primorial 1 = 2 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_one, nth0]

private lemma p2 : OMA.S_oeis_a094709.primorial 2 = 6 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ, Finset.prod_range_one, nth0, nth1]
  rfl

private lemma p3 : OMA.S_oeis_a094709.primorial 3 = 30 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, nth0, nth1, nth2]
  rfl

end A094709H1Proof

theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · rw [A094709H1Proof.p1]; exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · rw [A094709H1Proof.p2]; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · rw [A094709H1Proof.p3]; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
