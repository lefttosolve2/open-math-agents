import OMAReductions.R_oeis_a236481_R1

namespace A9A236481
open OMA.S_oeis_a236481

lemma nth_odd (i : ℕ) (hi : 1 ≤ i) : Nat.nth Nat.Prime i % 2 = 1 := by
  have hp := Nat.prime_nth_prime i
  have h2 : Nat.nth Nat.Prime i ≠ 2 := by
    intro h
    have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime i :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two, h] at this
    exact lt_irrefl _ this
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

lemma gap (i : ℕ) (hi : 1 ≤ i) :
    ∀ j, Nat.nth Nat.Prime i + 2 * j ≤ Nat.nth Nat.Prime (i + j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime (i + j) < Nat.nth Nat.Prime (i + (j + 1)) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    have o1 := nth_odd (i + j) (by omega)
    have o2 := nth_odd (i + (j + 1)) (by omega)
    omega

lemma mono (i j : ℕ) (h : i ≤ j) : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j :=
  (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h

lemma two_le_iter (a k : ℕ) (ha : 2 ≤ a) : 2 ≤ (prime^[k]) a := by
  cases k with
  | zero => simpa using ha
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact (Nat.prime_nth_prime _).two_le

end A9A236481

open OMA.S_oeis_a236481 A9A236481 in
theorem OMA.solution : OMA.R_oeis_a236481_R1.H1 := by
  intro a b k ha hb
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have hx2 := two_le_iter a k ha
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize hX : (prime^[k]) a = x at ih hx2 ⊢
    generalize hY : ((fun y => prime (y - 1))^[k]) b = y at ih ⊢
    simp only [prime]
    have e : 2 ^ (k + 1) * (b - a - 2) = 2 * (2 ^ k * (b - a - 2)) := by ring
    rw [e]
    generalize 2 ^ k * (b - a - 2) = E at ih ⊢
    have hg := gap (x - 1) (by omega) (1 + E)
    have hm := mono (x - 1 + (1 + E)) (y - 1 - 1) (by omega)
    omega
