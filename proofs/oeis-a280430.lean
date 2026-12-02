import OMAStatements.S_oeis_a280430
import Mathlib
namespace OMA.S_oeis_a280430
lemma FF (N k : ℕ) : (Nat.fib (N+(k+1)) : ℤ) = Nat.fib k * Nat.fib N + Nat.fib (k+1) * Nat.fib (N+1) := by
  have := Nat.fib_add k N
  rw [show N+(k+1) = k+N+1 by ring]; exact_mod_cast this

lemma A' (t s c : ℕ) (hc : 2*(3*t+s)/3 = 2*t+c) : a (3*t+s) =
  ((3*t+s : ℕ) - 1 : ℤ) * ((Nat.fib c + Nat.fib (c+1)) * Nat.fib (2*t) + (Nat.fib c + 2 * Nat.fib (c+1)) * Nat.fib (2*t+1))
  - 2 * (Nat.fib (c+1) * Nat.fib (2*t) + (Nat.fib c + Nat.fib (c+1)) * Nat.fib (2*t+1)) + 2*(2*t+c) + 6 := by
  unfold a fibAt idx
  have e2 : (Nat.fib (c+2) : ℤ) = Nat.fib c + Nat.fib (c+1) := by rw [Nat.fib_add_two]; push_cast; ring
  have e3 : (Nat.fib (c+2+1) : ℤ) = Nat.fib c + 2 * Nat.fib (c+1) := by
    rw [Nat.fib_add_two (n := c+1), Nat.fib_add_two]; push_cast; ring
  have f3 := FF (2*t) (c+2)
  have f2 := FF (2*t) (c+1)
  rw [hc, show 2*t+c+3 = 2*t+(c+2+1) by ring, show 2*t+c+2 = 2*t+(c+1+1) by ring, f3, f2]
  simp only [show c+1+1 = c+2 from rfl, e2, e3]
  push_cast; ring

lemma Af (n t s c : ℕ) (h : n = 3*t+s) (hc : 2*(3*t+s)/3 = 2*t+c) : a n =
  ((3*t+s : ℕ) - 1 : ℤ) * ((Nat.fib c + Nat.fib (c+1)) * Nat.fib (2*t) + (Nat.fib c + 2 * Nat.fib (c+1)) * Nat.fib (2*t+1))
  - 2 * (Nat.fib (c+1) * Nat.fib (2*t) + (Nat.fib c + Nat.fib (c+1)) * Nat.fib (2*t+1)) + 2*(2*t+c) + 6 := by
  subst h
  exact A' t s c hc
end OMA.S_oeis_a280430
open OMA.S_oeis_a280430


theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  by_cases hj : j < 18
  · interval_cases j <;> decide +kernel
  · have hex : ∃ t, j = 3*t+18 ∨ j = 3*t+19 ∨ j = 3*t+20 :=
      ⟨(j-18)/3, by omega⟩
    obtain ⟨t, h⟩ := hex
    rcases h with rfl | rfl | rfl
    · have key : ∀ i ∈ Finset.range 17, denominator i * (if i ≤ 3*t+18 then a (3*t+18-i) else 0)
          = denominator i * a (3*t+18-i) := by
        intro i hi
        have : i < 17 := Finset.mem_range.mp hi
        rw [if_pos (by omega)]
      rw [Finset.sum_congr rfl key]
      have hn : numerator (3*t+18) = 0 := by
        unfold numerator
        rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
        try rfl
      rw [hn]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [Af (3*t+18-0) t 18 12 (by omega) (by omega), Af (3*t+18-1) t 17 11 (by omega) (by omega),
        Af (3*t+18-2) t 16 10 (by omega) (by omega), Af (3*t+18-3) t 15 10 (by omega) (by omega),
        Af (3*t+18-4) t 14 9 (by omega) (by omega), Af (3*t+18-5) t 13 8 (by omega) (by omega),
        Af (3*t+18-6) t 12 8 (by omega) (by omega), Af (3*t+18-7) t 11 7 (by omega) (by omega),
        Af (3*t+18-8) t 10 6 (by omega) (by omega), Af (3*t+18-9) t 9 6 (by omega) (by omega),
        Af (3*t+18-10) t 8 5 (by omega) (by omega), Af (3*t+18-11) t 7 4 (by omega) (by omega),
        Af (3*t+18-12) t 6 4 (by omega) (by omega), Af (3*t+18-13) t 5 3 (by omega) (by omega),
        Af (3*t+18-14) t 4 2 (by omega) (by omega), Af (3*t+18-15) t 3 2 (by omega) (by omega),
        Af (3*t+18-16) t 2 1 (by omega) (by omega)]
      norm_num [denominator]
      try push_cast
      try ring
    · have key : ∀ i ∈ Finset.range 17, denominator i * (if i ≤ 3*t+19 then a (3*t+19-i) else 0)
          = denominator i * a (3*t+19-i) := by
        intro i hi
        have : i < 17 := Finset.mem_range.mp hi
        rw [if_pos (by omega)]
      rw [Finset.sum_congr rfl key]
      have hn : numerator (3*t+19) = 0 := by
        unfold numerator
        rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
        try rfl
      rw [hn]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [Af (3*t+19-0) t 19 12 (by omega) (by omega), Af (3*t+19-1) t 18 12 (by omega) (by omega),
        Af (3*t+19-2) t 17 11 (by omega) (by omega), Af (3*t+19-3) t 16 10 (by omega) (by omega),
        Af (3*t+19-4) t 15 10 (by omega) (by omega), Af (3*t+19-5) t 14 9 (by omega) (by omega),
        Af (3*t+19-6) t 13 8 (by omega) (by omega), Af (3*t+19-7) t 12 8 (by omega) (by omega),
        Af (3*t+19-8) t 11 7 (by omega) (by omega), Af (3*t+19-9) t 10 6 (by omega) (by omega),
        Af (3*t+19-10) t 9 6 (by omega) (by omega), Af (3*t+19-11) t 8 5 (by omega) (by omega),
        Af (3*t+19-12) t 7 4 (by omega) (by omega), Af (3*t+19-13) t 6 4 (by omega) (by omega),
        Af (3*t+19-14) t 5 3 (by omega) (by omega), Af (3*t+19-15) t 4 2 (by omega) (by omega),
        Af (3*t+19-16) t 3 2 (by omega) (by omega)]
      norm_num [denominator]
      try push_cast
      try ring
    · have key : ∀ i ∈ Finset.range 17, denominator i * (if i ≤ 3*t+20 then a (3*t+20-i) else 0)
          = denominator i * a (3*t+20-i) := by
        intro i hi
        have : i < 17 := Finset.mem_range.mp hi
        rw [if_pos (by omega)]
      rw [Finset.sum_congr rfl key]
      have hn : numerator (3*t+20) = 0 := by
        unfold numerator
        rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
        try rfl
      rw [hn]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [Af (3*t+20-0) t 20 13 (by omega) (by omega), Af (3*t+20-1) t 19 12 (by omega) (by omega),
        Af (3*t+20-2) t 18 12 (by omega) (by omega), Af (3*t+20-3) t 17 11 (by omega) (by omega),
        Af (3*t+20-4) t 16 10 (by omega) (by omega), Af (3*t+20-5) t 15 10 (by omega) (by omega),
        Af (3*t+20-6) t 14 9 (by omega) (by omega), Af (3*t+20-7) t 13 8 (by omega) (by omega),
        Af (3*t+20-8) t 12 8 (by omega) (by omega), Af (3*t+20-9) t 11 7 (by omega) (by omega),
        Af (3*t+20-10) t 10 6 (by omega) (by omega), Af (3*t+20-11) t 9 6 (by omega) (by omega),
        Af (3*t+20-12) t 8 5 (by omega) (by omega), Af (3*t+20-13) t 7 4 (by omega) (by omega),
        Af (3*t+20-14) t 6 4 (by omega) (by omega), Af (3*t+20-15) t 5 3 (by omega) (by omega),
        Af (3*t+20-16) t 4 2 (by omega) (by omega)]
      norm_num [denominator]
      try push_cast
      try ring
