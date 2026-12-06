import OMAReductions.R_oeis_a391038_R1
import Mathlib.Tactic

open OMA.S_oeis_a391038

private lemma part1 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 60) : ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  interval_cases n
  · exact ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 3, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 3, 3, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 3, 3, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 5, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 5, 5, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 7, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 7, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 5, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 3, 11, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨3, 1, 11, 1, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 11, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 11, 3, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 11, 3, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 11, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 3, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 11, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 7, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 7, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 13, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 5, 13, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 13, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 7, 13, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩

private lemma part2 (n : ℕ) (h1 : 61 ≤ n) (h2 : n ≤ 120) : ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  interval_cases n
  · exact ⟨1, 1, 11, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 11, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 11, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 3, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 7, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 17, 3, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 13, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 17, 5, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 17, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 5, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 13, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 7, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 11, 17, 3, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 7, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 19, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 19, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 3, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 7, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 7, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 13, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 13, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩

private lemma part3 (n : ℕ) (h1 : 121 ≤ n) (h2 : n ≤ 180) : ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  interval_cases n
  · exact ⟨1, 5, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 3, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨3, 1, 23, 1, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 11, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 11, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 11, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 19, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 13, 19, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 23, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 23, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 5, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 5, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 7, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 23, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 23, 11, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 19, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 17, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 11, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 23, 13, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩

private lemma part4 (n : ℕ) (h1 : 181 ≤ n) (h2 : n ≤ 240) : ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  interval_cases n
  · exact ⟨1, 1, 19, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 19, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 11, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 17, 23, 1, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 7, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 7, 13, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨3, 7, 19, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 11, 11, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 3, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨3, 1, 29, 1, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inl rfl, rfl⟩
  · exact ⟨1, 1, 29, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 23, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 29, 5, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 17, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 23, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 29, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 19, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨3, 7, 17, 23, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨3, 19, 23, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 23, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 23, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 23, 19, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 29, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 5, 29, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 11, 29, 7, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 7, 29, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩

private lemma part5 (n : ℕ) (h1 : 241 ≤ n) (h2 : n ≤ 300) : ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  interval_cases n
  · exact ⟨1, 1, 31, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 29, 13, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 11, 29, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 11, 29, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨7, 11, 17, 3, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 1, 31, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 3, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 5, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 13, 29, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 7, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 7, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 13, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 7, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, rfl⟩
  · exact ⟨5, 1, 31, 7, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 31, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 17, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 29, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 29, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 11, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 11, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨3, 5, 11, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨3, 7, 29, 17, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 17, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 23, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨11, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 13, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨3, 1, 13, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inl rfl, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨3, 3, 13, 31, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, rfl⟩
  · exact ⟨1, 1, 29, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 3, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨1, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩
  · exact ⟨1, 7, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, ⟨3, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨8, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, rfl⟩
  · exact ⟨1, 11, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, ⟨5, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨15, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨6, by omega⟩⟩, rfl⟩
  · exact ⟨1, 5, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, ⟨2, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨14, by omega⟩⟩, Or.inr ⟨by norm_num, ⟨9, by omega⟩⟩, rfl⟩

theorem OMA.solution : OMA.R_oeis_a391038_R1.H1 := by
  intro n h300 h0
  if h1 : n ≤ 60 then exact part1 n h0 h1
  else if h2 : n ≤ 120 then exact part2 n (by omega) h2
  else if h3 : n ≤ 180 then exact part3 n (by omega) h3
  else if h4 : n ≤ 240 then exact part4 n (by omega) h4
  else exact part5 n (by omega) h300
