import OMAStatements.S_oeis_a350542
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a350542

lemma twin_mod (m : ℕ) (h : Twin m) (hm : 6 < m) : m % 30 = 0 ∨ m % 30 = 12 ∨ m % 30 = 18 := by
  obtain ⟨h1, h2⟩ := h
  have a : ¬ 2 ∣ m - 1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h1).1 hd; omega
  have b : ¬ 3 ∣ m - 1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).1 hd; omega
  have c : ¬ 3 ∣ m + 1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 hd; omega
  have d : ¬ 5 ∣ m - 1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h1).1 hd; omega
  have e : ¬ 5 ∣ m + 1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h2).1 hd; omega
  have f2 : m % 2 = 0 := by
    by_contra hh; exact a (by omega)
  have f3 : m % 3 = 0 := by
    by_contra hh
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h
    · exact b (by omega)
    · exact c (by omega)
  have f5 : m % 5 ≠ 1 := fun hh => d (by omega)
  have f6 : m % 5 ≠ 4 := fun hh => e (by omega)
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := by
  refine ⟨?_, ?_⟩
  · intro x y z w hx hs
    obtain ⟨tx, ty, tz, tw, h1, h2, h3, -, -, -⟩ := hs
    have a := OMA_Helpers.twin_mod x tx hx
    have b := OMA_Helpers.twin_mod y ty (by omega)
    have c := OMA_Helpers.twin_mod z tz (by omega)
    have d := OMA_Helpers.twin_mod w tw (by omega)
    omega
  · refine ⟨12, 18, 30, 42, by norm_num, ?_, by norm_num⟩
    unfold OMA.S_oeis_a350542.Successive
    refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    all_goals first
      | (norm_num [OMA.S_oeis_a350542.Twin]; done)
      | (intro n hn
         simp only [Finset.mem_Ioo] at hn
         obtain ⟨hn1, hn2⟩ := hn
         interval_cases n <;> norm_num [OMA.S_oeis_a350542.Twin])
