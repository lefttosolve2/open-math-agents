import OMAReductions.R_oeis_a084745_R1
import Mathlib.Tactic.ReduceModChar

-- Step oeis-a084745.R1.H1: hypothesis H1 of reduction oeis-a084745.R1
-- Credit: @eraZnus
-- Least k with n^k - k prime for n = 2..21: 2,1,1,2,1,2,1,2,3,18,1,2,1,2,3,6,1,2,1,2.
-- The 19-digit value 11^18 - 18 is certified prime by the Lucas criterion with base 5:
-- p - 1 = 2 * 3^2 * 17 * 107 * 1289653 * 131671037, modular powers by reduce_mod_char.

namespace OMAStepA084745H1

lemma big_prime : Nat.Prime 5559917313492231463 := by
  apply lucas_primality 5559917313492231463 5
  · show (5 : ZMod 5559917313492231463) ^ 5559917313492231462 = 1
    reduce_mod_char
  · intro q hq hdvd
    have hfac : 5559917313492231463 - 1 = 2 * 3 * 3 * 17 * 107 * 1289653 * 131671037 := by norm_num
    rw [hfac] at hdvd
    have e : ∀ r, r.Prime → q ∣ r → q = r :=
      fun r hr h => (Nat.prime_dvd_prime_iff_eq hq hr).mp h
    simp only [Nat.Prime.dvd_mul hq, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h
    · obtain rfl := e 2 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 2779958656746115731 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 3 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 1853305771164077154 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 3 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 1853305771164077154 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 17 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 327053959617190086 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 107 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 51961844051329266 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 1289653 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 4311173093454 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)
    · obtain rfl := e 131671037 (by norm_num) h
      show (5 : ZMod 5559917313492231463) ^ 42225818526 ≠ 1
      first
      | (reduce_mod_char; done)
      | (reduce_mod_char; decide)

end OMAStepA084745H1

open OMAStepA084745H1

theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n hn21 hn2
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by
      rw [show 11 ^ 18 - 18 = 5559917313492231463 by norm_num]
      exact big_prime⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
