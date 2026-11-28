import OMAStatements.S_oeis_a210529
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting
open OMA.S_oeis_a210529
-- Take a larger prime congruent to p modulo (p-1)!. This gives the stronger
-- unsquared congruence simultaneously for every prime less than p.
theorem OMA.solution : type_of% @OMA.S_oeis_a210529.main := fun n _ => by
  have hp : (primeAt n).Prime := Nat.prime_nth_prime _
  obtain ⟨q, hq, h, e⟩ := Nat.forall_exists_prime_gt_and_modEq (primeAt n) (Nat.factorial_ne_zero _) (hp.coprime_factorial_of_lt (Nat.sub_one_lt hp.ne_zero))
  exact ⟨_, Nat.sInf_mem ⟨q, .inr h, hq.ne', fun r hr hrp => (e.of_dvd (Nat.dvd_factorial hr.pos (by have := Nat.le_self_pow two_ne_zero r; omega))).pow 2⟩, fun _ => Nat.sInf_le⟩
