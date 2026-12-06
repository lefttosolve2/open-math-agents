import OMAStatements.S_oeis_a334337
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

open Finset OMA.S_oeis_a334337

theorem OMA.solution : type_of% @OMA.S_oeis_a334337.main := by
  have pc (n q : ℕ) (hq : q.Prime) (hd : q ∣ n.factorial.totient) : q ∣ n.factorial := by
    rcases hq.dvd_mul.1 (Nat.totient_mul_prod_primeFactors n.factorial ▸ dvd_mul_of_dvd_left hd _) with h | h; · exact h
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).1 h; have pp := Nat.prime_of_mem_primeFactors hp
    exact hq.dvd_factorial.2 ((Nat.le_of_dvd (by have := pp.two_le; omega) hqp).trans ((Nat.sub_le p 1).trans (pp.dvd_factorial.1 (Nat.dvd_of_mem_primeFactors hp))))
  have mu (n j : ℕ) (hn : 0 < n) : ∃ m : ℕ, 0 < m ∧ (m * n).totient = n.factorial.totient ^ (j + 1) := by
    obtain ⟨v, hv⟩ := Nat.dvd_factorial hn le_rfl; have hF := Nat.factorial_ne_zero n
    have hvpos : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ Nat.factorial_pos n)
    have hφ := Nat.totient_pos.mpr (Nat.factorial_pos n)
    refine ⟨v * n.factorial.totient ^ j, by positivity, ?_⟩
    rw [show v * n.factorial.totient ^ j * n = n.factorial * n.factorial.totient ^ j by (conv_rhs => lhs; rw [hv]); ring,
      Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_mul hF (pow_ne_zero _ (by simpa using hF)),
      union_eq_left.2 fun q hq => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq,
        pc n q (Nat.prime_of_mem_primeFactors hq) ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)), hF⟩,
      ← Nat.div_mul_right_comm (Nat.prod_primeFactors_dvd _), mul_right_comm, ← Nat.totient_eq_div_primeFactors_mul, pow_succ']
  exact ⟨fun n hn => let ⟨m, hm, he⟩ := mu n 2 hn; ⟨m, hm, _, he⟩,
    fun _ n hn => let ⟨m, hm, he⟩ := mu n 1 hn; ⟨m, hm, _, by simpa [pow_two] using he⟩⟩
