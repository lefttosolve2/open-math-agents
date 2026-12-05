import OMAStatements.S_oeis_a103176
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

open OMA.S_oeis_a103176
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_oeis_a103176.main := fun n hn hd => by
  have I := Nat.infinite_setOfPred_prime
  let p := Nat.nth Nat.Prime
  have M : StrictMono p := Nat.nth_strictMono I
  have h (j) : p j < p (j + 1) := M (Nat.lt_succ_self j)
  have O (k) : Odd (p (k + 1)) := (Nat.nth_mem_of_infinite I _).odd_of_ne_two fun e =>
    (M (Nat.succ_pos k)).ne' (e.trans Nat.nth_prime_zero_eq_two.symm)
  by_cases hp : n.Prime
  · refine ⟨?_, hp⟩
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, Nat.totient_prime hp]
    have := hp.two_le; omega
  exfalso
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp at hd
  obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
  have hs : n + 3 ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have := Finset.sum_le_sum_of_subset (f := id) (show {1, m} ⊆ n.properDivisors from fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_properDivisors] <;> omega)
    rw [Finset.sum_pair (by omega)] at this; simp only [id] at this; omega
  have ht := Nat.totient_lt n (by omega)
  have := (Nat.totient_eq_iff_prime (by omega)).not.mpr hp
  have := Nat.totient_pos.mpr (show 0 < n by omega)
  let k := Nat.totient n - 1
  change p (σ 1 n - 1) - p k = 6 at hd
  have := M.monotone (show k + 5 ≤ σ 1 n - 1 by omega)
  have o0 := O k; have o1 := O (k + 1); have o2 := O (k + 2); have o3 := O (k + 3); have o4 := O (k + 4)
  rcases o0 with ⟨a, _⟩; rcases o1 with ⟨b, _⟩; rcases o2 with ⟨c, _⟩; rcases o3 with ⟨d, _⟩; rcases o4 with ⟨e, _⟩
  have := h k; have := h (k + 1); have := h (k + 2); have := h (k + 3); have := h (k + 4)
  simp only [add_assoc, Nat.reduceAdd] at *; omega
