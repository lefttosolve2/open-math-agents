import OMAStatements.S_oeis_a322108
import Mathlib

open OMA.S_oeis_a322108

theorem cum_formula (n : ℕ) : 4 * cumulative n = n * (n + 2) + n % 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [cumulative]
  | one => norm_num [cumulative, Finset.sum_range_succ]
  | more n h0 h1 =>
    have hsum : cumulative (n + 2) = cumulative n + (n + 2) / 2 + (n + 3) / 2 := by
      simp [cumulative, Finset.sum_range_succ, Nat.add_assoc]
      omega
    have hmod : (n + 2) % 2 = n % 2 := by omega
    have hdiv : (n + 2) / 2 + (n + 3) / 2 = n + 2 := by omega
    rw [hsum, hmod]
    nlinarith
theorem twice_steps (n : ℕ) : 2 * steps n = n * (n + 1) := by
  unfold steps
  have h : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with he | ho
    · exact dvd_mul_of_dvd_left he.two_dvd _
    · have he : Even (n + 1) := by rcases ho with ⟨k, hk⟩; exact ⟨k+1, by omega⟩
      exact dvd_mul_of_dvd_right he.two_dvd _
  omega

theorem steps_mod (n : ℕ) : steps n % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  have hprod : (n * (n + 1)) % 4 = ((n % 4) * ((n % 4 + 1) % 4)) % 4 := by
    simp [Nat.mul_mod, Nat.add_mod]
  have hn : n % 4 < 4 := Nat.mod_lt _ (by omega)
  unfold steps
  generalize hm : n * (n + 1) = m at hprod ⊢
  interval_cases h : n % 4 <;> norm_num at * <;> omega
theorem OMA.solution : type_of% @OMA.S_oeis_a322108.main := by
  intro n hn
  have hp : n - 1 + 1 = n := by omega
  have hs0 := twice_steps n
  have ht0 := twice_steps (n-1)
  have hs : 2 * (steps n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hs0
  have ht : 2 * (steps (n-1) : ℤ) = ((n : ℤ)-1) * (n : ℤ) := by
    have hh : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have ht' : 2 * (steps (n-1) : ℤ) = ((n-1 : ℕ) : ℤ) * (((n-1 : ℕ) : ℤ) + 1) := by exact_mod_cast ht0
    rw [hh] at ht'
    nlinarith
  have hsum : (steps n : ℤ) + (steps (n-1) : ℤ) + 1 = (n : ℤ)^2 + 1 := by nlinarith
  have hdiff : (steps n : ℤ) - ((steps (n-1) : ℤ) + 1) = (n : ℤ)-1 := by nlinarith
  have hc1 := cum_formula (steps n)
  have hc2 := cum_formula (steps (n-1)+1)
  have h1 : 4 * (cumulative (steps n) : ℤ) = (steps n : ℤ) * ((steps n : ℤ) + 2) + (steps n % 2 : ℕ) := by exact_mod_cast hc1
  have h2 : 4 * (cumulative (steps (n-1)+1) : ℤ) = ((steps (n-1) : ℤ)+1) * ((steps (n-1) : ℤ)+3) + ((steps (n-1)+1) % 2 : ℕ) := by exact_mod_cast hc2
  have hsmod := steps_mod n
  have htmod := steps_mod (n-1)
  have hcorr : correction n = 2 + 2 * ((steps n % 2 : ℕ) : ℤ) - 2 * (((steps (n-1)+1) % 2 : ℕ) : ℤ) := by
    unfold correction
    have hmod : n % 4 < 4 := Nat.mod_lt _ (by omega)
    interval_cases h : n % 4 <;> norm_num [h] at hsmod ⊢ <;> omega
  unfold distance
  have hmul := congrArg (fun z : ℤ => ((n : ℤ) - 1) * z) hsum
  nlinarith