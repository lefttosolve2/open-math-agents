import OMAStatements.S_mo_214846
import Mathlib

-- gcd i j = sum of phi d over common divisors d (Nat.sum_totient). Swapping sums,
-- each d contributes phi d times the square of the number of multiples of d in 1..n,
-- which is n / d.

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  unfold OMA.S_mo_214846.G
  have key1 : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      Nat.gcd i j = ∑ d ∈ Icc 1 n, (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0)
        * Nat.totient d := by
    intro i hi j hj
    rw [mem_Icc] at hi hj
    have hfil : (Icc 1 n).filter (fun d => d ∣ i ∧ d ∣ j) = (Nat.gcd i j).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hd : d ≤ i := Nat.le_of_dvd (by omega) h1
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h1 (by omega)
        exact ⟨⟨hd0, by omega⟩, h1, h2⟩
    conv_lhs => rw [← Nat.sum_totient (Nat.gcd i j), ← hfil, sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h1 : d ∣ i <;> by_cases h2 : d ∣ j <;> simp [h1, h2]
  have hc : ∀ d, ∑ i ∈ Icc 1 n, (if d ∣ i then 1 else 0) = n / d := by
    intro d
    rw [← card_filter]
    have : Icc 1 n = Ioc 0 n := by
      ext x; simp only [mem_Icc, mem_Ioc]; omega
    rw [this]
    exact Nat.Ioc_filter_dvd_card_eq_div n d
  calc ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j
      = ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
          (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0) * Nat.totient d :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => key1 i hi j hj
    _ = ∑ d ∈ Icc 1 n, ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
          (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0) * Nat.totient d := by
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    _ = ∑ d ∈ Icc 1 n, Nat.totient d * (n / d) ^ 2 := by
        apply sum_congr rfl
        intro d _
        simp_rw [← sum_mul, ← mul_sum]
        rw [← sum_mul, hc d]
        ring
