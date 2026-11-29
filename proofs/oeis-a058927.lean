import OMAStatements.S_oeis_a058927
import Mathlib

-- Problem: OEIS A058927, Jeffery's conjecture on the numerators of the triangular-cacti series.
-- Upstream: formal-conjectures statements/oeis-a058927.lean:0 (declaration OMA.S_oeis_a058927.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `(2n+1)! = (2n+1) (2n-1)‼ 2^n n!`, so `A034940(n)/(2n+1)! = (2n+1)^(n-1)/(2^n n!)`.
The numerator of `A/B` (`A = (2n+1)^(n-1)`, `B = n! 2^n`) is `A / gcd(B, A)`, and since `A` is odd,
`gcd(B, A) = gcd(n!, A)`, which is the largest divisor of `n!` dividing `A`, i.e. `d n`. -/

namespace A058927Aux

open OMA.S_oeis_a058927

theorem fact_eq (n : ℕ) : (2 * n + 1).factorial =
    (2 * n + 1) * Nat.doubleFactorial (2 * n - 1) * (2 ^ n * n.factorial) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_add_one,
    Nat.doubleFactorial_two_mul]

theorem cross (n : ℕ) :
    A034940 n * (n.factorial * 2 ^ n) = A052750 n * (2 * n + 1).factorial := by
  unfold A034940 A052750
  rw [fact_eq]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    ring

theorem coeff_eq (n : ℕ) :
    coeffS n = ((A052750 n : ℕ) : ℚ) / ((n.factorial * 2 ^ n : ℕ) : ℚ) := by
  unfold coeffS
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast cross n

theorem zpow_eq (n : ℕ) : ((2 * n + 1 : ℚ)) ^ ((n : ℤ) - 1) = ((A052750 n : ℕ) : ℚ) := by
  unfold A052750
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    have h : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [h, zpow_natCast]
    norm_num

theorem d_eq (n : ℕ) : d n = Nat.gcd n.factorial (A052750 n) := by
  unfold d
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    simp only [Finset.mem_filter, Nat.mem_divisors] at hk
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n))
      (Nat.dvd_gcd hk.1.1 hk.2)
  · apply Finset.le_sup (f := id)
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left _ _, (Nat.factorial_pos n).ne'⟩, Nat.gcd_dvd_right _ _⟩

theorem part1 (n : ℕ) :
    coeffS n = ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1)) / ((Nat.factorial n : ℚ) * 2 ^ n) := by
  rw [coeff_eq, zpow_eq]
  norm_cast

theorem part2 (n : ℕ) : (a n : ℚ) = (A052750 n : ℚ) / (d n : ℚ) := by
  have hcop2 : Nat.Coprime (2 ^ n) (A052750 n) := by
    unfold A052750
    exact Nat.Coprime.pow _ _ (Nat.coprime_two_left.2 ⟨n, by ring⟩)
  have hB : 0 < n.factorial * 2 ^ n := by positivity
  have hd : d n = Nat.gcd (n.factorial * 2 ^ n) (A052750 n) := by
    rw [d_eq, Nat.Coprime.gcd_mul_right_cancel _ hcop2]
  have hc : coeffS n = Rat.divInt (A052750 n : ℤ) ((n.factorial * 2 ^ n : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, coeff_eq]
    simp only [Int.cast_natCast]
  have hsign : (((n.factorial * 2 ^ n : ℕ) : ℤ)).sign = 1 :=
    Int.sign_eq_one_of_pos (by exact_mod_cast hB)
  have hgcd : Int.gcd ((n.factorial * 2 ^ n : ℕ) : ℤ) (A052750 n : ℤ) =
      Nat.gcd (n.factorial * 2 ^ n) (A052750 n) := Int.gcd_natCast_natCast _ _
  have hdvd : ((Nat.gcd (n.factorial * 2 ^ n) (A052750 n) : ℕ) : ℤ) ∣ (A052750 n : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
  have hg0 : ((Nat.gcd (n.factorial * 2 ^ n) (A052750 n) : ℕ) : ℚ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left (A052750 n) hB
    exact_mod_cast this.ne'
  unfold a
  rw [hc, Rat.num_divInt, hsign, one_mul, hgcd, hd, Int.cast_div hdvd (by exact_mod_cast hg0)]
  norm_cast

theorem solve : ∀ n : ℕ,
    coeffS n = ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1)) / ((Nat.factorial n : ℚ) * 2 ^ n) ∧
    (a n : ℚ) = (A052750 n : ℚ) / (d n : ℚ) := fun n => ⟨part1 n, part2 n⟩

end A058927Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a058927.main := A058927Aux.solve
