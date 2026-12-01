import OMAReductions.R_mo_337981_R1
import Mathlib

open OMA.S_mo_337981

private theorem lagrange (D : Finset ℕ) :
    ∑ i ∈ D, ∑ j ∈ D, ((i : ℤ) - j) ^ 2 =
      2 * ((D.card : ℤ) * ∑ d ∈ D, (d : ℤ) ^ 2 - (∑ d ∈ D, (d : ℤ)) ^ 2) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem OMA.solution : OMA.R_mo_337981_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
  have hnn : n ∈ n.divisors := Nat.mem_divisors_self n hn0
  have hcard : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, h1⟩
  show 0 < ((n.divisors.card : ℕ) : ℤ) ∧
    0 < ((n.divisors.card : ℕ) : ℤ) * (∑ d ∈ n.divisors, (d : ℤ) ^ 2) -
      (∑ d ∈ n.divisors, (d : ℤ)) ^ 2 ∧
    divisorVariance n = ((((n.divisors.card : ℕ) : ℤ) * (∑ d ∈ n.divisors, (d : ℤ) ^ 2) -
      (∑ d ∈ n.divisors, (d : ℤ)) ^ 2 : ℤ) : ℚ) / (((n.divisors.card : ℕ) : ℤ) : ℚ) ^ 2
  refine ⟨by exact_mod_cast hcard, ?_, ?_⟩
  · have hl := lagrange n.divisors
    have hpos : 0 < ∑ i ∈ n.divisors, ∑ j ∈ n.divisors, ((i : ℤ) - j) ^ 2 := by
      have hinner : ∀ i ∈ n.divisors, 0 ≤ ∑ j ∈ n.divisors, ((i : ℤ) - j) ^ 2 :=
        fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have s1 := Finset.single_le_sum hinner h1
      have s3 : ((1 : ℕ) - (n : ℤ)) ^ 2 ≤ ∑ j ∈ n.divisors, (((1 : ℕ) : ℤ) - j) ^ 2 :=
        Finset.single_le_sum (f := fun j : ℕ => (((1 : ℕ) : ℤ) - j) ^ 2)
          (fun j _ => sq_nonneg _) hnn
      have s4 : 0 < ((1 : ℕ) - (n : ℤ)) ^ 2 := by
        have : (1 : ℤ) < n := by exact_mod_cast hn
        push_cast
        nlinarith
      linarith
    linarith
  · unfold divisorVariance
    have hk : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast hcard.ne'
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    field_simp
    ring
