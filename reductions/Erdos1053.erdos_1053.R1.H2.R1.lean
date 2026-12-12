import OMAReductions.R_Erdos1053_erdos_1053_R1

/-!
Apply the general divisor-sum upper bound to a multiple of n. A coprime
factor m of size at most n costs at most one extra double-exponential
scale, while multiplying the abundancy by the full factor σ(m)/m.
-/

namespace OMA.R_Erdos1053_erdos_1053_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Uniform big-O part of Gronwall's bound, on dyadic double-exponential scales. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ t x : ℕ, 1 ≤ t → 0 < x → x ≤ 2 ^ (2 ^ t) →
    σ 1 x ≤ A * t * x

/-- For large multipliers, the primes absent from n support a number
at most n of arbitrarily high abundancy. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 0 < n → σ 1 n = k * n →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Nat.Coprime n m ∧ B * m ≤ σ 1 m

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_R1.H2 := by
  intro h1 h2 C hC
  obtain ⟨A, hA⟩ := h1
  obtain ⟨K, hK⟩ := h2 (A * (C + 1) + 1)
  refine ⟨2 ^ (2 ^ (C * (K + 1))), ?_⟩
  intro n k hn hnpos hs
  by_cases hk : k ≤ K + 1
  · exact le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C hk))) hn
  have hkpos : 0 < k := by omega
  obtain ⟨m, hm, hmn, hcop, hb⟩ := hK n k (by omega) hnpos hs
  by_contra! hsmall
  have hsize : n * m ≤ 2 ^ (2 ^ (C * k + 1)) := by
    rw [pow_succ 2 (C * k), mul_two, pow_add]
    exact Nat.mul_le_mul hsmall.le (hmn.trans hsmall.le)
  have hu := hA (C * k + 1) (n * m) (by omega) (Nat.mul_pos hnpos hm) hsize
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hs] at hu
  have ht : C * k + 1 ≤ (C + 1) * k := by rw [add_mul, one_mul]; omega
  have hlt : A * (C * k + 1) < (A * (C + 1) + 1) * k := by
    rw [add_mul (A * (C + 1)), one_mul, mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A ht) (Nat.lt_add_of_pos_right hkpos)
  apply (not_lt_of_ge hu)
  calc
    _ < (A * (C + 1) + 1) * k * (n * m) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hnpos hm)
    _ = k * n * ((A * (C + 1) + 1) * m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (k * n) hb

end OMA.R_Erdos1053_erdos_1053_R1_H2_R1
