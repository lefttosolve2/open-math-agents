import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1
import Mathlib

/-!
# Erdos249.erdos_249.R1.H2.R1.H1

`p / q ≤ 1` is settled at `M = 4` (`P(4) = 18`), `p / q ≥ 3 / 2` at `M = 5` (`P(5) = 40`), and the
remaining pairs are scaled down by `gcd p q` to coprime pairs, where the hypothesis applies; both
alternatives are preserved when multiplying back by the gcd.
-/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1.H1 := by
  intro core p q hq
  by_cases h1 : p ≤ q
  · refine ⟨4, Or.inl ?_⟩
    have e : (∑ n ∈ Finset.range (4 + 1), φ n * 2 ^ (4 - n)) = 18 := by decide +kernel
    rw [e]
    have : p * 2 ^ 4 = p * 16 := by norm_num
    rw [this]
    omega
  by_cases h2 : 3 * q ≤ 2 * p
  · refine ⟨5, Or.inr ?_⟩
    have e : (∑ n ∈ Finset.range (5 + 1), φ n * 2 ^ (5 - n)) = 40 := by decide +kernel
    rw [e]
    have : p * 2 ^ 5 = p * 32 := by norm_num
    rw [this]
    omega
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p (by omega)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hp : p = (p / Nat.gcd p q) * Nat.gcd p q := (Nat.div_mul_cancel (Nat.gcd_dvd_left p q)).symm
  have hq' : q = (q / Nat.gcd p q) * Nat.gcd p q :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right p q)).symm
  generalize p / Nat.gcd p q = a at hcop hp
  generalize q / Nat.gcd p q = b at hcop hq'
  generalize Nat.gcd p q = g at hg hp hq'
  subst hp hq'
  have hba : b < a := Nat.lt_of_mul_lt_mul_right (a := g) (by omega)
  have h23 : 2 * a < 3 * b := by
    have : (2 * a) * g < (3 * b) * g := by
      have : ¬ 3 * (b * g) ≤ 2 * (a * g) := h2
      rw [mul_assoc, mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hb3 : 3 ≤ b := by omega
  obtain ⟨M, hM⟩ := core a b hb3 hcop hba h23
  refine ⟨M, ?_⟩
  generalize (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) = P at hM ⊢
  rcases hM with h | h
  · left
    calc a * g * 2 ^ M = (a * 2 ^ M) * g := by ring
      _ ≤ (b * P) * g := Nat.mul_le_mul_right g h
      _ = b * g * P := by ring
  · right
    calc b * g * P + b * g * (M + 2) = (b * P + b * (M + 2)) * g := by ring
      _ < (a * 2 ^ M) * g := Nat.mul_lt_mul_of_pos_right h hg
      _ = a * g * 2 ^ M := by ring
