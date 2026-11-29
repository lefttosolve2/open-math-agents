import OMAStatements.S_oeis_a387205
import Mathlib

/-!
OEIS A387205. Degree 0: `L 0 = π i`, and `1 + 2π i - π²/2 + ((π i)² - (2π i + 4) π i)/2 = 1`.
Degree `m + 1`: the convolution is `2 L_0 L_{m+1} + ∑_{k<m} 1/((k+1)(m-k))`, and
`1/((k+1)(m-k)) = (1/(k+1) + 1/(m-k))/(m+1)`, so the middle sum is `2 H_m/(m+1)` (reflection).
Hence `coeff (m+1) = (2 + H_m)/(m+1)` and `(m+1)! coeff (m+1) = m! (2 + H_m)`.
-/

namespace OMA.A387205

open OMA.S_oeis_a387205

lemma L_succ (j : ℕ) : L (j + 1) = -((j : ℂ) + 1)⁻¹ := by
  simp [L]

lemma mid (m : ℕ) : ∑ k ∈ Finset.range m, L (k + 1) * L (m - k) = 2 / ((m : ℂ) + 1) * H m := by
  have h1 : ∀ k ∈ Finset.range m, L (k + 1) * L (m - k) =
      1 / ((m : ℂ) + 1) * (((k + 1 : ℕ) : ℂ)⁻¹ + ((m - 1 - k + 1 : ℕ) : ℂ)⁻¹) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e : m - k = (m - 1 - k) + 1 := by omega
    rw [e, L_succ, L_succ]
    have hc : ((m - 1 - k : ℕ) : ℂ) = (m : ℂ) - 1 - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have hm1 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have hmk : ((m - 1 - k : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    push_cast
    rw [hc] at hmk ⊢
    field_simp
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hrefl : ∑ k ∈ Finset.range m, ((m - 1 - k + 1 : ℕ) : ℂ)⁻¹ =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ)⁻¹ :=
    Finset.sum_range_reflect (fun j => ((j + 1 : ℕ) : ℂ)⁻¹) m
  rw [hrefl]
  unfold H
  ring

end OMA.A387205

open OMA.S_oeis_a387205 OMA.A387205 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387205.main := by
  intro n
  rcases n with _ | m
  · have hL0 : L 0 = Real.pi * Complex.I := by simp [L]
    rw [if_pos rfl]
    unfold coeff
    rw [if_pos rfl, Finset.sum_range_one, Nat.sub_self, hL0, Nat.factorial_zero, Nat.cast_one]
    linear_combination (-(Real.pi : ℂ) ^ 2 / 2) * Complex.I_sq
  · have hsum : ∑ k ∈ Finset.range (m + 1 + 1), L k * L (m + 1 - k) =
        2 * (L 0 * L (m + 1)) + ∑ k ∈ Finset.range m, L (k + 1) * L (m - k) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
      ring
    have hL0 : L 0 = Real.pi * Complex.I := by simp [L]
    have hm1 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    simp only [coeff, Nat.succ_ne_zero, if_false, zero_add, Nat.add_sub_cancel]
    rw [hsum, mid, hL0, L_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
