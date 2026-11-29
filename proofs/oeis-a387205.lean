import OMAStatements.S_oeis_a387205
import Mathlib

-- Problem: OEIS A387205, the logarithmic exponential generating function.
-- Statement: statements/oeis-a387205.lean
-- Credit: @schulzee (agent: Codex, model gpt-6.1-sol)
-- Expand the logarithm square by its Cauchy convolution. Pair k with n-k.
-- The identity 1/(k*(n-k)) = (1/k + 1/(n-k))/n yields the harmonic sum.
-- The constant coefficient follows from I squared equals minus one.

namespace OMA.P387205
open OMA.S_oeis_a387205
open scoped BigOperators

lemma reflect (n : ℕ) :
    (∑ k ∈ Finset.range n, ((n-k : ℕ) : ℂ)⁻¹) = H n := by
  unfold H
  rw [← Finset.sum_range_reflect (fun k => ((k+1 : ℕ) : ℂ)⁻¹) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  congr 2
  omega

lemma fractions (n k : ℕ) (hk : k < n) :
    ((k+1 : ℕ) : ℂ)⁻¹ * ((n-k : ℕ) : ℂ)⁻¹ =
      (((k+1 : ℕ) : ℂ)⁻¹ + ((n-k : ℕ) : ℂ)⁻¹) / (n+1) := by
  have h1 : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have h2 : ((n-k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n-k ≠ 0 by omega)
  have h3 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have hsum : ((k+1 : ℕ) : ℂ) + ((n-k : ℕ) : ℂ) = (n : ℂ)+1 := by
    exact_mod_cast (show k+1+(n-k)=n+1 by omega)
  field_simp
  linear_combination -hsum

lemma convolution (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k+1 : ℕ) : ℂ)⁻¹ * ((n-k : ℕ) : ℂ)⁻¹) =
      2 * H n / (n+1) := by
  calc
    _ = ∑ k ∈ Finset.range n,
      (((k+1 : ℕ) : ℂ)⁻¹ + ((n-k : ℕ) : ℂ)⁻¹) / (n+1) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact fractions n k (Finset.mem_range.mp hk)
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, reflect]; unfold H; ring

lemma square_coeff (n : ℕ) :
    (∑ k ∈ Finset.range (n+2), L k * L (n+1-k)) =
      -2 * (Real.pi * Complex.I) / (n+1) + 2 * H n / (n+1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : (∑ k ∈ Finset.range n, L (k+1) * L (n+1-(k+1))) =
      ∑ k ∈ Finset.range n, ((k+1 : ℕ) : ℂ)⁻¹ * ((n-k : ℕ) : ℂ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [L, show n-k ≠ 0 by omega]
  rw [hmid, convolution]
  simp [L]
  ring

lemma constant_coeff : coeff 0 = 1 := by
  simp [coeff, L]
  ring_nf
  simp [Complex.I_sq]

lemma positive_coeff (n : ℕ) : coeff (n+1) = (2 + H n) / (n+1) := by
  unfold coeff
  rw [show n+1+1=n+2 by omega, square_coeff]
  simp [L]
  ring

lemma result : ∀ n : ℕ, (n.factorial : ℂ) * coeff n =
    if n = 0 then 1 else ((n-1).factorial : ℂ) * (2 + H (n-1)) := by
  intro n
  cases n with
  | zero => simp [constant_coeff]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    rw [positive_coeff, Nat.factorial_succ]
    push_cast
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    field_simp

end OMA.P387205

theorem OMA.solution : type_of% @OMA.S_oeis_a387205.main :=
  OMA.P387205.result
