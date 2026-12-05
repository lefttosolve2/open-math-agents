import OMAStatements.S_mo_219262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hN' : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have h := geom_sum_mul (ζ ^ d) N
  rw [hN', sub_self] at h
  have hs : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k :=
    Finset.sum_congr rfl fun k _ => pow_mul ζ d k
  rw [hs]
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact absurd (sub_eq_zero.mp h1) hd
