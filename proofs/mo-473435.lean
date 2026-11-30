import OMAStatements.S_mo_473435
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.SetNotation

-- Problem: a sentence not preserved under unions of chains (MathOverflow 473435)
-- Proof: M = ℤ, R = ≤, A n = [-n, ∞). In A n take x = -n and z = y. The union is ℤ, where
-- x would need some z with x ≤ z ≤ x - 1.

open OMA.S_mo_473435 in
theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℤ, (· ≤ ·), fun n => {k : ℤ | -(n : ℤ) ≤ k}, ?_, ?_, ?_⟩
  · intro n k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    push_cast
    omega
  · intro n
    refine ⟨-(n : ℤ), le_refl (-(n : ℤ)), fun y hy => ⟨y, hy, (hy : -(n : ℤ) ≤ y), le_refl y⟩⟩
  · rintro ⟨x, -, hx⟩
    have hy : x - 1 ∈ ⋃ n : ℕ, {k : ℤ | -(n : ℤ) ≤ k} := by
      refine Set.mem_iUnion.2 ⟨(x - 1).natAbs, ?_⟩
      simp only [Set.mem_ofPred_eq]
      omega
    obtain ⟨z, -, h1, h2⟩ := hx (x - 1) hy
    change x ≤ z at h1
    change z ≤ x - 1 at h2
    omega
