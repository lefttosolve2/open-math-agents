import OMAStatements.S_mo_203915
import Mathlib

-- Problem: mo-203915
-- Upstream: https://mathoverflow.net/questions/203915
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux203915

theorem frob_sum {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (f : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ^ (p ^ i)) ^ p - ∑ i ∈ Finset.range n, f ^ (p ^ i) = f ^ (p ^ n) - f := by
  induction n with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_pow_char, ← pow_mul, ← pow_succ]
    linear_combination ih

end OMA.Aux203915

theorem OMA.solution : type_of% @OMA.S_mo_203915.main := by
  intro p _ R _ _ t n x
  simp only
  have hS := OMA.Aux203915.frob_sum p (x ^ 3 + t * x) n
  have hf : (x ^ 3 + t * x) ^ (p ^ n) = x ^ (3 * p ^ n) + t ^ (p ^ n) * x ^ (p ^ n) := by
    rw [add_pow_char_pow, mul_pow, pow_mul]
  refine ⟨fun y hy => ?_, fun Y hY => ?_⟩
  · rw [add_pow_char]
    linear_combination hy + hS + hf
  · rw [sub_pow_char]
    linear_combination hY - hS - hf
