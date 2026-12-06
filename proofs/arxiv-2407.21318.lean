import OMAStatements.S_arxiv_2407_21318
import Mathlib

theorem OMA.geomFactor (x : ℂ) (k l : ℕ) :
    ∑ m ∈ Finset.range (k * l), x ^ m
      = (∑ j ∈ Finset.range k, x ^ j) * ∑ i ∈ Finset.range l, (x ^ k) ^ i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [pow_add, ← pow_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_21318.main := by
  intro u hu k l
  unfold OMA.S_arxiv_2407_21318.quantumInteger
  rw [OMA.geomFactor (u ^ 2) k l]
  have h1 : (u ^ k) ^ 2 = (u ^ 2) ^ k := by ring
  rw [h1]
  have h2 : u ^ (1 - ((k * l : ℕ) : ℤ)) = u ^ (1 - (k : ℤ)) * (u ^ k) ^ (1 - (l : ℤ)) := by
    rw [← zpow_natCast u k, ← zpow_mul, ← zpow_add₀ hu]
    congr 1
    push_cast
    ring
  rw [h2]
  ring
