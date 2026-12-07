import OMAReductions.R_oeis_a007377_R1

namespace OMA.R_oeis_a007377_R1_H2_R2

open Filter
open scoped Topology

/-- Every one of the lowest two times floor(k/8) decimal digits is nonzero. -/
private def LowerClear (k : ℕ) : Prop :=
  ∀ i : Fin (2 * (k / 8)), 2 ^ k / 10 ^ i.val % 10 ≠ 0

private instance (k : ℕ) : Decidable (LowerClear k) := by
  unfold LowerClear
  infer_instance

/-- Low decimal positions settle the conjecture outside a set of natural density zero. -/
def H1 : Prop :=
  (∀ k : ℕ, ¬ LowerClear k → 0 ∈ Nat.digits 10 (2 ^ k)) ∧
  Tendsto (fun n : ℕ => (((Finset.range n).filter LowerClear).card : ℝ) / n) atTop (𝓝 0)

/-- It remains to settle the exponents that survive the low-position sieve. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 9 < k → LowerClear k → 0 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a007377_R1.H2 := by
  intro low remaining k hk
  by_cases clear : LowerClear k
  · exact remaining k hk clear
  · exact low.1 k clear

end OMA.R_oeis_a007377_R1_H2_R2
