import OMAStatements.S_mo_337565

namespace OMA.R_mo_337565_R1

open Filter OMA.S_mo_337565
open scoped BigOperators Topology

theorem weightedSum_split (X : ℝ) :
    weightedSum X = (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, term m 1) +
      (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 2 (⌊X⌋₊ / m), term m n) := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  have hdiv : 1 ≤ ⌊X⌋₊ / m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m)).2 (by simpa using hu)
  have hsplit : Finset.Icc 1 (⌊X⌋₊ / m) = insert 1 (Finset.Icc 2 (⌊X⌋₊ / m)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]

/-- Positivity of the convergent Euler product. -/
def H1 : Prop := 0 < leadingConstant

/-- The denominator-one contribution has the full leading term. -/
def H2 : Prop :=
  Tendsto (fun X : ℝ => (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, term m 1) / (X * Real.log X))
    atTop (𝓝 leadingConstant)

/-- The contribution from all larger odd denominators is lower order. -/
def H3 : Prop :=
  Tendsto (fun X : ℝ =>
    (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 2 (⌊X⌋₊ / m), term m n) / (X * Real.log X)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_337565.main := by
  intro hpos hd ho
  refine ⟨hpos, ?_⟩
  have hs := hd.add ho
  simpa only [add_zero, ← add_div, ← weightedSum_split] using hs

end OMA.R_mo_337565_R1
