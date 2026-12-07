import OMAStatements.S_mo_58182
import Mathlib.Tactic

/-!
# Proof for MO 58182 (Closed formula for linear exponential sums)

Writing `Complex.exp (k * c) = (Complex.exp c) ^ k` turns the interval sum over
`Finset.Ico N (N + M + 1)` into the geometric sum `geom_sum_Ico'`.
-/

/-- Proves `OMA.S_mo_58182.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  rw [eq_div_iff (sub_ne_zero.mpr hc)]
  have hcongr : (∑ k ∈ Finset.Ico N (N + M + 1), Complex.exp ((k : ℂ) * c)) * (Complex.exp c - 1) =
      ∑ k ∈ Finset.Ico N (N + M + 1), (Complex.exp c ^ (k + 1) - Complex.exp c ^ k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Complex.exp_nat_mul]
    push_cast
    rw [add_mul, one_mul, Complex.exp_add]
    ring
  rw [hcongr, Finset.sum_Ico_eq_sum_range, show N + M + 1 - N = M + 1 by omega]
  simpa [add_assoc] using Finset.sum_range_sub (fun i => Complex.exp c ^ (N + i)) (M + 1)
