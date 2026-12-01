import OMAStatements.S_arxiv_1804_05047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047.main := by
  intro q a hq
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℚ) ≠ 0 := hqpos.ne'
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hterm : ∀ i : ℕ, (((q : ℚ) ^ 2 - 1) * (q : ℚ) ^ (2 * i)) / (((q : ℚ) + 1) * (q : ℚ) ^ i)
      = ((q : ℚ) - 1) * (q : ℚ) ^ i := by
    intro i
    rw [div_eq_iff (mul_ne_zero hq1 (pow_ne_zero _ hq0)), pow_mul]
    ring
  constructor
  · rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  · rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
    ring
