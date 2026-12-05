import OMAStatements.S_arxiv_1812_10258
import Mathlib

open OMA.S_arxiv_1812_10258 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((1 : R), (a : R) * 0) = (1, 0)
    rw [mul_zero]
  · intro x y
    show ((multiply c x y).1, (a : R) * (multiply c x y).2)
      = multiply c' (x.1, (a : R) * x.2) (y.1, (a : R) * y.2)
    refine Prod.ext ?_ ?_
    · rfl
    · show (a : R) * (x.1 * y.2 + x.2 * y.1 + c * x.2 * y.2)
        = x.1 * ((a : R) * y.2) + (a : R) * x.2 * y.1 + c' * ((a : R) * x.2) * ((a : R) * y.2)
      rw [hc]; ring
  · intro x
    show ((-c * x.1, (a : R) * x.1, (a : R) * x.1, (a : R) ^ 2 * x.2) : R × R × R × R)
      = ((a : R) * (-c' * x.1), (a : R) * x.1, (a : R) * x.1, (a : R) * ((a : R) * x.2))
    rw [hc]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
    · show -((a : R) * c') * x.1 = (a : R) * (-c' * x.1)
      ring
    · show (a : R) ^ 2 * x.2 = (a : R) * ((a : R) * x.2)
      ring
  · intro x
    show (↑(a⁻¹) : R) * ((a : R) * x.2) = x.2
    rw [← mul_assoc, Units.inv_mul, one_mul]
  · intro b x
    show (x.1, (b : R) * ((a : R) * x.2)) = (x.1, ((b * a : Rˣ) : R) * x.2)
    rw [Units.val_mul, mul_assoc]
