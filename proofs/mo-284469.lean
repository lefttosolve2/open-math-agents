import OMAStatements.S_mo_284469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284469.main := by
  intro f _ ⟨s, a, hf⟩
  refine ⟨fun z => ∑ n ∈ s, a n * z ^ n, by fun_prop, by fun_prop, fun t => ?_⟩
  rw [hf t, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [OMA.S_mo_284469.base, OMA.S_mo_284469.halfFrame, OMA.S_mo_284469.mode]
  have e : Complex.exp (↑t * Complex.I) ^ n = (Complex.exp (↑t * Complex.I / 2))⁻¹ *
      Complex.exp ((↑n + 1 / 2) * ↑t * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  rw [e]; ring
