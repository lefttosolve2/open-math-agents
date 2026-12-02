import OMAStatements.S_mo_490873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  have hmul : ∀ (f g : MonoidAlgebra ℤ G) (x : G),
      (f * g).coeff x = ∑ h : G, f.coeff h * g.coeff (h⁻¹ * x) := by
    intro f g x
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    intro i
    exact zero_mul _
  constructor
  · intro A f g hf hg a ha x
    rw [hmul, hmul]
    refine ((Equiv.sum_comp a.toEquiv
      (fun h => f.coeff h * g.coeff (h⁻¹ * a x))).symm).trans ?_
    refine Finset.sum_congr rfl ?_
    intro h _
    show f.coeff (a h) * g.coeff ((a h)⁻¹ * a x) = f.coeff h * g.coeff (h⁻¹ * x)
    rw [← map_inv a h, ← map_mul a, hf a ha h, hg a ha (h⁻¹ * x)]
  · intro H f g hf hg h₁ hh₁ h₂ hh₂ x
    rw [hmul, hmul]
    refine ((Equiv.sum_comp (Equiv.mulLeft h₁)
      (fun h => f.coeff h * g.coeff (h⁻¹ * (h₁ * x * h₂)))).symm).trans ?_
    refine Finset.sum_congr rfl ?_
    intro h _
    show f.coeff (h₁ * h) * g.coeff ((h₁ * h)⁻¹ * (h₁ * x * h₂))
      = f.coeff h * g.coeff (h⁻¹ * x)
    have e1 : f.coeff (h₁ * h) = f.coeff h := by
      have h0 := hf h₁ hh₁ 1 H.one_mem h
      rwa [mul_one] at h0
    have e : (h₁ * h)⁻¹ * (h₁ * x * h₂) = 1 * (h⁻¹ * x) * h₂ := by group
    rw [e1, e, hg 1 H.one_mem h₂ hh₂]
