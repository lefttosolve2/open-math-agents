import OMAStatements.S_arxiv_2607_25760
import Mathlib

/-!
Apply the symmetry hypothesis to the two eigenfunctions: `lam * ∫ f g = nu * ∫ f g`, and
`lam ≠ nu`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760.main := by
  intro V _ μ W L hsym f g lam nu hne hf hg
  have h := hsym f g
  rw [hf, hg] at h
  have e1 : ∀ x, (lam • f).1 x * g.1 x = lam * (f.1 x * g.1 x) := by
    intro x
    show (lam * f.1 x) * g.1 x = lam * (f.1 x * g.1 x)
    ring
  have e2 : ∀ x, f.1 x * (nu • g).1 x = nu * (f.1 x * g.1 x) := by
    intro x
    show f.1 x * (nu * g.1 x) = nu * (f.1 x * g.1 x)
    ring
  simp only [e1, e2] at h
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  have h3 : (lam - nu) * ∫ x, f.1 x * g.1 x ∂μ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0
