import OMAStatements.S_arxiv_2607_25760

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760.main := by
  intro V _ μ W L hL f g lam nu hne hf hg
  have h1 : lam * (∫ x, f.1 x * g.1 x ∂μ) = ∫ x, (L f).1 x * g.1 x ∂μ := by
    rw [← integral_const_mul, hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change lam * (f.1 x * g.1 x) = (lam * f.1 x) * g.1 x
    ring
  have h2 : nu * (∫ x, f.1 x * g.1 x ∂μ) = ∫ x, f.1 x * (L g).1 x ∂μ := by
    rw [← integral_const_mul, hg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change nu * (f.1 x * g.1 x) = f.1 x * (nu * g.1 x)
    ring
  have h3 : (lam - nu) * (∫ x, f.1 x * g.1 x ∂μ) = 0 := by
    have h12 : lam * (∫ x, f.1 x * g.1 x ∂μ) = nu * (∫ x, f.1 x * g.1 x ∂μ) :=
      h1.trans ((hL f g).trans h2.symm)
    rw [sub_mul, h12, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h
