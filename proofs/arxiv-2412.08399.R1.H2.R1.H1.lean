import OMAReductions.R_arxiv_2412_08399_R1_H2_R1

/-!
# Rigidity from two opposite endpoint inequalities

Credit: @tyagishubham177

The inverse-count inequalities alone would permit a nontrivial
interval above the critical rank 1 / sqrt 2. The lower bound on
the gap rules out that branch, even at 7 / 10.
-/

theorem OMA.solution : OMA.R_arxiv_2412_08399_R1_H2_R1.H1 := by
  intro r u w h
  obtain ⟨hr, htop, hp, hu, huw, gap, lo, hi⟩ := h
  have up : 0 < u := by linarith
  have wp : 0 < w := lt_of_lt_of_le up huw
  have upper : (2*r-1)*(u-1-r) ≤ r := by
    apply le_of_mul_le_mul_right _ wp
    calc
      (2*r-1)*(u-1-r)*w = (2*r-1)*w*(u-1-r) := by ring
      _ ≤ r*u := hi
      _ ≤ r*w := mul_le_mul_of_nonneg_left huw hr.le
  have cut : r < (7:ℝ)/10 := by
    by_contra! high
    have lower : (7:ℝ)/2 ≤ u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr high) up.le]
    have h₁ : 0 ≤ (2*r-1)*(u-7/2) :=
      mul_nonneg hp.le (sub_nonneg.mpr lower)
    have h₂ : 0 ≤ (r-7/10)*(1-r) :=
      mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr htop)
    nlinarith
  refine ⟨le_antisymm huw ?_, cut⟩
  by_contra! bigger
  have sign : 2*r^2-1 < 0 := by nlinarith
  have neg := mul_neg_of_neg_of_pos sign (sub_pos.mpr bigger)
  nlinarith only [lo, hi, neg]
