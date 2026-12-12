import OMAStatements.S_arxiv_1901_07252
import Mathlib

open OMA.S_arxiv_1901_07252 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_07252.main := by
  intro Q hS _ hQ ω ω'
  have hQ' : ∀ i j, Q (.inr j) (.inl i) = 0 := by
    intro i j
    rw [hS.apply]
    exact hQ i j
  have key : ∀ (i j : Index) (a b : Index × Index),
      (leftPol ω - rightPol ω') i a * wedgePair Q a b * (leftPol ω - rightPol ω') j b
        = leftPol ω i a * wedgePair Q a b * leftPol ω j b
          + rightPol ω' i a * wedgePair Q a b * rightPol ω' j b := by
    intro i j a b
    have c1 : leftPol ω i a * wedgePair Q a b * rightPol ω' j b = 0 := by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      rcases i with i | i <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
        rcases j with j | j <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
        simp [leftPol, rightPol, wedgePair, hQ]
    have c2 : rightPol ω' i a * wedgePair Q a b * leftPol ω j b = 0 := by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      rcases i with i | i <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
        rcases j with j | j <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
        simp [leftPol, rightPol, wedgePair, hQ']
    simp only [Pi.sub_apply]
    linear_combination (-1 : ℂ) * c1 - c2
  have hc : contract Q (leftPol ω - rightPol ω') (leftPol ω - rightPol ω')
      = contract Q (leftPol ω) (leftPol ω) + contract Q (rightPol ω') (rightPol ω') := by
    ext i j
    simp only [contract, Matrix.add_apply, key, Finset.sum_add_distrib]
  unfold theta
  rw [hc, Matrix.add_mul, smul_add]
