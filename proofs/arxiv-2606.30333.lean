import OMAStatements.S_arxiv_2606_30333
import Mathlib

/-!
# arxiv-2606.30333: one-flip local minima of an Ising energy

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2606.30333, Lemma 3.3
(Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury).

Proof sketch. Write `flip s i = s - 2 s_i e_i`. Expanding the quadratic form and using that
`J` is symmetric with zero diagonal gives
`energy (flip s i) - energy s = 2 s_i ∑ j, J i j * s j`,
so the one-flip inequality at `i` is exactly `0 ≤ s_i ∑ j, J i j * s j`.
-/

open OMA.S_arxiv_2606_30333 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_30333.main := by
  intro n J s hsym hdiag _
  have key : ∀ i, energy J (S_arxiv_2606_30333.flip s i) - energy J s = 2 * (s i * ∑ j, J i j * s j) := by
    intro i
    have ht : ∀ j, S_arxiv_2606_30333.flip s i j = s j - 2 * s i * (if j = i then (1 : ℝ) else 0) := by
      intro j
      unfold S_arxiv_2606_30333.flip
      by_cases h : j = i
      · subst h; simp; ring
      · simp [Function.update_of_ne h, h]
    have e1 : ∀ a b, S_arxiv_2606_30333.flip s i a * J a b * S_arxiv_2606_30333.flip s i b =
        s a * J a b * s b
          - 2 * s i * ((if a = i then (1 : ℝ) else 0) * (J a b * s b))
          - 2 * s i * ((s a * J a b) * (if b = i then (1 : ℝ) else 0))
          + 4 * s i ^ 2 * ((if a = i then (1 : ℝ) else 0) *
              ((if b = i then (1 : ℝ) else 0) * J a b)) := by
      intro a b
      rw [ht, ht]
      ring
    have h1 : ∑ a, ∑ b, (if a = i then (1 : ℝ) else 0) * (J a b * s b) =
        ∑ b, J i b * s b := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    have h2 : ∑ a, ∑ b, (s a * J a b) * (if b = i then (1 : ℝ) else 0) =
        ∑ a, J i a * s a := by
      apply Finset.sum_congr rfl
      intro a _
      have h : ∑ b, (s a * J a b) * (if b = i then (1 : ℝ) else 0) = s a * J a i := by
        rw [Finset.sum_eq_single i] <;> simp +contextual
      rw [h, hsym a i]
      ring
    have h3 : ∑ a, ∑ b, (if a = i then (1 : ℝ) else 0) *
        ((if b = i then (1 : ℝ) else 0) * J a b) = 0 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [hdiag]
    have hsum : ∑ a, ∑ b, S_arxiv_2606_30333.flip s i a * J a b * S_arxiv_2606_30333.flip s i b =
        (∑ a, ∑ b, s a * J a b * s b)
          - 2 * s i * (∑ a, ∑ b, (if a = i then (1 : ℝ) else 0) * (J a b * s b))
          - 2 * s i * (∑ a, ∑ b, (s a * J a b) * (if b = i then (1 : ℝ) else 0))
          + 4 * s i ^ 2 * (∑ a, ∑ b, (if a = i then (1 : ℝ) else 0) *
              ((if b = i then (1 : ℝ) else 0) * J a b)) := by
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    unfold energy
    rw [hsum, h1, h2, h3]
    ring
  constructor
  · intro h i
    have h1 := h i
    have h2 := key i
    linarith
  · intro h i
    have h1 := h i
    have h2 := key i
    linarith
