import OMAStatements.S_arxiv_2509_06610
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev hsum hneq hp hμ hτ
  have hterm : ∀ i : Fin 3,
      (1 / ev i - 1) ^ 2 * ev i = 1 / ev i - 2 + ev i := by
    intro i
    have hne : ev i ≠ 0 := ne_of_gt (hev i)
    field_simp [hne]
    ring
  have hident : (∑ i, (1 / ev i - 1)) =
      ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
    calc
      (∑ i, (1 / ev i - 1)) = (∑ i, (1 / ev i)) - 3 := by
        simp only [Finset.sum_sub_distrib]
        norm_num
      _ = (∑ i, (1 / ev i - 2 + ev i)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
        norm_num
        ring
      _ = ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
        apply Finset.sum_congr rfl
        intro i hi
        symm
        exact hterm i
  have hpos : 0 < ∑ i : Fin 3, (1 / ev i - 1) ^ 2 * ev i := by
    apply Finset.sum_pos' (s := Finset.univ)
    · intro j hj
      exact mul_nonneg (sq_nonneg _) (le_of_lt (hev j))
    · obtain ⟨i, hi⟩ := hneq
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hne : ev i ≠ 0 := ne_of_gt (hev i)
      have hdiff : 1 / ev i - 1 ≠ 0 := by
        intro hz
        have hz' : 1 / ev i = 1 := by linarith
        have hz'' := (div_eq_iff hne).mp hz'
        apply hi
        simpa using hz''.symm
      exact mul_pos (sq_pos_of_ne_zero hdiff) (hev i)
  constructor
  · intro heq
    rw [hident] at heq
    have hcoef : p / (2 * μ) = 1 / τ := by
      nlinarith [heq, hpos]
    field_simp at hcoef ⊢
    nlinarith
  · intro htau
    rw [htau]
    rw [hident]
    field_simp
