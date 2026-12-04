import OMAStatements.S_arxiv_2509_06610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  have hterm : ∀ i, (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
    intro i
    have := (hpos i).ne'
    field_simp
    ring
  have hzero : ∑ i, (ev i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hS2 : ∑ i, (1 / ev i - 1) ^ 2 * ev i = ∑ i, (1 / ev i - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, hzero, add_zero]
  have hSpos : 0 < ∑ i, (1 / ev i - 1) := by
    rw [← hS2]
    obtain ⟨j, hj⟩ := hne
    have hj0 := (hpos j).ne'
    have hx : 1 / ev j - 1 ≠ 0 := by
      intro h
      apply hj
      field_simp at h
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hpos i).le)
      ⟨j, Finset.mem_univ _, mul_pos (by positivity) (hpos j)⟩
  constructor
  · intro h
    rw [hS2] at h
    have h2 : p / (2 * μ) = 1 / τ := by
      have := mul_right_cancel₀ hSpos.ne' (by linarith : (p / (2 * μ)) * (∑ i, (1 / ev i - 1)) =
        (1 / τ) * (∑ i, (1 / ev i - 1)))
      exact this
    field_simp at h2
    field_simp
    linarith
  · intro h
    rw [hS2, h]
    field_simp