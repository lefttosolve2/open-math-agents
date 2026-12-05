import OMAStatements.S_arxiv_2509_06610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  have h1 : ∀ i, (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
    intro i
    have := (hpos i).ne'
    field_simp
    ring
  have h0 : (∑ i, (ev i - 1)) = 0 := by
    rw [Fin.sum_univ_three] at hsum ⊢
    linarith
  have hS : (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, (1 / ev i - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, h0, add_zero]
  have hSpos : 0 < ∑ i, (1 / ev i - 1) := by
    rw [← hS]
    obtain ⟨i₀, hi₀⟩ := hne
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (sq_nonneg _) (hpos i).le
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      have hne' : 1 / ev i₀ - 1 ≠ 0 := by
        intro h
        apply hi₀
        have h2 : 1 / ev i₀ = 1 := by linarith
        have h3 := (hpos i₀).ne'
        field_simp at h2
        linarith
      exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))) (hpos i₀)
  rw [hS]
  constructor
  · intro h
    have h2 : p / (2 * μ) = 1 / τ := by
      have h3 : (p / (2 * μ)) * (∑ i, (1 / ev i - 1)) = (1 / τ) * (∑ i, (1 / ev i - 1)) := by
        linarith
      exact mul_right_cancel₀ hSpos.ne' h3
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    rw [eq_div_iff hp.ne']
    linear_combination h2
  · intro h
    subst h
    rw [one_div_div]
