import OMAStatements.S_arxiv_2509_06610

namespace OMA.P_arxiv_2509_06610

open OMA.S_arxiv_2509_06610
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev_pos hsum hne hp hμ hτ
  have hsum_eq : (∑ i : Fin 3, (1 / ev i - 1) ^ 2 * ev i) = ∑ i : Fin 3, (1 / ev i - 1) := by
    have hterm : ∀ i : Fin 3, (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
      intro i
      have hi : ev i ≠ 0 := (hev_pos i).ne'
      field_simp [hi]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
    simp
  have hS_pos : 0 < ∑ i : Fin 3, (1 / ev i - 1) ^ 2 * ev i := by
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hev_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hdiff_ne : 1 / ev i₀ - 1 ≠ 0 := by
      intro h0
      have h1 : 1 / ev i₀ = 1 := sub_eq_zero.mp h0
      have hi0_ne : ev i₀ ≠ 0 := (hev_pos i₀).ne'
      have : ev i₀ = 1 := by
        have := (div_eq_iff hi0_ne).mp h1
        linarith
      exact hi₀ this
    exact mul_pos (sq_pos_of_ne_zero hdiff_ne) (hev_pos i₀)
  rw [hsum_eq] at hS_pos ⊢
  set S : ℝ := ∑ i : Fin 3, (1 / ev i - 1)
  constructor
  · intro heq
    have hcoeff : p / (2 * μ) = 1 / τ := by
      have h1 : (-(p / (2 * μ)) + 1 / τ) * S = 0 := by linarith
      have h2 : -(p / (2 * μ)) + 1 / τ = 0 := (mul_eq_zero.mp h1).resolve_right hS_pos.ne'
      linarith
    have h2μ : 2 * μ ≠ 0 := by positivity
    have hp_ne : p ≠ 0 := hp.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp [h2μ, hp_ne, hτ_ne] at hcoeff ⊢
    linarith
  · intro hτeq
    rw [hτeq]
    have h2μ : 2 * μ ≠ 0 := by positivity
    have hp_ne : p ≠ 0 := hp.ne'
    field_simp [h2μ, hp_ne]

end OMA.P_arxiv_2509_06610

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main :=
  OMA.P_arxiv_2509_06610.solution
