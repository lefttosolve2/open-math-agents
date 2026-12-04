import OMAStatements.S_arxiv_2509_06610

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev hsum hne hp hμ hτ
  let S := ∑ i, (1 / ev i - 1)
  let T := ∑ i, (1 / ev i - 1)^2 * ev i
  have hST : T = S := by
    calc
      T = ∑ i : Fin 3, (1 / ev i - 1 + (ev i - 1)) := by
        apply sum_congr rfl
        intro i _
        field_simp [(hev i).ne'] <;> ring
      _ = S := by simp [S,sum_add_distrib,sum_sub_distrib,hsum]
  obtain ⟨i,hi⟩ := hne
  have hpos : 0 < T := by
    apply sum_pos'
    · intro j _
      exact mul_nonneg (sq_nonneg _) (hev j).le
    · refine ⟨i,mem_univ _,mul_pos (sq_pos_of_ne_zero ?_) (hev i)⟩
      exact fun e => hi (by have h := sub_eq_zero.mp e; field_simp [(hev i).ne'] at h; linarith)
  change (-(p/(2*μ))*S = -(1/τ)*T) ↔ _
  rw [hST] at hpos ⊢
  constructor
  · intro h
    have e := mul_right_cancel₀ hpos.ne' h
    field_simp [hμ.ne',hτ.ne'] at e
    apply (eq_div_iff hp.ne').mpr
    linarith
  · intro h
    rw [h]
    field_simp [hp.ne',hμ.ne'] <;> ring
