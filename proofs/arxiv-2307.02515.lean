import OMAStatements.S_arxiv_2307_02515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hb hx hy hz ε hε
  have hd : 0 < ε / (3 * C) := by positivity
  have hU : {n | ε / (3 * C) < ‖x n - x₀‖} ⊔ {n | ε / (3 * C) < ‖y n - y₀‖} ⊔
      {n | ε / (3 * C) < ‖z n - z₀‖} ∈ I :=
    I.sup_mem (I.sup_mem (hx _ hd) (hy _ hd)) (hz _ hd)
  refine I.lower ?_ hU
  intro n hn
  by_contra h
  simp only [Set.sup_eq_union, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at h hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have key : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ ε := by
    have : C * (3 * (ε / (3 * C))) = ε := by field_simp
    nlinarith
  linarith [hb n]
