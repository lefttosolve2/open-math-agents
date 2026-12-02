import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

open OMA.S_arxiv_2609_15591

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V _ _ G _ hG hB
  obtain ⟨σ,hσ,hν⟩ := h d hd V G hG hB
  refine ⟨σ,hσ,?_⟩
  intro μ hμ
  have hμ2 : μ^2 ≤ 4 * ((d : ℝ) - 1) := hν _ (hμ.pow 2)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs := Real.sq_sqrt (sub_nonneg.mpr hd')
  have hA : |μ|^2 ≤ (2 * Real.sqrt ((d : ℝ)-1))^2 := by rw [sq_abs]; nlinarith
  by_contra! hb
  exact (not_lt_of_ge hA) (pow_lt_pow_left₀ hb (by positivity) (by decide))
