import OMAStatements.S_mo_212518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P _ _ _
  rintro ⟨f, h⟩
  have h1 := h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop] at h1
  obtain ⟨⟨N, K⟩, hNK⟩ := h1
  have h2 := hNK (N, max K ((P N).natDegree + 1))
    (Prod.mk_le_mk.mpr ⟨le_refl _, le_max_left _ _⟩)
  have h3 : (P N).coeff (max K ((P N).natDegree + 1)) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := le_max_right K ((P N).natDegree + 1)
    omega
  dsimp only at h2
  rw [h3, zero_div] at h2
  norm_num at h2
