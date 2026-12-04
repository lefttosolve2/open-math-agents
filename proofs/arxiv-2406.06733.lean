import OMAStatements.S_arxiv_2406_06733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H hH
  have key : ∀ a : E, a ≠ 0 → ‖H a‖ < ‖a‖ := by
    intro a ha
    have h1 := hH a ha
    have h2 : inner ℝ a (-J (H a)) ≤ ‖a‖ * ‖-J (H a)‖ := real_inner_le_norm _ _
    rw [norm_neg, LinearIsometry.norm_map] at h2
    have h3 : 0 ≤ ‖H a‖ := norm_nonneg _
    nlinarith
  refine ⟨key, ?_⟩
  intro hc
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hHH : H (H a) = -a := by
    have := LinearMap.congr_fun hc a
    simpa using this
  have hHa : H a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hHH
    exact ha (neg_eq_zero.mp hHH.symm)
  have e1 := key (H a) hHa
  have e2 := key a ha
  rw [hHH, norm_neg] at e1
  linarith
