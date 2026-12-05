import OMAStatements.S_arxiv_2501_11654
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hderiv hweak
  have hzero : ∀ t ∈ Ici (0 : ℝ), dB t + curl (E t) = 0 := by
    intro t ht
    have h := hweak t ht (dB t + curl (E t))
    rw [← inner_add_left, inner_self_eq_zero] at h
    exact h
  have hdivconst : ∀ t ∈ Ici (0 : ℝ), div (B t) = div B₀ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have hcont : ContinuousOn (fun s => div (B s)) (Icc 0 t) := by
      intro s hs
      have := (hderiv s hs.1).continuousWithinAt
      exact (div.continuous.continuousAt.comp_continuousWithinAt this).mono Icc_subset_Ici_self
    have hd : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun s => div (B s)) 0 (Ici s) s := by
      intro s hs
      have h1 := (hderiv s hs.1).mono (Ici_subset_Ici.2 hs.1)
      have h2 := div.hasFDerivAt.comp_hasDerivWithinAt s h1
      have h3 : div (dB s) = 0 := by
        have := hzero s hs.1
        rw [add_eq_zero_iff_eq_neg] at this
        rw [this, map_neg, hcomplex, neg_zero]
      rw [h3] at h2
      exact h2
    have := constant_of_has_deriv_right_zero hcont hd t ⟨ht0, le_rfl⟩
    rw [this, hB₀]
  intro t ht
  have h2 := hdivconst t ht
  have h3 : div (B t) = 0 := by rw [h2, hdiv₀]
  exact ⟨hzero t ht, h2, h3, hexact _ h3⟩
