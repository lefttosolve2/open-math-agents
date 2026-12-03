import OMAStatements.S_arxiv_2501_11654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hderiv hweak
  have h1 : ∀ t ∈ Set.Ici (0 : ℝ), dB t + curl (E t) = 0 := by
    intro t ht
    have h := hweak t ht (dB t + curl (E t))
    rw [← inner_add_left] at h
    exact inner_self_eq_zero.mp h
  have hD : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s => div (B s)) 0 (Set.Ici 0) t := by
    intro t ht
    have h := div.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hz : div (dB t) = 0 := by
      have e : dB t = -curl (E t) := eq_neg_of_add_eq_zero_left (h1 t ht)
      rw [e, map_neg, hcomplex, neg_zero]
    rw [hz] at h
    exact h
  have hconst : ∀ t ∈ Set.Ici (0 : ℝ), div (B t) = div (B 0) := by
    intro t ht
    have hcont : ContinuousOn (fun s => div (B s)) (Set.Icc 0 t) := fun s hs =>
      ((hD s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
    have hder : ∀ x ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt (fun s => div (B s)) 0 (Set.Ici x) x :=
      fun x hx => (hD x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)
    exact constant_of_has_deriv_right_zero hcont hder t ⟨ht, le_refl t⟩
  intro t ht
  have h2 : div (B t) = div B₀ := by rw [hconst t ht, hB₀]
  have h3 : div (B t) = 0 := by rw [h2, hdiv₀]
  exact ⟨h1 t ht, h2, h3, hexact _ h3⟩
