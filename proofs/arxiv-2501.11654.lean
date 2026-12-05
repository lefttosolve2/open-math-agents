import OMAStatements.S_arxiv_2501_11654
import Mathlib

/-!
Testing the weak equation against `dB t + curl (E t)` gives the strong equation. Hence
`div (dB s) = -div (curl (E s)) = 0`, so `s ↦ div (B s)` has zero right derivative on `[0, ∞)`
and is constant there by the mean value theorem; exactness then gives the potential.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hderiv hweak
  have hstrong : ∀ s ∈ Set.Ici (0 : ℝ), dB s + curl (E s) = 0 := by
    intro s hs
    have h := hweak s hs (dB s + curl (E s))
    rw [← inner_add_left] at h
    exact inner_self_eq_zero.mp h
  have hg : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r => div (B r)) 0 (Set.Ici 0) s := by
    intro s hs
    have h1 := div.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
    have h2 : div (dB s) = 0 := by
      rw [eq_neg_of_add_eq_zero_left (hstrong s hs), map_neg, hcomplex, neg_zero]
    rw [h2] at h1
    exact h1
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  have hconst := constant_of_has_deriv_right_zero (f := fun r => div (B r)) (a := 0) (b := t)
    (fun x hx => ((hg x hx.1).continuousWithinAt).mono Set.Icc_subset_Ici_self)
    (fun x hx => (hg x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)) t (Set.right_mem_Icc.mpr ht')
  have hdt : div (B t) = div B₀ := by
    rw [hconst, hB₀]
  refine ⟨hstrong t ht, hdt, hdt.trans hdiv₀, hexact _ (hdt.trans hdiv₀)⟩
