import OMAStatements.S_arxiv_2611_27331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by

  intro E W V _ _ _ _ B A Adual hspan
  have key : ∀ z : V →ₗ[ℂ] V, z.comp A = 0 → (∀ e, z.comp (B e) = (B e).comp z) → z = 0 := by
    intro z hzA hzB
    have hw : ∀ (w : List E) (u : W),
        z (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u)) = 0 := by
      intro w u
      induction w with
      | nil => exact LinearMap.congr_fun hzA u
      | cons e w ih =>
        show z (B e (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u))) = 0
        have h1 := LinearMap.congr_fun (hzB e)
          (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u))
        simp only [LinearMap.comp_apply] at h1
        rw [h1, ih, map_zero]
    apply LinearMap.ext_on hspan
    intro x hx
    obtain ⟨⟨w, u⟩, rfl⟩ := hx
    rw [LinearMap.zero_apply]
    exact hw w u
  refine ⟨?_, ?_⟩
  · intro g hgA hgB _
    have hz := key (g.toLinearMap - LinearMap.id)
      (by rw [LinearMap.sub_comp, hgA, LinearMap.id_comp, sub_self])
      (by
        intro e
        rw [LinearMap.sub_comp, LinearMap.comp_sub, hgB e, LinearMap.id_comp, LinearMap.comp_id])
    ext x
    have h2 := LinearMap.congr_fun hz x
    simpa [sub_eq_zero] using h2
  · intro z hzA hzB _
    exact key z hzA hzB
