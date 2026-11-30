import OMAStatements.S_arxiv_2611_27331
import Mathlib

open OMA.S_arxiv_2611_27331

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  have hzero : ∀ z : V →ₗ[ℂ] V, z.comp A = 0 →
      (∀ e, z.comp (B e) = (B e).comp z) → z = 0 := by
    intro z hzA hzB
    have hword : ∀ (w : List E) (u : W), z (wordAction (fun e => B e) w (A u)) = 0 := by
      intro w u
      induction w with
      | nil =>
        simpa [wordAction] using LinearMap.congr_fun hzA u
      | cons e tl ih =>
        change z (B e (wordAction (fun e => B e) tl (A u))) = 0
        have hcomm := LinearMap.congr_fun (hzB e) (wordAction (fun e => B e) tl (A u))
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm, ih, map_zero]
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨⟨w, u⟩, rfl⟩
    exact hword w u
  refine ⟨fun g hgA hgB _ => ?_, fun z hzA hzB _ => hzero z hzA hzB⟩
  have hdiff : g.toLinearMap - LinearMap.id = 0 := by
    refine hzero (g.toLinearMap - LinearMap.id) ?_ fun e => ?_
    · ext u
      simpa [sub_eq_zero] using LinearMap.congr_fun hgA u
    · ext v
      have h := LinearMap.congr_fun (hgB e) v
      simp only [LinearMap.comp_apply] at h
      simp [h]
  ext v
  have hv := LinearMap.congr_fun hdiff v
  simpa [sub_eq_zero] using hv
