import OMAStatements.S_arxiv_2610_35319
import Mathlib

open OMA.S_arxiv_2610_35319


theorem X_main : ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E) (D : F →L[ℝ] F) (C : E →L[ℝ] F)
    (S : ℝ → E →L[ℝ] F) (u : ℝ → E) (v : ℝ → F) (t : ℝ)
    (force : E) (Sdot : E →L[ℝ] F),
    HasDerivAt u (A (u t) + force) t →
    HasDerivAt v (D (v t) + C (u t)) t →
    HasDerivAt S Sdot t →
    Sdot + (S t).comp A - D.comp (S t) = -C →
    HasDerivAt (fun s => v s + S s (u s))
      (D (v t + S t (u t)) + S t force) t := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hsyl
  have h := hv.add (hS.clm_apply hu)
  convert h using 1
  swap
  have e : Sdot (u t) = (-C) (u t) - (S t).comp A (u t) + D.comp (S t) (u t) := by
    rw [← hsyl]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    abel
  rw [e]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_add]
  abel
  rfl


theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := X_main
