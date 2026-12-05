import OMAStatements.S_arxiv_2610_35319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hrel
  have h1 := hS.clm_apply hu
  have h2 := hv.add h1
  have h3 : Sdot (u t) + S t (A (u t)) - D (S t (u t)) = -C (u t) := by
    have := congrArg (fun T : E →L[ℝ] F => T (u t)) hrel
    simpa using this
  have h4 : C (u t) = -(Sdot (u t) + S t (A (u t)) - D (S t (u t))) := by
    rw [h3]; simp
  have h5 : D (v t + S t (u t)) + S t force
      = D (v t) + C (u t) + (Sdot (u t) + S t (A (u t) + force)) := by
    simp only [map_add]
    rw [h4]
    abel
  rw [h5]
  exact h2
