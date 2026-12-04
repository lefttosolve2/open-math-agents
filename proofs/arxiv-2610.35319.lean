import OMAStatements.S_arxiv_2610_35319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS h
  have he := congrArg (fun L : E →L[ℝ] F => L (u t)) h
  change Sdot (u t) + S t (A (u t)) - D (S t (u t)) = -C (u t) at he
  have hc := hS.clm_apply hu
  convert hv.add hc using 1
  · congr 1
  · simp only [map_add]
    by_contra h_c; push_neg at h_c
    grind
