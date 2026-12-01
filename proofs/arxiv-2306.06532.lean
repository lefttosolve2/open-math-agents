import OMAStatements.S_arxiv_2306_06532
import Mathlib

open OMA.S_arxiv_2306_06532

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532.main := by
  intro M N _ _ A C ωA ωC θ φ hθ hφ t li
  have h := (hθ t li.2).add (hφ t li.1)
  refine h.congr_deriv ?_
  simp only [multiplexField, kuramotoField]
  have e1 : ∀ j, θ t j + φ t li.1 - (θ t li.2 + φ t li.1) = θ t j - θ t li.2 := fun j => by ring
  have e2 : ∀ k, θ t li.2 + φ t k - (θ t li.2 + φ t li.1) = φ t k - φ t li.1 := fun k => by ring
  simp only [e1, e2]
  ring
