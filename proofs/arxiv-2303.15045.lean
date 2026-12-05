import OMAStatements.S_arxiv_2303_15045
import Mathlib

open OMA.S_arxiv_2303_15045 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hsub hatom hneg hconj hex
  have all : ∀ φ : Formula A, φ ∈ X := by
    intro φ
    induction φ with
    | atom a => exact hatom a
    | neg φ ih => exact hneg φ ih
    | conj φ ψ ih1 ih2 => exact hconj φ ih1 ψ ih2
    | ex m φ ih => exact hex m φ ih
  exact Set.Subset.antisymm hsub (fun φ _ => all φ)
