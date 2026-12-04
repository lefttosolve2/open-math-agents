import OMAStatements.S_arxiv_2303_15045
import Mathlib

/-!
By structural induction every formula belongs to `X`, because `X` contains the atoms and is
closed under negation, conjunction and existential quantification. Since `X` is contained in the
set of formed formulas, the two sets are equal.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hsub hatom hneg hconj hex
  have hall : ∀ φ : OMA.S_arxiv_2303_15045.Formula A, φ ∈ X := by
    intro φ
    induction φ with
    | atom a => exact hatom a
    | neg φ ih => exact hneg φ ih
    | conj φ ψ ih1 ih2 => exact hconj φ ih1 ψ ih2
    | ex m φ ih => exact hex m φ ih
  exact Set.Subset.antisymm hsub (fun φ _ => hall φ)
