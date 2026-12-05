import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  have key : ∀ (A B : Set X), interior (closure A) = A → interior (closure B) = B →
      μ (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB h
    have hAo : IsOpen A := hA ▸ isOpen_interior
    have ho : IsOpen (A \ closure B) := hAo.sdiff isClosed_closure
    have h0 : μ (A \ closure B) = 0 :=
      measure_mono_null (diff_subset_diff_right subset_closure) h
    have he : A \ closure B = ∅ := (ho.measure_eq_zero_iff μ).1 h0
    have hsub : A ⊆ closure B := diff_eq_empty.1 he
    rw [← hB]
    exact interior_maximal hsub hAo
  exact Subset.antisymm (key U V hU hV h1) (key V U hV hU h2)
