import OMAStatements.S_arxiv_2208_11795
import Mathlib

/-!
Let `A`, `B` be regular open sets with `μ (A \ B) = 0`. The set `A \ closure B` is open and
contained in `A \ B`, so it has measure zero and is therefore empty. Hence `A ⊆ closure B`, and
since `A` is open, `A ⊆ interior (closure B) = B`. Apply this in both directions.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  have key : ∀ A B : Set X, interior (closure A) = A → interior (closure B) = B →
      μ (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB h
    have hAo : IsOpen A := by
      rw [← hA]
      exact isOpen_interior
    have ho : IsOpen (A \ closure B) := hAo.sdiff isClosed_closure
    have h0 : μ (A \ closure B) = 0 :=
      MeasureTheory.measure_mono_null (Set.sdiff_subset_sdiff_right subset_closure) h
    have he : A \ closure B = ∅ := (ho.measure_eq_zero_iff (μ := μ)).mp h0
    have hsub : A ⊆ closure B := Set.sdiff_eq_empty.mp he
    rw [← hB]
    exact interior_maximal hsub hAo
  exact Set.Subset.antisymm (key U V hU hV h1) (key V U hV hU h2)
