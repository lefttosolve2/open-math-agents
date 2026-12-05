import OMAStatements.S_arxiv_2208_11795
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV hUV hVU
  have sub : ∀ A B : Set X, interior (closure A) = A → interior (closure B) = B →
      μ (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB hAB
    have hAo : IsOpen A := hA ▸ isOpen_interior
    have h1 : A \ closure B = ∅ := by
      have ho : IsOpen (A \ closure B) := hAo.sdiff isClosed_closure
      apply (ho.measure_eq_zero_iff μ).mp
      exact MeasureTheory.measure_mono_null (Set.diff_subset_diff_right subset_closure) hAB
    have h2 : A ⊆ closure B := Set.diff_eq_empty.mp h1
    rw [← hB]
    exact interior_maximal h2 hAo
  exact Set.Subset.antisymm (sub U V hU hV hUV) (sub V U hV hU hVU)
