import OMAStatements.S_arxiv_2208_11795

namespace OMA.P_arxiv_2208_11795

open OMA.S_arxiv_2208_11795 MeasureTheory Set

theorem solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV hUV hVU
  have hsub : ∀ (A B : Set X), interior (closure A) = A → interior (closure B) = B →
      μ (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB hAB
    have hA_open : IsOpen A := hA ▸ isOpen_interior
    have hopen : IsOpen (A \ closure B) := hA_open.sdiff isClosed_closure
    have hmeas : μ (A \ closure B) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_right subset_closure) hAB
    have hempty : A \ closure B = ∅ := by
      by_contra hne
      exact (IsOpen.measure_pos μ hopen (Set.nonempty_iff_ne_empty.mpr hne)).ne' hmeas
    have hAcl : A ⊆ closure B := Set.sdiff_eq_empty.mp hempty
    rw [← hB]
    exact interior_maximal hAcl hA_open
  exact Set.Subset.antisymm (hsub U V hU hV hUV) (hsub V U hV hU hVU)

end OMA.P_arxiv_2208_11795

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main :=
  OMA.P_arxiv_2208_11795.solution
