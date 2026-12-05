import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ hμ U V hU hV hUV hVU
  have hopenU : IsOpen U := by rw [← hU]; exact isOpen_interior
  have hopenV : IsOpen V := by rw [← hV]; exact isOpen_interior
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxV
    have hne : (U \ closure V).Nonempty := by
      by_contra hn
      have hs : U ⊆ closure V := by
        intro y hy
        by_contra hyc
        exact hn ⟨y, hy, hyc⟩
      have hi : U ⊆ interior (closure V) := interior_maximal hs hopenU
      exact hxV (by rw [← hV]; exact hi hx)
    have hpos : μ (U \ closure V) ≠ 0 := hμ.open_pos _ (hopenU.sdiff isClosed_closure) hne
    have hs : U \ closure V ⊆ U \ V := by
      intro z hz
      exact ⟨hz.1, fun hv => hz.2 (subset_closure hv)⟩
    exact hpos (measure_mono_null hs hUV)
  · intro x hx
    by_contra hxU
    have hne : (V \ closure U).Nonempty := by
      by_contra hn
      have hs : V ⊆ closure U := by
        intro y hy
        by_contra hyc
        exact hn ⟨y, hy, hyc⟩
      have hi : V ⊆ interior (closure U) := interior_maximal hs hopenV
      exact hxU (by rw [← hU]; exact hi hx)
    have hpos : μ (V \ closure U) ≠ 0 := hμ.open_pos _ (hopenV.sdiff isClosed_closure) hne
    have hs : V \ closure U ⊆ V \ U := by
      intro z hz
      exact ⟨hz.1, fun hu => hz.2 (subset_closure hu)⟩
    exact hpos (measure_mono_null hs hVU)
