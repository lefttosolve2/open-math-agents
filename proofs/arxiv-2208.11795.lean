import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory Set

namespace OMA.S_arxiv_2208_11795

lemma sub_of {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (U V : Set X)
    (hU : interior (closure U) = U) (hV : interior (closure V) = V) (h : μ (U \ V) = 0) :
    U ⊆ V := by
  have hUo : IsOpen U := by rw [← hU]; exact isOpen_interior
  have hopen : IsOpen (U \ closure V) := hUo.sdiff isClosed_closure
  have hz : μ (U \ closure V) = 0 :=
    measure_mono_null (diff_subset_diff_right subset_closure) h
  have hemp : U \ closure V = ∅ := hopen.measure_eq_zero_iff μ |>.mp hz
  have hsub : U ⊆ closure V := diff_eq_empty.mp hemp
  rw [← hV, ← interior_eq_iff_isOpen.mpr hUo]
  exact interior_mono hsub

end OMA.S_arxiv_2208_11795

open OMA.S_arxiv_2208_11795 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  exact Subset.antisymm (sub_of μ U V hU hV h1) (sub_of μ V U hV hU h2)
