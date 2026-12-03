import OMAStatements.S_mo_227828

namespace OMA.P_mo_227828
open OMA.S_mo_227828 MeasureTheory
open scoped MeasureTheory

theorem solution : ∀ (μ ν : Measure ℝ) [NullSingletonClass ν] (s : Set ℝ),
    s.Countable → μ sᶜ = 0 → μ ⟂ₘ ν := by
  intro μ ν _ s hs hμ
  exact ⟨sᶜ, hs.measurableSet.compl, hμ, by rw [compl_compl]; exact hs.measure_zero ν⟩

end OMA.P_mo_227828

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := OMA.P_mo_227828.solution
