import OMAStatements.S_mo_337663
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨fun x y => ⟨by simp, ?_⟩, fun x y u v _ h => by linarith, by norm_num⟩
  have : ∀ s : ℝ, deriv (fun t : ℝ => -t) s = -1 := fun s => by
    rw [deriv_neg']
  rw [this, this]; norm_num
