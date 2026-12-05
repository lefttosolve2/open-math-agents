import OMAStatements.S_mo_337663
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  have hn : ∀ x : ℝ, deriv (fun t : ℝ => -t) x = -1 := fun x => by simpa using (hasDerivAt_neg x).deriv
  refine ⟨fun x y => ⟨by simp, by rw [hn, hn]; norm_num⟩, fun x y u v _ h => by linear_combination -h, by norm_num⟩
