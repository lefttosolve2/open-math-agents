import OMAStatements.S_mo_337663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  have h : ∀ z : ℝ, deriv (fun t : ℝ => -t) z = -1 :=
    fun z => ((hasDerivAt_id' z).neg).deriv
  refine ⟨fun x y => ⟨by simp, ?_⟩, fun x y u v _ h2 => by linarith, by norm_num⟩
  rw [h, h]
  norm_num
