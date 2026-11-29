import OMAStatements.S_mo_306800
import Mathlib

open OMA.S_mo_306800

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n hn r B
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ‖x‖ < B} = Metric.ball 0 (min r B) := by
    ext x; simp [lt_min_iff]
  rw [hs, EuclideanSpace.volume_ball, Fintype.card_fin]
