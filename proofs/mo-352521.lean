import OMAStatements.S_mo_352521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hcard ⟨v, hv⟩ hconn
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have h2 := (G.mem_neighborFinset _ _).2 h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
    simp [hv] at h2
