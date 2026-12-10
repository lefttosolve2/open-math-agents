import OMAStatements.S_oeis_a212958
import Mathlib

open OMA.S_oeis_a212958

lemma pc2 : pairCount 2 = 6 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have h1 := (h 2 le_rfl).2
  rw [pc2] at h1
  norm_num at h1
