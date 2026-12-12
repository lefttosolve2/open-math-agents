import OMAStatements.S_oeis_a259934
import Mathlib

open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a ha hr k hk
  have h1 := hr (k + 1) (by omega)
  have h2 := hr (k + 2) (by omega)
  have hs1 : k + 1 - 1 = k := by omega
  have hs2 : k + 2 - 1 = k + 1 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have he : a (k + 2) = a (k + 1) + d (a (k + 1)) := by omega
  rw [← he]
  omega
