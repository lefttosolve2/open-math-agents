import OMAStatements.S_mo_320157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨_, _, hperm⟩ := hP
  obtain ⟨n, r, hn⟩ := hperm e e
  have hfix : T (e, e) = (e, e) := (he e).1
  have hit : T^[n] (e, e) = (e, e) := Function.iterate_fixed hfix n
  rw [hit] at hn
  exact (Prod.mk.inj hn).1
