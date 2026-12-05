import OMAStatements.S_mo_320157
import Mathlib

open OMA.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP hE
  obtain ⟨hY, hOne, hTerm⟩ := hP
  have hfix : T (e, e) = (e, e) := (hE e).1
  obtain ⟨n, r, hn⟩ := hTerm e e
  have hiter : T^[n] (e, e) = (e, e) := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hfix, ih] 
  rw [hiter] at hn
  exact congrArg Prod.fst hn
