import OMAStatements.S_mo_483927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483927.main := by
  intro f hf
  have h : (f : ℂ →+* ℂ) = RingHom.id ℂ ∨ (f : ℂ →+* ℂ) = starRingEnd ℂ :=
    Complex.ringHom_eq_id_or_conj_of_continuous (f := (f : ℂ →+* ℂ)) hf
  rcases h with h | h
  · left; intro z; exact congrArg (fun g : ℂ →+* ℂ => g z) h
  · right; intro z; exact congrArg (fun g : ℂ →+* ℂ => g z) h