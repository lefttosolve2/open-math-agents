import OMAStatements.S_mo_333515
import Mathlib

/-!
# Irreducibility under iterates of a ring automorphism (MathOverflow 333515)

Shows `Irreducible x ↔ ∀ n : ℕ, Irreducible (φ^[n] x)` for any ring automorphism `φ`
of a domain: `n = 0` gives the backward direction, and preserving units and factorizations
along `φ` and `φ.symm` gives the inductive step.
-/

private lemma irreducible_map_ringEquiv {R : Type*} [CommRing R] (φ : R ≃+* R)
    {y : R} (hy : Irreducible y) : Irreducible (φ y) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hyu : IsUnit y := by
      simpa using hu.map φ.symm.toMonoidHom
    exact hy.not_isUnit hyu
  · intro a b hab
    have hyab : y = φ.symm a * φ.symm b := by
      calc y = φ.symm (φ y) := (φ.symm_apply_apply y).symm
        _ = φ.symm (a * b) := by rw [hab]
        _ = φ.symm a * φ.symm b := map_mul φ.symm a b
    rcases hy.isUnit_or_isUnit hyab with ha | hb
    · left; simpa using ha.map φ.toMonoidHom
    · right; simpa using hb.map φ.toMonoidHom

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact irreducible_map_ringEquiv φ ih
  · intro h
    exact h 0
