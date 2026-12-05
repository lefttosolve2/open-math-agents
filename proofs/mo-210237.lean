import OMAStatements.S_mo_210237
import Mathlib

open Function

universe u

 theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  constructor
  · intro α z step
    let f : ℕ × α → ℕ × α := OMA.S_mo_210237.stepPair step
    have hcoord : ∀ n : ℕ, (f^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => simp [f, OMA.S_mo_210237.stepPair]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp [f, OMA.S_mo_210237.stepPair, ih]
    have hstep : ∀ n : ℕ, (f^[n + 1] (0, z)).2 =
        step n ((f^[n] (0, z)).2) := by
      intro n
      rw [show n + 1 = Nat.succ n by omega, Function.iterate_succ_apply']
      simp [f, OMA.S_mo_210237.stepPair, hcoord]
    have hrec : ∀ n : ℕ, (f^[n] (0, z)).2 = Nat.rec z step n := by
      intro n
      induction n with
      | zero => simp [f, OMA.S_mo_210237.stepPair]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp [f, OMA.S_mo_210237.stepPair, hcoord, ih]
    exact ⟨by simp [f, OMA.S_mo_210237.stepPair], hcoord, hstep, hrec⟩
  · intro α z step n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.rec, Function.iterate_succ_apply', ih]
