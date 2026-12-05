import OMAStatements.S_mo_144206
import Mathlib

/-! In the repeated-epsilon resolution each differential takes the scalar
coordinate into the nilpotent coordinate. Its kernel and image are both
the augmentation ideal. -/
open OMA.S_mo_144206 TrivSqZeroExt

private theorem action (x : A) : eps * x = inr x.fst := by
  ext <;> simp [eps, fst_mul, snd_mul, MulOpposite.smul_eq_mul_unop]

private theorem kernel (x : A) : eps * x = 0 ↔ x.fst = 0 := by
  rw [action]
  constructor
  · intro h; simpa using congrArg TrivSqZeroExt.snd h
  · intro h; simp [h]

private theorem image (x : A) : (∃ y : A, eps*y = x) ↔ x.fst = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; simp [action]
  · intro h
    refine ⟨inl x.snd, ?_⟩
    rw [action]; ext <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  refine ⟨?_, (kernel eps).mpr (by rfl), fun x => (kernel x).trans (image x).symm, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    norm_num [eps] at this
  · intro x hx h
    exact one_ne_zero (hx ▸ (kernel x).mp h)
