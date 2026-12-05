import OMAStatements.S_mo_431960
import Mathlib

open OMA.S_mo_431960

theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  let f : B →ₐ[A] A := TrivSqZeroExt.fstHom A A A
  let g : B →ₐ[A] A :=
    { toFun := fun b => b.fst + 2 * b.snd
      map_one' := by simp
      map_zero' := by simp
      map_add' := by
        intro x y
        simp [mul_add]
        ring
      map_mul' := by
        intro x y
        change x.fst * y.fst + 2 * (x.fst * y.snd + x.snd * y.fst) =
          (x.fst + 2 * x.snd) * (y.fst + 2 * y.snd)
        have h : (2 : A) * 2 = 0 := by decide
        linear_combination -x.snd * y.snd * h
      commutes' := by intro a; change a + 2 * 0 = a; ring }
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · exact fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  · intro a
    exact ⟨TrivSqZeroExt.inl a, by change a + 2 * 0 = a; ring⟩
  · intro p hp
    letI : p.IsPrime := hp
    have hz : Ideal.Quotient.mk p (2 : A) = 0 := by
      apply mul_self_eq_zero.mp
      rw [← map_mul]
      exact map_zero _
    apply RingHom.ext
    intro b
    change Ideal.Quotient.mk p b.fst = Ideal.Quotient.mk p (b.fst + 2 * b.snd)
    simp [hz]
  · rintro ⟨h, heq⟩
    have hid (a : A) : h a = a := h.commutes a
    have hz := DFunLike.congr_fun heq (TrivSqZeroExt.inr (1 : A))
    change h (0 + 2 * 1) = 0 at hz
    rw [hid] at hz
    exact (by decide : (0 + 2 * 1 : A) ≠ 0) hz
