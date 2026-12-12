import OMAStatements.S_mo_503625
import Mathlib

/-!
All parts are direct computations on integer triples: unfold the definitions and
close each coordinate with `ring`; the non-vanishing of the bracket follows from
the value `f * g` of the contact form on it.
-/

open OMA.S_mo_503625 in
theorem OMA.solution : type_of% @OMA.S_mo_503625.main := by
  have hb : ∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g := by
    intro x f g df2 dg1
    simp only [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, hb, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · intro x
    simp only [alphaForm, X1, X2, X3]
    exact ⟨by ring, by ring, by ring⟩
  · intro x f g df2 dg1 hf hg h
    have h3 := hb x f g df2 dg1
    rw [h] at h3
    have h2 : f * g = 0 := by
      rw [← h3]
      simp only [alphaForm]
      ring
    exact (mul_ne_zero hf hg) h2
  · intro x y z
    show (x, y, z - y * y + y * y) = (x, y, z)
    rw [sub_add_cancel]
  · intro u v w
    show (u, v, w + v * v - v * v) = (u, v, w)
    rw [add_sub_cancel_right]
  · intro u v w
    exact ⟨rfl, rfl, rfl⟩
