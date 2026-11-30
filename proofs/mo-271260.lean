import OMAStatements.S_mo_271260
import Mathlib

namespace OMA.P_mo_271260

open OMA.S_mo_271260

abbrev G3 : Type := Equiv.Perm (Fin 3)

lemma torsor (x x' : G3) : ∃! g : G3, g • x = x' := by
  refine ⟨x' * x⁻¹, by simp, ?_⟩
  intro g hg
  rw [← hg]
  simp

lemma key (a b x y : G3) :
    Quot.mk (balancingStep G3 G3 G3) (a * b * x, y)
      = Quot.mk (balancingStep G3 G3 G3) (b * a * x, y) := by
  have h1 : Quot.mk (balancingStep G3 G3 G3) (a * b * x, y)
      = Quot.mk (balancingStep G3 G3 G3) (b * x, a * y) := by
    apply Quot.sound
    exact ⟨a, b * x, y, by simp [mul_assoc], by simp⟩
  have h2 : Quot.mk (balancingStep G3 G3 G3) (b * x, a * y)
      = Quot.mk (balancingStep G3 G3 G3) (x, b * a * y) := by
    apply Quot.sound
    exact ⟨b, x, a * y, by simp, by simp [mul_assoc]⟩
  have h3 : Quot.mk (balancingStep G3 G3 G3) (b * a * x, y)
      = Quot.mk (balancingStep G3 G3 G3) (x, b * a * y) := by
    apply Quot.sound
    exact ⟨b * a, x, y, by simp, by simp⟩
  rw [h1, h2, h3]

end OMA.P_mo_271260

open OMA.S_mo_271260 OMA.P_mo_271260 in
theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro h
  obtain ⟨A, hA, huniq⟩ := h G3 G3 G3 torsor torsor
  let a : G3 := Equiv.swap 0 1
  let b : G3 := Equiv.swap 1 2
  have e1 := hA (a * b) 1 1
  have e2 := hA (b * a) 1 1
  have e3 := key a b 1 1
  simp only [smul_eq_mul] at e1 e2
  obtain ⟨g, -, hg⟩ := huniq (Quot.mk _ ((1 : G3), (1 : G3)))
    (Quot.mk _ (a * b * 1, (1 : G3)))
  have f1 := hg (a * b) e1
  have f2 := hg (b * a) (e2.trans e3.symm)
  have : a * b = b * a := f1.trans f2.symm
  revert this
  decide
