import OMAStatements.S_mo_402419
import Mathlib

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro h a
    have he := congrArg SemidirectProduct.left
      (h (inl a) (inr (Multiplicative.ofAdd 1)) :
        (inl a : A ⋊[φ] Multiplicative (ZMod 2)) * inr (Multiplicative.ofAdd 1) =
          inr (Multiplicative.ofAdd 1) * inl a)
    have ha : a = a⁻¹ := by simpa [hφ] using he
    calc
      a*a = a*a⁻¹ := congrArg (a * ·) ha
      _ = 1 := mul_inv_cancel a
  · intro ha
    have hval : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd 1 := by
      decide +kernel
    have hinv (a : A) : a⁻¹ = a := by
      calc
        a⁻¹ = a⁻¹ * (a*a) := by rw [ha, mul_one]
        _ = a := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hfix (t : Multiplicative (ZMod 2)) (a : A) : φ t a = a := by
      rcases hval t with rfl | rfl
      · simp
      · simpa [hφ] using hinv a
    intro x y
    apply SemidirectProduct.ext
    · simp [hfix, mul_comm]
    · simp [mul_comm]
