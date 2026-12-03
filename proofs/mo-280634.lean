import OMAStatements.S_mo_280634
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  have key : ∀ G : Polynomial ℚ,
      Polynomial.eval 1 ((Polynomial.X - 1)^2 * G) = 0
      ∧ Polynomial.eval 1 (Polynomial.derivative ((Polynomial.X - 1)^2 * G)) = 0
      ∧ Polynomial.eval 1 (Polynomial.derivative (Polynomial.derivative
          ((Polynomial.X - 1)^2 * G))) = 2 * Polynomial.eval 1 G := by
    intro G
    refine ⟨by simp, by simp [Polynomial.derivative_mul, Polynomial.derivative_pow], ?_⟩
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have key3 : ∀ H : Polynomial ℚ, Polynomial.eval 1 (Polynomial.derivative
      (Polynomial.derivative (Polynomial.derivative ((Polynomial.X - 1)^3 * H))))
      = 6 * Polynomial.eval 1 H := by
    intro H
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    left
    norm_num
  have e : OMA.S_mo_280634.f t = (Polynomial.X - 1)^2 * (Polynomial.X * (Polynomial.X-2)
      * (Polynomial.X-3) * (Polynomial.X-4) * (Polynomial.X - Polynomial.C t)) := by
    unfold OMA.S_mo_280634.f
    ring
  have e1 : OMA.S_mo_280634.f 1 = (Polynomial.X - 1)^3 * (Polynomial.X * (Polynomial.X-2)
      * (Polynomial.X-3) * (Polynomial.X-4)) := by
    unfold OMA.S_mo_280634.f
    rw [map_one]
    ring
  obtain ⟨k1, k2, k3⟩ := key (Polynomial.X * (Polynomial.X-2) * (Polynomial.X-3)
    * (Polynomial.X-4) * (Polynomial.X - Polynomial.C t))
  refine ⟨by rw [e]; exact k1, by rw [e]; exact k2, ?_, ?_⟩
  · rw [e, k3]
    simp
    ring
  · rw [e1, key3]
    simp
    norm_num
