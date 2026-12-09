import OMAStatements.S_mo_427994
import Mathlib

-- Problem: mo-427994
-- Upstream: https://mathoverflow.net/questions/427994
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux427994
open OMA.S_mo_427994 MvPolynomial

theorem px5 : pderiv 0 (X 0 ^ 5 : MvPolynomial (Fin 2) ℂ) = 5 * X 0 ^ 4 := by
  simp [Derivation.leibniz_pow]; try ring
theorem py5 : pderiv 1 (X 0 ^ 5 : MvPolynomial (Fin 2) ℂ) = 0 := by
  simp [Derivation.leibniz_pow]
theorem px32 : pderiv 0 (X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = 3 * X 0 ^ 2 * X 1 ^ 2 := by
  simp [Derivation.leibniz, Derivation.leibniz_pow]; try ring
theorem py32 : pderiv 1 (X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = 2 * X 0 ^ 3 * X 1 := by
  simp [Derivation.leibniz, Derivation.leibniz_pow]; try ring

theorem act_f (a b c : ℂ) : act a b c f =
    C (5 * a) * X 0 ^ 5 + C a * (X 0 ^ 3 * X 1 ^ 2) + C (2 * b + 5 * c) * (X 0 ^ 4 * X 1) +
      C (3 * c) * (X 0 ^ 2 * X 1 ^ 3) := by
  unfold act f
  simp only [map_add, px5, py5, px32, py32, smul_eq_C_mul, map_mul]
  ring_nf
  try simp only [map_ofNat]
  try ring

end OMA.Aux427994

open OMA.Aux427994 OMA.S_mo_427994 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_427994.main := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · unfold act; simp only [px5, py5, smul_eq_C_mul]; simp; rw [map_ofNat C 5]; ring
  · unfold act; simp only [px32, py32, smul_eq_C_mul]; simp; ring
  · intro a b c l h
    rw [act_f] at h
    have ev : ∀ x y : ℂ, 5 * a * x ^ 5 + a * (x ^ 3 * y ^ 2) + (2 * b + 5 * c) * (x ^ 4 * y) +
        3 * c * (x ^ 2 * y ^ 3) = l * (x ^ 5 + x ^ 3 * y ^ 2) := by
      intro x y
      have := congrArg (eval ![x, y]) h
      simp [f, smul_eq_C_mul] at this
      linear_combination this
    have e1 := ev 1 0
    have e2 := ev 1 1
    have e3 := ev 1 (-1)
    have e4 := ev 1 2
    norm_num at e1 e2 e3 e4
    have ha : a = 0 := by linear_combination (e2 + e3 - 4 * e1) / (-8)
    subst ha
    have hc : c = 0 := by linear_combination (e4 - 2 * e2 - e1) / 18
    subst hc
    refine ⟨rfl, ?_, rfl⟩
    linear_combination e2 / 2 - e1
