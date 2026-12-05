import OMAStatements.S_mo_449548
import Mathlib

namespace OMA.X_mo_449548
open OMA.S_mo_449548
open scoped InnerProductSpace ComplexConjugate

theorem psi_part (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ψ : Fin 4 → EuclideanSpace ℂ (Fin 2))
    (hψ : ∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) :
    4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 =
      2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) := by
  have h00 : ∀ a, ψ a 0 * conj (ψ a 0) = (1 / 2 : ℂ) * (1 + v a 2) := fun a => by
    have := congrFun (congrFun (hψ a) 0) 0; simpa using this
  have h01 : ∀ a, ψ a 0 * conj (ψ a 1) = (1 / 2 : ℂ) * (v a 0 - v a 1 * Complex.I) := fun a => by
    have := congrFun (congrFun (hψ a) 0) 1; simpa using this
  have h10 : ∀ a, ψ a 1 * conj (ψ a 0) = (1 / 2 : ℂ) * (v a 0 + v a 1 * Complex.I) := fun a => by
    have := congrFun (congrFun (hψ a) 1) 0; simpa using this
  have h11 : ∀ a, ψ a 1 * conj (ψ a 1) = (1 / 2 : ℂ) * (1 - v a 2) := fun a => by
    have := congrFun (congrFun (hψ a) 1) 1; simpa using this
  have hin : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = conj (ψ a 0) * ψ b 0 + conj (ψ a 1) * ψ b 1 := fun a b => by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hre : ∀ a b, ⟪v a, v b⟫_ℝ = v a 0 * v b 0 + v a 1 * v b 1 + v a 2 * v b 2 := fun a b => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  set T := ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ with hTdef
  have key : T * conj T =
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 0)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 0 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 0 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 0)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 0 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 0)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 0)) * (ψ 2 0 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) +
      (ψ 0 1 * conj (ψ 0 1)) * (ψ 1 1 * conj (ψ 1 1)) * (ψ 2 1 * conj (ψ 2 1)) * (ψ 3 1 * conj (ψ 3 1)) := by
    rw [hTdef, hin 0 1, hin 2 3, hin 0 3, hin 2 1]
    simp only [map_add, map_mul, Complex.conj_conj]
    ring
  apply Complex.ofReal_injective
  have hT : ((‖T‖ : ℝ) : ℂ) ^ 2 = T * conj T := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  push_cast
  rw [hT, key]
  beta_reduce at h00 h01 h10 h11 ⊢
  simp only [h00, h01, h10, h11, hre]
  push_cast
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  ring

theorem f_form (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hv : ∀ a, ‖v a‖ = 1) :
    2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) =
      (2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖) ^ 2 + 2 * (‖v 0 + v 3‖ * ‖v 1 + v 2‖) ^ 2
        - (‖v 0 - v 2‖ * ‖v 1 - v 3‖) ^ 2) / 4 := by
  have e1 : ‖v 0 + v 1‖ ^ 2 = 2 + 2 * ⟪v 0, v 1⟫_ℝ := by rw [norm_add_sq_real, hv 0, hv 1]; ring
  have e2 : ‖v 2 + v 3‖ ^ 2 = 2 + 2 * ⟪v 2, v 3⟫_ℝ := by rw [norm_add_sq_real, hv 2, hv 3]; ring
  have e3 : ‖v 0 + v 3‖ ^ 2 = 2 + 2 * ⟪v 0, v 3⟫_ℝ := by rw [norm_add_sq_real, hv 0, hv 3]; ring
  have e4 : ‖v 1 + v 2‖ ^ 2 = 2 + 2 * ⟪v 1, v 2⟫_ℝ := by rw [norm_add_sq_real, hv 1, hv 2]; ring
  have e5 : ‖v 0 - v 2‖ ^ 2 = 2 - 2 * ⟪v 0, v 2⟫_ℝ := by rw [norm_sub_sq_real, hv 0, hv 2]; ring
  have e6 : ‖v 1 - v 3‖ ^ 2 = 2 - 2 * ⟪v 1, v 3⟫_ℝ := by rw [norm_sub_sq_real, hv 1, hv 3]; ring
  rw [mul_pow, mul_pow, mul_pow, e1, e2, e3, e4, e5, e6]
  ring

theorem ptol (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ‖v 0 - v 2‖ * ‖v 1 - v 3‖ ≤ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ + ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (v 0) (-v 1) (v 2) (-v 3)
  simp only [dist_eq_norm, sub_neg_eq_add] at h
  have a1 : ‖-v 1 + v 3‖ = ‖v 1 - v 3‖ := by rw [← norm_neg]; congr 1; abel
  have a2 : ‖-v 1 - v 2‖ = ‖v 1 + v 2‖ := by rw [← norm_neg]; congr 1; abel
  rw [a1, a2] at h
  linarith

theorem sol : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀ a, ‖v a‖ = 1) →
    ∀ f : ℝ, f = 2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) →
    (∀ ψ : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) →
      4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = f) ∧
    0 ≤ f ∧
    (f = 0 ↔ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = ‖v 0 + v 3‖ * ‖v 1 + v 2‖ ∧
      ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖)) := by
  intro v hv f hf
  have hform := f_form v hv
  have hD := ptol v
  set P := ‖v 0 + v 1‖ * ‖v 2 + v 3‖
  set Q := ‖v 0 + v 3‖ * ‖v 1 + v 2‖
  set D := ‖v 0 - v 2‖ * ‖v 1 - v 3‖
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hsq : D ^ 2 ≤ (P + Q) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  refine ⟨fun ψ hψ => by rw [hf]; exact psi_part v ψ hψ, ?_, ?_⟩
  · rw [hf, hform]
    nlinarith [sq_nonneg (P - Q)]
  · constructor
    · intro h0
      rw [hf, hform] at h0
      have hPQ : P = Q := by nlinarith [sq_nonneg (P - Q)]
      refine ⟨hPQ, ?_⟩
      have : D ^ 2 = (2 * P) ^ 2 := by rw [← hPQ] at h0; nlinarith
      have h2P : 0 ≤ 2 * P := by positivity
      nlinarith [sq_nonneg (D - 2 * P), sq_nonneg (D + 2 * P)]
    · rintro ⟨h1, h2⟩
      rw [hf, hform, ← h1, h2]
      ring

end OMA.X_mo_449548

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := OMA.X_mo_449548.sol
