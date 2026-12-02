import OMAStatements.S_mo_496887
import Mathlib

-- Disproof against the statement in pull request 126158: k = 1 and the Bell state
-- (|00> + |11>)/sqrt 2. Its marginal is I/2 (positive definite), every qubit expectation is 0,
-- but the state is pure, so it is not positive definite.

namespace OMA.S_mo_496887.W
open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

def v : Qubits 1 → ℂ := fun x => if (x.1 : ℕ) = (x.2 : ℕ) then 1 else 0

noncomputable def ρ : Matrix (Qubits 1) (Qubits 1) ℂ := (1 / 2 : ℂ) • vecMulVec v (star v)

theorem sv : star v = v := by
  funext x; simp only [Pi.star_apply, v]; split_ifs <;> simp

theorem ρ_apply (x y : Qubits 1) : ρ x y = (1 / 2 : ℂ) * (v x * v y) := by
  simp [ρ, vecMulVec_apply, sv]

theorem psd : ρ.PosSemidef := by
  unfold ρ
  have h0 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  exact (posSemidef_vecMulVec_self_star v).smul h0

theorem sum2 (f : Fin (2 ^ 1) → ℂ) : ∑ a, f a = f 0 + f 1 := by
  exact Fin.sum_univ_two f

theorem tr : ρ.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, ρ_apply, Fintype.sum_prod_type, sum2, Fin.sum_univ_two, v]
  norm_num

theorem marg : marginal ρ = (1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  ext a a'
  simp only [marginal, ρ_apply, Fin.sum_univ_two, v, Matrix.smul_apply, one_apply]
  fin_cases a <;> fin_cases a' <;> norm_num

theorem expz (i : Fin 3) : expectation ρ i = 0 := by
  simp only [expectation, Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply, ρ_apply,
    Fintype.sum_prod_type, sum2, Fin.sum_univ_two, v]
  fin_cases i <;> simp [pauli]

theorem disp : ¬ (∀ (k : ℕ) (ρ : Matrix (Qubits k) (Qubits k) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → (marginal ρ).PosDef →
    Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ →
    ρ.PosDef) := by
  intro h
  have hm : (marginal ρ).PosDef := by
    have h0 : (0 : ℂ) < 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_lt_real.mpr (by norm_num)
    rw [marg]; exact PosDef.one.smul h0
  have hlt : Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ := by
    simp only [expz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    rw [norm_pos_iff, marg]
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  have hpd := h 1 ρ psd tr hm hlt
  have := hpd.dotProduct_mulVec_pos (x := Pi.single ((0 : Fin (2 ^ 1)), (1 : Fin 2)) 1)
    (by intro h0; have := congrFun h0 ((0 : Fin (2 ^ 1)), (1 : Fin 2)); simp at this)
  have hz : ρ *ᵥ Pi.single ((0 : Fin (2 ^ 1)), (1 : Fin 2)) (1 : ℂ) = 0 := by
    funext x
    rw [Matrix.mulVec, dotProduct_single, mul_one, ρ_apply, Pi.zero_apply]
    simp [v]
  rw [hz, dotProduct_zero] at this
  exact lt_irrefl _ this

end OMA.S_mo_496887.W

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := OMA.S_mo_496887.W.disp
