import OMAStatements.S_mo_496887
import Mathlib

/-!
# Disproof for MathOverflow 496887

Disproves the quantum marginal/Bloch-norm positivity criterion at `k = 1` using the 2-qubit maximally entangled Bell state
`ρ = (1/2) |ψ⟩⟨ψ|` for `|ψ⟩ = |00⟩ + |11⟩`:
- `ρ` is rank-1 positive semidefinite with `ρ.trace = 1`, hence not positive definite
  (vanishing on `|01⟩`).
- Its first-qubit marginal is `(1/2) • I₂`, which is positive definite with L² operator norm `1/2`.
- All three second-qubit Pauli expectations `expectation ρ i` vanish, so the Bloch norm is `0 < 1/2`.
-/

namespace OMA.P_mo_496887

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

private noncomputable def bellRho : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / 2 : ℂ) else 0

private lemma bellRho_isHermitian : bellRho.IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellRho, Matrix.conjTranspose_apply]

private lemma sum_fin_two_pow_one (f : Fin (2 ^ 1) → ℂ) :
    (∑ a, f a) = f 0 + f 1 := by
  exact Fin.sum_univ_two (f := f)

private lemma finsupp_double_sum {α : Type*} [Fintype α] (M : Matrix α α ℂ) (x : α →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      ∑ i : α, ∑ j : α, star (x i) * M i j * x j := by
  rw [Finsupp.sum_fintype _ _ (fun i => by simp [Finsupp.sum])]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finsupp.sum_fintype _ _ (fun _ => by simp)

private lemma bellRho_posSemidef : bellRho.PosSemidef := by
  refine ⟨bellRho_isHermitian, fun x => ?_⟩
  have hval : (x.sum fun i xi => x.sum fun j xj => star xi * bellRho i j * xj) =
      (((1 / 2 : ℝ) * Complex.normSq (x (0, 0) + x (1, 1)) : ℝ) : ℂ) := by
    rw [finsupp_double_sum]
    simp only [Fintype.sum_prod_type, sum_fin_two_pow_one, Fin.sum_univ_two, bellRho,
      Matrix.of_apply, Complex.star_def, Complex.normSq_apply]
    norm_num
    apply Complex.ext <;> simp <;> ring
  rw [hval]
  exact_mod_cast mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Complex.normSq_nonneg _)

private lemma bellRho_trace : bellRho.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, sum_fin_two_pow_one,
    Fin.sum_univ_two, bellRho, Matrix.of_apply]
  norm_num

private lemma marginal_bellRho :
    marginal bellRho = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [marginal, bellRho, Fin.sum_univ_two]

private lemma marginal_bellRho_posDef : (marginal bellRho).PosDef := by
  rw [marginal_bellRho]
  refine ⟨?_, fun x hx => ?_⟩
  · ext a a'
    fin_cases a <;> fin_cases a' <;> simp [Matrix.conjTranspose_apply]
  · have hval : (x.sum fun i xi => x.sum fun j xj =>
        star xi * (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) * xj) =
        (((1 / 2 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1)) : ℝ) : ℂ) := by
      rw [finsupp_double_sum]
      simp only [Matrix.smul_apply, Matrix.one_apply, Complex.star_def,
        Complex.normSq_apply]
      norm_num
      apply Complex.ext <;> simp <;> ring
    rw [hval]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    have hns : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
      rcases hx01 with h0 | h1
      · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (x 1)]
      · linarith [Complex.normSq_nonneg (x 0), Complex.normSq_pos.mpr h1]
    exact_mod_cast mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hns

private lemma expectation_bellRho (i : Fin 3) : expectation bellRho i = 0 := by
  fin_cases i <;>
    · simp only [expectation, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        sum_fin_two_pow_one, Fin.sum_univ_two, bellRho, Matrix.of_apply, pauli]
      norm_num

private lemma marginal_bellRho_norm : ‖marginal bellRho‖ = 1 / 2 := by
  rw [marginal_bellRho, norm_smul, norm_one, mul_one]
  norm_num

private lemma bellRho_not_posDef : ¬ bellRho.PosDef := by
  intro hpd
  let x₀ : Qubits 1 →₀ ℂ := Finsupp.single (0, 1) 1
  have hx₀ : x₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hpos := hpd.2 hx₀
  have hzero : (x₀.sum fun i xi => x₀.sum fun j xj => star xi * bellRho i j * xj) = 0 := by
    simp [x₀, Finsupp.sum_single_index, bellRho]
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

private lemma bellRho_hyp_bloch :
    Real.sqrt (∑ i : Fin 3, ‖expectation bellRho i‖ ^ 2) < ‖marginal bellRho‖ := by
  simp only [expectation_bellRho, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, Real.sqrt_zero, marginal_bellRho_norm]
  norm_num

end OMA.P_mo_496887

/-- Disproves the criterion at `k = 1` using the 2-qubit Bell state. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro hmain
  exact OMA.P_mo_496887.bellRho_not_posDef
    (hmain 1 OMA.P_mo_496887.bellRho OMA.P_mo_496887.bellRho_posSemidef
      OMA.P_mo_496887.bellRho_trace OMA.P_mo_496887.marginal_bellRho_posDef
      OMA.P_mo_496887.bellRho_hyp_bloch)
