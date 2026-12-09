import OMAStatements.S_mo_377934
import Mathlib

-- Problem: mo-377934
-- Upstream: https://mathoverflow.net/questions/377934
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux377934

open MvPolynomial OMA.S_mo_377934

theorem sc_antisymm {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (α β γ : Fin n) :
    sc b α β γ = - sc b β α γ := by
  unfold sc
  rw [show ⁅b α, b β⁆ = -⁅b β, b α⁆ from (lie_skew _ _).symm, map_neg]
  rfl

theorem dsum_apply {n : ℕ} (s : Finset (Fin n))
    (D : Fin n → Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) : (∑ α ∈ s, D α) f = ∑ α ∈ s, D α f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem part1 {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (f : MvPolynomial (Fin n) ℝ) :
    ∑ α, X α * coadDer b α f = 0 := by
  have hE : (∑ α, (X α : MvPolynomial (Fin n) ℝ) • coadDer b α) = 0 := by
    apply MvPolynomial.derivation_ext
    intro γ
    rw [dsum_apply]
    simp only [Derivation.smul_apply, coadDer, mkDerivation_X, Derivation.coe_zero, Pi.zero_apply,
      smul_eq_mul]
    have hT : ∀ T : MvPolynomial (Fin n) ℝ, T = -T → T = 0 := by
      intro T h
      have h2 : (2 : MvPolynomial (Fin n) ℝ) * T = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 two_ne_zero
      · exact h3
    have h : (∑ α, ∑ β, X α * (C (sc b α β γ) * X β) : MvPolynomial (Fin n) ℝ) = 0 := by
      apply hT
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [sc_antisymm b β α γ, C_neg]
      ring
    simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [h, neg_zero]
  have := congrArg (fun D : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ) => D f) hE
  simpa [dsum_apply] using this

theorem part2 {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) :
    (∀ (f : MvPolynomial (Fin n) ℝ) (α : Fin n), coadDer b α f = 0) ↔
      ∀ x y : L, ⁅x, y⁆ = 0 := by
  constructor
  · intro h
    have hsc : ∀ α β γ, sc b α β γ = 0 := by
      intro α β γ
      have h1 := h (X γ) α
      simp only [coadDer, mkDerivation_X] at h1
      have h2 := congrArg (coeff (Finsupp.single β 1)) h1
      simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj] using h2
    have hb : ∀ α β, ⁅b α, b β⁆ = 0 := by
      intro α β
      apply (b.repr.map_eq_zero_iff).mp
      ext γ
      exact hsc α β γ
    intro x y
    calc ⁅x, y⁆ = ⁅∑ i, b.repr x i • b i, ∑ j, b.repr y j • b j⁆ := by
          rw [b.sum_repr, b.sum_repr]
      _ = 0 := by
          simp only [sum_lie, lie_sum, smul_lie, lie_smul, hb, smul_zero, Finset.sum_const_zero]
  · intro h f α
    have hD : coadDer b α = 0 := by
      apply MvPolynomial.derivation_ext
      intro γ
      simp [coadDer, mkDerivation_X, sc, h]
    rw [hD]
    rfl

end OMA.Aux377934

theorem OMA.solution : type_of% @OMA.S_mo_377934.main := by
  intro n L _ _ b
  exact ⟨OMA.Aux377934.part1 b, OMA.Aux377934.part2 b⟩
