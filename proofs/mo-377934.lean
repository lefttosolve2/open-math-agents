import OMAStatements.S_mo_377934

open OMA.S_mo_377934
open MvPolynomial

lemma sc_antisymm {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (α β γ : Fin n) :
    sc b α β γ = - sc b β α γ := by
  have h : ⁅b α, b β⁆ = -⁅b β, b α⁆ := (lie_skew _ _).symm
  show b.repr ⁅b α, b β⁆ γ = - b.repr ⁅b β, b α⁆ γ
  rw [h, map_neg, Finsupp.neg_apply]

lemma coadDer_X {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (α γ : Fin n) :
    coadDer b α (X γ) = -∑ β, C (sc b α β γ) * X β := by
  unfold coadDer
  rw [mkDerivation_X]

lemma quad_zero {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (γ : Fin n) :
    ∑ α, X α * coadDer b α (X γ) = 0 := by
  simp only [coadDer_X, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  set S : MvPolynomial (Fin n) ℝ := ∑ α, ∑ β, X α * (C (sc b α β γ) * X β) with hS
  have h2 : S = -S := by
    conv_lhs => rw [hS, Finset.sum_comm]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [sc_antisymm b β α γ, C_neg]
    ring
  have : S = 0 := by
    exact self_eq_neg.mp h2
  rw [this]; simp

theorem OMA.solution : type_of% @OMA.S_mo_377934.main := by
  intro n L _ _ b
  refine ⟨?_, ?_⟩
  · intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [mul_add, Finset.sum_add_distrib, hp, hq]
    | mul_X p i hp =>
      have : ∀ α, coadDer b α (p * X i) = p * coadDer b α (X i) + X i * coadDer b α p := by
        intro α
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
      simp only [this, mul_add, Finset.sum_add_distrib]
      have e1 : ∑ α, X α * (p * coadDer b α (X i)) = p * ∑ α, X α * coadDer b α (X i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        ring
      have e2 : ∑ α, X α * (X i * coadDer b α p) = X i * ∑ α, X α * coadDer b α p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        ring
      rw [e1, e2, quad_zero, hp]; simp
  · constructor
    · intro h x y
      have hc : ∀ α β γ, sc b α β γ = 0 := by
        intro α β γ
        have h0 := h (X γ) α
        rw [coadDer_X] at h0
        have h1 := congrArg (MvPolynomial.coeff (Finsupp.single β 1)) h0
        classical
        simp [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj] at h1
        simpa using h1
      have hb : ∀ α β, ⁅b α, b β⁆ = 0 := by
        intro α β
        apply b.ext_elem
        intro γ
        have := hc α β γ
        unfold sc at this
        simpa using this
      have hx := b.sum_repr x
      have hy := b.sum_repr y
      rw [← hx, ← hy]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, hb, smul_zero, Finset.sum_const_zero]
    · intro h f α
      have : coadDer b α = 0 := by
        apply MvPolynomial.derivation_ext
        intro γ
        rw [coadDer_X]
        have : ∀ β, sc b α β γ = 0 := by
          intro β
          unfold sc
          rw [h]; simp
        simp [this]
      rw [this]; rfl
