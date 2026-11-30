import OMAStatements.S_mo_354277
import Mathlib

namespace OMA.Aux354277

open MvPolynomial OMA.S_mo_354277

/-- The polynomial ring in two variables. -/
abbrev A := MvPolynomial (Fin 2) ℚ

/-- The derivation `x ∂/∂x`. -/
noncomputable def D1 : Derivation ℚ A A := (X 0 : A) • (pderiv 0 : Derivation ℚ A A)

/-- The derivation `∂/∂y`. -/
noncomputable def D2 : Derivation ℚ A A := pderiv 1

lemma D1_apply (a : A) : D1 a = X 0 * pderiv 0 a := rfl

lemma D2_apply (a : A) : D2 a = pderiv 1 a := rfl

lemma D1_X0 : D1 (X 0 : A) = X 0 := by
  rw [D1_apply, pderiv_X_self, mul_one]

lemma D1_X1 : D1 (X 1 : A) = 0 := by
  rw [D1_apply, pderiv_X_of_ne (by decide), mul_zero]

lemma D2_X0 : D2 (X 0 : A) = 0 := by
  rw [D2_apply, pderiv_X_of_ne (by decide)]

lemma D2_X1 : D2 (X 1 : A) = 1 := by
  rw [D2_apply, pderiv_X_self]

lemma hcomm (a : A) : D2 (D1 a) = D1 (D2 a) := by
  have h : ⁅D1, D2⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · change ⁅D1, D2⁆ (X 0 : A) = (0 : Derivation ℚ A A) (X 0)
      rw [Derivation.commutator_apply, D2_X0, D1_X0, D2_X0, map_zero, sub_zero]
      rfl
    · change ⁅D1, D2⁆ (X 1 : A) = (0 : Derivation ℚ A A) (X 1)
      rw [Derivation.commutator_apply, D2_X1, D1_X1, map_zero, sub_zero]
      have : D1 (1 : A) = 0 := Derivation.map_one_eq_zero D1
      rw [this]
      rfl
  have h' := congrArg (fun D : Derivation ℚ A A => D a) h
  simp only [Derivation.commutator_apply] at h'
  have h'' : D1 (D2 a) - D2 (D1 a) = 0 := h'
  linear_combination -h''

/-- The Poisson bracket `{a, b} = x (a_x b_y - a_y b_x)`. -/
noncomputable def br : A →ₗ[ℚ] A →ₗ[ℚ] A :=
  LinearMap.mk₂ ℚ (fun a b => D1 a * D2 b - D2 a * D1 b)
    (fun a a' b => by
      simp only [map_add]
      ring)
    (fun c a b => by
      rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub])
    (fun a b b' => by
      simp only [map_add]
      ring)
    (fun c a b => by
      rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub])

lemma br_apply (a b : A) : br a b = D1 a * D2 b - D2 a * D1 b := rfl

lemma isPoisson : IsPoissonBracket ℚ A br := by
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · rw [br_apply]
    ring
  · simp only [br_apply, map_sub, Derivation.leibniz, smul_eq_mul, hcomm]
    ring
  · simp only [br_apply, Derivation.leibniz, smul_eq_mul]
    ring
  · simp only [br_apply, Derivation.leibniz, smul_eq_mul]
    ring

lemma range_f : Set.range (fun _ : Fin 1 => (X 0 : A)) = {X 0} := Set.range_const

lemma isIdeal : IsPoissonIdeal br (Ideal.span (Set.range (fun _ : Fin 1 => (X 0 : A)))) := by
  intro a ha b
  rw [range_f, Ideal.mem_span_singleton'] at ha ⊢
  obtain ⟨c, rfl⟩ := ha
  refine ⟨(c + D1 c) * D2 b - D2 c * D1 b, ?_⟩
  simp only [br_apply, Derivation.leibniz, smul_eq_mul, D1_X0, D2_X0]
  ring

lemma br_X1_X0 : br (X 1 : A) (X 0) = -X 0 := by
  rw [br_apply, D1_X1, D2_X0, D2_X1, D1_X0]
  ring

lemma br_X0_X0 : br (X 0 : A) (X 0) = 0 := by
  rw [br_apply]
  ring

end OMA.Aux354277

open OMA.Aux354277 OMA.S_mo_354277 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  refine ⟨ℚ, inferInstance, inferInstance, 2, 1, br, fun _ => X 0, isPoisson, isIdeal, ?_, ?_⟩
  · refine ⟨fun i _ _ => if i = 1 then -1 else 0, ?_⟩
    intro i j
    rw [Fin.sum_univ_one]
    fin_cases i
    · simp [br_X0_X0]
    · simp [br_X1_X0]
  · intro Z hZ
    refine ⟨1, 0, 0, ?_⟩
    intro h0
    have h := hZ 1 0
    rw [Fin.sum_univ_one, h0, zero_mul] at h
    have h' : br (X 1 : A) (X 0) = 0 := h
    rw [br_X1_X0, neg_eq_zero] at h'
    exact (X_ne_zero (0 : Fin 2)) h'
