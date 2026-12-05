import OMAStatements.S_mo_260997

/-!
# Proof for `mo-260997`

Let `R g := (ρ g ⊗ₖ τ g) ⊗ₖ υ g` be the tensor-product representation of `G` on `(I × J) × K`.
The Reynolds averaging operator `P := |G|⁻¹ • ∑ g : G, R g` satisfies `R g * P = P` for every `g`,
so `P * P = P`, `range P` equals the `G`-fixed subspace, and linearity + multiplicativity of the
Kronecker product trace yields the generalized character sum formula.
-/

namespace OMA.P_mo_260997

open scoped Kronecker Matrix

private lemma kronecker_mul {α β γ δ R : Type*} [Fintype β] [Fintype δ]
    [CommSemiring R] (A : Matrix α β R) (B : Matrix γ δ R)
    {β' δ' : Type*} (C : Matrix β β' R) (D : Matrix δ δ' R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma kronecker_trace {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A : Matrix α α R) (B : Matrix β β R) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma nat_nsmul_eq_cast_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (n : ℕ) (m : M) : n • m = (n : ℂ) • m := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, add_smul, ih]

theorem solution_proof : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  classical
  let R : G → Matrix ((I × J) × K) ((I × J) × K) ℂ := fun g => (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  have hR_mul : ∀ a b : G, R a * R b = R (a * b) := by
    intro a b
    dsimp [R]
    rw [kronecker_mul, kronecker_mul, map_mul, map_mul, map_mul]
  let nG : ℂ := (Fintype.card G : ℂ)
  have hnG : nG ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let P : Matrix ((I × J) × K) ((I × J) × K) ℂ := nG⁻¹ • ∑ g : G, R g
  have hRP : ∀ g : G, R g * P = P := by
    intro g
    dsimp [P]
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    simp_rw [hR_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      change R g *ᵥ (P *ᵥ w) = P *ᵥ w
      rw [Matrix.mulVec_mulVec, hRP g]
    · intro hv
      refine ⟨v, ?_⟩
      have hv' : ∀ g : G, R g *ᵥ v = v := hv
      dsimp [P]
      rw [Matrix.smul_mulVec]
      have hsum : (∑ g : G, R g) *ᵥ v = ∑ g : G, R g *ᵥ v := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        exact Finset.sum_comm
      rw [hsum]
      simp_rw [hv']
      rw [Finset.sum_const, Finset.card_univ, nat_nsmul_eq_cast_smul, smul_smul,
        inv_mul_cancel₀ hnG, one_smul]
  · calc
      P * P = (nG⁻¹ • ∑ g : G, R g) * P := rfl
      _ = nG⁻¹ • ((∑ g : G, R g) * P) := Matrix.smul_mul _ _ _
      _ = nG⁻¹ • ∑ g : G, R g * P := by rw [Matrix.sum_mul]
      _ = nG⁻¹ • ∑ _g : G, P := by
        congr 1
        exact Finset.sum_congr rfl fun g _ => hRP g
      _ = nG⁻¹ • (nG • P) := by
        rw [Finset.sum_const, Finset.card_univ, nat_nsmul_eq_cast_smul]
      _ = P := by rw [smul_smul, inv_mul_cancel₀ hnG, one_smul]
  · intro h k
    have hPmul : P * ((1 ⊗ₖ τ h) ⊗ₖ υ k) =
        nG⁻¹ • ∑ g : G, (ρ g ⊗ₖ τ (g * h)) ⊗ₖ υ (g * k) := by
      dsimp [P]
      rw [Matrix.smul_mul, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp [R]
      rw [kronecker_mul, kronecker_mul, Matrix.mul_one, ← map_mul, ← map_mul]
    rw [hPmul, Matrix.trace_smul, Matrix.trace_sum]
    simp only [smul_eq_mul, kronecker_trace, mul_assoc]
    rfl

end OMA.P_mo_260997

theorem OMA.solution : type_of% @OMA.S_mo_260997.main :=
  OMA.P_mo_260997.solution_proof
