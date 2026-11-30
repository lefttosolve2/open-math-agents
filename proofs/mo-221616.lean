import OMAStatements.S_mo_221616

open OMA.S_mo_221616
open scoped BigOperators

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_221616.main := by
  intro a b _ _ _ _ A B C D H hH M N
  have hp (n : ℕ) :
      (let (P, Q, R, S) := blockPowers A B C D n; fromBlocks P Q R S) = H ^ n := by
    induction n with
    | zero =>
      ext i j
      cases i <;> cases j <;> simp [blockPowers, Matrix.one_apply]
    | succ n ih =>
      change (let (P, Q, R, S) := blockPowers A B C D n;
        fromBlocks (P * A + Q * C) (P * B + Q * D) (R * A + S * C) (R * B + S * D)) =
        H ^ (n + 1)
      rw [pow_succ, ← ih]
      unfold H
      rcases blockPowers A B C D n with ⟨P, Q, R, S⟩
      exact (fromBlocks_multiply _ _ _ _ _ _ _ _).symm
  have hMN : M = N := by
    unfold M N
    rw [NormedSpace.exp_eq_tsum ℝ]
    apply tsum_congr
    intro n
    rcases hh : blockPowers A B C D n with ⟨P, Q, R, S⟩
    simpa [hh] using congrArg (fun Z : Matrix (a ⊕ b) (a ⊕ b) ℝ =>
      ((n.factorial : ℝ)⁻¹) • Z) (hp n)
  have hPD : N.PosDef := by
    let K : Matrix (a ⊕ b) (a ⊕ b) ℝ := (1 / 2 : ℝ) • H
    have heq : K + K = H := by unfold K; rw [← add_smul]; norm_num
    have hK : K.IsHermitian := by
      unfold K
      exact hH.smul (by rfl)
    have hE : (NormedSpace.exp K).IsHermitian := hK.exp
    have hpos := PosDef.conjTranspose_mul_self (NormedSpace.exp K)
      (mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp K))
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl K), heq] at hpos
    exact hpos
  have hunit : IsUnit M.toBlocks₁₁.det := by
    rw [hMN]
    exact (isUnit_iff_isUnit_det _).mp (hPD.submatrix Sum.inl_injective).isUnit
  refine ⟨hunit, fun x y z w => ?_⟩
  let P := M.toBlocks₁₁
  let Q := M.toBlocks₁₂
  let R := M.toBlocks₂₁
  let S := M.toBlocks₂₂
  have hM : M = fromBlocks P Q R S := (fromBlocks_toBlocks _).symm
  rw [← hMN]
  conv_lhs => rw [hM, fromBlocks_mulVec]
  rw [fromBlocks_mulVec]
  have pairEq (u u' : a → ℝ) (v v' : b → ℝ) :
      Sum.elim u v = Sum.elim u' v' ↔ u = u' ∧ v = v' := by
    constructor
    · intro e
      exact ⟨funext fun i => congrFun e (Sum.inl i), funext fun i => congrFun e (Sum.inr i)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [pairEq, pairEq]
  have hP : IsUnit P.det := hunit
  change P *ᵥ x + Q *ᵥ y = z ∧ R *ᵥ x + S *ᵥ y = w ↔
    P⁻¹ *ᵥ z + (-(P⁻¹ * Q)) *ᵥ y = x ∧
      (R * P⁻¹) *ᵥ z + (S - R * P⁻¹ * Q) *ᵥ y = w
  have first : P *ᵥ x + Q *ᵥ y = z ↔ P⁻¹ *ᵥ z - P⁻¹ *ᵥ (Q *ᵥ y) = x := by
    constructor
    · intro e
      rw [← e, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec]
      abel
    · intro e
      rw [← e, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec,
        one_mulVec]
      abel
  rw [neg_mulVec, ← mulVec_mulVec, ← sub_eq_add_neg, ← first]
  simp only [← mulVec_mulVec, sub_mulVec]
  constructor
  · rintro ⟨e, e'⟩
    exact ⟨e, by
      rw [← e, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec, mulVec_add, ← e']
      abel⟩
  · rintro ⟨e, e'⟩
    exact ⟨e, by
      rw [← e', ← e, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec, mulVec_add]
      abel⟩
