import OMAStatements.S_mo_221616
import Mathlib
open scoped BigOperators
open Matrix

namespace OMA.X_mo_221616
open OMA.S_mo_221616

theorem bp_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) (n : ℕ) :
    fromBlocks (blockPowers A B C D n).1 (blockPowers A B C D n).2.1
      (blockPowers A B C D n).2.2.1 (blockPowers A B C D n).2.2.2 = (fromBlocks A B C D) ^ n := by
  induction n with
  | zero => simp [blockPowers, fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ← ih, fromBlocks_multiply]
    rfl

theorem vec_lemma {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix a a ℝ) (Q : Matrix a b ℝ) (R : Matrix b a ℝ) (S : Matrix b b ℝ)
    (hP : IsUnit P.det) (x : a → ℝ) (y : b → ℝ) (z : a → ℝ) (w : b → ℝ) :
    (fromBlocks P Q R S *ᵥ Sum.elim x y = Sum.elim z w) ↔
      (fromBlocks P⁻¹ (-(P⁻¹ * Q)) (R * P⁻¹) (S - R * P⁻¹ * Q) *ᵥ Sum.elim z y = Sum.elim x w) := by
  have h1 : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hz, hw⟩
    subst hz hw
    constructor
    · simp only [mulVec_add, neg_mulVec, mulVec_mulVec, h1, one_mulVec]; abel
    · simp only [mulVec_add, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]; abel
  · rintro ⟨hx, hw⟩
    subst hx hw
    constructor
    · simp only [mulVec_add, Matrix.mul_neg, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, h2, Matrix.one_mul, one_mulVec]; abel
    · simp only [mulVec_add, Matrix.mul_neg, neg_mulVec, mulVec_neg, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel

end OMA.X_mo_221616

open OMA.X_mo_221616 in
theorem OMA.solution : type_of% @OMA.S_mo_221616.main := by
  intro a b _ _ _ _ A B C D H hH M N
  have hMN : M = N := by
    simp only [M, N]
    rw [NormedSpace.exp_eq_tsum ℝ]
    congr 1; funext n
    show (n.factorial : ℝ)⁻¹ • fromBlocks (OMA.S_mo_221616.blockPowers A B C D n).1
      (OMA.S_mo_221616.blockPowers A B C D n).2.1
      (OMA.S_mo_221616.blockPowers A B C D n).2.2.1 (OMA.S_mo_221616.blockPowers A B C D n).2.2.2 = _
    rw [bp_eq]
  set E := NormedSpace.exp ((1/2:ℝ) • H) with hE
  have hNE : N = E * E := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num [N]
  have hHs : ((1/2:ℝ) • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hH.eq, star_trivial]
  have hEh : Eᴴ = E := (hHs.exp).eq
  have hEu : IsUnit E := Matrix.isUnit_exp _
  have hpd : N.PosDef := by
    rw [hNE]; nth_rewrite 1 [← hEh]
    exact PosDef.conjTranspose_mul_self E (mulVec_injective_iff_isUnit.mpr hEu)
  have hpd11 : (N.toBlocks₁₁).PosDef := hpd.submatrix Sum.inl_injective
  have hdet : IsUnit (N.toBlocks₁₁).det := isUnit_iff_ne_zero.mpr hpd11.det_pos.ne'
  rw [hMN]
  refine ⟨hdet, ?_⟩
  intro x y z w
  conv_lhs => rw [← fromBlocks_toBlocks N]
  exact vec_lemma _ _ _ _ hdet x y z w
