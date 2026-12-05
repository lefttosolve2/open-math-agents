import OMAStatements.S_mo_221616
import Mathlib

open Matrix

theorem OMA.blockPowers_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) (n : ℕ) :
    fromBlocks (OMA.S_mo_221616.blockPowers A B C D n).1 (OMA.S_mo_221616.blockPowers A B C D n).2.1
      (OMA.S_mo_221616.blockPowers A B C D n).2.2.1 (OMA.S_mo_221616.blockPowers A B C D n).2.2.2
      = (fromBlocks A B C D) ^ n := by
  induction n with
  | zero => simp [OMA.S_mo_221616.blockPowers, fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ← ih, fromBlocks_multiply]
    rfl

theorem OMA.exp_posDef {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℝ)
    (hH : H.IsHermitian) : (NormedSpace.exp H).PosDef := by
  set K : Matrix m m ℝ := (2:ℝ)⁻¹ • H with hK
  have hKK : K + K = H := by
    rw [hK, ← add_smul]; norm_num
  have hKh : K.IsHermitian := by
    rw [hK]; unfold Matrix.IsHermitian; rw [conjTranspose_smul, hH.eq]; simp
  have hE : NormedSpace.exp H = (NormedSpace.exp K)ᴴ * NormedSpace.exp K := by
    rw [(Matrix.IsHermitian.exp hKh).eq, ← Matrix.exp_add_of_commute K K (Commute.refl K), hKK]
  rw [hE]
  apply Matrix.PosDef.conjTranspose_mul_self
  exact Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp K)

theorem OMA.ppt {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P Pi : Matrix a a ℝ) (Q : Matrix a b ℝ) (R : Matrix b a ℝ) (S : Matrix b b ℝ)
    (h1 : Pi * P = 1) (h2 : P * Pi = 1) (x : a → ℝ) (y : b → ℝ) (z : a → ℝ) (w : b → ℝ) :
    (P *ᵥ x + Q *ᵥ y = z ∧ R *ᵥ x + S *ᵥ y = w) ↔
    (Pi *ᵥ z + (-(Pi * Q)) *ᵥ y = x ∧ (R * Pi) *ᵥ z + (S - R * Pi * Q) *ᵥ y = w) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · simp [mulVec_add, mulVec_mulVec, neg_mulVec, h1]
    · simp [mulVec_add, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc, h1]
  · rintro ⟨rfl, rfl⟩
    constructor
    · have h3 : P * (Pi * Q) = Q := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      simp [mulVec_add, mulVec_mulVec, neg_mulVec, mulVec_neg, h2, h3]
    · simp only [mulVec_add, mulVec_mulVec, neg_mulVec, mulVec_neg, sub_mulVec, Matrix.mul_assoc]
      abel

theorem OMA.solution : type_of% @OMA.S_mo_221616.main := by
  intro a b _ _ _ _ A B C D H hH M N
  have hMN : M = N := by
    show (∑' n : ℕ, _) = NormedSpace.exp H
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    rw [← OMA.blockPowers_eq A B C D n]
  have hpd : N.PosDef := OMA.exp_posDef H hH
  have hpd11 : (M.toBlocks₁₁).PosDef := by
    rw [hMN]
    exact hpd.submatrix (e := Sum.inl) Sum.inl_injective
  have hdet : IsUnit (M.toBlocks₁₁).det := hpd11.det_pos.ne'.isUnit
  refine ⟨hdet, fun x y z w => ?_⟩
  rw [← hMN]
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Sum.elim_eq_iff, Sum.elim_eq_iff]
  exact OMA.ppt _ _ _ _ _ (nonsing_inv_mul _ hdet) (mul_nonsing_inv _ hdet) x y z w
