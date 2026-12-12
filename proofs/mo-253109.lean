import OMAStatements.S_mo_253109
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic

open OMA.S_mo_253109
open Matrix

namespace OMA.P_mo_253109

variable {r : ℕ}

lemma pair_mul (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) :
    matPairing P y x = y ⬝ᵥ (P *ᵥ x) := by
  simp only [matPairing, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma pair_vec (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) :
    matPairing P y x = (y ᵥ* P) ⬝ᵥ x :=
  (pair_mul P y x).trans (Matrix.dotProduct_mulVec y P x)

lemma perfect_iff (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  let e := (LinearEquiv.piRing ℤ ℤ (Fin r) ℤ).toEquiv
  let f (y : Fin r → ℤ) : (Fin r → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := matPairing P y
      map_add' := by
        intro u v
        simp only [matPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [matPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring }
  have he : e ∘ f = P.vecMul := by
    funext y i
    change matPairing P y (Pi.single i 1) = _
    rw [pair_vec, dotProduct_single_one]
  change Function.Bijective f ↔ _
  rw [← e.comp_bijective, he]
  rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_surjective_iff_isUnit]
  exact ⟨fun h => h.2, fun h => ⟨Matrix.vecMul_injective_of_isUnit
    (Matrix.vecMul_surjective_iff_isUnit.mp h), h⟩⟩

lemma std_eq (i : Fin r) : OMA.S_mo_253109.stdBasis i = Pi.single i (1 : ℤ) := by
  funext j
  simp [OMA.S_mo_253109.stdBasis, Pi.single_apply]

lemma root_data (A : Matrix (Fin r) (Fin r) ℤ) :
    ∃ (Dsc Dad : LusztigRootDatum A),
      Dsc.pairing = 1 ∧ Dsc.coroot = OMA.S_mo_253109.stdBasis ∧ Dad.pairing = 1 ∧ Dad.root = OMA.S_mo_253109.stdBasis ∧
      (∀ y x : Fin r → ℤ,
        matPairing Dad.pairing (A.transpose.mulVec y) x = matPairing A y x ∧
        matPairing Dsc.pairing y (A.mulVec x) = matPairing A y x) := by
  have hp : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) :=
    (perfect_iff _).2 (Or.inl Matrix.det_one)
  refine ⟨⟨1, hp, OMA.S_mo_253109.stdBasis, A.col, ?_⟩, ⟨1, hp, A.row, OMA.S_mo_253109.stdBasis, ?_⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  · intro i j
    simp [pair_mul, std_eq, single_dotProduct, Matrix.col]
  · intro i j
    simp only [pair_mul, Matrix.one_mulVec, std_eq, dotProduct_single_one, Matrix.row]
  · intro y x
    constructor
    · rw [pair_mul, Matrix.one_mulVec, Matrix.mulVec_transpose, pair_vec]
    · rw [pair_mul, Matrix.one_mulVec, pair_mul]

lemma reflections {A : Matrix (Fin r) (Fin r) ℤ}
    (D : LusztigRootDatum A) (i : Fin r) (hi : A i i = 2) (y x : Fin r → ℤ) :
    simpleReflX D i (simpleReflX D i x) = x ∧
    simpleReflY D i (simpleReflY D i y) = y ∧
    matPairing D.pairing (simpleReflY D i y) x = matPairing D.pairing y (simpleReflX D i x) := by
  have hR (v w z : Fin r → ℤ) (c : ℤ) :
      matPairing D.pairing v (w - c • z) =
        matPairing D.pairing v w - c * matPairing D.pairing v z := by
    simp only [pair_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hL (v w z : Fin r → ℤ) (c : ℤ) :
      matPairing D.pairing (v - c • w) z =
        matPairing D.pairing v z - c * matPairing D.pairing w z := by
    simp only [pair_mul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have hh := (D.cartan_eq i i).trans hi
  unfold simpleReflX simpleReflY
  refine ⟨?_, ?_, ?_⟩
  · rw [hR, hh]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hL, hh]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hL, hR, mul_comm (matPairing D.pairing y (D.root i))]

lemma cartan_shift {n : ℕ} (i j : Fin n) :
    cartanAn (n + 1) i.succ j.succ = cartanAn n i j := by
  simp [cartanAn, Fin.val_succ, Nat.add_right_cancel_iff, Nat.add_assoc]

lemma cartan_rec (n : ℕ) :
    (cartanAn (n + 2)).det = 2 * (cartanAn (n + 1)).det - (cartanAn n).det := by
  let A := cartanAn (n + 2)
  let B := A.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  change A.det = _
  have hA : A.submatrix Fin.succ (0 : Fin (n + 2)).succAbove = cartanAn (n + 1) := by
    ext i j
    exact cartan_shift i j
  have hB : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = cartanAn n := by
    ext i j
    simp only [B, A, Matrix.submatrix_apply, Fin.zero_succAbove, Fin.one_succAbove_succ,
      cartan_shift]
  have hBcol (i : Fin n) : B i.succ 0 = 0 := by
    simp [B, A, cartanAn, Fin.one_succAbove_zero, Fin.val_succ]
  have hBdet : B.det = -(cartanAn n).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hB]
    simp [hBcol, B, A, cartanAn, Fin.one_succAbove_zero]
  have hArow (j : Fin n) : A 0 j.succ.succ = 0 := by
    simp [A, cartanAn, Fin.val_succ]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, hA]
  rw [Fin.succ_zero_eq_one]
  change _ + (_ * _ * B.det + _) = _
  rw [hBdet]
  simp [hArow, A, cartanAn, Fin.val_succ, sub_eq_add_neg]

lemma det_cartan (n : ℕ) : (cartanAn n).det = (n : ℤ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.det_fin_zero]
  | one => simp [Matrix.det_fin_one, cartanAn]
  | more n h₀ h₁ =>
    rw [cartan_rec, h₀, h₁]
    push_cast
    ring

end OMA.P_mo_253109

open OMA.P_mo_253109

theorem OMA.solution : type_of% @OMA.S_mo_253109.main := by
  have hb : cartanB2.det = 2 := by decide +kernel
  have hd : cartanD4.det = 4 := by decide +kernel
  have hg : cartanG2.det = 1 := by decide +kernel
  have hf : cartanF4.det = 1 := by decide +kernel
  refine ⟨fun _ => perfect_iff, fun _ => root_data, ?_, ?_, ?_⟩
  · exact fun _ _ h D i => reflections D i (h i)
  · intro n hn
    refine ⟨det_cartan n, ?_⟩
    rw [perfect_iff, det_cartan]
    omega
  · simp [hb, hd, hg, hf, perfect_iff]
