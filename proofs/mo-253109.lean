import OMAStatements.S_mo_253109
import Mathlib

/-!
Part 1: the pairing is `(y ᵥ* P) ⬝ᵥ x`; surjectivity onto the coordinate functionals gives
a left inverse of `P`, hence a unit determinant; conversely `P⁻¹` inverts the map.
Parts 2-4: direct dot-product identities and bilinearity. Part 5: expansion along the first
row and then the first column gives `det A_{n+2} = 2 det A_{n+1} - det A_n`; the small
Cartan matrices are expanded explicitly.
-/
open OMA.S_mo_253109 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_253109.main := by
  have hmp : ∀ {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ),
      matPairing P y x = y ⬝ᵥ (P *ᵥ x) := by
    intro r P y x
    unfold matPairing
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hmp' : ∀ {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ),
      matPairing P y x = (y ᵥ* P) ⬝ᵥ x := by
    intro r P y x
    rw [hmp, Matrix.dotProduct_mulVec]
  have hdotstd : ∀ {r : ℕ} (v : Fin r → ℤ) (k : Fin r), v ⬝ᵥ OMA.S_mo_253109.stdBasis k = v k := by
    intro r v k
    simp [dotProduct, OMA.S_mo_253109.stdBasis]
  have hstdL : ∀ {r : ℕ} (v : Fin r → ℤ) (k : Fin r), OMA.S_mo_253109.stdBasis k ⬝ᵥ v = v k := by
    intro r v k
    simp [dotProduct, OMA.S_mo_253109.stdBasis]
  have hP1 : ∀ (r : ℕ) (P : Matrix (Fin r) (Fin r) ℤ),
      IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
    intro r P
    rw [← Int.isUnit_iff]
    unfold IsPerfectPairing
    constructor
    · intro hP
      choose Y hY using fun j : Fin r => hP.2 (LinearMap.proj j)
      have hYP : Matrix.of Y * P = 1 := by
        ext j k
        have h := LinearMap.congr_fun (hY j) (OMA.S_mo_253109.stdBasis k)
        change matPairing P (Y j) (OMA.S_mo_253109.stdBasis k) =
          OMA.S_mo_253109.stdBasis k j at h
        rw [hmp', hdotstd] at h
        rw [Matrix.one_apply]
        exact h
      have hdet := congrArg Matrix.det hYP
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hdet)
    · intro hu
      refine ⟨fun y y' h => ?_, fun f => ⟨(fun k => f (OMA.S_mo_253109.stdBasis k)) ᵥ* P⁻¹, ?_⟩⟩
      · have hv : y ᵥ* P = y' ᵥ* P := by
          funext k
          have h1 := LinearMap.congr_fun h (OMA.S_mo_253109.stdBasis k)
          change matPairing P y (OMA.S_mo_253109.stdBasis k) =
            matPairing P y' (OMA.S_mo_253109.stdBasis k) at h1
          rwa [hmp', hmp', hdotstd, hdotstd] at h1
        have h2 := congrArg (fun v => v ᵥ* P⁻¹) hv
        simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hu, Matrix.vecMul_one] at h2
        exact h2
      · refine LinearMap.ext fun x => ?_
        change matPairing P _ x = f x
        rw [hmp', Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hu, Matrix.vecMul_one,
          LinearMap.pi_apply_eq_sum_univ f x]
        unfold dotProduct
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, mul_comm (x k)]
        show f (OMA.S_mo_253109.stdBasis k) * x k = f _ * x k
        congr 2
        exact funext fun j => if_congr eq_comm rfl rfl
  have hA : ∀ (n : ℕ) (i j : Fin n), cartanAn n i j =
      if i.val = j.val then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 :=
    fun _ _ _ => rfl
  have hval : ∀ (n : ℕ) (i j : Fin n),
      (i.val ≠ j.val ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) → cartanAn n i j = 0 := by
    intro n i j h
    have hneg : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
    rw [hA, if_neg h.1, if_neg hneg]
  have hv2 : ∀ (n : ℕ) (i j : Fin n), i.val = j.val → cartanAn n i j = 2 :=
    fun n i j h => by rw [hA, if_pos h]
  have hvm : ∀ (n : ℕ) (i j : Fin n), i.val ≠ j.val →
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → cartanAn n i j = -1 :=
    fun n i j h1 h2 => by rw [hA, if_neg h1, if_pos h2]
  have hshift : ∀ (n : ℕ) (i j : Fin n), cartanAn (n + 1) i.succ j.succ = cartanAn n i j := by
    intro n i j
    rw [hA, hA, Fin.val_succ, Fin.val_succ]
    split_ifs <;> omega
  have hrec : ∀ n : ℕ, (cartanAn (n + 1 + 1)).det =
      2 * (cartanAn (n + 1)).det - (cartanAn n).det := by
    intro n
    have z1 : ((0 : Fin (n + 1 + 1)) : ℕ) = 0 := by simp
    have z2 : ((Fin.succ (0 : Fin (n + 1)) : Fin (n + 1 + 1)) : ℕ) = 1 := by simp
    have h0row : ∀ j : Fin n, cartanAn (n + 1 + 1) 0 j.succ.succ = 0 := by
      intro j
      have z3 : (j.succ.succ : ℕ) = j + 1 + 1 := rfl
      exact hval _ _ _ (by omega)
    have h0col : ∀ j : Fin n, cartanAn (n + 1 + 1) j.succ.succ 0 = 0 := by
      intro j
      have z3 : (j.succ.succ : ℕ) = j + 1 + 1 := rfl
      exact hval _ _ _ (by omega)
    have e00 : cartanAn (n + 1 + 1) 0 0 = 2 := hv2 _ _ _ rfl
    have e01 : cartanAn (n + 1 + 1) 0 (Fin.succ 0) = -1 := hvm _ _ _ (by omega) (by omega)
    have e10 : cartanAn (n + 1 + 1) (Fin.succ 0) 0 = -1 := hvm _ _ _ (by omega) (by omega)
    have e0 : (cartanAn (n + 1 + 1)).submatrix Fin.succ (Fin.succAbove 0) = cartanAn (n + 1) := by
      ext i j
      exact hshift (n + 1) i j
    have e11 : ((cartanAn (n + 1 + 1)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
        (Fin.succAbove 0) (Fin.succAbove 0) = cartanAn n := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero,
        Fin.succ_succAbove_succ, Fin.succAbove_zero, hshift, hshift]
    have e1 : ((cartanAn (n + 1 + 1)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
        -(cartanAn n).det := by
      rw [Matrix.det_succ_column _ 0, Fin.sum_univ_succ]
      simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero, h0col, e10, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      rw [e11]
      simp only [Fin.val_zero]
      ring
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h0row, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [e00, e01, e0, e1, z1, z2]
    ring
  have hdet : ∀ n : ℕ, (cartanAn n).det = (n : ℤ) + 1 ∧
      (cartanAn (n + 1)).det = (n : ℤ) + 1 + 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [Matrix.det_isEmpty]; norm_num, ?_⟩
      show (cartanAn 1).det = _
      rw [Matrix.det_unique, hv2 _ _ _ rfl]
      norm_num
    | succ n ih =>
      refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
      rw [hrec, ih.1, ih.2, Nat.cast_succ]
      ring
  refine ⟨hP1, ?_, ?_, ?_, ?_⟩
  · intro r A
    have hone : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) :=
      (hP1 r 1).mpr (Or.inl Matrix.det_one)
    refine ⟨⟨1, hone, OMA.S_mo_253109.stdBasis, fun j k => A k j, fun i j => ?_⟩,
      ⟨1, hone, fun i k => A i k, OMA.S_mo_253109.stdBasis, fun i j => ?_⟩, rfl, rfl, rfl, rfl,
      fun y x => ⟨?_, ?_⟩⟩
    · rw [hmp, Matrix.one_mulVec, hstdL]
    · rw [hmp, Matrix.one_mulVec, hdotstd]
    · show matPairing (1 : Matrix (Fin r) (Fin r) ℤ) (A.transpose.mulVec y) x = matPairing A y x
      rw [hmp, hmp, Matrix.one_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    · show matPairing (1 : Matrix (Fin r) (Fin r) ℤ) y (A.mulVec x) = matPairing A y x
      rw [hmp, hmp, Matrix.one_mulVec]
  · intro r A hA2 D i y x
    have hcc : matPairing D.pairing (D.coroot i) (D.root i) = 2 :=
      (D.cartan_eq i i).trans (hA2 i)
    have hR : ∀ (u v w : Fin r → ℤ) (c : ℤ), matPairing D.pairing u (v - c • w) =
        matPairing D.pairing u v - c * matPairing D.pairing u w := by
      intro u v w c
      rw [hmp', hmp', hmp', dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hL : ∀ (u w v : Fin r → ℤ) (c : ℤ), matPairing D.pairing (u - c • w) v =
        matPairing D.pairing u v - c * matPairing D.pairing w v := by
      intro u w v c
      rw [hmp, hmp, hmp, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · unfold simpleReflX
      rw [hR, hcc]
      module
    · unfold simpleReflY
      rw [hL, hcc]
      module
    · unfold simpleReflX simpleReflY
      rw [hL, hR]
      ring
  · intro n hn
    refine ⟨(hdet n).1, ?_⟩
    rw [hP1, (hdet n).1]
    omega
  · have hB2 : cartanB2.det = 2 := by
      rw [cartanB2, Matrix.det_fin_two_of]
      norm_num
    have hG2 : cartanG2.det = 1 := by
      rw [cartanG2, Matrix.det_fin_two_of]
      norm_num
    have hD4 : cartanD4.det = 4 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
        Matrix.det_fin_three, Matrix.det_fin_three]
      decide
    have hF4 : cartanF4.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
        Matrix.det_fin_three, Matrix.det_fin_three]
      decide
    refine ⟨hB2, by rw [hP1, hB2]; norm_num, hD4, by rw [hP1, hD4]; norm_num, hG2,
      (hP1 _ _).mpr (Or.inl hG2), hF4, (hP1 _ _).mpr (Or.inl hF4)⟩
