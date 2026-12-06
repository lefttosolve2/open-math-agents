import OMAStatements.S_mo_439620
import Mathlib

open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix

namespace OMA.P439620

open OMA.S_mo_439620

theorem lifted_eq {n : ℕ} (Q R : Mat n) : lifted Q R = symmetricPart (Q * R) := by
  unfold lifted symmetricPart stack exchange
  rw [fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows, transpose_transpose,
    transpose_mul]
  simp

theorem sym_transpose {n : ℕ} (A : Mat n) : (symmetricPart A)ᵀ = symmetricPart A := by
  unfold symmetricPart
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem sym_of_symm {n : ℕ} (A : Mat n) (h : Aᵀ = A) : symmetricPart A = A := by
  unfold symmetricPart
  rw [h, ← two_smul ℝ A, smul_smul]
  norm_num

theorem sym_add {n : ℕ} (A B : Mat n) :
    symmetricPart (A + B) = symmetricPart A + symmetricPart B := by
  unfold symmetricPart
  rw [transpose_add, ← smul_add]
  congr 1
  abel

theorem sym_sub {n : ℕ} (A B : Mat n) :
    symmetricPart (A - B) = symmetricPart A - symmetricPart B := by
  unfold symmetricPart
  rw [transpose_sub, ← smul_sub]
  congr 1
  abel

theorem rank_symm {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : (rankStep c v)ᵀ = rankStep c v := by
  unfold rankStep
  rw [transpose_smul, transpose_vecMulVec]

theorem norm_sym_le {n : ℕ} (M : Mat n) : ‖symmetricPart M‖ ≤ ‖M‖ := by
  unfold symmetricPart
  rw [norm_smul]
  have h := norm_add_le M Mᵀ
  rw [frobenius_norm_transpose] at h
  have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

theorem dot_transpose {n : ℕ} (E : Mat n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Eᵀ *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem dot_sym {n : ℕ} (A : Mat n) (hA : Aᵀ = A) (x w : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ w) = (A *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

/-! Bilinearity of the Frobenius pairing. -/

theorem iF_add_left {n : ℕ} (A B C : Mat n) : innerF (A + B) C = innerF A C + innerF B C := by
  simp [innerF, add_mul, Finset.sum_add_distrib]

theorem iF_sub_left {n : ℕ} (A B C : Mat n) : innerF (A - B) C = innerF A C - innerF B C := by
  simp [innerF, sub_mul, Finset.sum_sub_distrib]

theorem iF_smul_left {n : ℕ} (c : ℝ) (A C : Mat n) : innerF (c • A) C = c * innerF A C := by
  simp [innerF, Finset.mul_sum, mul_assoc]

theorem iF_comm {n : ℕ} (A B : Mat n) : innerF A B = innerF B A := by
  simp [innerF, mul_comm]

theorem iF_add_right {n : ℕ} (A B C : Mat n) : innerF C (A + B) = innerF C A + innerF C B := by
  rw [iF_comm, iF_add_left, iF_comm A, iF_comm B]

theorem iF_sub_right {n : ℕ} (A B C : Mat n) : innerF C (A - B) = innerF C A - innerF C B := by
  rw [iF_comm, iF_sub_left, iF_comm A, iF_comm B]

theorem iF_smul_right {n : ℕ} (c : ℝ) (A C : Mat n) : innerF C (c • A) = c * innerF C A := by
  rw [iF_comm, iF_smul_left, iF_comm]

theorem iF_vv {n : ℕ} (a b c d : Fin n → ℝ) :
    innerF (vecMulVec a b) (vecMulVec c d) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [innerF, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem iF_vv_A {n : ℕ} (a b : Fin n → ℝ) (A : Mat n) :
    innerF (vecMulVec a b) A = a ⬝ᵥ (A *ᵥ b) := by
  simp only [innerF, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem iF_self_nonneg {n : ℕ} (A : Mat n) : 0 ≤ innerF A A := by
  unfold innerF
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))

theorem repair_transpose {n : ℕ} (x r : Fin n → ℝ) : (repair x r)ᵀ = repair x r := by
  unfold repair
  simp only [transpose_sub, transpose_smul, transpose_add, transpose_vecMulVec]
  rw [add_comm (vecMulVec x r)]

theorem repair_mulVec {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) : repair x r *ᵥ x = r := by
  unfold repair
  simp only [sub_mulVec, smul_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [dotProduct_comm r x]
  field_simp
  ring

theorem repair_iF {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    innerF (repair x r) (repair x r) = 2 * (r ⬝ᵥ r) / (x ⬝ᵥ x) - ((x ⬝ᵥ r) / (x ⬝ᵥ x)) ^ 2 := by
  unfold repair
  simp only [iF_sub_left, iF_sub_right, iF_add_left, iF_add_right, iF_smul_left, iF_smul_right,
    iF_vv]
  rw [dotProduct_comm r x]
  field_simp
  ring

end OMA.P439620

open Matrix Finset OMA.P439620 OMA.S_mo_439620 in
open scoped Matrix.Norms.Frobenius Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    refine ⟨lifted_eq Q R, by rw [lifted_eq]; exact sym_transpose _, fun h => ?_⟩
    rw [lifted_eq, sym_of_symm _ h]
  · intro n A B c v
    have : symmetricPart B - (symmetricPart A + rankStep c v) =
        symmetricPart (B - (A + rankStep c v)) := by
      rw [sym_sub, sym_add, sym_of_symm _ (rank_symm c v)]
    rw [this]
    exact norm_sym_le _
  · intro n E κ hE x y
    have h1 := hE x y
    have h2 := hE y x
    have key : x ⬝ᵥ (symmetricPart E *ᵥ y) =
        (1 / 2 : ℝ) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x)) := by
      unfold symmetricPart
      rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dot_transpose, smul_eq_mul]
    rw [key]
    rw [abs_le] at h1 h2 ⊢
    have e : κ * Real.sqrt (y ⬝ᵥ y) * Real.sqrt (x ⬝ᵥ x) =
        κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by ring
    rw [e] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro n A Q R v c δ hA hQR t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hdec : lifted (Q (t + 1)) (R (t + 1)) - A (t + 1) =
          symmetricPart (Q (t + 1) * R (t + 1) - (Q t * R t + rankStep (c t) (v t))) +
          (lifted (Q t) (R t) - A t) := by
        rw [lifted_eq, lifted_eq, hA, sym_sub, sym_add, sym_of_symm _ (rank_symm _ _)]
        abel
      rw [hdec]
      have := norm_add_le (symmetricPart (Q (t + 1) * R (t + 1) - (Q t * R t + rankStep (c t) (v t))))
        (lifted (Q t) (R t) - A t)
      have := norm_sym_le (Q (t + 1) * R (t + 1) - (Q t * R t + rankStep (c t) (v t)))
      have := hQR t
      linarith
  · intro n Q R x y hx
    refine ⟨?_, ?_, ?_⟩
    · rw [transpose_add, lifted_eq, sym_transpose, repair_transpose]
    · rw [add_mulVec, repair_mulVec _ _ hx]
      abel
    · exact repair_iF _ _ hx
  · intro n x r hx A hA hAx
    have hHA : innerF (repair x r) A = innerF (repair x r) (repair x r) := by
      rw [repair_iF _ _ hx]
      unfold repair
      simp only [iF_sub_left, iF_add_left, iF_smul_left, iF_vv_A]
      rw [hAx, dot_sym A hA x r, hAx]
      field_simp
      ring
    have hexp : innerF (A - repair x r) (A - repair x r) =
        innerF A A - 2 * innerF (repair x r) A + innerF (repair x r) (repair x r) := by
      rw [iF_sub_left, iF_sub_right, iF_sub_right, iF_comm A (repair x r)]
      ring
    have := iF_self_nonneg (A - repair x r)
    linarith
