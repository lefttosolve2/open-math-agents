import OMAStatements.S_mo_439620
import Mathlib

open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix
open OMA.S_mo_439620

namespace MO439620

lemma h_lifted {n : ℕ} (Q R : Mat n) : lifted Q R = symmetricPart (Q * R) := by
  unfold lifted symmetricPart stack exchange
  rw [transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [transpose_mul]

lemma h_symT {n : ℕ} (X : Mat n) : (symmetricPart X)ᵀ = symmetricPart X := by
  unfold symmetricPart
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

lemma h_sym_of_symm {n : ℕ} (X : Mat n) (h : Xᵀ = X) : symmetricPart X = X := by
  unfold symmetricPart
  rw [h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma h_sym_norm {n : ℕ} (X : Mat n) : ‖symmetricPart X‖ ≤ ‖X‖ := by
  unfold symmetricPart
  rw [norm_smul]
  have h1 : ‖X + Xᵀ‖ ≤ ‖X‖ + ‖Xᵀ‖ := norm_add_le _ _
  rw [frobenius_norm_transpose] at h1
  have h2 : ‖(1/2:ℝ)‖ = 1/2 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [h2]
  linarith

lemma h_sym_sub {n : ℕ} (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    symmetricPart B - (symmetricPart A + rankStep c v)
      = symmetricPart (B - (A + rankStep c v)) := by
  ext i j
  simp only [symmetricPart, rankStep, Matrix.vecMulVec_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

lemma h_step {n : ℕ} (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    ‖symmetricPart B - (symmetricPart A + rankStep c v)‖ ≤ ‖B - (A + rankStep c v)‖ := by
  rw [h_sym_sub]
  exact h_sym_norm _

lemma h_bil {n : ℕ} (E : Mat n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (symmetricPart E *ᵥ y) = (1/2) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x)) := by
  unfold symmetricPart
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, mulVec_transpose, smul_eq_mul]
  congr 2
  rw [dotProduct_comm, ← dotProduct_mulVec]

lemma h_c3 {n : ℕ} (E : Mat n) (κ : ℝ)
    (h : ∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y))
    (x y : Fin n → ℝ) :
    |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y) := by
  rw [h_bil]
  have h1 := h x y
  have h2 := h y x
  have h3 : |(1/2:ℝ) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x))|
      ≤ (1/2) * (|x ⬝ᵥ (E *ᵥ y)| + |y ⬝ᵥ (E *ᵥ x)|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have := abs_add_le (x ⬝ᵥ (E *ᵥ y)) (y ⬝ᵥ (E *ᵥ x))
    linarith
  have h4 : κ*Real.sqrt (y ⬝ᵥ y)*Real.sqrt (x ⬝ᵥ x)
      = κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y) := by ring
  linarith

lemma h_c4 {n : ℕ} (A Q R : ℕ → Mat n) (v : ℕ → Fin n → ℝ) (c δ : ℕ → ℝ)
    (hA : ∀ i, A (i+1) = A i + rankStep (c i) (v i))
    (hQ : ∀ i, ‖Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))‖ ≤ δ i) (t : ℕ) :
    ‖lifted (Q t) (R t)-A t‖ ≤ ‖lifted (Q 0) (R 0)-A 0‖ + ∑ i ∈ range t, δ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have e : lifted (Q (t+1)) (R (t+1)) - A (t+1) =
        (symmetricPart (Q (t+1) * R (t+1))
            - (symmetricPart (Q t * R t) + rankStep (c t) (v t)))
          + (lifted (Q t) (R t) - A t) := by
      rw [hA t, h_lifted, h_lifted]
      abel
    rw [e]
    have h1 := norm_add_le (symmetricPart (Q (t+1) * R (t+1))
            - (symmetricPart (Q t * R t) + rankStep (c t) (v t))) (lifted (Q t) (R t) - A t)
    have h2 := h_step (Q t * R t) (Q (t+1) * R (t+1)) (c t) (v t)
    have h3 := hQ t
    linarith

lemma innerF_comm {n : ℕ} (A B : Mat n) : innerF A B = innerF B A := by
  unfold innerF
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))

lemma innerF_add_left {n : ℕ} (A B C : Mat n) :
    innerF (A + B) C = innerF A C + innerF B C := by
  simp only [innerF, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma innerF_sub_left {n : ℕ} (A B C : Mat n) :
    innerF (A - B) C = innerF A C - innerF B C := by
  simp only [innerF, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma innerF_smul_left {n : ℕ} (c : ℝ) (A C : Mat n) :
    innerF (c • A) C = c * innerF A C := by
  simp only [innerF, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma innerF_vmv_left {n : ℕ} (a b : Fin n → ℝ) (D : Mat n) :
    innerF (vecMulVec a b) D = a ⬝ᵥ (D *ᵥ b) := by
  simp only [innerF, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma innerF_self_nonneg {n : ℕ} (A : Mat n) : 0 ≤ innerF A A := by
  unfold innerF
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))

lemma h_inner_repair {n : ℕ} (x r : Fin n → ℝ) (A : Mat n) (hA : Aᵀ = A)
    (hx : A *ᵥ x = r) :
    innerF (repair x r) A = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  have h1 : x ⬝ᵥ (A *ᵥ r) = r ⬝ᵥ r := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, hx]
  simp only [repair, innerF_sub_left, innerF_smul_left, innerF_add_left, innerF_vmv_left,
    hx, h1]
  ring

lemma h_repairT {n : ℕ} (x r : Fin n → ℝ) : (repair x r)ᵀ = repair x r := by
  ext i j
  simp only [repair, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

lemma h_vmv_mulVec {n : ℕ} (u v w : Fin n → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma h_repair_mulVec {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    repair x r *ᵥ x = r := by
  simp only [repair, sub_mulVec, smul_mulVec, add_mulVec, h_vmv_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [dotProduct_comm r x]
  field_simp
  ring

lemma h_c5 {n : ℕ} (Q R : Mat n) (x y : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    (lifted Q R + repair x (y - lifted Q R *ᵥ x))ᵀ
        = lifted Q R + repair x (y - lifted Q R *ᵥ x) ∧
    (lifted Q R + repair x (y - lifted Q R *ᵥ x)) *ᵥ x = y ∧
    innerF (repair x (y - lifted Q R *ᵥ x)) (repair x (y - lifted Q R *ᵥ x)) =
      2*((y - lifted Q R *ᵥ x) ⬝ᵥ (y - lifted Q R *ᵥ x))/(x ⬝ᵥ x)
        - ((x ⬝ᵥ (y - lifted Q R *ᵥ x))/(x ⬝ᵥ x))^2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_add, h_repairT, h_lifted, h_symT]
  · rw [add_mulVec, h_repair_mulVec _ _ hx]
    abel
  · exact h_inner_repair x _ _ (h_repairT _ _) (h_repair_mulVec _ _ hx)

lemma h_c6 {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) (A : Mat n) (hA : Aᵀ = A)
    (hAx : A *ᵥ x = r) :
    innerF (repair x r) (repair x r) ≤ innerF A A := by
  have h1 := h_inner_repair x r A hA hAx
  have h2 := h_inner_repair x r (repair x r) (h_repairT _ _) (h_repair_mulVec _ _ hx)
  have h3 := innerF_self_nonneg (A - repair x r)
  rw [innerF_sub_left, innerF_comm A (A - repair x r),
    innerF_comm (repair x r) (A - repair x r), innerF_sub_left, innerF_sub_left,
    innerF_comm A (repair x r)] at h3
  linarith

end MO439620

theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    refine ⟨MO439620.h_lifted Q R, ?_, ?_⟩
    · rw [MO439620.h_lifted, MO439620.h_symT]
    · intro h
      rw [MO439620.h_lifted, MO439620.h_sym_of_symm _ h]
  · intro n A B c v
    exact MO439620.h_step A B c v
  · intro n E κ h x y
    exact MO439620.h_c3 E κ h x y
  · intro n A Q R v c δ hA hQ t
    exact MO439620.h_c4 A Q R v c δ hA hQ t
  · intro n Q R x y hx
    exact MO439620.h_c5 Q R x y hx
  · intro n x r hx A hA hAx
    exact MO439620.h_c6 x r hx A hA hAx
