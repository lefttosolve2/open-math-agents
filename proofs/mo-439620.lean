import OMAStatements.S_mo_439620

namespace OMA.S_mo_439620.Proof

open Matrix Finset OMA.S_mo_439620
open scoped Matrix.Norms.Frobenius Matrix

lemma lifted_eq_symmetricPart {n : ℕ} (Q R : Mat n) :
    lifted Q R = symmetricPart (Q * R) := by
  ext i j
  simp only [lifted, symmetricPart, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_sum_type, stack, exchange,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ a : Fin n, R a i * Q j a = ∑ a : Fin n, Q j a * R a i :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h2]

lemma symmetricPart_transpose {n : ℕ} (A : Mat n) :
    (symmetricPart A)ᵀ = symmetricPart A := by
  ext i j
  simp only [symmetricPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

lemma symmetricPart_eq_self {n : ℕ} {A : Mat n} (hA : Aᵀ = A) :
    symmetricPart A = A := by
  ext i j
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, hij]
  ring

lemma symmetricPart_sub {n : ℕ} (A B : Mat n) :
    symmetricPart (A - B) = symmetricPart A - symmetricPart B := by
  ext i j
  simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma symmetricPart_add {n : ℕ} (A B : Mat n) :
    symmetricPart (A + B) = symmetricPart A + symmetricPart B := by
  ext i j
  simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

lemma rankStep_transpose {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    (rankStep c v)ᵀ = rankStep c v := by
  ext i j
  simp only [rankStep, Matrix.transpose_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma norm_symmetricPart_le {n : ℕ} (E : Mat n) :
    ‖symmetricPart E‖ ≤ ‖E‖ := by
  have h1 : ‖symmetricPart E‖ = (1 / 2 : ℝ) * ‖E + Eᵀ‖ := by
    rw [symmetricPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖E + Eᵀ‖ ≤ ‖E‖ + ‖Eᵀ‖ := norm_add_le E Eᵀ
  have h3 : ‖Eᵀ‖ = ‖E‖ := Matrix.frobenius_norm_transpose E
  linarith

lemma dotProduct_transpose_mulVec {n : ℕ} (E : Mat n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Eᵀ *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma vecMulVec_mulVec_eq {n : ℕ} (u v x : Fin n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma innerF_symm {n : ℕ} (A B : Mat n) : innerF A B = innerF B A := by
  simp only [innerF]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma innerF_add_right {n : ℕ} (A B C : Mat n) :
    innerF A (B + C) = innerF A B + innerF A C := by
  simp only [innerF, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerF_sub_right {n : ℕ} (A B C : Mat n) :
    innerF A (B - C) = innerF A B - innerF A C := by
  simp only [innerF, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma innerF_smul_right {n : ℕ} (A B : Mat n) (c : ℝ) :
    innerF A (c • B) = c * innerF A B := by
  simp only [innerF, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma innerF_sub_left {n : ℕ} (A B C : Mat n) :
    innerF (A - B) C = innerF A C - innerF B C := by
  rw [innerF_symm, innerF_sub_right, innerF_symm C A, innerF_symm C B]

lemma innerF_vecMulVec_right {n : ℕ} (A : Mat n) (u v : Fin n → ℝ) :
    innerF A (vecMulVec u v) = u ⬝ᵥ (A *ᵥ v) := by
  simp only [innerF, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma repair_transpose {n : ℕ} (x r : Fin n → ℝ) :
    (repair x r)ᵀ = repair x r := by
  ext i j
  simp only [repair, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma repair_mulVec {n : ℕ} (x r : Fin n → ℝ) (hs : x ⬝ᵥ x ≠ 0) :
    repair x r *ᵥ x = r := by
  have hrx : r ⬝ᵥ x = x ⬝ᵥ r := dotProduct_comm r x
  ext i
  have h1 : (repair x r *ᵥ x) i =
      (1 / (x ⬝ᵥ x)) * ((x ⬝ᵥ x) * r i + (r ⬝ᵥ x) * x i) -
        ((x ⬝ᵥ r) / (x ⬝ᵥ x) ^ 2) * ((x ⬝ᵥ x) * x i) := by
    simp only [repair, sub_mulVec, smul_mulVec, add_mulVec, vecMulVec_mulVec_eq,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [h1, hrx]
  field_simp [hs]
  ring

lemma innerF_eq_of_symm_mulVec {n : ℕ} (x r : Fin n → ℝ) (hs : x ⬝ᵥ x ≠ 0)
    (A : Mat n) (hA : Aᵀ = A) (hAx : A *ᵥ x = r) :
    innerF A (repair x r) = 2 * (r ⬝ᵥ r) / (x ⬝ᵥ x) - ((x ⬝ᵥ r) / (x ⬝ᵥ x)) ^ 2 := by
  have hxr : x ⬝ᵥ (A *ᵥ r) = r ⬝ᵥ r := by
    rw [← dotProduct_transpose_mulVec, hA, hAx]
  rw [repair, innerF_sub_right, innerF_smul_right, innerF_add_right, innerF_smul_right,
    innerF_vecMulVec_right, innerF_vecMulVec_right, innerF_vecMulVec_right, hAx, hxr]
  field_simp [hs]
  ring

end OMA.S_mo_439620.Proof

open Matrix Finset OMA.S_mo_439620 OMA.S_mo_439620.Proof
open scoped Matrix.Norms.Frobenius Matrix

theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    have h1 := lifted_eq_symmetricPart Q R
    refine ⟨h1, ?_, ?_⟩
    · rw [h1]; exact symmetricPart_transpose (Q * R)
    · intro hsym
      rw [h1]; exact symmetricPart_eq_self hsym
  · intro n A B c v
    have hsym_rank : symmetricPart (rankStep c v) = rankStep c v :=
      symmetricPart_eq_self (rankStep_transpose c v)
    have heq : symmetricPart B - (symmetricPart A + rankStep c v) =
        symmetricPart (B - (A + rankStep c v)) := by
      rw [symmetricPart_sub, symmetricPart_add, hsym_rank]
    rw [heq]
    exact norm_symmetricPart_le _
  · intro n E κ hE x y
    have hxy : x ⬝ᵥ (symmetricPart E *ᵥ y) =
        (1 / 2 : ℝ) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x)) := by
      have h1 : symmetricPart E *ᵥ y = (1 / 2 : ℝ) • (E *ᵥ y + Eᵀ *ᵥ y) := by
        simp only [symmetricPart, smul_mulVec, add_mulVec]
      rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_transpose_mulVec]
    rw [hxy, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := hE x y
    have h2 := hE y x
    have htri := abs_add_le (x ⬝ᵥ (E *ᵥ y)) (y ⬝ᵥ (E *ᵥ x))
    nlinarith [mul_comm (Real.sqrt (x ⬝ᵥ x)) (Real.sqrt (y ⬝ᵥ y))]
  · intro n A Q R v c δ hA hδ t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hsplit : lifted (Q (t + 1)) (R (t + 1)) - A (t + 1) =
          (lifted (Q (t + 1)) (R (t + 1)) - (lifted (Q t) (R t) + rankStep (c t) (v t))) +
            (lifted (Q t) (R t) - A t) := by
        rw [hA t]
        abel
      have hstep : ‖lifted (Q (t + 1)) (R (t + 1)) - (lifted (Q t) (R t) + rankStep (c t) (v t))‖ ≤
          δ t := by
        rw [lifted_eq_symmetricPart, lifted_eq_symmetricPart]
        have hsym_rank : symmetricPart (rankStep (c t) (v t)) = rankStep (c t) (v t) :=
          symmetricPart_eq_self (rankStep_transpose (c t) (v t))
        have heq : symmetricPart (Q (t + 1) * R (t + 1)) -
            (symmetricPart (Q t * R t) + rankStep (c t) (v t)) =
            symmetricPart (Q (t + 1) * R (t + 1) - (Q t * R t + rankStep (c t) (v t))) := by
          rw [symmetricPart_sub, symmetricPart_add, hsym_rank]
        rw [heq]
        exact (norm_symmetricPart_le _).trans (hδ t)
      have htri := norm_add_le
        (lifted (Q (t + 1)) (R (t + 1)) - (lifted (Q t) (R t) + rankStep (c t) (v t)))
        (lifted (Q t) (R t) - A t)
      rw [← hsplit] at htri
      linarith
  · intro n Q R x y hs
    dsimp only
    set S := lifted Q R
    set r := y - S *ᵥ x
    set H := repair x r
    have hS_sym : Sᵀ = S := by
      rw [show S = symmetricPart (Q * R) from lifted_eq_symmetricPart Q R]
      exact symmetricPart_transpose (Q * R)
    have hH_sym : Hᵀ = H := repair_transpose x r
    have hHx : H *ᵥ x = r := repair_mulVec x r hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.transpose_add, hS_sym, hH_sym]
    · rw [add_mulVec, hHx]
      simp [r]
    · exact innerF_eq_of_symm_mulVec x r hs H hH_sym hHx
  · intro n x r hs A hA hAx
    set H := repair x r
    have hH_sym : Hᵀ = H := repair_transpose x r
    have hHx : H *ᵥ x = r := repair_mulVec x r hs
    have hAH : innerF A H = innerF H H := by
      rw [innerF_eq_of_symm_mulVec x r hs A hA hAx,
        innerF_eq_of_symm_mulVec x r hs H hH_sym hHx]
    have hnonneg : 0 ≤ innerF (A - H) (A - H) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hexpand : innerF (A - H) (A - H) = innerF A A - innerF H H := by
      rw [innerF_sub_left, innerF_sub_right, innerF_sub_right, innerF_symm H A, hAH]
      ring
    linarith
