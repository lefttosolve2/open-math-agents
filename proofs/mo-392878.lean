import OMAStatements.S_mo_392878
import Mathlib

namespace OMA.X_mo_392878
open Matrix

lemma orth_le {n m : ℕ} (f : Fin m → (Fin n → ℚ)) (h0 : ∀ i, f i ⬝ᵥ f i ≠ 0)
    (h1 : ∀ i j, i ≠ j → f i ⬝ᵥ f j = 0) : m ≤ n := by
  have hli : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 : (∑ j, g j • f j) ⬝ᵥ f i = g i * (f i ⬝ᵥ f i) := by
      rw [sum_dotProduct, Finset.sum_eq_single i]
      · rw [smul_dotProduct, smul_eq_mul]
      · intro j _ hj
        rw [smul_dotProduct, h1 j i hj, smul_zero]
      · simp
    rw [hg, zero_dotProduct] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right (h0 i)
  simpa using hli.fintype_card_le_finrank

lemma skew_dot (A : Matrix (Fin 6) (Fin 6) ℚ) (hA : Aᵀ = -A) (x y : Fin 6 → ℚ) :
    (A *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (A *ᵥ y)) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
    dotProduct_comm]

lemma skew_self (A : Matrix (Fin 6) (Fin 6) ℚ) (hA : Aᵀ = -A) (x : Fin 6 → ℚ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have := skew_dot A hA x x
  rw [dotProduct_comm] at this
  linarith

lemma orth_dot (A : Matrix (Fin 6) (Fin 6) ℚ) (hA : Aᵀ * A = 1) (x y : Fin 6 → ℚ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec,
    dotProduct_comm]

lemma tr_eq_neg' (A : Matrix (Fin 6) (Fin 6) ℚ) (hAo : Aᵀ * A = 1) (hA2 : A * A = -1) :
    Aᵀ = -A := by
  calc Aᵀ = Aᵀ * (-(A * A)) := by rw [hA2, neg_neg, mul_one]
    _ = -((Aᵀ * A) * A) := by rw [mul_neg, Matrix.mul_assoc]
    _ = -A := by rw [hAo, one_mul]

section
variable (J K : Matrix (Fin 6) (Fin 6) ℚ) (hJo : Jᵀ * J = 1) (hKo : Kᵀ * K = 1)
  (hJ2 : J * J = -1) (hK2 : K * K = -1) (hJK : J * K + K * J = 0)
include hJo hKo hJ2 hK2 hJK

set_option maxHeartbeats 2000000 in
lemma contra : False := by
  have hJt : Jᵀ = -J := tr_eq_neg' J hJo hJ2
  have hKt : Kᵀ = -K := tr_eq_neg' K hKo hK2
  have hKJ : K * J = -(J * K) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hJK]
  have hLt : (J * K)ᵀ = -(J * K) := by
    rw [transpose_mul, hJt, hKt, neg_mul_neg, hKJ]
  have hLo : (J * K)ᵀ * (J * K) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ, hJo, Matrix.one_mul, hKo]
  -- action on vectors
  set L := J * K with hL
  have JJ : ∀ y, J *ᵥ (J *ᵥ y) = -y := by intro y; rw [mulVec_mulVec, hJ2, neg_mulVec, one_mulVec]
  have KK : ∀ y, K *ᵥ (K *ᵥ y) = -y := by intro y; rw [mulVec_mulVec, hK2, neg_mulVec, one_mulVec]
  have JK : ∀ y, J *ᵥ (K *ᵥ y) = L *ᵥ y := by intro y; rw [mulVec_mulVec]
  have KJ : ∀ y, K *ᵥ (J *ᵥ y) = -(L *ᵥ y) := by
    intro y; rw [mulVec_mulVec, hKJ, neg_mulVec]
  have JL : ∀ y, J *ᵥ (L *ᵥ y) = -(K *ᵥ y) := by
    intro y; rw [← JK, JJ]
  have KL : ∀ y, K *ᵥ (L *ᵥ y) = J *ᵥ y := by
    intro y
    rw [← JK y, KJ (K *ᵥ y), ← JK (K *ᵥ y), KK y, mulVec_neg, neg_neg]
  have LJ : ∀ y, L *ᵥ (J *ᵥ y) = K *ᵥ y := by
    intro y
    rw [← JK (J *ᵥ y), KJ y, mulVec_neg, JL, neg_neg]
  have LK : ∀ y, L *ᵥ (K *ᵥ y) = -(J *ᵥ y) := by
    intro y
    rw [← JK (K *ᵥ y), KK y, mulVec_neg]
  have LL : ∀ y, L *ᵥ (L *ᵥ y) = -y := by
    intro y
    rw [← JK (L *ᵥ y), KL y, JJ y]
  -- skewness facts
  have sJ := skew_dot J hJt
  have sK := skew_dot K hKt
  have sL := skew_dot L hLt
  have zJ := skew_self J hJt
  have zK := skew_self K hKt
  have zL := skew_self L hLt
  -- within a block
  have blk : ∀ y : Fin 6 → ℚ, (J *ᵥ y) ⬝ᵥ (K *ᵥ y) = 0 ∧ (J *ᵥ y) ⬝ᵥ (L *ᵥ y) = 0 ∧
      (K *ᵥ y) ⬝ᵥ (L *ᵥ y) = 0 := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · rw [sJ, JK, zL, neg_zero]
    · rw [sJ, JL, dotProduct_neg, zK, neg_zero, neg_zero]
    · rw [sK, KL, zJ, neg_zero]
  -- a nonzero vector and a second one orthogonal to its block
  let x : Fin 6 → ℚ := fun _ => 1
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [x] at this
  let M : Matrix (Fin 4) (Fin 6) ℚ := Matrix.of ![x, J *ᵥ x, K *ᵥ x, L *ᵥ x]
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hwk, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hwM : M *ᵥ w = 0 := hwk
  have w0 : x ⬝ᵥ w = 0 := by
    have h := congrFun hwM 0
    have e : (M *ᵥ w) 0 = x ⬝ᵥ w := rfl
    rw [e] at h; exact h
  have w1 : (J *ᵥ x) ⬝ᵥ w = 0 := by
    have h := congrFun hwM 1
    have e : (M *ᵥ w) 1 = (J *ᵥ x) ⬝ᵥ w := rfl
    rw [e] at h; exact h
  have w2 : (K *ᵥ x) ⬝ᵥ w = 0 := by
    have h := congrFun hwM 2
    have e : (M *ᵥ w) 2 = (K *ᵥ x) ⬝ᵥ w := rfl
    rw [e] at h; exact h
  have w3 : (L *ᵥ x) ⬝ᵥ w = 0 := by
    have h := congrFun hwM 3
    have e : (M *ᵥ w) 3 = (L *ᵥ x) ⬝ᵥ w := rfl
    rw [e] at h; exact h
  -- cross block orthogonality, written as (P w) ⬝ (Q x)
  have c00 : w ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact w0
  have c01 : w ⬝ᵥ (J *ᵥ x) = 0 := by rw [dotProduct_comm]; exact w1
  have c02 : w ⬝ᵥ (K *ᵥ x) = 0 := by rw [dotProduct_comm]; exact w2
  have c03 : w ⬝ᵥ (L *ᵥ x) = 0 := by rw [dotProduct_comm]; exact w3
  have c10 : (J *ᵥ w) ⬝ᵥ x = 0 := by rw [sJ, c01, neg_zero]
  have c11 : (J *ᵥ w) ⬝ᵥ (J *ᵥ x) = 0 := by rw [orth_dot J hJo, c00]
  have c12 : (J *ᵥ w) ⬝ᵥ (K *ᵥ x) = 0 := by rw [sJ, JK, c03, neg_zero]
  have c13 : (J *ᵥ w) ⬝ᵥ (L *ᵥ x) = 0 := by rw [sJ, JL, dotProduct_neg, c02, neg_zero, neg_zero]
  have c20 : (K *ᵥ w) ⬝ᵥ x = 0 := by rw [sK, c02, neg_zero]
  have c21 : (K *ᵥ w) ⬝ᵥ (J *ᵥ x) = 0 := by rw [sK, KJ, dotProduct_neg, c03, neg_zero, neg_zero]
  have c22 : (K *ᵥ w) ⬝ᵥ (K *ᵥ x) = 0 := by rw [orth_dot K hKo, c00]
  have c23 : (K *ᵥ w) ⬝ᵥ (L *ᵥ x) = 0 := by rw [sK, KL, c01, neg_zero]
  have c30 : (L *ᵥ w) ⬝ᵥ x = 0 := by rw [sL, c03, neg_zero]
  have c31 : (L *ᵥ w) ⬝ᵥ (J *ᵥ x) = 0 := by rw [sL, LJ, c02, neg_zero]
  have c32 : (L *ᵥ w) ⬝ᵥ (K *ᵥ x) = 0 := by rw [sL, LK, dotProduct_neg, c01, neg_zero, neg_zero]
  have c33 : (L *ᵥ w) ⬝ᵥ (L *ᵥ x) = 0 := by rw [orth_dot L hLo, c00]
  obtain ⟨bx1, bx2, bx3⟩ := blk x
  obtain ⟨bw1, bw2, bw3⟩ := blk w
  have nx : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
  have nw : w ⬝ᵥ w ≠ 0 := fun h => hw0 (dotProduct_self_eq_zero.mp h)
  let f : Fin 8 → (Fin 6 → ℚ) :=
    ![x, J *ᵥ x, K *ᵥ x, L *ᵥ x, w, J *ᵥ w, K *ᵥ w, L *ᵥ w]
  have h8 := orth_le f (by
      intro i
      fin_cases i <;> simp only [f] <;> simp [orth_dot J hJo, orth_dot K hKo, orth_dot L hLo, nx, nw])
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
        simp at hij ⊢ <;>
        first
        | assumption
        | (rw [dotProduct_comm]; assumption)
        | exact zJ _
        | exact zK _
        | exact zL _
        | (rw [dotProduct_comm]; exact zJ _)
        | (rw [dotProduct_comm]; exact zK _)
        | (rw [dotProduct_comm]; exact zL _))
  omega
end

end OMA.X_mo_392878

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨⟨fun _ => !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0], ?_, ?_, ?_⟩, ?_⟩
  · intro i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨A, hAo, hA2, hAc⟩
    by_contra hm
    push Not at hm
    exact OMA.X_mo_392878.contra (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (hAo _) (hAo _) (hA2 _)
      (hA2 _) (hAc _ _ (by simp [Fin.ext_iff]))
