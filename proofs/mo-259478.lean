import OMAStatements.S_mo_259478
import Mathlib

open OMA.S_mo_259478 Matrix

namespace OMA.P_mo_259478

lemma jsq (n : ℕ) (K : Type) [CommRing K] : OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K = -1 := by
  simp only [OMA.S_mo_259478.J, fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one,
    zero_add, add_zero]
  rw [← fromBlocks_one (l := Fin n) (m := Fin n) (α := K), fromBlocks_neg]
  simp

lemma jt (n : ℕ) (K : Type) [CommRing K] : (OMA.S_mo_259478.J n K).transpose = -OMA.S_mo_259478.J n K := by
  simp [OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_neg]

lemma cong_comp {n : ℕ} {K : Type} [CommRing K]
    (M R U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (R * U).transpose * M * (R * U) = U.transpose * (R.transpose * M * R) * U := by
  simp [transpose_mul, Matrix.mul_assoc]

lemma symp_cong {n : ℕ} {K : Type} [CommRing K]
    (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : IsSymplectic R) :
    (-(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K) * R = 1 ∧
    OMA.S_mo_259478.J n K * (R.transpose * M * R) =
      (-(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K) * (OMA.S_mo_259478.J n K * M) * R := by
  constructor
  · calc
      -(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K * R = -(OMA.S_mo_259478.J n K) * (R.transpose * OMA.S_mo_259478.J n K * R) := by noncomm_ring
      _ = 1 := by rw [h, neg_mul, jsq, neg_neg]
  · have hh : -(OMA.S_mo_259478.J n K) * R.transpose * (OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K) = OMA.S_mo_259478.J n K * R.transpose := by rw [jsq]; simp
    calc
      _ = (-(OMA.S_mo_259478.J n K) * R.transpose * (OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K)) * M * R := by rw [hh]; noncomm_ring
      _ = _ := by noncomm_ring

lemma trace_ham (n : ℕ) (K : Type) [CommRing K]
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h : IsHamiltonian H) : H.trace = 0 := by
  unfold IsHamiltonian at h
  rw [← fromBlocks_toBlocks H] at h ⊢
  have e := congrArg Matrix.toBlocks₁₂ h
  simp [OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at e
  change H.toBlocks₂₂ + H.toBlocks₁₁.transpose = 0 at e
  have et := congrArg Matrix.trace e
  simp at et
  simpa [Matrix.trace, Fintype.sum_sum_type, add_comm] using et

def m2 {K : Type} [Zero K] (a b c d : K) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
  fromBlocks (diagonal fun _ => a) (diagonal fun _ => b) (diagonal fun _ => c) (diagonal fun _ => d)

end OMA.P_mo_259478

open OMA.P_mo_259478

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_259478.main := by
  refine ⟨trace_ham, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ M P Pinv h hp hq hh
    apply h
    simpa [trace_mul_cycle, hp] using trace_ham n K _ hh
  · intro n K _ A B D ha hd M
    have hm : M.transpose = M := by simp [M, fromBlocks_transpose, ha, hd]
    have hh : IsHamiltonian (OMA.S_mo_259478.J n K * M) := by
      unfold IsHamiltonian
      rw [transpose_mul, hm, jt]
      calc
        _ = (OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K) * M - M * (OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K) := by noncomm_ring
        _ = 0 := by rw [jsq]; simp
    refine ⟨hh, symp_cong M, ?_⟩
    intro u v lam mu hu hv
    unfold IsHamiltonian at hh
    have h := congrArg (fun X => dotProduct u (X.mulVec v)) hh
    simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, ← mulVec_mulVec, hv] at h
    rw [dotProduct_transpose_mulVec, hu, dotProduct_comm (OMA.S_mo_259478.J n K *ᵥ v), smul_dotProduct] at h
    rw [mulVec_smul, dotProduct_smul] at h
    simpa [smul_eq_mul, add_mul, add_comm] using h
  · intro n K _ M R lam s hr hs hc U
    have e := (symp_cong M R hr).2.trans hc
    have em : R.transpose * M * R = fromBlocks 0 (diagonal lam) (diagonal lam) 0 := by
      have h := congrArg (fun X => -OMA.S_mo_259478.J n K * X) e
      rw [← Matrix.mul_assoc, neg_mul, jsq, neg_neg, one_mul] at h
      simpa [OMA.S_mo_259478.J, fromBlocks_multiply, fromBlocks_neg, diagonal_neg, -fromBlocks_diagonal] using h
    have hs' : s * s + s * s = 1 := by linear_combination hs
    constructor
    · rw [IsSymplectic, cong_comp, hr]
      simp [U, OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply, transpose_smul, smul_mul_assoc,
        Matrix.mul_smul, smul_smul, ← add_smul, hs', ← neg_add, -fromBlocks_diagonal]
    · rw [cong_comp, em]
      simp [U, fromBlocks_transpose, fromBlocks_multiply, transpose_smul, smul_mul_assoc,
        Matrix.mul_smul, smul_smul, ← add_smul, hs', -diagonal_neg, ← neg_add, -fromBlocks_diagonal] <;>
        simp [← add_smul, hs', ← diagonal_neg]
  · intro n K _ L Linv Q s si hL hLi hQ hs hsk R
    let S := fromBlocks (diagonal s) 0 0 (diagonal s)
    have h1 : (Linv * Q).transpose * OMA.S_mo_259478.J n K * (Linv * Q) =
        fromBlocks 0 (diagonal fun i => si i * si i) (-diagonal fun i => si i * si i) 0 := by
      rw [cong_comp, hsk]
    change IsSymplectic (Linv * Q * S) ∧ _
    constructor
    · rw [IsSymplectic, cong_comp, h1]
      have h : ∀ i, s i * (si i * si i) * s i = 1 := by
        intro i
        calc
          _ = (s i * si i) * (s i * si i) := by ring
          _ = 1 := by rw [hs]; simp
      simp [S, OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply, h, diagonal_one, -fromBlocks_diagonal] <;> simp [← diagonal_neg]
    · have h2 : Linv.transpose * (L.transpose * L) * Linv = 1 := by
        calc
          _ = (L * Linv).transpose * (L * Linv) := by rw [transpose_mul]; noncomm_ring
          _ = 1 := by simp [hL]
      change (Linv * Q * S).transpose * (L.transpose * L) * (Linv * Q * S) = _
      rw [cong_comp, cong_comp, h2, mul_one, hQ]
      simp [S, fromBlocks_transpose, fromBlocks_multiply, -fromBlocks_diagonal]
  · intro n K _ A Ai B D ha h1 h2 hs
    let C := Ai * B
    have hc : A * C = B := by simp [C, ← Matrix.mul_assoc, h1]
    have hcs : C.transpose = C := hs
    have hct : C * A = B.transpose := by rw [← hc, transpose_mul, ha, hcs]
    refine ⟨fromBlocks 1 (-C) 0 1, ?_, ?_⟩
    · simp [IsSymplectic, OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply, C, hs]
    · refine ⟨A, D - B.transpose * C, ?_⟩
      have hprod : C * B = B.transpose * C := by
        calc
          C * B = C * (A * C) := by rw [hc]
          _ = B.transpose * C := by rw [← Matrix.mul_assoc, hct]
      simp [fromBlocks_transpose, fromBlocks_multiply, hc, hct, hcs, sub_eq_add_neg,
        mul_add, add_mul, hprod, add_comm]
  · intro K _ _ _
    have hsym : (counterexampleM K).transpose = counterexampleM K := by
      simp [counterexampleM, fromBlocks_transpose]
    have hpow : (OMA.S_mo_259478.J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 := by
      have hb : (counterexampleB K)^4 = (-4 : K) • 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, counterexampleB, Matrix.one_apply]
      have hbt : ((counterexampleB K).transpose)^4 = (-4 : K) • 1 := by
        simpa [← transpose_pow, transpose_smul] using congrArg Matrix.transpose hb
      rw [OMA.S_mo_259478.J, counterexampleM, fromBlocks_multiply]
      simp only [zero_mul, mul_zero, one_mul, neg_mul, zero_add, add_zero, fromBlocks_diagonal_pow, (show Even (4 : ℕ) by decide).neg_pow, hb, hbt]
      calc
        _ = (-4 : K) • fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) 0 0 1 := by simp only [fromBlocks_smul, smul_zero]
        _ = _ := by rw [fromBlocks_one]
    refine ⟨hsym, hpow, ?_, ?_⟩
    · rintro ⟨R, a, d, hr, hd⟩
      let Ri := -(OMA.S_mo_259478.J 2 K) * R.transpose * OMA.S_mo_259478.J 2 K
      have hi : Ri * R = 1 := (symp_cong (counterexampleM K) R hr).1
      have hi' : R * Ri = 1 := mul_eq_one_comm.mp hi
      have he : OMA.S_mo_259478.J 2 K * fromBlocks (diagonal a) 0 0 (diagonal d) =
          Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K) * R := by
        rw [← hd]
        exact (symp_cong (counterexampleM K) R hr).2
      have hp (k : ℕ) : (Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K) * R)^k =
          Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K)^k * R := by
        induction k with
        | zero => simpa using hi.symm
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          calc
            _ = Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K)^k * (R * Ri) * (OMA.S_mo_259478.J 2 K * counterexampleM K) * R := by noncomm_ring
            _ = _ := by simp [hi', Matrix.mul_assoc]
      have h := congrArg (fun X => X^4) he
      rw [hp, hpow] at h
      simp only [Matrix.mul_smul, smul_mul_assoc, mul_one, hi] at h
      have e : (OMA.S_mo_259478.J 2 K * fromBlocks (diagonal a) 0 0 (diagonal d))^4 =
          fromBlocks (diagonal fun i => (d i * a i)^2) 0 0 (diagonal fun i => (d i * a i)^2) := by
        rw [show 4 = 2 * 2 by decide, pow_mul]
        simp [OMA.S_mo_259478.J, pow_two, fromBlocks_multiply, diagonal_mul_diagonal, mul_comm, -fromBlocks_diagonal]
      rw [e] at h
      have hh := congrArg (fun X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K => X (Sum.inl 0) (Sum.inl 0)) h
      simp [Matrix.one_apply] at hh
      nlinarith [sq_nonneg (d 0 * a 0)]
    · let T := diagonal (fun i : Fin 2 => if i = 0 then (1 : K) else -1)
      let R := fromBlocks 1 (-(2:K)⁻¹ • T) T ((2:K)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K))
      refine ⟨R, ?_, ?_⟩
      · unfold IsSymplectic
        ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
          norm_num [R, T, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.diagonal, Matrix.transpose_apply] <;> ring
      · unfold IsBlockDiag
        refine ⟨(R.transpose * counterexampleM K * R).toBlocks₁₁,
          (R.transpose * counterexampleM K * R).toBlocks₂₂, ?_⟩
        ext (i|i) (j|j)
        · rfl
        · fin_cases i <;> fin_cases j <;>
            norm_num [R, T, counterexampleM, counterexampleB, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal, Matrix.transpose_apply] <;> ring
        · fin_cases i <;> fin_cases j <;>
            norm_num [R, T, counterexampleM, counterexampleB, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal, Matrix.transpose_apply] <;> ring
        · rfl
  · intro K _ _ _ hs M hm
    let a := M (Sum.inl 0) (Sum.inl 0)
    let b := M (Sum.inl 0) (Sum.inr 0)
    let d := M (Sum.inr 0) (Sum.inr 0)
    have hM : M = m2 a b b d := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> simp [m2, a, b, d]
      exact (congrArg (fun X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K => X (Sum.inl 0) (Sum.inr 0)) hm)
    rw [hM]
    clear hM hm
    by_cases ha : a = 0
    · by_cases hd : d = 0
      · refine ⟨m2 1 (-(2:K)⁻¹) 1 ((2:K)⁻¹), fun _ => 2*b, fun _ => -b / 2, ?_, ?_⟩
        all_goals
          try unfold IsSymplectic
          ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
            norm_num [m2, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
              Matrix.one_apply, ha, hd, Matrix.transpose_apply] <;> ring
      · refine ⟨m2 1 0 (-b/d) 1, fun _ => a-b*b/d, fun _ => d, ?_, ?_⟩
        all_goals
          try unfold IsSymplectic
          ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
            norm_num [m2, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
              Matrix.one_apply, Matrix.transpose_apply] <;> field_simp <;> ring
    · refine ⟨m2 1 (-b/a) 0 1, fun _ => a, fun _ => d-b*b/a, ?_, ?_⟩
      all_goals
        try unfold IsSymplectic
        ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
          norm_num [m2, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
            Matrix.one_apply, Matrix.transpose_apply] <;> field_simp <;> ring
