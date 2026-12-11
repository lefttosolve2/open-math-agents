import OMAStatements.S_mo_259478
import Mathlib

-- Problem: mo-259478
-- Upstream: https://mathoverflow.net/questions/259478
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_259478
open Matrix OMA.S_mo_259478

variable {n : ℕ} {K : Type} [CommRing K]

lemma j_sq : OMA.S_mo_259478.J n K * OMA.S_mo_259478.J n K = -(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  simp [OMA.S_mo_259478.J, fromBlocks_multiply]
  rw [← fromBlocks_one (l := Fin n) (m := Fin n) (α := K), fromBlocks_neg]
  simp

lemma j_trans : (OMA.S_mo_259478.J n K).transpose = -OMA.S_mo_259478.J n K := by
  simp [OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_neg]

lemma j_left : -(OMA.S_mo_259478.J n K) * OMA.S_mo_259478.J n K = 1 := by rw [neg_mul, j_sq, neg_neg]

lemma j_right : OMA.S_mo_259478.J n K * -(OMA.S_mo_259478.J n K) = 1 := by rw [mul_neg, j_sq, neg_neg]

lemma htrace (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : IsHamiltonian H) : H.trace = 0 := by
  rw [← fromBlocks_toBlocks H] at h ⊢
  have e : H.toBlocks₂₂ = -H.toBlocks₁₁.transpose := by
    have h' := congrArg Matrix.toBlocks₁₂ h
    simp [OMA.S_mo_259478.J, fromBlocks_multiply, fromBlocks_transpose,
      toBlocks₁₂] at h'
    exact eq_neg_of_add_eq_zero_left h'
  simp [trace, Fintype.sum_sum_type, e]

lemma simptrace (M P Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : M.trace ≠ 0) (hp : P * Pinv = 1) (_ : Pinv * P = 1) :
    ¬ IsHamiltonian (Pinv * M * P) := by
  intro hh
  apply h
  have z := htrace _ hh
  rwa [trace_mul_comm, ← mul_assoc, hp, one_mul] at z

lemma symp_inv (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : IsSymplectic R) :
    -(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K * R = 1 := by
  unfold IsSymplectic at h
  rw [mul_assoc, mul_assoc, ← mul_assoc R.transpose, h, j_left]

lemma symp_sim (R M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    OMA.S_mo_259478.J n K * (R.transpose * M * R) =
      (-(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K) * (OMA.S_mo_259478.J n K * M) * R := by
  calc
    _ = (-(OMA.S_mo_259478.J n K) * R.transpose * (-(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))) * M * R := by
      noncomm_ring
    _ = _ := by rw [← j_sq]; noncomm_ring

lemma ham_sym (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : M.transpose = M) : IsHamiltonian (OMA.S_mo_259478.J n K * M) := by
  unfold IsHamiltonian
  rw [transpose_mul, h, j_trans, mul_assoc M, neg_mul, j_sq, ← mul_assoc, j_sq]
  simp

lemma eigen_orth (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (h : IsHamiltonian H) (u v : Fin n ⊕ Fin n → K) (lam mu : K)
    (hu : H.mulVec u = lam • u) (hv : H.mulVec v = mu • v) :
    (lam + mu) * dotProduct u ((OMA.S_mo_259478.J n K).mulVec v) = 0 := by
  have hh := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
    dotProduct u (X.mulVec v)) h
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero,
    ← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, dotProduct_transpose_mulVec,
    hu, smul_eq_mul] at hh
  rw [add_mul, add_comm]
  simpa only [dotProduct_comm ((OMA.S_mo_259478.J n K).mulVec v) u] using hh

lemma symp_mul (R U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hR : IsSymplectic R) (hU : IsSymplectic U) : IsSymplectic (R * U) := by
  unfold IsSymplectic at *
  rw [transpose_mul]
  calc
    _ = U.transpose * (R.transpose * OMA.S_mo_259478.J n K * R) * U := by noncomm_ring
    _ = _ := by rw [hR, hU]


omit [CommRing K] in
lemma sym_block (A B D : Matrix (Fin n) (Fin n) K)
    (hA : A.transpose = A) (hD : D.transpose = D) :
    (fromBlocks A B B.transpose D).transpose = fromBlocks A B B.transpose D := by
  simp [fromBlocks_transpose, hA, hD]

lemma cartan (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (lam : Fin n → K) (s : K) (hR : IsSymplectic R) (hs : 2 * s * s = 1)
    (h : (-(OMA.S_mo_259478.J n K) * R.transpose * OMA.S_mo_259478.J n K) *
      (OMA.S_mo_259478.J n K * M) * R =
      fromBlocks (diagonal lam) 0 0 (diagonal (fun i => -lam i))) :
    let U := fromBlocks (s • (1 : Matrix (Fin n) (Fin n) K))
      (-(s • (1 : Matrix (Fin n) (Fin n) K)))
      (s • (1 : Matrix (Fin n) (Fin n) K)) (s • (1 : Matrix (Fin n) (Fin n) K))
    IsSymplectic (R * U) ∧ (R * U).transpose * M * (R * U) =
      fromBlocks (diagonal lam) 0 0 (diagonal (fun i => -lam i)) := by
  let X : Matrix (Fin n) (Fin n) K := s • 1
  let D := diagonal lam
  let U := fromBlocks X (-X) X X
  change IsSymplectic (R * U) ∧
    (R * U).transpose * M * (R * U) = fromBlocks D 0 0 (diagonal (fun i => -lam i))
  have hXX : X * X + X * X = 1 := by
    have hs' : s * s + s * s = 1 := by linear_combination hs
    simp [X, smul_smul, ← add_smul, hs']
  have hXt : X.transpose = X := by simp [X]
  have hU : IsSymplectic U := by
    simp [IsSymplectic, U, OMA.S_mo_259478.J, fromBlocks_transpose,
      fromBlocks_multiply, hXt, hXX, ← neg_add]
  refine ⟨symp_mul _ _ hR hU, ?_⟩
  have hd : diagonal (fun i => -lam i) = -D := by
    ext i j
    by_cases e : i = j <;> simp [D, e]
  rw [hd] at h ⊢
  have hm' := congrArg (fun Y => -(OMA.S_mo_259478.J n K) * Y) ((symp_sim R M).trans h)
  have hm : R.transpose * M * R = fromBlocks 0 D D 0 := by
    simpa [← mul_assoc, j_left, OMA.S_mo_259478.J, fromBlocks_neg, fromBlocks_multiply] using hm'
  have hc : X * D = D * X := by
    simp [X]
  have hd2 : X * D * X + X * D * X = D := by
    rw [hc, mul_assoc, ← mul_add, hXX, mul_one]
  rw [transpose_mul]
  calc
    _ = U.transpose * (R.transpose * M * R) * U := by noncomm_ring
    _ = _ := by
      rw [hm]
      simp [U, fromBlocks_transpose, fromBlocks_multiply, hXt, hd2, ← neg_add]

lemma williamson (L Linv Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (s sInv : Fin n → K) (hL : L * Linv = 1) (_ : Linv * L = 1)
    (hQ : Q.transpose * Q = 1) (hs : ∀ i, s i * sInv i = 1)
    (h : Q.transpose * (Linv.transpose * OMA.S_mo_259478.J n K * Linv) * Q =
      fromBlocks 0 (diagonal (fun i => sInv i * sInv i))
        (-diagonal (fun i => sInv i * sInv i)) 0) :
    let R := Linv * Q * fromBlocks (diagonal s) 0 0 (diagonal s)
    IsSymplectic R ∧ R.transpose * (L.transpose * L) * R =
      fromBlocks (diagonal (fun i => s i * s i)) 0 0 (diagonal (fun i => s i * s i)) := by
  let E := fromBlocks (diagonal s) 0 0 (diagonal s)
  have hE : E.transpose = E := by simp [E]
  have hD : diagonal s * diagonal (fun i => sInv i * sInv i) * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    by_cases e : i = j
    · subst j
      simp only [diagonal_apply_eq, one_apply_eq]
      calc
        s i * (sInv i * sInv i) * s i = (s i * sInv i) * (s i * sInv i) := by ring
        _ = 1 := by rw [hs, one_mul]
    · simp [one_apply, e]
  change IsSymplectic (Linv * Q * E) ∧
    (Linv * Q * E).transpose * (L.transpose * L) * (Linv * Q * E) = _
  constructor
  · unfold IsSymplectic
    simp only [transpose_mul, hE]
    calc
      _ = E * (Q.transpose * (Linv.transpose * OMA.S_mo_259478.J n K * Linv) * Q) * E := by noncomm_ring
      _ = _ := by
        rw [h]
        simp [E, OMA.S_mo_259478.J, fromBlocks_multiply, hD, -fromBlocks_diagonal, -diagonal_mul_diagonal, -diagonal_neg]
  · have hLt : Linv.transpose * L.transpose = 1 := by rw [← transpose_mul, hL, transpose_one]
    simp only [transpose_mul, hE]
    calc
      _ = E * Q.transpose * (Linv.transpose * L.transpose) * (L * Linv) * Q * E := by noncomm_ring
      _ = _ := by
        rw [hLt, hL, mul_one, mul_one, mul_assoc E, hQ, mul_one]
        simp [E, fromBlocks_multiply, diagonal_mul_diagonal, -fromBlocks_diagonal]

lemma shear (A Ainv B D : Matrix (Fin n) (Fin n) K)
    (hA : A.transpose = A) (hAi : A * Ainv = 1) (_ : Ainv * A = 1)
    (hC : (Ainv * B).transpose = Ainv * B) :
    IsSympBlockDiag (fromBlocks A B B.transpose D) := by
  let C := Ainv * B
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := fromBlocks 1 (-C) 0 1
  have hCt : C.transpose = C := hC
  have hAC : A * C = B := by simp [C, ← mul_assoc, hAi]
  have hCA : C * A = B.transpose := by rw [← hAC, transpose_mul, hA, hCt]
  have hCB : C * B = B.transpose * C := by
    calc
      C * B = C * (A * C) := congrArg (fun X => C * X) hAC.symm
      _ = (C * A) * C := (mul_assoc C A C).symm
      _ = B.transpose * C := by rw [hCA]
  refine ⟨R, ?_, A, D - B.transpose * C, ?_⟩
  · simp [IsSymplectic, R, OMA.S_mo_259478.J, fromBlocks_multiply, fromBlocks_transpose, hCt]
  · simp [R, fromBlocks_multiply, fromBlocks_transpose, hCt, hAC, hCA, hCB, sub_eq_add_neg,
      add_comm]


lemma counter_pow : (OMA.S_mo_259478.J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 := by
  have h : OMA.S_mo_259478.J 2 K * counterexampleM K =
      fromBlocks (counterexampleB K).transpose 0 0 (-counterexampleB K) := by
    simp [OMA.S_mo_259478.J, counterexampleM, fromBlocks_multiply]
  rw [h, fromBlocks_diagonal_pow]
  have hneg : (-4 : K) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) =
      fromBlocks ((-4 : K) • (1 : Matrix (Fin 2) (Fin 2) K)) 0 0
        ((-4 : K) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
    rw [← fromBlocks_one (l := Fin 2) (m := Fin 2) (α := K), fromBlocks_smul]
    simp
  rw [hneg]
  simp only [fromBlocks_inj, eq_self, true_and]
  constructor
  all_goals
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, counterexampleB, one_apply]

lemma symp_not_diag {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (h : (OMA.S_mo_259478.J 2 F * M) ^ 4 = (-4 : F) • 1) : ¬ IsSympDiag M := by
  rintro ⟨R, a, d, hR, hD⟩
  let H := OMA.S_mo_259478.J 2 F * M
  let T := -(OMA.S_mo_259478.J 2 F) * R.transpose * OMA.S_mo_259478.J 2 F
  let N := OMA.S_mo_259478.J 2 F * fromBlocks (diagonal a) 0 0 (diagonal d)
  have hTR : T * R = 1 := symp_inv R hR
  have hRT : R * T = 1 := mul_eq_one_comm.mp hTR
  have hN : N = T * H * R := by
    dsimp [N, T, H]
    rw [← hD, symp_sim]
  have hpow : ∀ j : ℕ, N ^ j = T * H ^ j * R := by
    intro j
    induction j with
    | zero => simpa using hTR.symm
    | succ j ih =>
      rw [pow_succ, ih, hN, pow_succ]
      calc
        _ = T * H ^ j * (R * T) * H * R := by noncomm_ring
        _ = _ := by rw [hRT, mul_one]; noncomm_ring
  have h' : N ^ 4 = (-4 : F) • 1 := by
    rw [hpow, show H ^ 4 = (-4 : F) • 1 from h]
    simp [hTR]
  have hN' : N = fromBlocks 0 (diagonal d) (-diagonal a) 0 := by
    simp [N, OMA.S_mo_259478.J, fromBlocks_multiply, -fromBlocks_diagonal]
  have h2 : N ^ 2 = fromBlocks (-diagonal d * diagonal a) 0 0 (-diagonal a * diagonal d) := by
    rw [pow_two, hN']
    simp [fromBlocks_multiply]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h2, fromBlocks_diagonal_pow] at h'
  have hh := congrArg (fun X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F =>
    X (Sum.inl 0) (Sum.inl 0)) h'
  simp [pow_two, diagonal_mul_diagonal, one_apply] at hh
  have hnon : 0 ≤ (d 0 * a 0) * (d 0 * a 0) := mul_self_nonneg _
  nlinarith [hh]

lemma counter_block {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsSympBlockDiag (counterexampleM F) := by
  let T : Matrix (Fin 2) (Fin 2) F := diagonal (fun i => if i = 0 then 1 else -1)
  let R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
    fromBlocks 1 ((-(1 / 2 : F)) • T) T ((1 / 2 : F) • 1)
  refine ⟨R, ?_, (R.transpose * counterexampleM F * R).toBlocks₁₁,
    (R.transpose * counterexampleM F * R).toBlocks₂₂, ?_⟩
  · unfold IsSymplectic
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [R, T, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, one_apply, diagonal_apply]
  · rw [Matrix.ext_iff_blocks]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, true_and, and_true]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [R, T, counterexampleM, counterexampleB, toBlocks₁₂, toBlocks₂₁,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply, diagonal_apply]


def matTwo (a b c d : K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
  fromBlocks (diagonal (fun _ => a)) (diagonal (fun _ => b))
    (diagonal (fun _ => c)) (diagonal (fun _ => d))

lemma diag_two_of (x y z p q r s : K)
    (hdet : p * s - q * r = 1) (hoff : p * (x * q + y * s) + r * (y * q + z * s) = 0) :
    IsSympDiag (matTwo x y y z) := by
  refine ⟨matTwo p q r s, fun _ => p * (x * p + y * r) + r * (y * p + z * r),
    fun _ => q * (x * q + y * s) + s * (y * q + z * s), ?_, ?_⟩
  · unfold IsSymplectic
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [matTwo, OMA.S_mo_259478.J, Matrix.mul_apply, Fintype.sum_sum_type,
        one_apply]
    all_goals first | linear_combination hdet | linear_combination -hdet | ring
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [matTwo, Matrix.mul_apply, Fintype.sum_sum_type]
    all_goals first | linear_combination hoff | ring

lemma diag_two {F : Type} [Field F]
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F) (h : M.transpose = M)
    (h2 : (2 : F) ≠ 0) : IsSympDiag M := by
  let x := M (Sum.inl 0) (Sum.inl 0)
  let y := M (Sum.inl 0) (Sum.inr 0)
  let z := M (Sum.inr 0) (Sum.inr 0)
  have hy : M (Sum.inr 0) (Sum.inl 0) = y :=
    congrArg (fun X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F => X (Sum.inl 0) (Sum.inr 0)) h
  have hM : M = matTwo x y y z := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [matTwo, x, y, z, hy]
  rw [hM]
  by_cases hx : x = 0
  · by_cases hz : z = 0
    · apply diag_two_of x y z 1 (-1/2) 1 (1/2)
      · field_simp
        ring
      · rw [hx, hz]
        ring
    · apply diag_two_of x y z 1 0 (-y/z) 1
      · ring
      · field_simp
        ring
  · apply diag_two_of x y z 1 (-y/x) 0 1
    · ring
    · field_simp
      ring

end OMA.Aux_mo_259478

open OMA.Aux_mo_259478 OMA.S_mo_259478 in
theorem OMA.solution : type_of% @OMA.S_mo_259478.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ H h
    exact htrace H h
  · intro n K _ M P Pinv h hp hi
    exact simptrace M P Pinv h hp hi
  · intro n K _ A B D hA hD
    dsimp
    have h := ham_sym _ (sym_block A B D hA hD)
    refine ⟨h, ?_, ?_⟩
    · intro R hR
      exact ⟨symp_inv R hR, symp_sim R _⟩
    · intro u v lam mu hu hv
      exact eigen_orth _ h u v lam mu hu hv
  · intro n K _
    exact cartan
  · intro n K _
    exact williamson
  · intro n K _
    exact shear
  · intro K _ _ _
    exact ⟨sym_block 0 (counterexampleB K) 0 (Matrix.transpose_zero) (Matrix.transpose_zero),
      counter_pow, symp_not_diag _ counter_pow, counter_block⟩
  · intro K _ _ _ _ M h
    exact diag_two M h (by norm_num)
