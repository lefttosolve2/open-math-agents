import OMAStatements.S_mo_259478

namespace OMA.P_mo_259478

open OMA.S_mo_259478

/-! ### Basic identities for `J n K` -/

private lemma J_transpose (n : ℕ) (K : Type 0) [Ring K] :
    (J n K).transpose = -(J n K) := by
  unfold J
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.transpose_neg, Matrix.transpose_one, Matrix.fromBlocks_neg,
      neg_zero, neg_neg]

private lemma J_mul_J (n : ℕ) (K : Type 0) [Ring K] :
    J n K * J n K = -1 := by
  unfold J
  rw [Matrix.fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_neg, mul_one]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

private lemma neg_J_mul_J (n : ℕ) (K : Type 0) [Ring K] :
    -(J n K) * J n K = 1 := by
  rw [neg_mul, J_mul_J, neg_neg]

/-! ### Part (1): Hamiltonian trace vanishing & similarity obstruction -/

private lemma hamiltonian_trace_zero (n : ℕ) (K : Type 0) [CommRing K]
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hH : IsHamiltonian H) :
    H.trace = 0 := by
  have hblk : H = Matrix.fromBlocks (H.submatrix Sum.inl Sum.inl)
      (H.submatrix Sum.inl Sum.inr)
      (H.submatrix Sum.inr Sum.inl)
      (H.submatrix Sum.inr Sum.inr) := (Matrix.fromBlocks_toBlocks H).symm
  set X := H.submatrix Sum.inl Sum.inl
  set Y := H.submatrix Sum.inl Sum.inr
  set Z := H.submatrix Sum.inr Sum.inl
  set W := H.submatrix Sum.inr Sum.inr
  have hH' : J n K * Matrix.fromBlocks X Y Z W +
      (Matrix.fromBlocks X Y Z W).transpose * J n K = 0 := by
    rw [← hblk]; exact hH
  unfold J at hH'
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add] at hH'
  have hWX : W + X.transpose = 0 := by
    ext i j
    have hij := congrFun (congrFun hH' (Sum.inl i)) (Sum.inr j)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero,
      neg_mul, mul_neg] at hij
    exact hij
  have hW : W = -X.transpose := eq_neg_of_add_eq_zero_left hWX
  rw [hblk]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  rw [hW]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_neg_distrib, add_neg_cancel]

private lemma not_similar_to_hamiltonian (n : ℕ) (K : Type 0) [CommRing K]
    (M P Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hM : M.trace ≠ 0) (hPP : P * Pinv = 1) (_hPP' : Pinv * P = 1) :
    ¬ IsHamiltonian (Pinv * M * P) := by
  intro hH
  have htr0 := hamiltonian_trace_zero n K (Pinv * M * P) hH
  have htr : (Pinv * M * P).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, one_mul]
  rw [htr] at htr0
  exact hM htr0

/-! ### Part (2): `J M` is Hamiltonian, symplectic similarity, and `J`-orthogonality -/

private lemma J_mul_symm_hamiltonian (n : ℕ) (K : Type 0) [CommRing K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hM : M.transpose = M) :
    IsHamiltonian (J n K * M) := by
  unfold IsHamiltonian
  rw [Matrix.transpose_mul, hM, J_transpose, ← Matrix.mul_assoc, J_mul_J,
      neg_mul, one_mul, Matrix.mul_assoc, neg_mul, J_mul_J, neg_neg, mul_one,
      neg_add_cancel]

private lemma symp_left_inv_and_sim (n : ℕ) (K : Type 0) [CommRing K]
    (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hR : IsSymplectic R) :
    let Rinv := -(J n K) * R.transpose * J n K
    Rinv * R = 1 ∧ J n K * (R.transpose * M * R) = Rinv * (J n K * M) * R := by
  intro Rinv
  refine ⟨?_, ?_⟩
  · show -(J n K) * R.transpose * J n K * R = 1
    rw [Matrix.mul_assoc (-(J n K)) R.transpose (J n K),
        Matrix.mul_assoc (-(J n K)) (R.transpose * J n K) R, hR, neg_J_mul_J]
  · show J n K * (R.transpose * M * R) = -(J n K) * R.transpose * J n K * (J n K * M) * R
    rw [Matrix.mul_assoc (-(J n K) * R.transpose) (J n K) (J n K * M),
        ← Matrix.mul_assoc (J n K) (J n K) M, J_mul_J,
        neg_mul (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) M, one_mul,
        mul_neg, neg_mul (J n K) R.transpose, neg_mul (J n K * R.transpose) M,
        neg_neg,
        Matrix.mul_assoc (J n K) R.transpose M, Matrix.mul_assoc (J n K) (R.transpose * M) R]

private lemma hamiltonian_eigenvector_orth (n : ℕ) (K : Type 0) [CommRing K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hM : M.transpose = M)
    (u v : Fin n ⊕ Fin n → K) (lam mu : K)
    (hu : (J n K * M).mulVec u = lam • u)
    (hv : (J n K * M).mulVec v = mu • v) :
    (lam + mu) * dotProduct u ((J n K).mulVec v) = 0 := by
  have hH : J n K * (J n K * M) + (J n K * M).transpose * J n K = 0 :=
    J_mul_symm_hamiltonian n K M hM
  have h1 : lam * dotProduct u ((J n K).mulVec v) =
      dotProduct u (((J n K * M).transpose * J n K).mulVec v) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hu, ← Matrix.vecMul_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : mu * dotProduct u ((J n K).mulVec v) =
      dotProduct u ((J n K * (J n K * M)).mulVec v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec]
  rw [add_mul, h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_comm, hH,
      Matrix.zero_mulVec, dotProduct_zero]

/-! ### Part (3): Explicit Cartan-subalgebra-to-diagonalization algorithm -/

private lemma cartan_to_diag (n : ℕ) (K : Type 0) [CommRing K]
    (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (lam : Fin n → K) (s : K)
    (hR : IsSymplectic R) (hs : 2 * s * s = 1)
    (hC : (-(J n K) * R.transpose * J n K) * (J n K * M) * R =
      Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal (fun i => -lam i))) :
    let U := Matrix.fromBlocks (s • (1 : Matrix (Fin n) (Fin n) K))
               (-(s • (1 : Matrix (Fin n) (Fin n) K)))
               (s • (1 : Matrix (Fin n) (Fin n) K))
               (s • (1 : Matrix (Fin n) (Fin n) K))
    IsSymplectic (R * U) ∧
    (R * U).transpose * M * (R * U) =
      Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal (fun i => -lam i)) := by
  intro U
  have hss : s * s + s * s = 1 := by
    calc s * s + s * s = (2 : K) * (s * s) := (two_mul (s * s)).symm
      _ = 2 * s * s := (mul_assoc (2 : K) s s).symm
      _ = 1 := hs
  have hU_symp : IsSymplectic U := by
    unfold IsSymplectic J
    dsimp only [U]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_neg,
        Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, mul_one,
      Matrix.mul_smul, smul_smul,
      ← add_smul, hss, one_smul, add_neg_cancel, neg_add_cancel]
    rw [← neg_add, ← add_smul, hss, one_smul]
  have hRU_symp : IsSymplectic (R * U) := by
    unfold IsSymplectic
    calc (R * U).transpose * J n K * (R * U)
        = U.transpose * (R.transpose * J n K * R) * U := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = U.transpose * J n K * U := by rw [hR]
      _ = J n K := hU_symp
  have hJM_eq : J n K * (R.transpose * M * R) =
      Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal (fun i => -lam i)) := by
    rw [(symp_left_inv_and_sim n K M R hR).2, hC]
  have hRMR : R.transpose * M * R =
      Matrix.fromBlocks 0 (Matrix.diagonal lam) (Matrix.diagonal lam) 0 := by
    have h := congrArg (fun X => -(J n K) * X) hJM_eq
    rw [← Matrix.mul_assoc, neg_J_mul_J, one_mul] at h
    rw [h]
    unfold J
    rw [Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul,
      Matrix.diagonal_neg, neg_neg]
  refine ⟨hRU_symp, ?_⟩
  have hstep : (R * U).transpose * M * (R * U) = U.transpose * (R.transpose * M * R) * U := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hstep, hRMR]
  dsimp only [U]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, neg_mul, mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    ← add_smul, hss, one_smul, add_neg_cancel, neg_add_cancel]
  rw [← neg_add, ← add_smul, hss, one_smul, Matrix.diagonal_neg]

/-! ### Part (4): Explicit Williamson diagonalization algorithm -/

private lemma w_diag_mul_diag {n : ℕ} {K : Type 0} [CommRing K] (f g : Fin n → K) :
    Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal (fun i => f i * g i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.mul_apply, Matrix.diagonal]
  · simp [Matrix.mul_apply, Matrix.diagonal, hij]

private lemma w_diag_one {n : ℕ} {K : Type 0} [CommRing K] :
    Matrix.diagonal (fun _ : Fin n => (1 : K)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

private lemma williamson_alg (n : ℕ) (K : Type 0) [CommRing K]
    (L Linv Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (s sInv : Fin n → K)
    (hLL : L * Linv = 1) (_hLL' : Linv * L = 1)
    (hQ : Q.transpose * Q = 1)
    (hs : ∀ i, s i * sInv i = 1)
    (hSchur : Q.transpose * (Linv.transpose * J n K * Linv) * Q =
      Matrix.fromBlocks 0 (Matrix.diagonal (fun i => sInv i * sInv i))
        (-Matrix.diagonal (fun i => sInv i * sInv i)) 0) :
    let R := Linv * Q * Matrix.fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s)
    IsSymplectic R ∧
    R.transpose * (L.transpose * L) * R =
      Matrix.fromBlocks (Matrix.diagonal (fun i => s i * s i)) 0 0
        (Matrix.diagonal (fun i => s i * s i)) := by
  intro R
  set Ds : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
    Matrix.fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s)
  have hDsT : Ds.transpose = Ds := by
    dsimp only [Ds]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose]
  have hss1 : (fun i => s i * (sInv i * sInv i) * s i) = fun _ => (1 : K) := by
    funext i
    calc s i * (sInv i * sInv i) * s i
        = (s i * sInv i) * (s i * sInv i) := by
          rw [← mul_assoc (s i) (sInv i) (sInv i), mul_assoc (s i * sInv i) (sInv i) (s i),
              mul_comm (sInv i) (s i)]
      _ = 1 * 1 := by rw [hs i]
      _ = 1 := mul_one 1
  refine ⟨?_, ?_⟩
  · unfold IsSymplectic
    dsimp only [R]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hDsT]
    have hassoc : Ds * (Q.transpose * Linv.transpose) * J n K * (Linv * Q * Ds) =
        Ds * (Q.transpose * (Linv.transpose * J n K * Linv) * Q) * Ds := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hSchur]
    dsimp only [Ds]
    unfold J
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_zero,
      w_diag_mul_diag, hss1, w_diag_one]
  · have hLR : L * R = Q * Ds := by
      dsimp only [R]
      rw [← Matrix.mul_assoc L (Linv * Q) Ds, ← Matrix.mul_assoc L Linv Q, hLL, one_mul]
    have h1 : R.transpose * (L.transpose * L) * R = (L * R).transpose * (L * R) := by
      rw [Matrix.transpose_mul L R]
      simp only [Matrix.mul_assoc]
    rw [h1, hLR, Matrix.transpose_mul, hDsT]
    have h2 : Ds * Q.transpose * (Q * Ds) = Ds * (Q.transpose * Q) * Ds := by
      simp only [Matrix.mul_assoc]
    rw [h2, hQ, mul_one]
    dsimp only [Ds]
    rw [Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, w_diag_mul_diag]

/-! ### Part (5): Explicit symplectic shear Schur-complement block-diagonalization -/

private lemma shear_block_diag (n : ℕ) (K : Type 0) [CommRing K]
    (A Ainv B D : Matrix (Fin n) (Fin n) K)
    (hA : A.transpose = A) (hAA : A * Ainv = 1) (_hAA' : Ainv * A = 1)
    (hAB : (Ainv * B).transpose = Ainv * B) :
    IsSympBlockDiag (Matrix.fromBlocks A B B.transpose D) := by
  let X := Ainv * B
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 1 (-X) 0 1
  refine ⟨R, ?_, ?_⟩
  · unfold IsSymplectic J
    dsimp only [R]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_neg, hAB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, neg_zero]
    dsimp only [X]
    rw [add_neg_cancel]
  · refine ⟨A, D - B.transpose * X, ?_⟩
    dsimp only [R]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_neg, hAB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hAX : A * X = B := by
      dsimp only [X]; rw [← Matrix.mul_assoc, hAA, one_mul]
    have hXA : X * A = B.transpose := by
      have h := congrArg Matrix.transpose hAX
      rw [Matrix.transpose_mul, hA, hAB] at h
      exact h
    simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one, neg_mul, mul_neg]
    dsimp only [X] at hAX hXA ⊢
    rw [hAX, hXA, neg_add_cancel, neg_add_cancel]
    simp only [zero_mul, neg_zero, zero_add]
    rw [show Ainv * B * B = B.transpose * (Ainv * B) by rw [← hXA, Matrix.mul_assoc (Ainv * B) A (Ainv * B), hAX],
        add_comm, ← sub_eq_add_neg]

/-! ### Part (6): Constructive left-inverse ⇒ right-inverse & `4 × 4` indefinite separation -/

private lemma eq_zero_or_ne_zero_of_ord {K : Type 0} [LinearOrder K] [Zero K] (x : K) :
    x = 0 ∨ x ≠ 0 := by
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · exact Or.inr (ne_of_lt hlt)
  · exact Or.inl heq
  · exact Or.inr (ne_of_gt hgt)

private lemma exists_nonzero_coord {K : Type 0} [LinearOrder K] [Zero K] :
    ∀ {m : ℕ} (f : Fin m → K), (∃ i, f i ≠ 0) ∨ (∀ i, f i = 0)
  | 0, _ => Or.inr fun i => i.elim0
  | m + 1, f =>
    match eq_zero_or_ne_zero_of_ord (f 0) with
    | Or.inr hne => Or.inl ⟨0, hne⟩
    | Or.inl h0 =>
      match exists_nonzero_coord (fun i : Fin m => f i.succ) with
      | Or.inl ⟨i, hi⟩ => Or.inl ⟨i.succ, hi⟩
      | Or.inr hall => Or.inr fun i => Fin.cases h0 hall i

private lemma span_of_linIndep_aux {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ (m : ℕ) (v : Fin m → Fin m → K),
      (∀ c : Fin m → K, (∀ r : Fin m, ∑ j : Fin m, c j * v j r = 0) → ∀ j, c j = 0) →
      ∀ w : Fin m → K, ∃ c : Fin m → K, ∀ r : Fin m, ∑ j : Fin m, c j * v j r = w r
  | 0, _, _, _ => ⟨fun i => i.elim0, fun r => r.elim0⟩
  | m + 1, v, hind, w => by
    -- Check whether some v k 0 ≠ 0
    rcases exists_nonzero_coord (fun k : Fin (m + 1) => v k 0) with ⟨k, hvk0⟩ | hall0
    · -- Eliminate coordinate 0 using pivot k
      let idx (i : Fin m) : Fin (m + 1) := if i.val < k.val then i.castSucc else i.succ
      have hidx_ne : ∀ i : Fin m, idx i ≠ k := by
        intro i h
        dsimp only [idx] at h
        split_ifs at h with hlt
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
      have hidx_inj : ∀ i₁ i₂ : Fin m, idx i₁ = idx i₂ → i₁ = i₂ := by
        intro i₁ i₂ h
        dsimp only [idx] at h
        split_ifs at h with h1 h2 h2
        · ext; have hv := congrArg Fin.val h; simpa using hv
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · ext; have hv := congrArg Fin.val h; simpa using hv
      -- Reduced vectors v' i (r' : Fin m) := v (idx i) r'.succ - (v (idx i) 0 / v k 0) * v k r'.succ
      let v' (i : Fin m) (r' : Fin m) : K :=
        v (idx i) r'.succ - (v (idx i) 0 / v k 0) * v k r'.succ
      -- Helper to lift coefficients c' : Fin m → K + pivot coeff ck to Fin (m + 1) → K
      let lift (c' : Fin m → K) (ck : K) (j : Fin (m + 1)) : K :=
        if h : j = k then ck
        else if hlt : j.val < k.val then c' ⟨j.val, by omega⟩
        else c' ⟨j.val - 1, by have := j.isLt; have := Fin.val_ne_of_ne h; omega⟩
      have hlift_k : ∀ c' ck, lift c' ck k = ck := fun c' ck => by simp [lift]
      have hlift_idx : ∀ c' ck (i : Fin m), lift c' ck (idx i) = c' i := by
        intro c' ck i
        have hne := hidx_ne i
        dsimp only [lift]
        rw [dif_neg hne]
        dsimp only [idx]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; simp at h2; omega
        · exfalso; simp at h3; omega
        · rfl
      have hsum_split : ∀ (f : Fin (m + 1) → K),
          ∑ j : Fin (m + 1), f j = f k + ∑ i : Fin m, f (idx i) := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        congr 1
        refine (Finset.sum_nbij idx (fun i _ => Finset.mem_erase.mpr ⟨hidx_ne i, Finset.mem_univ _⟩)
          (fun i₁ _ i₂ _ h => hidx_inj i₁ i₂ h) ?_ (fun _ _ => rfl)).symm
        intro j hj
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        by_cases hlt : j.val < k.val
        · refine ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [idx]; rw [if_pos hlt]; ext; rfl
        · have hjpos : 0 < j.val := by have := Fin.val_ne_of_ne hne; omega
          refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [idx]
          have hnot : ¬ j.val - 1 < k.val := by have := Fin.val_ne_of_ne hne; omega
          rw [if_neg hnot]; ext; simp; omega
      have hind' : ∀ c' : Fin m → K, (∀ r' : Fin m, ∑ i : Fin m, c' i * v' i r' = 0) → ∀ i, c' i = 0 := by
        intro c' hc'
        let ck : K := -(∑ i : Fin m, c' i * (v (idx i) 0 / v k 0))
        have hzero : ∀ r : Fin (m + 1), ∑ j : Fin (m + 1), lift c' ck j * v j r = 0 := by
          intro r
          rw [hsum_split, hlift_k]
          simp only [hlift_idx]
          refine Fin.cases ?_ (fun r' => ?_) r
          · dsimp only [ck]
            rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc, div_mul_cancel₀ _ hvk0]
          · have hrew : ck * v k r'.succ + ∑ i : Fin m, c' i * v (idx i) r'.succ =
                ∑ i : Fin m, c' i * v' i r' := by
              dsimp only [ck, v']
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_sub, mul_assoc, sub_eq_add_neg, add_comm]
            rw [hrew, hc' r']
        have hall := hind (lift c' ck) hzero
        intro i
        have := hall (idx i)
        rwa [hlift_idx] at this
      let w' (r' : Fin m) : K := w r'.succ - (w 0 / v k 0) * v k r'.succ
      rcases span_of_linIndep_aux m v' hind' w' with ⟨c', hc'⟩
      let ck : K := w 0 / v k 0 - ∑ i : Fin m, c' i * (v (idx i) 0 / v k 0)
      refine ⟨lift c' ck, fun r => ?_⟩
      rw [hsum_split, hlift_k]
      simp only [hlift_idx]
      refine Fin.cases ?_ (fun r' => ?_) r
      · dsimp only [ck]
        rw [sub_mul, div_mul_cancel₀ _ hvk0, Finset.sum_mul]
        have heq : ∑ i : Fin m, c' i * (v (idx i) 0 / v k 0) * v k 0 =
            ∑ i : Fin m, c' i * v (idx i) 0 :=
          Finset.sum_congr rfl fun i _ => by rw [mul_assoc, div_mul_cancel₀ _ hvk0]
        rw [heq, sub_add_cancel]
      · dsimp only [ck]
        rw [sub_mul, Finset.sum_mul]
        have hrew : (w 0 / v k 0) * v k r'.succ -
            (∑ i : Fin m, c' i * (v (idx i) 0 / v k 0) * v k r'.succ) +
            ∑ i : Fin m, c' i * v (idx i) r'.succ =
            (w 0 / v k 0) * v k r'.succ + ∑ i : Fin m, c' i * v' i r' := by
          rw [sub_eq_add_neg, add_assoc]
          congr 1
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [v']
          rw [mul_sub, mul_assoc, sub_eq_add_neg, add_comm]
        rw [hrew, hc' r']
        dsimp only [w']
        rw [add_sub_cancel]
    · -- All v k 0 = 0: impossible! The first m vectors restrict to m linearly independent vectors in K^m,
      -- so they span the (m+1)-th vector v (Fin.last m), contradicting hind!
      exfalso
      let v0 (i : Fin m) (r' : Fin m) : K := v i.castSucc r'.succ
      have hind0 : ∀ c0 : Fin m → K, (∀ r' : Fin m, ∑ i : Fin m, c0 i * v0 i r' = 0) → ∀ i, c0 i = 0 := by
        intro c0 hc0
        let c : Fin (m + 1) → K := Fin.snoc c0 0
        have hzero : ∀ r : Fin (m + 1), ∑ j : Fin (m + 1), c j * v j r = 0 := by
          intro r
          refine Fin.cases ?_ (fun r' => ?_) r
          · refine Finset.sum_eq_zero fun j _ => ?_
            rw [hall0 j, mul_zero]
          · rw [Fin.sum_univ_castSucc]
            dsimp only [c]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
            exact hc0 r'
        have hall := hind c hzero
        intro i
        have := hall i.castSucc
        simpa [c] using this
      rcases span_of_linIndep_aux m v0 hind0 (fun r' => v (Fin.last m) r'.succ) with ⟨c0, hc0⟩
      let c : Fin (m + 1) → K := Fin.snoc c0 (-1)
      have hzero : ∀ r : Fin (m + 1), ∑ j : Fin (m + 1), c j * v j r = 0 := by
        intro r
        refine Fin.cases ?_ (fun r' => ?_) r
        · refine Finset.sum_eq_zero fun j _ => ?_
          rw [hall0 j, mul_zero]
        · rw [Fin.sum_univ_castSucc]
          dsimp only [c]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_mul, one_mul]
          rw [hc0 r', add_neg_cancel]
      have hlast := hind c hzero (Fin.last m)
      simp only [c, Fin.snoc_last, neg_eq_zero, one_ne_zero] at hlast

private lemma mul_eq_one_comm_4 {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) (hAB : A * B = 1) : B * A = 1 := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i =>
        match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr 0
        | _ => Sum.inr 1
      invFun := fun s =>
        match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr i => ⟨i.val + 2, by omega⟩
      left_inv := fun i => by
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      right_inv := fun s => by
        rcases s with i | i <;> (rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl) }
  let v (j r : Fin 4) : K := B (e r) (e j)
  have hind : ∀ c : Fin 4 → K, (∀ r : Fin 4, ∑ j : Fin 4, c j * v j r = 0) → ∀ j, c j = 0 := by
    intro c hc
    have hBmul : B.mulVec (fun s => c (e.symm s)) = 0 := by
      ext s
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Equiv.sum_comp e]
      have h := hc (e.symm s)
      simp only [v, Equiv.apply_symm_apply] at h
      simpa only [Equiv.symm_apply_apply, mul_comm] using h
    have h1 := congrArg A.mulVec hBmul
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    intro j
    have hj := congrFun h1 (e j)
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hj
  rcases span_of_linIndep_aux 4 v hind (fun r => if r = 0 then 1 else 0) with ⟨c0, hc0⟩
  rcases span_of_linIndep_aux 4 v hind (fun r => if r = 1 then 1 else 0) with ⟨c1, hc1⟩
  rcases span_of_linIndep_aux 4 v hind (fun r => if r = 2 then 1 else 0) with ⟨c2, hc2⟩
  rcases span_of_linIndep_aux 4 v hind (fun r => if r = 3 then 1 else 0) with ⟨c3, hc3⟩
  let col (k : Fin 4) : Fin 4 → K :=
    match k.val with
    | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
  have hcol : ∀ k r : Fin 4, ∑ j : Fin 4, col k j * v j r = if r = k then 1 else 0 := by
    intro k r
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hc0 r
    | 1, _ => exact hc1 r
    | 2, _ => exact hc2 r
    | 3, _ => exact hc3 r
  let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K := fun s t => col (e.symm t) (e.symm s)
  have hBC : B * C = 1 := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp e]
    have h := hcol (e.symm t) (e.symm s)
    simp only [v, C, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h ⊢
    rw [show (∑ x : Fin 4, B s (e x) * col (e.symm t) x) = ∑ x : Fin 4, col (e.symm t) x * B s (e x) from
      Finset.sum_congr rfl fun x _ => mul_comm _ _, h]
    by_cases hst : s = t
    · subst hst; simp
    · have hne : e.symm s ≠ e.symm t := fun heq => hst (e.symm.injective heq)
      simp [hst, hne]
  have hCA : C = A := by
    calc C = 1 * C := (one_mul C).symm
      _ = (A * B) * C := by rw [hAB]
      _ = A * (B * C) := Matrix.mul_assoc A B C
      _ = A * 1 := by rw [hBC]
      _ = A := mul_one A
  rwa [hCA] at hBC

private lemma counterexampleB_pow4 (K : Type 0) [CommRing K] :
    (counterexampleB K) ^ 4 = (-4 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hB2 : counterexampleB K * counterexampleB K =
      Matrix.of (fun i j : Fin 2 => if i = 0 then (if j = 0 then 0 else (2 : K))
        else (if j = 0 then (-2 : K) else 0)) := by
    ext i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ =>
      simp [Matrix.mul_apply, counterexampleB]
    | 0, _, 1, _ =>
      simp [Matrix.mul_apply, counterexampleB]
    | 1, _, 0, _ =>
      simp [Matrix.mul_apply, counterexampleB]
      rw [← neg_add, ← two_mul, mul_one]
    | 1, _, 1, _ =>
      simp [Matrix.mul_apply, counterexampleB]
  have hpow4 : (counterexampleB K) ^ 4 =
      (counterexampleB K * counterexampleB K) * (counterexampleB K * counterexampleB K) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [hpow4, hB2]
  ext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ =>
    simp [Matrix.mul_apply]
    norm_num
  | 0, _, 1, _ =>
    simp [Matrix.mul_apply]
  | 1, _, 0, _ =>
    simp [Matrix.mul_apply]
  | 1, _, 1, _ =>
    simp [Matrix.mul_apply]
    norm_num

private lemma counterexample_4x4 (K : Type 0) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (counterexampleM K).transpose = counterexampleM K ∧
    (J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 ∧
    ¬ IsSympDiag (counterexampleM K) ∧
    IsSympBlockDiag (counterexampleM K) := by
  have hsymm : (counterexampleM K).transpose = counterexampleM K := by
    unfold counterexampleM
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose]
  have hJM : J 2 K * counterexampleM K =
      Matrix.fromBlocks (counterexampleB K).transpose 0 0 (-(counterexampleB K)) := by
    unfold J counterexampleM
    rw [Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul]
  have hJM4 : (J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 := by
    rw [hJM]
    have hpow4 : ∀ (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K),
        X ^ 4 = (X * X) * (X * X) := fun X => by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [hpow4]
    simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add,
      neg_mul, mul_neg, neg_neg, neg_zero]
    have hB4 : (counterexampleB K * counterexampleB K) * (counterexampleB K * counterexampleB K) =
        (-4 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      have h := counterexampleB_pow4 K
      simpa only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc] using h
    have hBT4 : ((counterexampleB K).transpose * (counterexampleB K).transpose) *
        ((counterexampleB K).transpose * (counterexampleB K).transpose) =
        (-4 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hB4,
          Matrix.transpose_smul, Matrix.transpose_one]
    rw [hB4, hBT4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  refine ⟨hsymm, hJM4, ?_, ?_⟩
  · -- Not symplectically diagonalizable
    rintro ⟨R, a, d, hR, hdiag⟩
    set Rinv := -(J 2 K) * R.transpose * J 2 K
    have hinvL : Rinv * R = 1 := (symp_left_inv_and_sim 2 K (counterexampleM K) R hR).1
    have hinvR : R * Rinv = 1 := mul_eq_one_comm_4 Rinv R hinvL
    have hsim : J 2 K * (R.transpose * counterexampleM K * R) =
        Rinv * (J 2 K * counterexampleM K) * R :=
      (symp_left_inv_and_sim 2 K (counterexampleM K) R hR).2
    rw [hdiag] at hsim
    set Y := J 2 K * Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal d)
    have hY4_sim : Y ^ 4 = Rinv * (J 2 K * counterexampleM K) ^ 4 * R := by
      have hpow2 : ∀ (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K),
          (Rinv * X * R) * (Rinv * X * R) = Rinv * (X * X) * R := by
        intro X
        calc (Rinv * X * R) * (Rinv * X * R)
            = Rinv * X * (R * Rinv) * X * R := by simp only [Matrix.mul_assoc]
          _ = Rinv * X * 1 * X * R := by rw [hinvR]
          _ = Rinv * (X * X) * R := by simp only [mul_one, Matrix.mul_assoc]
      have hpow : ∀ (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K),
          (Rinv * X * R) ^ 4 = Rinv * X ^ 4 * R := by
        intro X
        have h4 : ∀ Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K, Z ^ 4 = (Z * Z) * (Z * Z) := by
          intro Z; simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
        rw [h4, h4 X, hpow2 X, hpow2 (X * X)]
      rw [hsim, hpow]
    rw [hJM4, Matrix.mul_smul, Matrix.smul_mul, mul_one, hinvL] at hY4_sim
    -- Compute Y^4 directly as a nonnegative diagonal matrix
    have hY : Y = Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal a) 0 := by
      dsimp only [Y]; unfold J
      rw [Matrix.fromBlocks_multiply]
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul]
    have hY2 : Y * Y = Matrix.fromBlocks (Matrix.diagonal (fun i => -(d i * a i))) 0 0
        (Matrix.diagonal (fun i => -(a i * d i))) := by
      rw [hY, Matrix.fromBlocks_multiply]
      simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_zero,
        w_diag_mul_diag, ← Matrix.diagonal_neg]
    have hY4 : Y ^ 4 = Matrix.fromBlocks (Matrix.diagonal (fun i => (d i * a i) * (d i * a i))) 0 0
        (Matrix.diagonal (fun i => (a i * d i) * (a i * d i))) := by
      have h4 : Y ^ 4 = (Y * Y) * (Y * Y) := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      rw [h4, hY2, Matrix.fromBlocks_multiply]
      simp only [zero_mul, mul_zero, add_zero, zero_add, w_diag_mul_diag, neg_mul_neg]
    rw [hY4] at hY4_sim
    have h00 := congrFun (congrFun hY4_sim (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hnn : (0 : K) ≤ (d 0 * a 0) * (d 0 * a 0) := mul_self_nonneg (d 0 * a 0)
    rw [h00] at hnn
    have hneg : (-4 : K) < 0 := by
      have h1 : (0 : K) < 1 := zero_lt_one
      have h2 : (0 : K) < 2 := by
        have := add_pos h1 h1; rwa [← two_mul, mul_one] at this
      have h4 : (0 : K) < 4 := by
        have := add_pos h2 h2
        rwa [show (2 : K) + 2 = 4 by norm_num] at this
      exact neg_lt_zero.mpr h4
    exact not_lt_of_ge hnn hneg
  · -- Symplectically block-diagonalizable via explicit rational R_4
    let half : K := (2 : K)⁻¹
    have h2ne : (2 : K) ≠ 0 := by
      have h1 : (0 : K) < 1 := zero_lt_one
      have h2 : (0 : K) < 2 := by
        have := add_pos h1 h1; rwa [← two_mul, mul_one] at this
      exact ne_of_gt h2
    have hhh : half + half = 1 := by
      dsimp only [half]
      rw [← two_mul, mul_inv_cancel₀ h2ne]
    have h2half : 2 * half = 1 := by rw [two_mul, hhh]
    have h2hh : 2 * (half * half) = half := by rw [← mul_assoc, h2half, one_mul]
    let Qblk : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun i j => if i = 0 then -half else if j = 0 then -half else half
    let Sblk : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun i j => if i = 0 then half else if j = 0 then half else -half
    let Tblk : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal (fun _ => half)
    let R4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K := Matrix.fromBlocks 1 Qblk Sblk Tblk
    have hQT : Qblk.transpose = Qblk := by
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl
    have hST : Sblk.transpose = Sblk := by
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl
    have hTT : Tblk.transpose = Tblk := Matrix.diagonal_transpose _
    have hSQ : Sblk * Qblk = Matrix.diagonal (fun _ => -half) := by
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ =>
        simp [Matrix.mul_apply, Sblk, Qblk, Matrix.diagonal, h2hh]
      | 0, _, 1, _ =>
        simp [Matrix.mul_apply, Sblk, Qblk, Matrix.diagonal]
      | 1, _, 0, _ =>
        simp [Matrix.mul_apply, Sblk, Qblk, Matrix.diagonal]
      | 1, _, 1, _ =>
        simp [Matrix.mul_apply, Sblk, Qblk, Matrix.diagonal]
        rw [← neg_add, ← two_mul, h2hh]
    have hQS : Qblk * Sblk = Matrix.diagonal (fun _ => -half) := by
      have h := congrArg Matrix.transpose hSQ
      rw [Matrix.transpose_mul, hQT, hST, Matrix.diagonal_transpose] at h
      exact h
    have hT_sub_SQ : Tblk - Sblk * Qblk = 1 := by
      rw [hSQ]
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => simp [Tblk, Matrix.diagonal, sub_neg_eq_add, hhh]
      | 0, _, 1, _ => simp [Tblk, Matrix.diagonal]
      | 1, _, 0, _ => simp [Tblk, Matrix.diagonal]
      | 1, _, 1, _ => simp [Tblk, Matrix.diagonal, sub_neg_eq_add, hhh]
    have hR4_symp : IsSymplectic R4 := by
      unfold IsSymplectic J
      dsimp only [R4]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, hQT, hST, hTT,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [mul_zero, add_zero, zero_add, one_mul, mul_one,
        neg_mul, mul_neg, neg_add_cancel]
      have hQT_eq : Qblk * Tblk = Tblk * Qblk := by
        ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        match i, hi, j, hj with
        | 0, _, 0, _ => simp [Matrix.mul_apply, Qblk, Tblk, Matrix.diagonal]
        | 0, _, 1, _ => simp [Matrix.mul_apply, Qblk, Tblk, Matrix.diagonal]
        | 1, _, 0, _ => simp [Matrix.mul_apply, Qblk, Tblk, Matrix.diagonal]
        | 1, _, 1, _ => simp [Matrix.mul_apply, Qblk, Tblk, Matrix.diagonal]
      have h12 : -(Sblk * Qblk) + Tblk = 1 := by
        rw [add_comm, ← sub_eq_add_neg]; exact hT_sub_SQ
      have h21 : -Tblk + Qblk * Sblk = -1 := by
        rw [hQS, ← hSQ, add_comm, ← sub_eq_add_neg, ← neg_sub, hT_sub_SQ]
      have h22 : -(Tblk * Qblk) + Qblk * Tblk = 0 := by rw [hQT_eq, neg_add_cancel]
      rw [h12, h21, h22]
    have hBS : counterexampleB K * Sblk = Matrix.diagonal (fun i => if i = 0 then (1 : K) else -1) := by
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Sblk, Matrix.diagonal, h2half]
      | 0, _, 1, _ => simp [Matrix.mul_apply, counterexampleB, Sblk, Matrix.diagonal]
      | 1, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Sblk, Matrix.diagonal]
      | 1, _, 1, _ =>
        simp [Matrix.mul_apply, counterexampleB, Sblk, Matrix.diagonal]
        rw [← neg_add, hhh]
    have hBTQ : (counterexampleB K).transpose * Qblk =
        Matrix.of fun i j => if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then -1 else 0) := by
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Qblk]
      | 0, _, 1, _ =>
        simp [Matrix.mul_apply, counterexampleB, Qblk]
        rw [← neg_add, hhh]
      | 1, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Qblk, h2half]
      | 1, _, 1, _ => simp [Matrix.mul_apply, counterexampleB, Qblk]
    have hBT_zero : counterexampleB K * Tblk + Sblk * ((counterexampleB K).transpose * Qblk) = 0 := by
      rw [hBTQ]
      ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Tblk, Sblk, Matrix.diagonal]
      | 0, _, 1, _ => simp [Matrix.mul_apply, counterexampleB, Tblk, Sblk, Matrix.diagonal]
      | 1, _, 0, _ => simp [Matrix.mul_apply, counterexampleB, Tblk, Sblk, Matrix.diagonal]
      | 1, _, 1, _ => simp [Matrix.mul_apply, counterexampleB, Tblk, Sblk, Matrix.diagonal]
    have hBT_zeroT : Qblk * (counterexampleB K * Sblk) + Tblk * (counterexampleB K).transpose = 0 := by
      have h := congrArg Matrix.transpose hBT_zero
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hTT, hST, hQT,
          Matrix.transpose_zero, add_comm, Matrix.mul_assoc] at h
      exact h
    refine ⟨R4, hR4_symp, Sblk * (counterexampleB K).transpose + counterexampleB K * Sblk,
      Tblk * ((counterexampleB K).transpose * Qblk) + Qblk * (counterexampleB K * Tblk), ?_⟩
    dsimp only [R4, counterexampleM]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, hQT, hST, hTT,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [mul_zero, add_zero, zero_add, one_mul, mul_one, Matrix.mul_assoc]
    rw [add_comm (Sblk * ((counterexampleB K).transpose * Qblk)), hBT_zero,
        add_comm (Tblk * (counterexampleB K).transpose), hBT_zeroT]

/-! ### Part (7): Complete `2 × 2` (`n = 1`) symplectic diagonalization -/

private lemma symp_diag_2x2 (K : Type 0) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hsqrt : ∀ x : K, 0 ≤ x → ∃ y : K, y * y = x)
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (hM : M.transpose = M) :
    IsSympDiag M := by
  let a : K := M (Sum.inl 0) (Sum.inl 0)
  let b : K := M (Sum.inl 0) (Sum.inr 0)
  let d : K := M (Sum.inr 0) (Sum.inr 0)
  have hba : M (Sum.inr 0) (Sum.inl 0) = b := by
    have h := congrFun (congrFun hM (Sum.inr 0)) (Sum.inl 0)
    exact h.symm
  have hMblk : M = Matrix.fromBlocks (Matrix.diagonal fun _ => a) (Matrix.diagonal fun _ => b)
      (Matrix.diagonal fun _ => b) (Matrix.diagonal fun _ => d) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [a, b, d, hba]
  rcases eq_zero_or_ne_zero_of_ord b with hb0 | hbne
  · refine ⟨1, fun _ => a, fun _ => d, ?_, ?_⟩
    · unfold IsSymplectic; rw [Matrix.transpose_one, one_mul, mul_one]
    · rw [Matrix.transpose_one, one_mul, mul_one, hMblk, hb0]
      congr 1 <;> (ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp)
  · have h4b2_pos : (0 : K) < 4 * (b * b) := by
      have hb2 : (0 : K) < b * b := mul_self_pos.mpr hbne
      have h1 : (0 : K) < 1 := zero_lt_one
      have h2 : (0 : K) < 2 := by
        have := add_pos h1 h1; rwa [← two_mul, mul_one] at this
      have h4 : (0 : K) < 4 := by
        have := add_pos h2 h2
        rwa [show (2 : K) + 2 = 4 by norm_num] at this
      exact mul_pos h4 hb2
    let Δ : K := (a - d) * (a - d) + 4 * (b * b)
    have hΔ_pos : (0 : K) < Δ := add_pos_of_nonneg_of_pos (mul_self_nonneg _) h4b2_pos
    rcases hsqrt Δ (le_of_lt hΔ_pos) with ⟨r0, hr0⟩
    -- Ensure r > 0 by taking r = r0 if 0 ≤ r0 else -r0
    have hex_r : ∃ r : K, 0 < r ∧ r * r = Δ := by
      rcases lt_trichotomy r0 0 with hlt | heq | hgt
      · exact ⟨-r0, neg_pos.mpr hlt, by rw [neg_mul_neg]; exact hr0⟩
      · exfalso; rw [heq, mul_zero] at hr0; exact ne_of_gt hΔ_pos hr0.symm
      · exact ⟨r0, hgt, hr0⟩
    rcases hex_r with ⟨r, hrpos, hrr⟩
    -- v1 = 2 * b, v2 = r - (a - d); show v1^2 + v2^2 > 0 since v1 = 2 * b ≠ 0
    let v1 : K := 2 * b
    let v2 : K := r - (a - d)
    have hv1_ne : v1 ≠ 0 := by
      have h1 : (0 : K) < 1 := zero_lt_one
      have h2 : (0 : K) < 2 := by
        have := add_pos h1 h1; rwa [← two_mul, mul_one] at this
      exact mul_ne_zero (ne_of_gt h2) hbne
    have hnorm_pos : (0 : K) < v1 * v1 + v2 * v2 :=
      add_pos_of_pos_of_nonneg (mul_self_pos.mpr hv1_ne) (mul_self_nonneg v2)
    rcases hsqrt (v1 * v1 + v2 * v2) (le_of_lt hnorm_pos) with ⟨t, htt⟩
    have ht_ne : t ≠ 0 := by
      intro ht0; rw [ht0, mul_zero] at htt; exact ne_of_gt hnorm_pos htt.symm
    let c : K := v1 / t
    let s : K := v2 / t
    have hcs : c * c + s * s = 1 := by
      dsimp only [c, s]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, htt, div_self (ne_of_gt hnorm_pos)]
    have hoff_v : b * (v1 * v1 - v2 * v2) - (a - d) * (v1 * v2) = 0 := by
      have h1 : v1 * v1 = 4 * (b * b) := by
        dsimp only [v1]
        calc (2 * b) * (2 * b) = (2 * 2) * (b * b) := by
              rw [mul_assoc 2 b (2 * b), ← mul_assoc b 2 b, mul_comm b 2, mul_assoc 2 b b, ← mul_assoc]
          _ = 4 * (b * b) := by norm_num
      have h2' : v2 * v2 + 2 * r * (a - d) = r * r + (a - d) * (a - d) := by
        dsimp only [v2]
        have hgen : ∀ u : K, (r - u) * (r - u) + 2 * r * u = r * r + u * u := fun u => by
          rw [sub_mul, mul_sub, mul_sub, mul_comm u r, two_mul, add_mul,
              sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
              add_assoc (r * r), add_comm (u * u) (-(r * u)),
              ← add_assoc (-(r * u)) (-(r * u)) (u * u),
              add_comm (-(r * u) + -(r * u)) (u * u),
              add_assoc (r * r), add_assoc (u * u), ← neg_add, neg_add_cancel, add_zero]
        exact hgen (a - d)
      have h3 : (a - d) * (v1 * v2) = b * (2 * r * (a - d) - 2 * ((a - d) * (a - d))) := by
        dsimp only [v1, v2]
        have hgen : ∀ u : K, u * (2 * b * (r - u)) = b * (2 * r * u - 2 * (u * u)) := fun u => by
          rw [mul_sub (2 * b) r u, mul_sub u (2 * b * r) (2 * b * u), mul_sub b]
          congr 1
          · calc u * (2 * b * r) = (2 * b * r) * u := mul_comm _ _
              _ = (b * (2 * r)) * u := by rw [mul_comm (2 : K) b, mul_assoc b 2 r]
              _ = b * (2 * r * u) := mul_assoc b (2 * r) u
          · calc u * (2 * b * u) = (2 * b * u) * u := mul_comm _ _
              _ = (b * (2 * u)) * u := by rw [mul_comm (2 : K) b, mul_assoc b 2 u]
              _ = b * (2 * (u * u)) := by rw [mul_assoc b, mul_assoc 2 u u]
        exact hgen (a - d)
      rw [h3, ← mul_sub]
      have hinner : v1 * v1 - v2 * v2 - (2 * r * (a - d) - 2 * ((a - d) * (a - d))) = 0 := by
        rw [h1]
        have h4 : 4 * (b * b) - v2 * v2 - (2 * r * (a - d) - 2 * ((a - d) * (a - d))) =
            4 * (b * b) + 2 * ((a - d) * (a - d)) - (v2 * v2 + 2 * r * (a - d)) := by
          rw [sub_sub, ← add_sub_assoc,
              sub_eq_add_neg (4 * (b * b)),
              sub_eq_add_neg (v2 * v2 + 2 * r * (a - d)),
              neg_add_rev, neg_neg, ← add_assoc, ← sub_eq_add_neg]
        rw [h4, h2', hrr]
        dsimp only [Δ]
        have hsum : 4 * (b * b) + 2 * ((a - d) * (a - d)) =
            (a - d) * (a - d) + 4 * (b * b) + (a - d) * (a - d) := by
          rw [two_mul, ← add_assoc, add_comm (4 * (b * b)) ((a - d) * (a - d))]
        rw [hsum, sub_self]
      rw [hinner, mul_zero]
    have hoff : -(a * (c * s)) + b * (c * c - s * s) + d * (c * s) = 0 := by
      have hrew : -(a * (c * s)) + b * (c * c - s * s) + d * (c * s) =
          (b * (v1 * v1 - v2 * v2) - (a - d) * (v1 * v2)) / (t * t) := by
        dsimp only [c, s]
        rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← sub_div,
            ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← neg_div,
            ← add_div, ← add_div]
        congr 1
        have hlin : ∀ X Y : K, -(a * X) + Y + d * X = Y - (a - d) * X := fun X Y => by
          rw [sub_mul, sub_eq_add_neg, neg_sub, sub_eq_add_neg (d * X),
              add_comm (d * X) (-(a * X)), add_comm (-(a * X)) Y, add_assoc]
        exact hlin (v1 * v2) (b * (v1 * v1 - v2 * v2))
      rw [hrew, hoff_v, zero_div]
    let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
      Matrix.fromBlocks (Matrix.diagonal fun _ => c) (Matrix.diagonal fun _ => -s)
        (Matrix.diagonal fun _ => s) (Matrix.diagonal fun _ => c)
    let a' : K := a * (c * c) + 2 * b * (c * s) + d * (s * s)
    let d' : K := a * (s * s) - 2 * b * (c * s) + d * (c * c)
    refine ⟨R, fun _ => a', fun _ => d', ?_, ?_⟩
    · unfold IsSymplectic J
      dsimp only [R]
      rw [Matrix.fromBlocks_transpose]
      simp only [Matrix.diagonal_transpose]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [hcs, mul_comm c s, add_comm (s * s) (c * c), ← neg_add]
    · rw [hMblk]
      dsimp only [R]
      rw [Matrix.fromBlocks_transpose]
      simp only [Matrix.diagonal_transpose]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq]
        dsimp only [a']
        rw [add_mul, add_mul,
            mul_assoc c a c, mul_comm a c, ← mul_assoc c c a, mul_comm (c * c) a,
            mul_assoc s b c, mul_comm b c, ← mul_assoc s c b, mul_comm (s * c) b, mul_comm s c,
            mul_assoc c b s, mul_comm b s, ← mul_assoc c s b, mul_comm (c * s) b,
            mul_assoc s d s, mul_comm d s, ← mul_assoc s s d, mul_comm (s * s) d,
            add_assoc (a * (c * c)), ← add_assoc (b * (c * s)) (b * (c * s)),
            ← two_mul (b * (c * s)), ← mul_assoc 2 b (c * s), ← add_assoc]
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq,
          Matrix.zero_apply]
        have hcalc : (c * a + s * b) * -s + (c * b + s * d) * c =
            -(a * (c * s)) + b * (c * c - s * s) + d * (c * s) := by
          rw [add_mul, add_mul, mul_neg, mul_neg, mul_sub,
              mul_assoc c a s, mul_comm a s, ← mul_assoc c s a, mul_comm (c * s) a,
              mul_assoc s b s, mul_comm b s, ← mul_assoc s s b, mul_comm (s * s) b,
              mul_assoc c b c, mul_comm b c, ← mul_assoc c c b, mul_comm (c * c) b,
              mul_assoc s d c, mul_comm d c, ← mul_assoc s c d, mul_comm (s * c) d, mul_comm s c,
              add_assoc (-(a * (c * s))), ← add_assoc (-(b * (s * s))) (b * (c * c)),
              add_comm (-(b * (s * s))) (b * (c * c)), ← sub_eq_add_neg, ← add_assoc]
        rw [hcalc, hoff]
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq,
          Matrix.zero_apply]
        have hcalc : (-s * a + c * b) * c + (-s * b + c * d) * s =
            -(a * (c * s)) + b * (c * c - s * s) + d * (c * s) := by
          rw [add_mul, add_mul, neg_mul, neg_mul, neg_mul, neg_mul, mul_sub,
              mul_assoc s a c, mul_comm a c, ← mul_assoc s c a, mul_comm (s * c) a, mul_comm s c,
              mul_assoc c b c, mul_comm b c, ← mul_assoc c c b, mul_comm (c * c) b,
              mul_assoc s b s, mul_comm b s, ← mul_assoc s s b, mul_comm (s * s) b,
              mul_assoc c d s, mul_comm d s, ← mul_assoc c s d, mul_comm (c * s) d,
              add_assoc (-(a * (c * s))), ← add_assoc (b * (c * c)) (-(b * (s * s))),
              ← sub_eq_add_neg, ← add_assoc]
        rw [hcalc, hoff]
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq]
        dsimp only [d']
        simp only [add_mul, neg_mul, mul_neg, neg_add, neg_neg]
        rw [
            mul_assoc s a s, mul_comm a s, ← mul_assoc s s a, mul_comm (s * s) a,
            mul_assoc c b s, mul_comm b s, ← mul_assoc c s b, mul_comm (c * s) b,
            mul_assoc s b c, mul_comm b c, ← mul_assoc s c b, mul_comm (s * c) b, mul_comm s c,
            mul_assoc c d c, mul_comm d c, ← mul_assoc c c d, mul_comm (c * c) d,
            add_assoc (a * (s * s)), ← add_assoc (-(b * (c * s))) (-(b * (c * s))),
            ← neg_add, ← two_mul (b * (c * s)), ← mul_assoc 2 b (c * s),
            ← add_assoc, ← sub_eq_add_neg]

/-! ### Final Assembly -/

private lemma main_proof : type_of% @OMA.S_mo_259478.main := by
  refine ⟨hamiltonian_trace_zero, not_similar_to_hamiltonian, ?_, cartan_to_diag,
    williamson_alg, shear_block_diag, counterexample_4x4, symp_diag_2x2⟩
  intro n K _ A B D hA hD
  have hM : (Matrix.fromBlocks A B B.transpose D).transpose =
      Matrix.fromBlocks A B B.transpose D := by
    rw [Matrix.fromBlocks_transpose, hA, hD, Matrix.transpose_transpose]
  exact ⟨J_mul_symm_hamiltonian n K _ hM,
    fun R hR => symp_left_inv_and_sim n K _ R hR,
    fun u v lam mu hu hv => hamiltonian_eigenvector_orth n K _ hM u v lam mu hu hv⟩

end OMA.P_mo_259478

theorem OMA.solution : type_of% @OMA.S_mo_259478.main :=
  OMA.P_mo_259478.main_proof
