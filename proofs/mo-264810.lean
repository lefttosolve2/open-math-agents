import OMAStatements.S_mo_264810

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_264810

open scoped Matrix

private lemma J_transpose (R : Type*) [CommRing R] (n : ℕ) : (J R n)ᵀ = J R n := by
  ext i j
  simp [J, Matrix.transpose_apply, Nat.add_comm]

private lemma J_mul_J (R : Type*) [CommRing R] (n : ℕ) : J R n * J R n = 1 := by
  ext i k
  simp only [Matrix.mul_apply, J, Matrix.of_apply, Matrix.one_apply]
  let j₀ : Fin (2 ^ (n - 1)) := ⟨2 ^ (n - 1) - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have h1 : (i : ℕ) + (j₀ : ℕ) + 1 = 2 ^ (n - 1) := by dsimp [j₀]; omega
    have h2 : ((j₀ : ℕ) + (k : ℕ) + 1 = 2 ^ (n - 1)) ↔ i = k := by
      dsimp [j₀]
      constructor
      · intro h; ext; omega
      · intro h; subst h; omega
    simp [h1, h2]
  · intro j _ hj
    have hne : (i : ℕ) + (j : ℕ) + 1 ≠ 2 ^ (n - 1) := by
      intro h
      apply hj
      ext
      dsimp [j₀]
      omega
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma blockEquiv_inl_val (n : ℕ) (i : Fin (2 ^ (n + 1 - 1))) :
    (blockEquiv n (Sum.inl i) : ℕ) = (i : ℕ) := by
  simp [blockEquiv]

private lemma blockEquiv_inr_val (n : ℕ) (i : Fin (2 ^ (n + 1 - 1))) :
    (blockEquiv n (Sum.inr i) : ℕ) = 2 ^ n + (i : ℕ) := by
  simp [blockEquiv, Nat.add_comm]

private lemma J_succ_succ (R : Type*) [CommRing R] (n : ℕ) :
    J R (n + 2) = Matrix.reindex (blockEquiv n) (blockEquiv n)
      (Matrix.fromBlocks 0 (J R (n + 1)) (J R (n + 1)) 0) := by
  ext i j
  obtain ⟨x, rfl⟩ := (blockEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (blockEquiv n).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hpow : 2 ^ (n + 2 - 1) = 2 ^ n + 2 ^ n := by
    rw [show n + 2 - 1 = n + 1 by omega, pow_succ]; ring
  have hpow1 : 2 ^ (n + 1 - 1) = 2 ^ n := by
    rw [show n + 1 - 1 = n by omega]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [J, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply,
        blockEquiv_inl_val]
      have ha := a.isLt; have hb := b.isLt
      split_ifs with h
      · omega
      · rfl
    | inr b =>
      simp only [J, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, blockEquiv_inl_val,
        blockEquiv_inr_val]
      have hiff : (a : ℕ) + (2 ^ n + (b : ℕ)) + 1 = 2 ^ (n + 2 - 1) ↔
          (a : ℕ) + (b : ℕ) + 1 = 2 ^ (n + 1 - 1) := by omega
      simp only [hiff]
  | inr a =>
    cases y with
    | inl b =>
      simp only [J, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, blockEquiv_inl_val,
        blockEquiv_inr_val]
      have hiff : (2 ^ n + (a : ℕ)) + (b : ℕ) + 1 = 2 ^ (n + 2 - 1) ↔
          (a : ℕ) + (b : ℕ) + 1 = 2 ^ (n + 1 - 1) := by omega
      simp only [hiff]
    | inr b =>
      simp only [J, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        blockEquiv_inr_val]
      split_ifs with h
      · omega
      · rfl

private lemma reindex_mul_reindex {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (e : α ≃ β) (M N : Matrix α α R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun k => by simp)

private lemma reindex_transpose {α β R : Type*} (e : α ≃ β) (M : Matrix α α R) :
    (Matrix.reindex e e M)ᵀ = Matrix.reindex e e Mᵀ := by
  ext i j; rfl

private lemma reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) : Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_smul {α β R : Type*} [CommRing R] (e : α ≃ β) (c : R) (M : Matrix α α R) :
    Matrix.reindex e e (c • M) = c • Matrix.reindex e e M := by
  ext i j; rfl

private lemma J_mul_A_transpose {R : Type*} [CommRing R] (a : ℕ → R) :
    ∀ n : ℕ, J R (n + 1) * (A a (n + 1))ᵀ = A a (n + 1) * J R (n + 1)
  | 0 => by
    ext i j
    simp [J, A, Matrix.mul_apply, Matrix.transpose_apply]
  | n + 1 => by
    have ih := J_mul_A_transpose a n
    rw [A, J_succ_succ, reindex_transpose, reindex_mul_reindex, reindex_mul_reindex]
    congr 1
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_smul, J_transpose]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, neg_zero, zero_add, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, J_mul_J, ih]

private lemma A_transpose_mul_J {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (A a (n + 1))ᵀ * J R (n + 1) = J R (n + 1) * A a (n + 1) := by
  calc (A a (n + 1))ᵀ * J R (n + 1)
      = (J R (n + 1) * J R (n + 1)) * (A a (n + 1))ᵀ * J R (n + 1) := by
          rw [J_mul_J, Matrix.one_mul]
    _ = J R (n + 1) * (J R (n + 1) * (A a (n + 1))ᵀ) * J R (n + 1) := by
          simp only [Matrix.mul_assoc]
    _ = J R (n + 1) * (A a (n + 1) * J R (n + 1)) * J R (n + 1) := by
          rw [J_mul_A_transpose]
    _ = J R (n + 1) * A a (n + 1) * (J R (n + 1) * J R (n + 1)) := by
          simp only [Matrix.mul_assoc]
    _ = J R (n + 1) * A a (n + 1) := by
          rw [J_mul_J, Matrix.mul_one]

private lemma A_transpose_mul_A {R : Type*} [CommRing R] (a : ℕ → R) :
    ∀ n : ℕ, (A a (n + 1))ᵀ * A a (n + 1) = (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) • 1
  | 0 => by
    ext i j
    have hi : i = 0 := Fin.ext (by have := i.isLt; norm_num at this; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; norm_num at this; omega)
    subst hi; subst hj
    simp [A, Matrix.mul_apply, Matrix.transpose_apply, sq]
  | n + 1 => by
    have ih := A_transpose_mul_A a n
    have hcomm := A_transpose_mul_J a n
    have hsum : ∑ i ∈ Finset.Icc 1 (n + 2), a i ^ 2 =
        (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) + a (n + 2) ^ 2 := by
      rw [show Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hsum, A, reindex_transpose, reindex_mul_reindex]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_smul, J_transpose]
    rw [Matrix.fromBlocks_multiply]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      J_mul_J, ih, hcomm, add_neg_cancel]
    rw [← sq]
    have hblk : Matrix.fromBlocks
        ((∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) •
            (1 : Matrix (Fin (2 ^ (n + 1 - 1))) (Fin (2 ^ (n + 1 - 1))) R) +
          a (n + 2) ^ 2 • 1) 0 0
        (a (n + 2) ^ 2 • 1 + (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) • 1) =
        ((∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) + a (n + 2) ^ 2) •
          (1 : Matrix (Fin (2 ^ (n + 1 - 1)) ⊕ Fin (2 ^ (n + 1 - 1)))
            (Fin (2 ^ (n + 1 - 1)) ⊕ Fin (2 ^ (n + 1 - 1))) R) := by
      rw [add_comm (a (n + 2) ^ 2 • (1 : Matrix (Fin (2 ^ (n + 1 - 1))) (Fin (2 ^ (n + 1 - 1))) R)),
        ← add_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rw [hblk, reindex_smul, reindex_one]

private lemma J_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (J R n).map f = J S n := by
  ext i j
  simp only [Matrix.map_apply, J, Matrix.of_apply]
  split_ifs <;> simp

private lemma A_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : ℕ → R) :
    ∀ n : ℕ, (A a n).map f = A (f ∘ a) n
  | 0 => by ext i j; simp [A]
  | 1 => by ext i j; simp [A]
  | n + 2 => by
    have ih := A_map f a (n + 1)
    ext i j
    obtain ⟨x, rfl⟩ := (blockEquiv n).surjective i
    obtain ⟨y, rfl⟩ := (blockEquiv n).surjective j
    simp only [A, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    cases x <;> cases y <;> simp [← ih, ← J_map f]

private def e₁ : ℕ → ℤ := fun i => if i = 1 then 1 else 0

private lemma A_e₁ : ∀ n : ℕ, A e₁ (n + 1) = 1
  | 0 => by
    ext i j
    have hi : i = 0 := Fin.ext (by have := i.isLt; norm_num at this; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; norm_num at this; omega)
    subst hi; subst hj
    simp [A, e₁]
  | n + 1 => by
    have ih := A_e₁ n
    have he : e₁ (n + 2) = 0 := by simp [e₁]
    rw [A, ih, he, zero_smul, neg_zero, Matrix.fromBlocks_one, reindex_one]

private lemma det_universal (n : ℕ) (hn : 2 ≤ n) :
    (A (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) n).det =
      (∑ i ∈ Finset.Icc 1 n, (MvPolynomial.X i : MvPolynomial ℕ ℤ) ^ 2) ^ (2 ^ (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set S : MvPolynomial ℕ ℤ := ∑ i ∈ Finset.Icc 1 (2 + m), (MvPolynomial.X i) ^ 2
  have hsq : ((A (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) (2 + m)).det) ^ 2 =
      (S ^ (2 ^ (2 + m - 2))) ^ 2 := by
    have hmul := congrArg Matrix.det (A_transpose_mul_A (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) (m + 1))
    rw [show m + 1 + 1 = 2 + m by omega] at hmul
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hmul
    rw [hmul, ← pow_mul]
    congr 1
    rw [show 2 + m - 1 = (2 + m - 2) + 1 by omega, pow_succ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    have heval := congrArg (MvPolynomial.eval e₁) hneg
    rw [RingHom.map_det, RingHom.mapMatrix_apply, A_map] at heval
    have hcomp : (MvPolynomial.eval e₁) ∘ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) = e₁ := by
      ext i; simp
    rw [hcomp, show 2 + m = (m + 1) + 1 by omega, A_e₁, Matrix.det_one] at heval
    have hS : MvPolynomial.eval e₁ S = 1 := by
      dsimp only [S]
      rw [map_sum, Finset.sum_eq_single 1]
      · simp [e₁]
      · intro i _ hi; simp [e₁, hi]
      · intro h; simp at h
    rw [map_neg, map_pow, hS, one_pow] at heval
    omega

end OMA.S_mo_264810

theorem OMA.solution : type_of% @OMA.S_mo_264810.main := by
  intro R _ a n hn
  let f : MvPolynomial ℕ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) a
  have h := congrArg f (OMA.S_mo_264810.det_universal n hn)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, OMA.S_mo_264810.A_map] at h
  have hcomp : f ∘ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) = a := by
    ext i; simp [f]
  rw [hcomp, map_pow, map_sum] at h
  simpa [f] using h
