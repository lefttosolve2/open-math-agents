import OMAStatements.S_mo_264810
import Mathlib

/-!
# mo-264810: det A_n = (a_1² + ⋯ + a_n²)^(2^(n-2))

* `J_{n+1} = [[0, J_n], [J_n, 0]]` after reindexing, so `J² = 1`, and `Jᵀ = J`.
* By induction, `J A_n J = A_nᵀ` and `A_n A_nᵀ = s_n • 1` with `s_n = a_1² + ⋯ + a_n²`. Hence
  `(det A_n)² = s_n ^ (2^(n-1))`.
* Over the domain `ℤ[X_1, X_2, …]` this gives `det A_n(X) = ± s_n(X)^(2^(n-2))`. Evaluating at
  `X_1 = 1, X_i = 0 (i ≥ 2)`, where `A_n = 1`, rules out the minus sign.
* `A` commutes with ring homomorphisms, so evaluating at `a` gives the identity in every commutative
  ring.
-/

namespace OMA.P264810

open OMA.S_mo_264810
open Matrix hiding J zero_apply

section general

variable {R : Type*} [CommRing R]

lemma reindex_mul_self {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M N : Matrix m m R) :
    reindex e e M * reindex e e N = reindex e e (M * N) := by
  simp only [reindex_apply]
  exact submatrix_mul_equiv M N e.symm e.symm e.symm

lemma reindex_one_self {m n : Type*} [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m R) = 1 := by
  simp only [reindex_apply]
  exact submatrix_one_equiv e.symm

lemma reindex_smul_self {m n : Type*} (e : m ≃ n) (c : R) (M : Matrix m m R) :
    reindex e e (c • M) = c • reindex e e M := by
  ext i j; simp [reindex_apply]

lemma blockEquiv_inl (n : ℕ) (x : Fin (2 ^ (n + 1 - 1))) :
    ((blockEquiv n (Sum.inl x) : Fin (2 ^ (n + 2 - 1))) : ℕ) = x := by
  simp [blockEquiv]

lemma blockEquiv_inr (n : ℕ) (x : Fin (2 ^ (n + 1 - 1))) :
    ((blockEquiv n (Sum.inr x) : Fin (2 ^ (n + 2 - 1))) : ℕ) = 2 ^ (n + 1 - 1) + x := by
  simp [blockEquiv]; omega

lemma pow_two_step (n : ℕ) : 2 ^ (n + 2 - 1) = 2 ^ (n + 1 - 1) * 2 := by
  rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]

lemma J_succ (n : ℕ) : J R (n + 2) =
    reindex (blockEquiv n) (blockEquiv n) (fromBlocks 0 (J R (n + 1)) (J R (n + 1)) 0) := by
  ext i j
  obtain ⟨x, rfl⟩ := (blockEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (blockEquiv n).surjective j
  have hp := pow_two_step n
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with x | x <;> rcases y with y | y
  · have hx := x.isLt; have hy := y.isLt
    simp only [J, of_apply, fromBlocks_apply₁₁, Matrix.zero_apply, blockEquiv_inl]
    rw [if_neg (by omega)]
  · have hx := x.isLt; have hy := y.isLt
    simp only [J, of_apply, fromBlocks_apply₁₂, blockEquiv_inl, blockEquiv_inr]
    by_cases h : (x : ℕ) + y + 1 = 2 ^ (n + 1 - 1)
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · have hx := x.isLt; have hy := y.isLt
    simp only [J, of_apply, fromBlocks_apply₂₁, blockEquiv_inl, blockEquiv_inr]
    by_cases h : (x : ℕ) + y + 1 = 2 ^ (n + 1 - 1)
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · have hx := x.isLt; have hy := y.isLt
    simp only [J, of_apply, fromBlocks_apply₂₂, Matrix.zero_apply, blockEquiv_inr]
    rw [if_neg (by omega)]

lemma J_one : J R 1 = 1 := by
  ext i j
  have hi : (i : ℕ) = 0 := by have := i.isLt; simp at this; omega
  have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp [J, one_apply, hi]

lemma J_transpose (n : ℕ) : (J R n)ᵀ = J R n := by
  ext i j
  simp only [J, transpose_apply, of_apply]
  rw [show (j : ℕ) + i = i + j by ring]

lemma J_sq (n : ℕ) : J R (n + 1) * J R (n + 1) = 1 := by
  induction n with
  | zero => rw [J_one, Matrix.one_mul]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, J_succ, reindex_mul_self, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, ih, fromBlocks_one,
      reindex_one_self]

lemma A_two (a : ℕ → R) (n : ℕ) : A a (n + 2) =
    reindex (blockEquiv n) (blockEquiv n)
      (fromBlocks (A a (n + 1)) (a (n + 2) • J R (n + 1))
        (-(a (n + 2) • J R (n + 1))) (A a (n + 1))) := rfl

lemma A_one_transpose (a : ℕ → R) : (A a 1)ᵀ = A a 1 := by
  ext i j; simp [A]

lemma JAJ (a : ℕ → R) (n : ℕ) : J R (n + 1) * A a (n + 1) * J R (n + 1) = (A a (n + 1))ᵀ := by
  induction n with
  | zero => rw [J_one, Matrix.one_mul, Matrix.mul_one, A_one_transpose]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, J_succ, A_two, reindex_mul_self, reindex_mul_self,
      transpose_reindex, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    have hJ := J_sq (R := R) n
    have hT := J_transpose (R := R) (n + 1)
    congr 1
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_neg, transpose_smul, hT,
      hJ, Matrix.mul_one, Matrix.one_mul, smul_zero, neg_zero]
    rw [ih]

lemma sum_succ (a : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n + 2), a i ^ 2 = (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) + a (n + 2) ^ 2 := by
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma AAt (a : ℕ → R) (n : ℕ) :
    A a (n + 1) * (A a (n + 1))ᵀ = (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) • 1 := by
  induction n with
  | zero =>
    ext i j
    have hi : (i : ℕ) = 0 := by have := i.isLt; simp at this; omega
    have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [A, Matrix.mul_apply, one_apply, sq]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, A_two, transpose_reindex, reindex_mul_self,
      fromBlocks_transpose, fromBlocks_multiply, sum_succ]
    have hJ := J_sq (R := R) n
    have hT := J_transpose (R := R) (n + 1)
    have hjaj := JAJ a n
    -- P J = J Pᵀ
    have hPJ : A a (n + 1) * J R (n + 1) = J R (n + 1) * (A a (n + 1))ᵀ := by
      rw [← hjaj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
    have hPtJ : (A a (n + 1))ᵀ * J R (n + 1) = J R (n + 1) * A a (n + 1) := by
      rw [← hjaj, Matrix.mul_assoc, hJ, Matrix.mul_one]
    simp only [transpose_neg, transpose_smul, hT, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, hJ, ih, hPJ, neg_neg, smul_smul, Matrix.mul_one,
      Matrix.one_mul]
    rw [show (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2 + a (n + 2) ^ 2) • (1 : Matrix _ _ R) =
        reindex (blockEquiv n) (blockEquiv n)
          (fromBlocks ((∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2 + a (n + 2) ^ 2) • 1) 0 0
            ((∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2 + a (n + 2) ^ 2) • 1)) by
      rw [← smul_zero (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2 + a (n + 2) ^ 2), ← fromBlocks_smul,
        fromBlocks_one, reindex_smul_self, reindex_one_self]]
    congr 1
    rw [fromBlocks_inj]
    refine ⟨by module, by module, by module, by module⟩

lemma det_sq (a : ℕ → R) (n : ℕ) :
    (A a (n + 1)).det ^ 2 = (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) ^ (2 ^ n) := by
  have h := congrArg Matrix.det (AAt a n)
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at h
  rw [sq, h, show n + 1 - 1 = n by omega]

/-- `A` commutes with ring homomorphisms. -/
lemma J_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) : (J R n).map f = J S n := by
  ext i j; simp only [J, map_apply, of_apply]; split_ifs <;> simp

lemma A_map {S : Type*} [CommRing S] (f : R →+* S) (a : ℕ → R) :
    ∀ n, (A a n).map f = A (f ∘ a) n
  | 0 => by ext i j; simp [A]
  | 1 => by ext i j; simp [A]
  | n + 2 => by
      rw [A_two, A_two]
      ext i j
      simp only [map_apply, reindex_apply, submatrix_apply]
      rcases ((blockEquiv n).symm i) with x | x <;> rcases ((blockEquiv n).symm j) with y | y
      · simp only [fromBlocks_apply₁₁]
        exact congrFun (congrFun (A_map f a (n + 1)) x) y
      · have hJm := congrFun (congrFun (J_map f (n + 1)) x) y
        simp only [map_apply] at hJm
        simp only [fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, map_mul,
          Function.comp_apply, hJm]
      · have hJm := congrFun (congrFun (J_map f (n + 1)) x) y
        simp only [map_apply] at hJm
        simp only [fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, map_neg,
          map_mul, Function.comp_apply, hJm]
      · simp only [fromBlocks_apply₂₂]
        exact congrFun (congrFun (A_map f a (n + 1)) x) y

lemma A_basis (e : ℕ → R) (he : ∀ i, 2 ≤ i → e i = 0) (he1 : e 1 = 1) :
    ∀ n, A e (n + 1) = 1
  | 0 => by
      ext i j
      have hi : (i : ℕ) = 0 := by have := i.isLt; simp at this; omega
      have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [A, he1, one_apply]
  | n + 1 => by
      rw [show n + 1 + 1 = n + 2 from rfl, A_two, A_basis e he he1 n, he (n + 2) (by omega),
        zero_smul, neg_zero, fromBlocks_one, reindex_one_self]

end general

/-- The generic case, over the domain `ℤ[X_1, X_2, …]`. -/
lemma generic (n : ℕ) :
    (A (fun i => (MvPolynomial.X i : MvPolynomial ℕ ℤ)) (n + 2)).det =
      (∑ i ∈ Finset.Icc 1 (n + 2), (MvPolynomial.X i : MvPolynomial ℕ ℤ) ^ 2) ^ (2 ^ n) := by
  set X : ℕ → MvPolynomial ℕ ℤ := fun i => MvPolynomial.X i
  have h := det_sq X (n + 1)
  rw [show 2 ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ], pow_mul] at h
  show (A X (n + 1 + 1)).det = (∑ i ∈ Finset.Icc 1 (n + 1 + 1), X i ^ 2) ^ 2 ^ n
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
  · exact h1
  · exfalso
    let e : ℕ → ℤ := fun i => if i = 1 then 1 else 0
    let g : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval₂Hom (Int.castRingHom ℤ) e
    have hge : g ∘ X = e := by funext i; simp [g, X]
    have h2 := congrArg g h1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, A_map g X (n + 1 + 1), hge,
      A_basis e (fun i hi => by simp [e]; omega) (by simp [e]) (n + 1), det_one] at h2
    have hs : g (∑ i ∈ Finset.Icc 1 (n + 2), X i ^ 2) = 1 := by
      rw [map_sum]
      rw [Finset.sum_eq_single 1]
      · simp [g, X, e]
      · intro b _ hb; simp [g, X, e, hb]
      · intro h; simp at h
    rw [map_neg, map_pow, hs, one_pow] at h2
    norm_num at h2

theorem main' : ∀ (R : Type) [CommRing R] (a : ℕ → R) (n : ℕ), 2 ≤ n →
    (A a n).det = (∑ i ∈ Finset.Icc 1 n, a i ^ 2) ^ (2 ^ (n - 2)) := by
  intro R _ a n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega]
  let f : MvPolynomial ℕ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) a
  have hfa : f ∘ (fun i => (MvPolynomial.X i : MvPolynomial ℕ ℤ)) = a := by
    funext i; simp [f]
  have h := congrArg f (generic k)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, A_map f _ (k + 2), hfa, map_pow, map_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [f]

end OMA.P264810

theorem OMA.solution : type_of% @OMA.S_mo_264810.main := OMA.P264810.main'
