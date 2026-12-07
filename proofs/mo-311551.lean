import OMAStatements.S_mo_311551
import Mathlib

namespace OMA.P_mo_311551
open Matrix Polynomial

/-- Newton's identities: over `ℝ`, the power sums `p_1, ..., p_n` of `n` numbers determine
their elementary symmetric functions `e_0, ..., e_n`. -/
lemma esymm_eq_of_psum_eq {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∀ k : ℕ, k ≤ n → (Finset.univ.val.map a).esymm k = (Finset.univ.val.map b).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Multiset.esymm]
    have key : ∀ c : Fin n → ℝ, (k : ℝ) * (Finset.univ.val.map c).esymm k = (-1) ^ (k + 1) *
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => p.1 < k),
          (-1) ^ p.1 * (Finset.univ.val.map c).esymm p.1 * ∑ i, c i ^ p.2 := by
      intro c
      have := congrArg (MvPolynomial.aeval c) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
      simpa [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, map_sum, map_mul,
        map_pow] using this
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk0
    rw [key a, key b]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1 hp.2 (by omega), h p.2 (by omega) (by omega)]

/-- Vieta: equal power sums give equal monic polynomials with those roots. -/
lemma prod_X_sub_C_eq_of_psum_eq {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∏ i, (X - C (a i)) = ∏ i, (X - C (b i)) := by
  have e := esymm_eq_of_psum_eq a b h
  have expand : ∀ c : Fin n → ℝ, ∏ i, (X - C (c i)) =
      ∑ j ∈ Finset.range (n + 1),
        (-1) ^ j * (C ((Finset.univ.val.map c).esymm j) * X ^ (n - j)) := by
    intro c
    have := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map c)
    rw [Multiset.map_map] at this
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [expand a, expand b]
  apply Finset.sum_congr rfl
  intro j hj
  rw [e j (by simpa [Nat.lt_succ_iff] using hj)]

/-- Conjugating by an orthogonal matrix does not change the trace of a power. -/
lemma trace_conj_pow {n : ℕ} (U D : Matrix (Fin n) (Fin n) ℝ) (h1 : U.transpose * U = 1)
    (k : ℕ) : ((U * D * U.transpose) ^ k).trace = (D ^ k).trace := by
  have h2 : U * U.transpose = 1 := mul_eq_one_comm.1 h1
  have hp : (U * D * U.transpose) ^ k = U * D ^ k * U.transpose := by
    induction k with
    | zero => simp [h2]
    | succ k ih =>
      have r1 : ∀ M : Matrix (Fin n) (Fin n) ℝ, U.transpose * (U * M) = M := fun M => by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc, r1]
  rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The spectral theorem for a real symmetric matrix, in plain matrix form. -/
lemma spectral_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U.transpose * U = 1 ∧
      A = U * diagonal hA.eigenvalues * U.transpose := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose] using this

end OMA.P_mo_311551

open OMA.P_mo_311551 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_311551.main := by
  intro n A B hA hB h
  have hA' : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  have hB' : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB
  obtain ⟨U, hU, sA⟩ := spectral_real A hA'
  obtain ⟨V, hV, sB⟩ := spectral_real B hB'
  have hsum : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ i, hA'.eigenvalues i ^ k = ∑ i, hB'.eigenvalues i ^ k := by
    intro k h1 h2
    have t := h k h1 h2
    rw [sA, sB, trace_conj_pow U _ hU, trace_conj_pow V _ hV] at t
    simpa [Matrix.diagonal_pow, Matrix.trace_diagonal] using t
  have hchar : A.charpoly = B.charpoly := by
    rw [hA'.charpoly_eq, hB'.charpoly_eq]
    exact prod_X_sub_C_eq_of_psum_eq _ _ hsum
  have heig : hA'.eigenvalues = hB'.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA' hB').2 hchar
  rw [← heig] at sB
  have hU2 : U * U.transpose = 1 := mul_eq_one_comm.1 hU
  have rU : ∀ M : Matrix (Fin n) (Fin n) ℝ, U.transpose * (U * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have rV : ∀ M : Matrix (Fin n) (Fin n) ℝ, V.transpose * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  refine ⟨U * V.transpose, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, rV, hU2]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    conv_lhs => rw [sB]
    conv_rhs => rw [sA]
    simp only [Matrix.mul_assoc, rU]
