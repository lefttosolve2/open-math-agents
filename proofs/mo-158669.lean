import OMAStatements.S_mo_158669
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
open OMA.S_mo_158669 Matrix Finset Polynomial
namespace SparseGap
variable {n : ℕ}

lemma step_eq (s : Rows n) (v : Fin n → ℝ) :
    step s v = dense s *ᵥ v := by
  ext i
  change _ = ∑ j, dense s i j * v j
  rw [← Finset.sum_subset (subset_univ (s.cols i)) (by
    intro j _ hj
    simp [dense, hj])]
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => by simp [dense, j.property]

lemma iter (s : Rows n) (k : ℕ) (v : Fin n → ℝ) :
    ((step s)^[k] v) = (dense s ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_eq, mulVec_mulVec, pow_succ']

lemma powers (s : Rows n) (h : (dense s).IsHermitian) (k : ℕ) :
    moments s k = ∑ i, (h.eigenvalues i)^k := by
  have ht : moments s k = (dense s ^ k).trace := by
    simp only [moments, iter, mulVec_single_one, Matrix.trace, Matrix.diag, Matrix.col, Matrix.transpose_apply]
  rw [ht]
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [diagonal_pow]

lemma newton (s : Rows n) (h : (dense s).IsHermitian) (k : ℕ) :
    elem (moments s) k =
      MvPolynomial.aeval h.eigenvalues (MvPolynomial.esymm (Fin n) ℝ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [elem]
    split
    · next hk => simp [hk]
    · next hk =>
      have ident := congrArg (MvPolynomial.aeval h.eigenvalues)
        (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at ident
      rw [div_eq_iff (Nat.cast_ne_zero.mpr hk), mul_comm _ (k : ℝ), ident]
      congr 1
      unfold lower
      conv_rhs => rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro a _
      rw [ih _ (Finset.mem_filter.mp a.property).2, powers s h]
      simp [MvPolynomial.psum]

lemma recover_eq (s : Rows n) (h : (dense s).IsHermitian) :
    recover s = (dense s).charpoly := by
  conv_rhs => rw [Polynomial.as_sum_range (dense s).charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ (dense s).charpoly.natDegree := by
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [coeff_eq_esymm_roots_of_splits h.splits_charpoly hi', newton s h,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, h.roots_charpoly_eq_eigenvalues,
    (dense s).charpoly_monic.leadingCoeff]
  simp


lemma stable (I : Finset ℕ) (x y : List ℝ) (δ : ℝ)
    (h : ∀ i, |val x i - val y i| ≤ δ) (i : ℕ) (hi : i ∈ winners I y) :
    (∀ j ∈ I, gap x j ≤ gap x i + 4*δ) ∧
      ((∀ j ∈ I, j ≠ i → gap y j + 4*δ < gap y i) → winners I x = {i}) := by
  have err (j : ℕ) : gap y j - 2*δ ≤ gap x j ∧ gap x j ≤ gap y j + 2*δ := by
    obtain ⟨a,b⟩ := abs_le.mp (h j)
    obtain ⟨c,d⟩ := abs_le.mp (h (j+1))
    unfold gap
    constructor <;> linarith
  obtain ⟨hI, hm⟩ := Finset.mem_filter.mp hi
  constructor
  · intro j hj
    linarith [(err j).2, (err i).1, hm j hj]
  · intro hsep
    have strict (j) (hj : j ∈ I) (hne : j ≠ i) : gap x j < gap x i := by
      linarith [(err j).2, (err i).1, hsep j hj hne]
    ext j
    rw [winners, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj,hmax⟩
      exact Classical.byContradiction fun hne => (strict j hj hne).not_ge (hmax i hI)
    · rintro rfl
      exact ⟨hI, fun k hk => (eq_or_ne k j).elim (fun e => e ▸ le_rfl)
        (fun e => (strict k hk e).le)⟩
end SparseGap

theorem OMA.solution : type_of% @OMA.S_mo_158669.main := by
  refine ⟨?_, SparseGap.stable⟩
  intro n s h
  refine ⟨SparseGap.recover_eq s h, ?_⟩
  intro ok _
  rw [SparseGap.recover_eq s h]
  intro x y I
  refine ⟨rfl, ?_⟩
  constructor
  · exact fun ⟨i,hi⟩ => ⟨i, (Finset.mem_filter.mp hi).1⟩
  · intro hn
    obtain ⟨i,hi,hm⟩ := I.exists_max_image (gap y) hn
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,hm⟩⟩

