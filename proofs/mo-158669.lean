import OMAStatements.S_mo_158669
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_158669

open Matrix Polynomial

private theorem spmv {n : ℕ} (A : Sparse n) (v : Fin n → ℝ) :
    A.apply v = A.matrix *ᵥ v := by
  ext i
  simp [Sparse.apply, Matrix.mulVec, dotProduct, Sparse.matrix, ite_mul]

private theorem trace_moment {n : ℕ} (A : Sparse n) (k : ℕ) :
    A.moment k = (A.matrix ^ k).trace := by
  have iter (t : ℕ) (v : Fin n → ℝ) : A.apply^[t] v = (A.matrix^t) *ᵥ v := by
    induction t generalizing v with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply, ih, spmv, Matrix.mulVec_mulVec, pow_succ]
  simp [Sparse.moment, iter, Matrix.trace, Matrix.diag]

private theorem powers {n : ℕ} (A : Sparse n) (h : A.matrix.IsHermitian) (k : ℕ) :
    A.moment k = ∑ i, h.eigenvalues i ^ k := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) h.eigenvectorUnitary
  have eqn : A.matrix = U (diagonal h.eigenvalues) := h.spectral_theorem
  rw [trace_moment]
  conv_lhs => rw [eqn, ← map_pow, Matrix.diagonal_pow]
  rw [show U = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary from rfl,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal]
  simp only [Pi.pow_apply]

private theorem symmetric {n : ℕ} (z : Fin n → ℝ) (m : ℕ → ℝ)
    (mom : ∀ i, m i = ∑ j, z j ^ i) (k : ℕ) :
    newton m k = (Finset.univ.val.map z).esymm k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [newton, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℝ 0 z,
        MvPolynomial.esymm_zero, map_one]
    | succ t =>
      let pairs := (Finset.antidiagonal (t+1)).filter (fun p => p.1 < t+1)
      have val := congrArg (MvPolynomial.aeval z)
        (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ (t+1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at val
      rw [newton]
      change (-1)^(t+2) / ((t+1 : ℕ) : ℝ) *
        (∑ a : ↥pairs, (-1)^a.val.1 * newton m a.val.1 * m a.val.2) = _
      have inner : (∑ a : ↥pairs, (-1 : ℝ)^a.val.1 * newton m a.val.1 * m a.val.2) =
          ∑ a ∈ pairs, (-1 : ℝ)^a.1 * (Finset.univ.val.map z).esymm a.1 *
            ∑ j, z j ^ a.2 := by
        calc
          _ = ∑ a : ↥pairs, (-1 : ℝ)^a.val.1 * (Finset.univ.val.map z).esymm a.val.1 *
              ∑ j, z j ^ a.val.2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [ih _ (Finset.mem_filter.mp a.property).2, mom]
          _ = _ := Finset.sum_coe_sort pairs (fun (a : ℕ × ℕ) => (-1 : ℝ)^a.1 *
            (Finset.univ.val.map z).esymm a.1 * ∑ j, z j ^ a.2)
      rw [inner]
      change ((t+1 : ℕ) : ℝ) * (Finset.univ.val.map z).esymm (t+1) =
        (-1)^(t+2) * ∑ a ∈ pairs, (-1 : ℝ)^a.1 * (Finset.univ.val.map z).esymm a.1 *
          ∑ j, z j ^ a.2 at val
      have nz : ((t+1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      linarith [val]

private theorem polynomial_eq {n : ℕ} (A : Sparse n) (h : A.matrix.IsHermitian) :
    reconstruct n A.moment = A.matrix.charpoly := by
  classical
  let zs := Finset.univ.val.map h.eigenvalues
  have vz := Multiset.prod_X_sub_X_eq_sum_esymm zs
  have card : zs.card = n := by simp [zs]
  rw [card] at vz
  rw [h.charpoly_eq]
  unfold reconstruct
  simp_rw [symmetric h.eigenvalues A.moment (powers A h)]
  convert! vz.symm using 1
  simp [zs, Finset.prod_eq_multiset_prod, Function.comp_def]

private theorem choose_best (xs : List ℝ) :
    (best xs = none ↔ xs.length < 2) ∧ ∀ i, best xs = some i →
    i+1 < xs.length ∧ ∀ j, j+1 < xs.length → gap xs j ≤ gap xs i := by
  constructor
  · simp [best,List.argmax_eq_none]; omega
  · intro i hi
    have mem : i ∈ (List.range (xs.length-1)).argmax (gap xs) := by
      change i ∈ best xs; simp [hi]
    have good := List.mem_range.mp (List.argmax_mem mem)
    refine ⟨by omega, fun j hj => List.le_of_mem_argmax (List.mem_range.mpr (by omega)) mem⟩

private theorem stable (xs ys : List ℝ) (ε : ℝ) (i : ℕ) (len : xs.length = ys.length)
    (approx : ∀ j, j < xs.length → |xs[j]! - ys[j]!| ≤ ε) (hi : best ys = some i)
    (j : ℕ) (hj : j+1 < xs.length) : gap xs j ≤ gap xs i + 4*ε := by
  obtain ⟨valid,maximal⟩ := (choose_best ys).2 i hi
  have cmp := maximal j (by omega)
  have a := abs_le.mp (approx i (by omega))
  have b := abs_le.mp (approx (i+1) (by omega))
  have c := abs_le.mp (approx j (by omega))
  have d := abs_le.mp (approx (j+1) hj)
  unfold gap at *
  linarith

end OMA.S_mo_158669

open OMA.S_mo_158669 in
theorem OMA.solution : type_of% @OMA.S_mo_158669.main := by
  refine ⟨?_, choose_best, stable⟩
  intro n A h
  have eqn := polynomial_eq A h
  refine ⟨eqn, fun cap => ?_⟩
  rw [eqn, positives, h.roots_charpoly_eq_eigenvalues]
  rfl
