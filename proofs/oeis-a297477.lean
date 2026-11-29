import OMAStatements.S_oeis_a297477
import Mathlib

-- Problem: A297477: Triangle read by rows: T(n, k) gives the coefficients of x^k of the characteristic polynomial P(n, x) of the n X n matrix M with entries M(i, j) = 1 if i = 1 or j = 1, -1 if i = j > 1, and 0 otherwise. T(0, 0) := 0.
-- Upstream: formal-conjectures statements/oeis-a297477.lean:0 (declaration OMA.S_oeis_a297477.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write N = M_n - x*1_n, z = 1 + x and m = n - 1. Multiplying N on the left by the upper
triangular matrix L whose first row is (z, 1, ..., 1) (and which is the identity below) gives a
lower triangular matrix with diagonal (z*(1-x) + m, -z, ..., -z), so z*P(n, x) = (z*(1-x) + m)*(-z)^m.
Cancelling z gives P(1, x) = 1 - x and P(n, x) = (-1)^n*z^(n-2)*(x^2 - n) for n >= 2, from which the
recurrence, the other closed form, the coefficients and P(n, 0) follow. The characteristic
polynomial of M_n is (-1)^n*P(n, x) = (x+1)^(n-2)*(x - sqrt n)*(x + sqrt n), which gives the
eigenvalues and the spectral radius. M_n is symmetric, and s^2 - M^2 = (s - M)(s + M) shows that
every positive eigenvalue t of M^2 has sqrt t or -sqrt t among the eigenvalues of M, so t is n or
1; and n is one, since sqrt n is an eigenvalue of M. -/

namespace OMA.P_oeis_a297477

open Polynomial OMA.S_oeis_a297477

/-- The matrix M_n - x*1_n. -/
noncomputable def N (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  (M n).map C - (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X])

lemma N_apply (n : ℕ) (i j : Fin n) :
    N n i j = (if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then 1 else if i = j then -1 else 0) -
      (if i = j then X else 0) := by
  by_cases h : i = j
  · subst h
    simp only [N, M, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, if_true]
    split_ifs <;> simp
  · simp only [N, M, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h, smul_eq_mul, mul_zero, if_neg h]
    split_ifs <;> simp

lemma N00 (m : ℕ) : N (m + 1) 0 0 = 1 - X := by
  rw [N_apply]; simp

lemma N0s (m : ℕ) (j : Fin m) : N (m + 1) 0 j.succ = 1 := by
  rw [N_apply]; simp [Ne.symm (Fin.succ_ne_zero j)]

lemma Ns0 (m : ℕ) (i : Fin m) : N (m + 1) i.succ 0 = 1 := by
  rw [N_apply]; simp [Fin.succ_ne_zero i]

lemma Nss (m : ℕ) (i j : Fin m) : N (m + 1) i.succ j.succ = if i = j then -1 - X else 0 := by
  rw [N_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.succ_inj]

/-- The row operation: add all rows to z times the first one. -/
noncomputable def L (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X] :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 1 + X else 1) else (if i = j then 1 else 0)

lemma L_det (m : ℕ) : (L m).det = 1 + X := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [L, Fin.succ_ne_zero]
  · intro i j hij
    have hij' : j < i := hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact Fin.not_lt_zero j hij'
    simp [L, hi, (ne_of_lt hij').symm]

lemma LN_00 (m : ℕ) : (L m * N (m + 1)) 0 0 = (1 + X : ℤ[X]) * (1 - X) + (m : ℤ[X]) := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [L, N00, Ns0, Fin.succ_ne_zero]

lemma LN_0s (m : ℕ) (j : Fin m) : (L m * N (m + 1)) 0 j.succ = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [L, N0s, Nss, Fin.succ_ne_zero]
  try ring

lemma LN_s (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (L m * N (m + 1)) i.succ j = N (m + 1) i.succ j := by
  rw [Matrix.mul_apply]
  simp [L, Fin.succ_ne_zero]

lemma LN_det (m : ℕ) :
    (L m * N (m + 1)).det = ((1 + X : ℤ[X]) * (1 - X) + (m : ℤ[X])) * (-(1 + X)) ^ m := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ, LN_00]
    congr 1
    have h : ∀ i : Fin m, (L m * N (m + 1)) i.succ i.succ = -(1 + X) := by
      intro i
      rw [LN_s, Nss, if_pos rfl]
      ring
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have hij' : i < j := hij
    have hj : j ≠ 0 := by
      rintro rfl
      exact Fin.not_lt_zero i hij'
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    by_cases hi : i = 0
    · subst hi
      exact LN_0s m j'
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [LN_s, Nss, if_neg]
      rintro rfl
      exact lt_irrefl _ hij'

lemma key (m : ℕ) :
    (1 + X : ℤ[X]) * P (m + 1) = ((1 + X : ℤ[X]) * (1 - X) + (m : ℤ[X])) * (-(1 + X)) ^ m := by
  have h := Matrix.det_mul (L m) (N (m + 1))
  rw [L_det, LN_det] at h
  rw [h]
  rfl

lemma hz : (1 + X : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 1) h
  simp [Polynomial.coeff_one] at this

lemma P_one : P 1 = 1 - X := by
  have h := key 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, zero_add] at h
  exact mul_left_cancel₀ hz h

lemma P_closed (k : ℕ) :
    P (k + 2) = (-1) ^ (k + 2) * (1 + X) ^ k * (X ^ 2 - ((k + 2 : ℕ) : ℤ[X])) := by
  have h : (1 + X) * P (k + 2) = ((1 + X) * (1 - X) + ((k + 1 : ℕ) : ℤ[X])) * (-(1 + X)) ^ (k + 1) :=
    key (k + 1)
  apply mul_left_cancel₀ hz
  rw [h, neg_pow (1 + X : ℤ[X])]
  push_cast
  ring

lemma P_recurr (n : ℕ) (hn : 2 ≤ n) :
    P n = -(1 + X) * P (n - 1) + (-1) ^ (n - 1) * (1 + X) ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rcases k with _ | k
  · have h2 := P_closed 0
    simp only [zero_add] at h2 ⊢
    rw [h2, P_one]
    push_cast
    ring
  · have h3 : P (k + 1 + 1) = P (k + 2) := rfl
    rw [P_closed (k + 1), h3, P_closed k]
    push_cast
    ring

lemma P_sol (n : ℕ) (hn : 2 ≤ n) :
    P n = (1 - X) * (-(1 + X)) ^ (n - 1) - ((n : ℤ[X]) - 1) * (-(1 + X)) ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, P_closed]
  simp only [neg_pow (1 + X : ℤ[X])]
  push_cast
  ring

lemma P_closed' (n : ℕ) (hn : 2 ≤ n) :
    P n = (-1) ^ n * (1 + X) ^ (n - 2) * (X ^ 2 - (n : ℤ[X])) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, P_closed]

lemma P_coeff (n k : ℕ) (hn : 2 ≤ n) : (P n).coeff k =
    (-1) ^ n * ((if 2 ≤ k then ((n - 2).choose (k - 2) : ℤ) else 0) - n * (n - 2).choose k) := by
  rw [P_closed' n hn]
  have e : (-1 : ℤ[X]) ^ n * (1 + X) ^ (n - 2) * (X ^ 2 - (n : ℤ[X])) =
      C ((-1) ^ n) * (X ^ 2 * (1 + X) ^ (n - 2) - C (n : ℤ) * (1 + X) ^ (n - 2)) := by
    simp only [map_pow, map_neg, map_one, map_natCast]
    ring
  rw [e, coeff_C_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
  simp only [coeff_one_add_X_pow]

lemma det_eval (n : ℕ) : (M n).det = (P n).eval 0 := by
  rw [P, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

lemma det_val (n : ℕ) (hn : 1 ≤ n) : (M n).det = (-1) ^ (n + 1) * n := by
  rw [det_eval]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [P_one]
    simp
  · rw [P_closed' n h]
    simp
    ring

lemma charpoly_M (n : ℕ) : (M n).charpoly = (-1) ^ n * P n := by
  rw [Matrix.charpoly, P]
  have e : Matrix.charmatrix (M n) = -((M n).map C - (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X])) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply, h]
  rw [e, Matrix.det_neg, Fintype.card_fin]

lemma charpoly_MR (n : ℕ) : (MR n).charpoly = ((M n).charpoly).map (Int.castRingHom ℝ) := by
  have e : MR n = (M n).map (Int.castRingHom ℝ) := by
    ext i j
    simp [MR]
  rw [e, Matrix.charpoly_map]

lemma charpoly_MR_one : (MR 1).charpoly = X - C 1 := by
  rw [charpoly_MR, charpoly_M, P_one]
  simp
  try ring

lemma charpoly_MR_closed (k : ℕ) : (MR (k + 2)).charpoly =
    (X - C (-1)) ^ k * ((X - C (Real.sqrt ((k + 2 : ℕ) : ℝ))) *
      (X - C (-Real.sqrt ((k + 2 : ℕ) : ℝ)))) := by
  rw [charpoly_MR, charpoly_M, P_closed]
  have hs : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hq : (X - C (Real.sqrt ((k + 2 : ℕ) : ℝ))) * (X - C (-Real.sqrt ((k + 2 : ℕ) : ℝ))) =
      X ^ 2 - (((k + 2 : ℕ) : ℝ[X])) := by
    have h1 : (X - C (Real.sqrt ((k + 2 : ℕ) : ℝ))) * (X - C (-Real.sqrt ((k + 2 : ℕ) : ℝ))) =
        X ^ 2 - C (Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
      rw [map_neg, map_mul]
      ring
    rw [h1, hs, map_natCast]
  have hneg : ((-1 : ℝ[X]) ^ (k + 2)) * (-1) ^ (k + 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hq]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_natCast]
  rw [show (X - C (-1 : ℝ)) = 1 + X by rw [map_neg, map_one, sub_neg_eq_add, add_comm]]
  calc (-1 : ℝ[X]) ^ (k + 2) * ((-1) ^ (k + 2) * (1 + X) ^ k * (X ^ 2 - ((k + 2 : ℕ) : ℝ[X])))
      = ((-1 : ℝ[X]) ^ (k + 2) * (-1) ^ (k + 2)) * ((1 + X) ^ k * (X ^ 2 - ((k + 2 : ℕ) : ℝ[X]))) := by
        ring
    _ = (1 + X) ^ k * (X ^ 2 - ((k + 2 : ℕ) : ℝ[X])) := by rw [hneg, one_mul]

lemma roots_one : (MR 1).charpoly.roots = {1} := by
  rw [charpoly_MR_one, roots_X_sub_C]

lemma roots_closed (k : ℕ) : (MR (k + 2)).charpoly.roots =
    Real.sqrt ((k + 2 : ℕ) : ℝ) ::ₘ (-Real.sqrt ((k + 2 : ℕ) : ℝ)) ::ₘ Multiset.replicate k (-1) := by
  rw [charpoly_MR_closed]
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
    (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))), roots_pow, roots_X_sub_C,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C,
    Multiset.nsmul_singleton, add_comm (Multiset.replicate k (-1 : ℝ)), Multiset.singleton_add,
    Multiset.cons_add, Multiset.singleton_add]

/-- Every eigenvalue of M_n is sqrt n, -sqrt n or -1, and sqrt n is one. -/
lemma roots_cases (n : ℕ) (hn : 1 ≤ n) :
    (∀ μ ∈ (MR n).charpoly.roots, μ = Real.sqrt n ∨ μ = -Real.sqrt n ∨ μ = -1) ∧
      Real.sqrt n ∈ (MR n).charpoly.roots := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [roots_one]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [roots_closed]
    refine ⟨fun μ hμ => ?_, by simp⟩
    rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_replicate] at hμ
    rcases hμ with h1 | h1 | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

lemma MR_symm (n : ℕ) : (MR n).transpose = MR n := by
  ext i j
  simp only [Matrix.transpose_apply, MR, M, Matrix.map_apply, Matrix.of_apply]
  by_cases h3 : i = j
  · subst h3; rfl
  · have h4 : ¬ j = i := fun h => h3 h.symm
    simp [h3, h4, or_comm]

lemma sq_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix.scalar (Fin n) (s * s) - A * A =
      (Matrix.scalar (Fin n) s - A) * (Matrix.scalar (Fin n) s + A) := by
  have hc : Matrix.scalar (Fin n) s * A = A * Matrix.scalar (Fin n) s :=
    (Matrix.scalar_commute s (fun r' => Commute.all s r') A).eq
  rw [map_mul]
  calc Matrix.scalar (Fin n) s * Matrix.scalar (Fin n) s - A * A
      = Matrix.scalar (Fin n) s * Matrix.scalar (Fin n) s + Matrix.scalar (Fin n) s * A
          - A * Matrix.scalar (Fin n) s - A * A := by rw [hc]; abel
    _ = (Matrix.scalar (Fin n) s - A) * (Matrix.scalar (Fin n) s + A) := by noncomm_ring

lemma mem_roots_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    t ∈ A.charpoly.roots ↔ (Matrix.scalar (Fin n) t - A).det = 0 := by
  rw [mem_roots (Matrix.charpoly_monic A).ne_zero, IsRoot.def, Matrix.eval_charpoly]

lemma norm_part (n : ℕ) (hn : 1 ≤ n) :
    (∀ μ ∈ ((MR n).transpose * MR n).charpoly.roots, μ ≤ n) ∧
      (n : ℝ) ∈ ((MR n).transpose * MR n).charpoly.roots := by
  rw [MR_symm]
  obtain ⟨hcases, hsq⟩ := roots_cases n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro μ hμ
    by_cases hp : μ ≤ 0
    · linarith
    push_neg at hp
    set s := Real.sqrt μ with hs_def
    have hs : s * s = μ := Real.mul_self_sqrt hp.le
    have hs0 : 0 < s := Real.sqrt_pos.mpr hp
    rw [mem_roots_iff, ← hs, sq_factor, Matrix.det_mul] at hμ
    rcases mul_eq_zero.mp hμ with h1 | h1
    · have hr : s ∈ (MR n).charpoly.roots := (mem_roots_iff _ _).mpr h1
      rcases hcases s hr with e | e | e
      · rw [← hs, e, Real.mul_self_sqrt hn0]
      · have := Real.sqrt_nonneg (n : ℝ)
        linarith
      · linarith
    · have e1 : Matrix.scalar (Fin n) s + MR n = -(Matrix.scalar (Fin n) (-s) - MR n) := by
        rw [map_neg]; abel
      rw [e1, Matrix.det_neg] at h1
      have h2 : (Matrix.scalar (Fin n) (-s) - MR n).det = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (pow_ne_zero _ (by norm_num))
        · exact h
      have hr : -s ∈ (MR n).charpoly.roots := (mem_roots_iff _ _).mpr h2
      rcases hcases (-s) hr with e | e | e
      · have := Real.sqrt_nonneg (n : ℝ)
        linarith
      · have e' : s = Real.sqrt n := by linarith
        rw [← hs, e', Real.mul_self_sqrt hn0]
      · have e' : s = 1 := by linarith
        rw [← hs, e']
        linarith
  · rw [mem_roots_iff, ← Real.mul_self_sqrt hn0, sq_factor, Matrix.det_mul,
      (mem_roots_iff _ _).mp hsq, zero_mul]

end OMA.P_oeis_a297477

open OMA.P_oeis_a297477 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297477.main := by
  refine ⟨⟨P_one, P_recurr⟩, fun n hn => ⟨P_sol n hn, P_closed' n hn⟩, P_coeff,
    fun n hn => ⟨det_eval n, det_val n hn⟩, ⟨roots_one, fun n hn => ?_⟩, fun n hn => ?_,
    norm_part⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 2 = k by omega]
    exact roots_closed k
  · obtain ⟨hcases, hsq⟩ := roots_cases n hn
    refine ⟨fun μ hμ => ?_, ⟨_, hsq, abs_of_nonneg (Real.sqrt_nonneg _)⟩⟩
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rcases hcases μ hμ with e | e | e
    · rw [e, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [e, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [e, abs_neg, abs_one]
      exact h1
