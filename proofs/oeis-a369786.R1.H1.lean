import OMAReductions.R_oeis_a369786_R1
import Mathlib

-- Step oeis-a369786.R1.H1: hypothesis H1 of reduction oeis-a369786.R1
-- Credit: @sdphadke
-- H1 := ∀ n, 6*(poly n).natDegree=n*(n+1)*(2*n+1) ∧ (poly n).reverse=poly n

/-- A single factor `1 + X ^ m` (with `m ≥ 1`) is palindromic. -/
theorem oeis_a369786_reverse_one_add_X_pow {m : ℕ} (hm : 1 ≤ m) :
    ((1 : Polynomial ℕ) + Polynomial.X ^ m).reverse = 1 + Polynomial.X ^ m := by
  have hdeg : ((1 : Polynomial ℕ) + Polynomial.X ^ m).natDegree = m := by
    have h1 : (1 : Polynomial ℕ).natDegree < ((Polynomial.X : Polynomial ℕ) ^ m).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hm
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1,
      Polynomial.natDegree_X_pow]
  unfold Polynomial.reverse
  rw [hdeg, Polynomial.reflect_add, Polynomial.reflect_one, Polynomial.reflect_monomial,
    Polynomial.revAt_le (Nat.le_refl m), Nat.sub_self, pow_zero]
  exact add_comm _ _

/-- A single factor `1 + X ^ (k ^ 2)` (with `k ≥ 1`) is nonzero. -/
theorem oeis_a369786_factor_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ((1 : Polynomial ℕ) + Polynomial.X ^ (k ^ 2)) ≠ 0 := by
  rw [add_comm, ← Polynomial.C_1]
  exact Polynomial.X_pow_add_C_ne_zero (pow_pos (by omega : 0 < k) 2) 1

/-- The sum-of-squares closed form, `6 * ∑_{k=1}^n k^2 = n (n+1) (2n+1)`. -/
theorem oeis_a369786_six_sum_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

theorem OMA.solution : OMA.R_oeis_a369786_R1.H1 := by
  have hdeg : ∀ m : ℕ, 6 * (OMA.S_oeis_a369786.poly m).natDegree
      = m * (m + 1) * (2 * m + 1) := by
    intro m
    have hfac : ∀ k ∈ Finset.Icc 1 m,
        ((1 : Polynomial ℕ) + Polynomial.X ^ (k ^ 2)) ≠ 0 :=
      fun k hk => oeis_a369786_factor_ne_zero (Finset.mem_Icc.mp hk).1
    have hdegk : ∀ k ∈ Finset.Icc 1 m,
        ((1 : Polynomial ℕ) + Polynomial.X ^ (k ^ 2)).natDegree = k ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 : (1 : Polynomial ℕ).natDegree < ((Polynomial.X : Polynomial ℕ) ^ (k ^ 2)).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        exact pow_pos (by omega : 0 < k) 2
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1,
        Polynomial.natDegree_X_pow]
    show 6 * (∏ k ∈ Finset.Icc 1 m, (1 + Polynomial.X ^ (k ^ 2))).natDegree
      = m * (m + 1) * (2 * m + 1)
    have hnd : (∏ k ∈ Finset.Icc 1 m, ((1 : Polynomial ℕ) + Polynomial.X ^ (k ^ 2))).natDegree
        = ∑ k ∈ Finset.Icc 1 m, ((1 : Polynomial ℕ) + Polynomial.X ^ (k ^ 2)).natDegree :=
      Polynomial.natDegree_prod _ _ hfac
    rw [hnd, Finset.sum_congr rfl hdegk, oeis_a369786_six_sum_sq]
  have hpal : ∀ m : ℕ, (OMA.S_oeis_a369786.poly m).reverse
      = OMA.S_oeis_a369786.poly m := by
    intro m
    induction m with
    | zero =>
      have h0 : OMA.S_oeis_a369786.poly 0 = 1 := by
        show (∏ k ∈ Finset.Icc 1 0, (1 + Polynomial.X ^ (k ^ 2))) = 1
        rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty]
      rw [h0, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    | succ m ih =>
      have hstep : OMA.S_oeis_a369786.poly (m + 1)
          = OMA.S_oeis_a369786.poly m * (1 + Polynomial.X ^ ((m + 1) ^ 2)) := by
        show (∏ k ∈ Finset.Icc 1 (m + 1), (1 + Polynomial.X ^ (k ^ 2)))
          = (∏ k ∈ Finset.Icc 1 m, (1 + Polynomial.X ^ (k ^ 2)))
            * (1 + Polynomial.X ^ ((m + 1) ^ 2))
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [hstep, Polynomial.reverse_mul_of_domain, ih,
        oeis_a369786_reverse_one_add_X_pow (one_le_pow₀ (by omega : 1 ≤ m + 1))]
  intro n
  exact ⟨hdeg n, hpal n⟩
