import OMAStatements.S_oeis_a126347

/-!
Proof of OEIS A126347 (Mikhail Kurkov's conjecture, Jul 06 2025).

From the defining recurrence of Kurkov's array `R`, the forward difference in the second
argument satisfies `R (n + 1) (k + 1) = R (n + 1) k + X ^ (n + 1) * R n k` with boundary
value `R (n + 1) 0 = R n n`. Iterating this forward difference yields the binomial expansion
`R n m = ∑ j ∈ range (m + 1), C(m, j) * X ^ (C(n + 1, 2) - C(n - j + 1, 2)) * R (n - j) 0`
for all `m ≤ n`. Setting `m = n` and reversing the summation index matches the exact
recurrence satisfied by the reflected polynomials `(B (n + 1)).reflect (C(n + 1, 2))`.
-/

namespace OMA.S_oeis_a126347

open Polynomial

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_mono {a b : ℕ} (h : a ≤ b) : a.choose 2 ≤ b.choose 2 :=
  Nat.choose_le_choose 2 h

private def expDiff (n j : ℕ) : ℕ :=
  (n + 1).choose 2 - (n - j + 1).choose 2

private lemma expDiff_zero (n : ℕ) : expDiff n 0 = 0 := by
  simp [expDiff]

private lemma expDiff_succ_add (n j : ℕ) (hjn : j ≤ n) :
    n + 1 + expDiff n j = expDiff (n + 1) (j + 1) := by
  unfold expDiff
  have hle : (n - j + 1).choose 2 ≤ (n + 1).choose 2 := choose_two_mono (by omega)
  have hsub : n + 1 - (j + 1) = n - j := by omega
  rw [hsub, choose_two_succ (n + 1)]
  omega

private lemma B_natDegree_le : ∀ n : ℕ, (B n).natDegree ≤ n.choose 2
  | 0 => by simp [B]
  | n + 1 => by
    rw [B]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have ih := B_natDegree_le k
    calc
      (((n.choose (k : ℕ) : ℕ[X]) * B k * X ^ (k : ℕ)).natDegree)
          ≤ ((n.choose (k : ℕ) : ℕ[X]) * B k).natDegree + (X ^ (k : ℕ) : ℕ[X]).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ ((n.choose (k : ℕ) : ℕ[X]).natDegree + (B k).natDegree) + (k : ℕ) := by
        gcongr
        · exact Polynomial.natDegree_mul_le
        · exact Polynomial.natDegree_X_pow_le _
      _ ≤ (0 + (k : ℕ).choose 2) + (k : ℕ) := by
        rw [Polynomial.natDegree_natCast]
        gcongr
      _ = ((k : ℕ) + 1).choose 2 := by
        rw [zero_add, choose_two_succ]
      _ ≤ (n + 1).choose 2 := choose_two_mono (by omega)

private lemma R_zero (n : ℕ) : R (n + 1) 0 = R n n := by
  simp [R]

private lemma R_step (n k : ℕ) : R (n + 1) (k + 1) = R (n + 1) k + X ^ (n + 1) * R n k := by
  simp only [R, Finset.sum_range_succ, mul_add, add_assoc]

private lemma R_expansion :
    ∀ m n : ℕ, m ≤ n →
      R n m = ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ[X]) * X ^ expDiff n j * R (n - j) 0
  | 0, n, _ => by
    simp [expDiff_zero]
  | m + 1, n, hmn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hm_le_n' : m ≤ n' := by omega
    rw [R_step, R_expansion m (n' + 1) (by omega), R_expansion m n' hm_le_n', Finset.mul_sum]
    have h1 :
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℕ[X]) * X ^ expDiff (n' + 1) j * R (n' + 1 - j) 0 =
        R (n' + 1) 0 +
          ∑ j ∈ Finset.range m,
            (m.choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, expDiff_zero, pow_zero, one_mul,
        Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : n' + 1 - (j + 1) = n' - j := by omega
      rw [hsub]
    have h2 :
        ∑ j ∈ Finset.range (m + 1),
          X ^ (n' + 1) * ((m.choose j : ℕ[X]) * X ^ expDiff n' j * R (n' - j) 0) =
        (∑ j ∈ Finset.range m,
          (m.choose j : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0) +
        X ^ expDiff (n' + 1) (m + 1) * R (n' - m) 0 := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < m := Finset.mem_range.mp hj
        calc
          X ^ (n' + 1) * ((m.choose j : ℕ[X]) * X ^ expDiff n' j * R (n' - j) 0)
              = (m.choose j : ℕ[X]) * (X ^ (n' + 1) * X ^ expDiff n' j) * R (n' - j) 0 := by ring
          _ = (m.choose j : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0 := by
              rw [← pow_add, expDiff_succ_add n' j (by omega)]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul]
        calc
          X ^ (n' + 1) * (X ^ expDiff n' m * R (n' - m) 0)
              = (X ^ (n' + 1) * X ^ expDiff n' m) * R (n' - m) 0 := by ring
          _ = X ^ expDiff (n' + 1) (m + 1) * R (n' - m) 0 := by
              rw [← pow_add, expDiff_succ_add n' m hm_le_n']
    have hmid :
        (∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0) +
        (∑ j ∈ Finset.range m,
          (m.choose j : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0) =
        ∑ j ∈ Finset.range m,
          ((m + 1).choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hrhs :
        ∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : ℕ[X]) * X ^ expDiff (n' + 1) j * R (n' + 1 - j) 0 =
        R (n' + 1) 0 +
          (∑ j ∈ Finset.range m,
            ((m + 1).choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0) +
          X ^ expDiff (n' + 1) (m + 1) * R (n' - m) 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, expDiff_zero, pow_zero,
        one_mul, Nat.sub_zero]
      have hlast : n' + 1 - (m + 1) = n' - m := by omega
      rw [hlast]
      have hcongr :
          ∑ j ∈ Finset.range m,
            ((m + 1).choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) *
              R (n' + 1 - (j + 1)) 0 =
          ∑ j ∈ Finset.range m,
            ((m + 1).choose (j + 1) : ℕ[X]) * X ^ expDiff (n' + 1) (j + 1) * R (n' - j) 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : n' + 1 - (j + 1) = n' - j := by omega
        rw [hsub]
      rw [hcongr]
      ring
    rw [h1, h2, hrhs, ← hmid]
    ring

private lemma coeff_reflect_of_natDegree_le {p : ℕ[X]} {N : ℕ} (hp : p.natDegree ≤ N) (i : ℕ) :
    (p.reflect N).coeff i = if i ≤ N then p.coeff (N - i) else 0 := by
  by_cases hi : i ≤ N
  · rw [if_pos hi, Polynomial.coeff_reflect, Polynomial.revAt_le hi]
  · rw [if_neg hi, Polynomial.coeff_reflect]
    have hgt : N < i := by omega
    rw [Polynomial.revAt_eq_self_of_lt hgt]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)

private lemma reflect_B_succ (n : ℕ) :
    (B (n + 1)).reflect ((n + 1).choose 2) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℕ[X]) * X ^ ((n + 1).choose 2 - (k + 1).choose 2) *
          (B k).reflect (k.choose 2) := by
  ext i
  rw [coeff_reflect_of_natDegree_le (B_natDegree_le (n + 1)) i]
  rw [Polynomial.finsetSum_coeff]
  have hB : B (n + 1) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℕ[X]) * B k * X ^ k := by
    rw [B, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℕ[X]) * B k * X ^ k)]
  by_cases hi : i ≤ (n + 1).choose 2
  · rw [if_pos hi, hB, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set M := (n + 1).choose 2
    set D := M - (k + 1).choose 2
    have hDM : (k + 1).choose 2 ≤ M := choose_two_mono (by omega)
    have hkc : (k + 1).choose 2 = k.choose 2 + k := choose_two_succ k
    rw [Polynomial.coeff_mul_X_pow', mul_assoc, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow_mul']
    by_cases hD : D ≤ i
    · rw [if_pos hD, coeff_reflect_of_natDegree_le (B_natDegree_le k) (i - D)]
      by_cases hle : i - D ≤ k.choose 2
      · have hk_le_Mi : k ≤ M - i := by omega
        rw [if_pos hle, if_pos hk_le_Mi]
        congr 1
        have hidx : M - i - k = k.choose 2 - (i - D) := by omega
        rw [hidx]
      · have hk_nle : ¬ (k ≤ M - i) := by omega
        rw [if_neg hle, if_neg hk_nle, mul_zero]
    · rw [if_neg hD, mul_zero]
      by_cases hk_le_Mi : k ≤ M - i
      · rw [if_pos hk_le_Mi]
        have hlt : (B k).natDegree < M - i - k :=
          lt_of_le_of_lt (B_natDegree_le k) (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · rw [if_neg hk_le_Mi]
  · rw [if_neg hi]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set M := (n + 1).choose 2
    set D := M - (k + 1).choose 2
    have hDM : (k + 1).choose 2 ≤ M := choose_two_mono (by omega)
    have hkc : (k + 1).choose 2 = k.choose 2 + k := choose_two_succ k
    rw [mul_assoc, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow_mul']
    have hD : D ≤ i := by omega
    rw [if_pos hD, coeff_reflect_of_natDegree_le (B_natDegree_le k) (i - D)]
    have hgt : ¬ (i - D ≤ k.choose 2) := by omega
    rw [if_neg hgt, mul_zero]

lemma main_proof : ∀ n : ℕ, R n n = (B (n + 1)).reflect ((n + 1).choose 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [R_expansion n n le_rfl, reflect_B_succ n]
    rw [← Finset.sum_range_reflect (fun k =>
      (n.choose k : ℕ[X]) * X ^ ((n + 1).choose 2 - (k + 1).choose 2) *
        (B k).reflect (k.choose 2)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n + 1 - 1 - j = n - j := by omega
    rw [hsub, Nat.choose_symm hj_le]
    unfold expDiff
    congr 1
    cases hnj : n - j with
    | zero =>
      simp [R, B]
    | succ m =>
      rw [R_zero]
      have hm_lt : m < n := by omega
      exact ih m hm_lt

end OMA.S_oeis_a126347

theorem OMA.solution : type_of% @OMA.S_oeis_a126347.main :=
  OMA.S_oeis_a126347.main_proof
