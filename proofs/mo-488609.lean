import OMAStatements.S_mo_488609
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Proof of mo-488609

We prove the four Stirling number recursions for `1 ≤ k < n` over `ℚ`:
1. `[n, k] = 1/(n - k) * ∑_{j=2}^{n-k+1} gchoose (-k) j * [n, k + j - 1] * (-1)^j`
2. `[n, k] = 1/(n - k) * ∑_{j=2}^{n-k+1} (j - 2)! * C(n, j) * [n - j + 1, k]`
3. `{n, k} = 1/(n - k) * ∑_{j=2}^{n-k+1} (j - 2)! * gchoose (-k) j * {n, k + j - 1}`
4. `{n, k} = 1/(n - k) * ∑_{j=2}^{n-k+1} C(n, j) * {n - j + 1, k} * (-1)^j`

After rewriting `gchoose (-k) j = (-1)^j * C(k + j - 1, j)` and clearing `n - k ≠ 0`,
each of the four identities is proved directly by induction on `n` using Pascal's
identity and the standard Stirling recurrences.
-/

open Finset OMA.S_mo_488609

private lemma prod_range_add_eq_choose_mul_factorial (k j : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ range j, (k + i) = (k + j - 1).choose j * j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    have hsub : k + j - 1 + 1 = k + j := by omega
    have hch := Nat.add_one_mul_choose_eq (k + j - 1) j
    rw [hsub] at hch
    have hadd : k + (j + 1) - 1 = k + j := by omega
    rw [hadd]
    calc (k + j - 1).choose j * j.factorial * (k + j)
        = (k + j) * (k + j - 1).choose j * j.factorial := by ring
      _ = (k + j).choose (j + 1) * (j + 1) * j.factorial := by rw [hch]
      _ = (k + j).choose (j + 1) * ((j + 1) * j.factorial) := by ring

private lemma gchoose_neg (k j : ℕ) (hk : 1 ≤ k) :
    gchoose (-(k : ℤ)) j = (-1 : ℚ) ^ j * ((k + j - 1).choose j : ℚ) := by
  rw [gchoose, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  have hprod : ∏ i ∈ range j, (-(k : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ j * ((∏ i ∈ range j, (k + i) : ℕ) : ℚ) := by
    have hconst : (-1 : ℚ) ^ j = ∏ _i ∈ range j, (-1 : ℚ) := by simp
    rw [hconst, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    push_cast
    ring
  push_cast
  rw [hprod, prod_range_add_eq_choose_mul_factorial k j hk]
  push_cast
  ring

private lemma stirlingFirst_sum_choose (n : ℕ) : ∀ k : ℕ,
    ∑ m ∈ range (n + 1), m.choose k * Nat.stirlingFirst n m =
      Nat.stirlingFirst n k + n * Nat.stirlingFirst n (k + 1) := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp [Nat.stirlingFirst]
  | succ n ih =>
    intro k
    rw [sum_range_succ', Nat.stirlingFirst_succ_zero, mul_zero, add_zero]
    have hsplit : ∑ m ∈ range (n + 1), (m + 1).choose k * Nat.stirlingFirst (n + 1) (m + 1) =
        n * ∑ m ∈ range (n + 1), (m + 1).choose k * Nat.stirlingFirst n (m + 1) +
        ∑ m ∈ range (n + 1), (m + 1).choose k * Nat.stirlingFirst n m := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.stirlingFirst_succ_succ]
      ring
    rw [hsplit]
    have hA : n * ∑ m ∈ range (n + 1), (m + 1).choose k * Nat.stirlingFirst n (m + 1) =
        n * (Nat.stirlingFirst n k + n * Nat.stirlingFirst n (k + 1)) := by
      cases n with
      | zero => simp
      | succ n' =>
        congr 1
        rw [← ih k]
        have h1 := sum_range_succ (fun m => m.choose k * Nat.stirlingFirst (n' + 1) m) (n' + 2)
        have h2 := sum_range_succ' (fun m => m.choose k * Nat.stirlingFirst (n' + 1) m) (n' + 2)
        rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : n' + 1 < n' + 2), mul_zero, add_zero] at h1
        rw [Nat.stirlingFirst_succ_zero, mul_zero, add_zero] at h2
        exact h2.symm.trans h1
    rw [hA]
    cases k with
    | zero =>
      have hB : ∑ m ∈ range (n + 1), (m + 1).choose 0 * Nat.stirlingFirst n m =
          Nat.stirlingFirst n 0 + n * Nat.stirlingFirst n 1 := by
        simpa using ih 0
      rw [hB, Nat.stirlingFirst_succ_zero, Nat.stirlingFirst_succ_succ]
      ring
    | succ k' =>
      have hB : ∑ m ∈ range (n + 1), (m + 1).choose (k' + 1) * Nat.stirlingFirst n m =
          (Nat.stirlingFirst n k' + n * Nat.stirlingFirst n (k' + 1)) +
          (Nat.stirlingFirst n (k' + 1) + n * Nat.stirlingFirst n (k' + 2)) := by
        rw [← ih k', ← ih (k' + 1), ← sum_add_distrib]
        refine sum_congr rfl fun m _ => ?_
        rw [Nat.choose_succ_succ]
        ring
      rw [hB, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_succ]
      ring

private lemma identity1 (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Icc 2 (n - k + 1),
        gchoose (-(k : ℤ)) j * (Nat.stirlingFirst n (k + j - 1) : ℚ) * (-1) ^ j := by
  have hnk : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
    linarith
  have hsum_nat := stirlingFirst_sum_choose n (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at hsum_nat
  have hsplit_range : ∑ m ∈ range (n + 1), m.choose (k - 1) * Nat.stirlingFirst n m =
      Nat.stirlingFirst n (k - 1) + k * Nat.stirlingFirst n k +
      ∑ m ∈ Icc (k + 1) n, m.choose (k - 1) * Nat.stirlingFirst n m := by
    have hsub1 : range (n + 1) = range (k + 1) ∪ Icc (k + 1) n := by
      ext m
      simp only [mem_range, mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) n) := by
      rw [disjoint_left]
      intro m hm1 hm2
      simp only [mem_range, mem_Icc] at hm1 hm2
      omega
    rw [hsub1, sum_union hdisj]
    congr 1
    have hlow : ∑ m ∈ range (k + 1), m.choose (k - 1) * Nat.stirlingFirst n m =
        ∑ m ∈ range (k - 1), m.choose (k - 1) * Nat.stirlingFirst n m +
        (k - 1).choose (k - 1) * Nat.stirlingFirst n (k - 1) +
        k.choose (k - 1) * Nat.stirlingFirst n k := by
      have hk2 : k + 1 = (k - 1) + 1 + 1 := by omega
      rw [hk2, sum_range_succ, sum_range_succ, hk1]
    rw [hlow]
    have hzero : ∑ m ∈ range (k - 1), m.choose (k - 1) * Nat.stirlingFirst n m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      rw [mem_range] at hm
      rw [Nat.choose_eq_zero_of_lt hm, zero_mul]
    have hch1 : k.choose (k - 1) = k := by
      rw [Nat.choose_symm hk, Nat.choose_one_right]
    rw [hzero, zero_add, Nat.choose_self, one_mul, hch1]
  rw [hsplit_range] at hsum_nat
  have hreindex : ∑ j ∈ Icc 2 (n - k + 1),
      gchoose (-(k : ℤ)) j * (Nat.stirlingFirst n (k + j - 1) : ℚ) * (-1) ^ j =
      ((∑ m ∈ Icc (k + 1) n, m.choose (k - 1) * Nat.stirlingFirst n m : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine sum_bij (fun j _ => k + j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [mem_Icc] at hj1 hj2
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      exact ⟨m - k + 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro j hj
      simp only [mem_Icc] at hj
      rw [gchoose_neg k j hk]
      have hsymm : (k + j - 1).choose j = (k + j - 1).choose (k - 1) := by
        rw [← Nat.choose_symm (by omega : j ≤ k + j - 1)]
        congr 1
        omega
      rw [hsymm, Nat.cast_mul]
      have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      calc (-1 : ℚ) ^ j * ((k + j - 1).choose (k - 1) : ℚ) * (Nat.stirlingFirst n (k + j - 1) : ℚ) * (-1) ^ j
          = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * (((k + j - 1).choose (k - 1) : ℚ) * (Nat.stirlingFirst n (k + j - 1) : ℚ)) := by ring
        _ = ((k + j - 1).choose (k - 1) : ℚ) * (Nat.stirlingFirst n (k + j - 1) : ℚ) := by rw [hsign, one_mul]
  rw [hreindex]
  have hsum_q : (Nat.stirlingFirst n (k - 1) : ℚ) + (k : ℚ) * (Nat.stirlingFirst n k : ℚ) +
      ((∑ m ∈ Icc (k + 1) n, m.choose (k - 1) * Nat.stirlingFirst n m : ℕ) : ℚ) =
      (Nat.stirlingFirst n (k - 1) : ℚ) + (n : ℚ) * (Nat.stirlingFirst n k : ℚ) := by
    exact_mod_cast hsum_nat
  have hval : ((∑ m ∈ Icc (k + 1) n, m.choose (k - 1) * Nat.stirlingFirst n m : ℕ) : ℚ) =
      ((n : ℚ) - (k : ℚ)) * (Nat.stirlingFirst n k : ℚ) := by linarith
  rw [hval]
  field_simp

private lemma stirlingFirst_rec2 (n : ℕ) : ∀ k : ℕ, 1 ≤ k →
    ∑ j ∈ Icc 2 (n + 1),
      ((j - 2).factorial : ℚ) * ((n + 1).choose j : ℚ) * (Nat.stirlingFirst (n + 1 - j + 1) k : ℚ) =
      (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * (Nat.stirlingFirst (n + 1) k : ℚ) := by
  induction n with
  | zero =>
    intro k hk
    have hemp : Icc 2 1 = ∅ := by decide
    rw [hemp, sum_empty]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rw [Nat.stirlingFirst_eq_zero_of_lt hk2]
      simp
  | succ n ih =>
    intro k hk
    set N := n + 1 with hN_def
    have hN : 1 ≤ N := by omega
    have hpascal : ∑ j ∈ Icc 2 (N + 1),
        ((j - 2).factorial : ℚ) * ((N + 1).choose j : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) =
        ∑ j ∈ Icc 2 (N + 1),
          ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) +
        ∑ j ∈ Icc 2 (N + 1),
          ((j - 2).factorial : ℚ) * (N.choose (j - 1) : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      have hch : (N + 1).choose j = N.choose (j - 1) + N.choose j := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.choose_succ_succ]
      rw [hch, Nat.cast_add]
      ring
    rw [hpascal]
    have hS1_trim : ∑ j ∈ Icc 2 (N + 1),
        ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) =
        ∑ j ∈ Icc 2 N,
          ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) := by
      have hIcc : Icc 2 (N + 1) = insert (N + 1) (Icc 2 N) := by
        ext j
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert (by simp)]
      rw [Nat.choose_eq_zero_of_lt (by omega : N < N + 1)]
      simp
    have hS1_split : ∑ j ∈ Icc 2 N,
        ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) =
        ∑ j ∈ Icc 2 N,
          ((N - j + 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ) +
        ∑ j ∈ Icc 2 N,
          ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) (k - 1) : ℚ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      have harg : N + 1 - j + 1 = (N - j + 1) + 1 := by omega
      have hk1 : k = (k - 1) + 1 := by omega
      rw [harg]
      conv_lhs => rw [hk1, Nat.stirlingFirst_succ_succ, ← hk1]
      push_cast
      ring
    have hS1b : ∑ j ∈ Icc 2 N,
        ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) (k - 1) : ℚ) =
        ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingFirst N (k - 1) : ℚ) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hzero : ∑ j ∈ Icc 2 N,
            ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) 0 : ℚ) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          rw [mem_Icc] at hj
          have hpos : N - j + 1 = (N - j) + 1 := by omega
          rw [hpos, Nat.stirlingFirst_succ_zero]
          simp
        rw [hzero, hN_def, Nat.stirlingFirst_succ_zero]
        simp
      · have hih := ih (k - 1) (by omega)
        rw [hih]
        have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub hk]
          simp
        rw [hksub]
        ring
    have hS2 : ∑ j ∈ Icc 2 (N + 1),
        ((j - 2).factorial : ℚ) * (N.choose (j - 1) : ℚ) * (Nat.stirlingFirst (N + 1 - j + 1) k : ℚ) =
        (N : ℚ) * (Nat.stirlingFirst N k : ℚ) +
        ∑ i ∈ Icc 2 N,
          ((i - 1 : ℕ) : ℚ) * ((i - 2).factorial : ℚ) * (N.choose i : ℚ) * (Nat.stirlingFirst (N - i + 1) k : ℚ) := by
      have hIcc : Icc 2 (N + 1) = insert 2 (Icc 3 (N + 1)) := by
        ext j
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert (by simp)]
      have h2 : N + 1 - 2 + 1 = N := by omega
      rw [h2, Nat.choose_one_right]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
      congr 1
      refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_Icc] at hj ⊢
        omega
      · intro j1 hj1 j2 hj2 heq
        simp only [mem_Icc] at hj1 hj2
        omega
      · intro i hi
        simp only [mem_Icc] at hi
        exact ⟨i + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        have hf : (j - 2).factorial = (j - 1 - 1) * (j - 1 - 2).factorial := by
          have h1 : j - 2 = (j - 1 - 2) + 1 := by omega
          have h2 : j - 1 - 1 = (j - 1 - 2) + 1 := by omega
          rw [h1, Nat.factorial_succ, ← h2]
        have harg : N + 1 - j + 1 = N - (j - 1) + 1 := by omega
        rw [hf, harg]
        push_cast
        ring
    rw [hS1_trim, hS1_split, hS1b, hS2]
    have hcomb : ∑ j ∈ Icc 2 N,
        ((N - j + 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ) +
        ∑ i ∈ Icc 2 N,
          ((i - 1 : ℕ) : ℚ) * ((i - 2).factorial : ℚ) * (N.choose i : ℚ) * (Nat.stirlingFirst (N - i + 1) k : ℚ) =
        (N : ℚ) * (((N : ℚ) - (k : ℚ)) * (Nat.stirlingFirst N k : ℚ)) := by
      rw [← sum_add_distrib, ← ih k hk, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      have hadd : ((N - j + 1 : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) = (N : ℚ) := by
        exact_mod_cast (by omega : N - j + 1 + (j - 1) = N)
      calc ((N - j + 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ) +
            ((j - 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ)
          = (((N - j + 1 : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ)) * (((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ)) := by ring
        _ = (N : ℚ) * (((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ)) := by rw [hadd]
    have hk1 : k = (k - 1) + 1 := by omega
    have hst : (Nat.stirlingFirst (N + 1) k : ℚ) =
        (N : ℚ) * (Nat.stirlingFirst N k : ℚ) + (Nat.stirlingFirst N (k - 1) : ℚ) := by
      conv_lhs => rw [hk1, Nat.stirlingFirst_succ_succ, ← hk1]
      push_cast
      ring
    rw [hst]
    have hrearr :
        (∑ j ∈ Icc 2 N,
            ((N - j + 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ) +
          ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingFirst N (k - 1) : ℚ)) +
        ((N : ℚ) * (Nat.stirlingFirst N k : ℚ) +
          ∑ i ∈ Icc 2 N,
            ((i - 1 : ℕ) : ℚ) * ((i - 2).factorial : ℚ) * (N.choose i : ℚ) * (Nat.stirlingFirst (N - i + 1) k : ℚ)) =
        (∑ j ∈ Icc 2 N,
            ((N - j + 1 : ℕ) : ℚ) * ((j - 2).factorial : ℚ) * (N.choose j : ℚ) * (Nat.stirlingFirst (N - j + 1) k : ℚ) +
          ∑ i ∈ Icc 2 N,
            ((i - 1 : ℕ) : ℚ) * ((i - 2).factorial : ℚ) * (N.choose i : ℚ) * (Nat.stirlingFirst (N - i + 1) k : ℚ)) +
        ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingFirst N (k - 1) : ℚ) +
        (N : ℚ) * (Nat.stirlingFirst N k : ℚ) := by ring
    rw [hrearr, hcomb]
    push_cast
    ring

private lemma identity2 (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Icc 2 (n - k + 1),
        ((j - 2).factorial : ℚ) * (n.choose j : ℚ) * (Nat.stirlingFirst (n - j + 1) k : ℚ) := by
  have hnk : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
    linarith
  have hn1 : n = (n - 1) + 1 := by omega
  have hrec := stirlingFirst_rec2 (n - 1) k hk
  rw [← hn1] at hrec
  have htrim : ∑ j ∈ Icc 2 (n - k + 1),
      ((j - 2).factorial : ℚ) * (n.choose j : ℚ) * (Nat.stirlingFirst (n - j + 1) k : ℚ) =
      ∑ j ∈ Icc 2 n,
        ((j - 2).factorial : ℚ) * (n.choose j : ℚ) * (Nat.stirlingFirst (n - j + 1) k : ℚ) := by
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
    simp only [mem_Icc] at hj hnot
    rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : n - j + 1 < k)]
    simp
  rw [htrim, hrec]
  field_simp

private lemma stirlingSecond_rec3 (n : ℕ) : ∀ k : ℕ, 1 ≤ k →
    ∑ m ∈ Icc (k + 1) (n + 1),
      ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
        (Nat.stirlingSecond (n + 1) m : ℚ) =
      (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * (Nat.stirlingSecond (n + 1) k : ℚ) := by
  induction n with
  | zero =>
    intro k hk
    have hemp : Icc (k + 1) 1 = ∅ := by
      ext m
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rw [Nat.stirlingSecond_eq_zero_of_lt hk2]
      simp
  | succ n ih =>
    intro k hk
    set N := n + 1 with hN_def
    have hsplit : ∑ m ∈ Icc (k + 1) (N + 1),
        ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
          (Nat.stirlingSecond (N + 1) m : ℚ) =
        ∑ m ∈ Icc (k + 1) (N + 1),
          (m : ℚ) * ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N m : ℚ) +
        ∑ m ∈ Icc (k + 1) (N + 1),
          ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N (m - 1) : ℚ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      have hm1 : m = (m - 1) + 1 := by omega
      have hst : (Nat.stirlingSecond (N + 1) m : ℚ) =
          (m : ℚ) * (Nat.stirlingSecond N m : ℚ) + (Nat.stirlingSecond N (m - 1) : ℚ) := by
        conv_lhs => rw [hm1, Nat.stirlingSecond_succ_succ, ← hm1]
        push_cast
        ring
      rw [hst]
      ring
    rw [hsplit]
    have hS1_trim : ∑ m ∈ Icc (k + 1) (N + 1),
        (m : ℚ) * ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
          (Nat.stirlingSecond N m : ℚ) =
        ∑ m ∈ Icc (k + 1) N,
          (m : ℚ) * ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N m : ℚ) := by
      refine (sum_subset (Icc_subset_Icc_right (by omega)) fun m hm hnot => ?_).symm
      simp only [mem_Icc] at hm hnot
      have hm_eq : m = N + 1 := by omega
      rw [hm_eq, Nat.stirlingSecond_eq_zero_of_lt (by omega : N < N + 1)]
      simp
    have hS2_reindex : ∑ m ∈ Icc (k + 1) (N + 1),
        ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
          (Nat.stirlingSecond N (m - 1) : ℚ) =
        ∑ r ∈ Icc k N,
          ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * ((r + 1).choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N r : ℚ) := by
      refine sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_Icc] at hm ⊢
        omega
      · intro m1 hm1 m2 hm2 heq
        simp only [mem_Icc] at hm1 hm2
        omega
      · intro r hr
        simp only [mem_Icc] at hr
        exact ⟨r + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro m hm
        simp only [mem_Icc] at hm
        have h1 : m - k - 1 = m - 1 - k := by omega
        have h2 : m - k + 1 = m - 1 - k + 2 := by omega
        have h3 : m - 1 + 1 = m := by omega
        rw [h1, h2, h3]
    rw [hS1_trim, hS2_reindex]
    have hS2_split : ∑ r ∈ Icc k N,
        ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * ((r + 1).choose (k - 1) : ℚ) *
          (Nat.stirlingSecond N r : ℚ) =
        ∑ r ∈ Icc k N,
          ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * (r.choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N r : ℚ) +
        ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingSecond N (k - 1) : ℚ) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [hN_def, Nat.stirlingSecond_succ_zero]
        simp
      · have hih := ih (k - 1) (by omega)
        have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub hk]
          simp
        have hS2b : ∑ r ∈ Icc k N,
            ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * (r.choose (k - 2) : ℚ) *
              (Nat.stirlingSecond N r : ℚ) =
            ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingSecond N (k - 1) : ℚ) := by
          have heq_sum : ∑ r ∈ Icc k N,
              ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * (r.choose (k - 2) : ℚ) *
                (Nat.stirlingSecond N r : ℚ) =
              ∑ r ∈ Icc (k - 1 + 1) N,
                ((r - (k - 1) - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - (k - 1) + 1) * (r.choose (k - 1 - 1) : ℚ) *
                  (Nat.stirlingSecond N r : ℚ) := by
            have hIcc : Icc k N = Icc (k - 1 + 1) N := by
              congr 1
              omega
            rw [hIcc]
            refine sum_congr rfl fun r hr => ?_
            rw [mem_Icc] at hr
            have h1 : r - k = r - (k - 1) - 1 := by omega
            have h2 : r - k + 2 = r - (k - 1) + 1 := by omega
            have h3 : k - 2 = k - 1 - 1 := by omega
            rw [h2, h1, h3]
          rw [heq_sum, hih, hksub]
          ring
        rw [← hS2b, ← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        have hch : (r + 1).choose (k - 1) = r.choose (k - 2) + r.choose (k - 1) := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          simp [Nat.choose_succ_succ]
        rw [hch, Nat.cast_add]
        ring
    rw [hS2_split]
    have hcomb : ∑ m ∈ Icc (k + 1) N,
        (m : ℚ) * ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
          (Nat.stirlingSecond N m : ℚ) +
        ∑ r ∈ Icc k N,
          ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * (r.choose (k - 1) : ℚ) *
            (Nat.stirlingSecond N r : ℚ) =
        (k : ℚ) * ((N : ℚ) + 1 - (k : ℚ)) * (Nat.stirlingSecond N k : ℚ) := by
      by_cases hkN : k ≤ N
      · have hIcc : Icc k N = insert k (Icc (k + 1) N) := by
          ext r
          simp only [mem_Icc, mem_insert]
          omega
        rw [hIcc, sum_insert (by simp)]
        have hch_k : k.choose (k - 1) = k := by
          rw [Nat.choose_symm hk, Nat.choose_one_right]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, hch_k]
        have hpair : ∑ m ∈ Icc (k + 1) N,
            (m : ℚ) * ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
              (Nat.stirlingSecond N m : ℚ) +
            ∑ r ∈ Icc (k + 1) N,
              ((r - k).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 2) * (r.choose (k - 1) : ℚ) *
                (Nat.stirlingSecond N r : ℚ) =
            (k : ℚ) * (((N : ℚ) - (k : ℚ)) * (Nat.stirlingSecond N k : ℚ)) := by
          rw [← sum_add_distrib, ← ih k hk, mul_sum]
          refine sum_congr rfl fun r hr => ?_
          rw [mem_Icc] at hr
          have hf : (r - k).factorial = (r - k) * (r - k - 1).factorial := by
            have h1 : r - k = (r - k - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.factorial_succ]
            rw [← h1]
          have hpow : (-1 : ℚ) ^ (r - k + 2) = -((-1 : ℚ) ^ (r - k + 1)) := by
            rw [show r - k + 2 = (r - k + 1) + 1 by omega, pow_succ]
            ring
          have hsub : (r : ℚ) - ((r - k : ℕ) : ℚ) = (k : ℚ) := by
            rw [Nat.cast_sub (by omega : k ≤ r)]
            ring
          rw [hf, Nat.cast_mul, hpow]
          calc (r : ℚ) * ((r - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 1) * (r.choose (k - 1) : ℚ) * (Nat.stirlingSecond N r : ℚ) +
                ((r - k : ℕ) : ℚ) * ((r - k - 1).factorial : ℚ) * -(-1 : ℚ) ^ (r - k + 1) * (r.choose (k - 1) : ℚ) * (Nat.stirlingSecond N r : ℚ)
              = ((r : ℚ) - ((r - k : ℕ) : ℚ)) * (((r - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 1) * (r.choose (k - 1) : ℚ) * (Nat.stirlingSecond N r : ℚ)) := by ring
            _ = (k : ℚ) * (((r - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - k + 1) * (r.choose (k - 1) : ℚ) * (Nat.stirlingSecond N r : ℚ)) := by rw [hsub]
        have hsign2 : (-1 : ℚ) ^ (2 : ℕ) = 1 := by norm_num
        rw [hsign2]
        linarith
      · have hemp1 : Icc (k + 1) N = ∅ := by
          ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
        have hemp2 : Icc k N = ∅ := by
          ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hemp1, hemp2, sum_empty, sum_empty, Nat.stirlingSecond_eq_zero_of_lt (by omega : N < k)]
        simp
    have hk1 : k = (k - 1) + 1 := by omega
    have hst : (Nat.stirlingSecond (N + 1) k : ℚ) =
        (k : ℚ) * (Nat.stirlingSecond N k : ℚ) + (Nat.stirlingSecond N (k - 1) : ℚ) := by
      conv_lhs => rw [hk1, Nat.stirlingSecond_succ_succ, ← hk1]
      push_cast
      ring
    rw [hst, ← add_assoc, hcomb]
    push_cast
    ring

private lemma identity3 (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Icc 2 (n - k + 1),
        ((j - 2).factorial : ℚ) * gchoose (-(k : ℤ)) j * (Nat.stirlingSecond n (k + j - 1) : ℚ) := by
  have hnk : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
    linarith
  have hn1 : n = (n - 1) + 1 := by omega
  have hrec := stirlingSecond_rec3 (n - 1) k hk
  rw [← hn1] at hrec
  have hreindex : ∑ j ∈ Icc 2 (n - k + 1),
      ((j - 2).factorial : ℚ) * gchoose (-(k : ℤ)) j * (Nat.stirlingSecond n (k + j - 1) : ℚ) =
      ∑ m ∈ Icc (k + 1) n,
        ((m - k - 1).factorial : ℚ) * (-1 : ℚ) ^ (m - k + 1) * (m.choose (k - 1) : ℚ) *
          (Nat.stirlingSecond n m : ℚ) := by
    refine sum_bij (fun j _ => k + j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [mem_Icc] at hj1 hj2
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      exact ⟨m - k + 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro j hj
      simp only [mem_Icc] at hj
      rw [gchoose_neg k j hk]
      have hsymm : (k + j - 1).choose j = (k + j - 1).choose (k - 1) := by
        rw [← Nat.choose_symm (by omega : j ≤ k + j - 1)]
        congr 1
        omega
      have h1 : k + j - 1 - k - 1 = j - 2 := by omega
      have h2 : k + j - 1 - k + 1 = j := by omega
      rw [hsymm, h1, h2]
      ring
  rw [hreindex, hrec]
  field_simp

private lemma stirlingSecond_succ_one (m : ℕ) : Nat.stirlingSecond (m + 1) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_succ_zero]

private lemma stirlingSecond_rec4 (n : ℕ) : ∀ k : ℕ,
    ∑ j ∈ range (n + 1),
      (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k + 1) : ℚ) =
      (Nat.stirlingSecond n k : ℚ) := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero]
      have hones : ∑ j ∈ range (n + 2),
          (-1 : ℚ) ^ j * ((n + 1).choose j : ℚ) * (Nat.stirlingSecond (n + 2 - j) 1 : ℚ) =
          ∑ j ∈ range (n + 2), (-1 : ℚ) ^ j * ((n + 1).choose j : ℚ) := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hpos : n + 2 - j = (n + 1 - j) + 1 := by omega
        rw [hpos, stirlingSecond_succ_one]
        simp
      rw [hones]
      have hbin := add_pow (-1 : ℚ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hbin
      rw [hbin]
    | succ k' =>
      rw [sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hsplit : ∑ j ∈ range (n + 1),
          (-1 : ℚ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℚ) * (Nat.stirlingSecond (n + 2 - (j + 1)) (k' + 2) : ℚ) =
          -(∑ j ∈ range (n + 1),
              (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k' + 2) : ℚ)) +
          ∑ j ∈ range (n + 1),
            (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k' + 2) : ℚ) := by
        rw [← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have harg : n + 2 - (j + 1) = n + 1 - j := by omega
        rw [harg, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [hsplit, ih (k' + 1)]
      have hshift : (Nat.stirlingSecond (n + 2) (k' + 2) : ℚ) +
          ∑ j ∈ range (n + 1),
            (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k' + 2) : ℚ) =
          ∑ j ∈ range (n + 1),
            (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 2 - j) (k' + 2) : ℚ) := by
        have hlast : ∑ j ∈ range (n + 1),
            (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k' + 2) : ℚ) =
            ∑ j ∈ range n,
              (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * (Nat.stirlingSecond (n + 1 - j) (k' + 2) : ℚ) := by
          rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
          simp
        rw [hlast]
        conv_rhs => rw [sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        have harg : n + 2 - (j + 1) = n + 1 - j := by omega
        rw [harg]
      have hrec_sum : ∑ j ∈ range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 2 - j) (k' + 2) : ℚ) =
          ((k' + 2 : ℕ) : ℚ) * (Nat.stirlingSecond n (k' + 1) : ℚ) + (Nat.stirlingSecond n k' : ℚ) := by
        rw [← ih (k' + 1), ← ih k', mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have harg : n + 2 - j = (n + 1 - j) + 1 := by omega
        rw [harg, Nat.stirlingSecond_succ_succ]
        push_cast
        ring
      have hst : (Nat.stirlingSecond (n + 1) (k' + 1) : ℚ) =
          ((k' + 1 : ℕ) : ℚ) * (Nat.stirlingSecond n (k' + 1) : ℚ) + (Nat.stirlingSecond n k' : ℚ) := by
        rw [Nat.stirlingSecond_succ_succ]
        push_cast
        ring
      rw [hst]
      push_cast at hrec_sum ⊢
      linarith

private lemma identity4 (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Icc 2 (n - k + 1),
        (n.choose j : ℚ) * (Nat.stirlingSecond (n - j + 1) k : ℚ) * (-1) ^ j := by
  have hnk : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
    linarith
  have hk1 : k - 1 + 1 = k := by omega
  have hrec := stirlingSecond_rec4 n (k - 1)
  rw [hk1] at hrec
  have hsplit : ∑ j ∈ range (n + 1),
      (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) =
      (Nat.stirlingSecond (n + 1) k : ℚ) - (n : ℚ) * (Nat.stirlingSecond n k : ℚ) +
      ∑ j ∈ Icc 2 n, (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) := by
    have hU : range (n + 1) = range 2 ∪ Icc 2 n := by
      ext j
      simp only [mem_range, mem_union, mem_Icc]
      omega
    have hD : Disjoint (range 2) (Icc 2 n) := by
      rw [disjoint_left]
      intro j hj1 hj2
      simp only [mem_range, mem_Icc] at hj1 hj2
      omega
    rw [hU, sum_union hD, sum_range_succ, sum_range_one]
    simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      Nat.sub_zero, Nat.add_sub_cancel]
    ring
  rw [hsplit] at hrec
  have hst : (Nat.stirlingSecond (n + 1) k : ℚ) =
      (k : ℚ) * (Nat.stirlingSecond n k : ℚ) + (Nat.stirlingSecond n (k - 1) : ℚ) := by
    conv_lhs => rw [← hk1, Nat.stirlingSecond_succ_succ, hk1]
    push_cast
    ring
  have htrim : ∑ j ∈ Icc 2 (n - k + 1),
      (n.choose j : ℚ) * (Nat.stirlingSecond (n - j + 1) k : ℚ) * (-1) ^ j =
      ∑ j ∈ Icc 2 n,
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) := by
    calc ∑ j ∈ Icc 2 (n - k + 1),
          (n.choose j : ℚ) * (Nat.stirlingSecond (n - j + 1) k : ℚ) * (-1) ^ j
        = ∑ j ∈ Icc 2 (n - k + 1),
            (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) := by
          refine sum_congr rfl fun j hj => ?_
          rw [mem_Icc] at hj
          have harg : n - j + 1 = n + 1 - j := by omega
          rw [harg]
          ring
      _ = ∑ j ∈ Icc 2 n,
            (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) := by
          refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
          simp only [mem_Icc] at hj hnot
          rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + 1 - j < k)]
          simp
  rw [htrim]
  have hval : ∑ j ∈ Icc 2 n,
      (-1 : ℚ) ^ j * (n.choose j : ℚ) * (Nat.stirlingSecond (n + 1 - j) k : ℚ) =
      ((n : ℚ) - (k : ℚ)) * (Nat.stirlingSecond n k : ℚ) := by linarith
  rw [hval]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_488609.main := by
  intro n k hk hkn
  exact ⟨identity1 n k hk hkn, identity2 n k hk hkn, identity3 n k hk hkn, identity4 n k hk hkn⟩
