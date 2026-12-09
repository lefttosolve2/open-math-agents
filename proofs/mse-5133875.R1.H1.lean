import OMAReductions.R_mse_5133875_R1
import Mathlib

namespace Mse5133875H1

open scoped BigOperators FourierTransform Topology
open OMA.S_mse_5133875 OMA.R_mse_5133875_R1
open MeasureTheory Filter Set Asymptotics

-- Piece 1: Newton-Euler Series Identity for Q n

noncomputable def deltaSeq (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n

lemma deltaSeq_reflect (n k : ℕ) :
    deltaSeq n k =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n := by
  unfold deltaSeq
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm hik, show k + 1 - (k - i) = i + 1 by omega]

lemma alt_sum_choose (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ)) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) m
  simp only [neg_add_cancel, one_pow, mul_one] at h
  rw [← h]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

lemma forwardDiff_pow_eq_zero :
    ∀ {d k : ℕ}, d < k →
      (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (i : ℝ) ^ d) = 0
  | 0, k, hdk => by
    have hk0 : k ≠ 0 := by omega
    have h := add_pow (1 : ℝ) (-1 : ℝ) k
    rw [add_neg_cancel, zero_pow hk0] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm, mul_left_comm]
  | d + 1, k, hdk => by
    cases k with
    | zero => omega
    | succ k' =>
      have hdk' : d < k' := by omega
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, add_zero]
      have hstep : ∀ j ∈ Finset.range (k' + 1),
          (-1 : ℝ) ^ (k' + 1 - (j + 1)) * (((k' + 1).choose (j + 1) : ℕ) : ℝ) *
            ((j + 1 : ℕ) : ℝ) ^ (d + 1) =
          (k' + 1 : ℝ) * ((-1 : ℝ) ^ (k' - j) * (k'.choose j : ℝ) *
            ((j : ℝ) + 1) ^ d) := by
        intro j _
        have hch : (((k' + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * (k'.choose j : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq k' j).symm
        rw [Nat.succ_sub_succ_eq_sub, pow_succ ((j + 1 : ℕ) : ℝ) d]
        calc
          (-1 : ℝ) ^ (k' - j) * (((k' + 1).choose (j + 1) : ℕ) : ℝ) *
              (((j + 1 : ℕ) : ℝ) ^ d * ((j + 1 : ℕ) : ℝ))
            = (-1 : ℝ) ^ (k' - j) *
                ((((k' + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                ((j + 1 : ℕ) : ℝ) ^ d := by ring
          _ = (-1 : ℝ) ^ (k' - j) * (((k' + 1 : ℕ) : ℝ) * (k'.choose j : ℝ)) *
                ((j + 1 : ℕ) : ℝ) ^ d := by rw [hch]
          _ = (k' + 1 : ℝ) * ((-1 : ℝ) ^ (k' - j) * (k'.choose j : ℝ) *
                ((j : ℝ) + 1) ^ d) := by push_cast; ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      have hexp : ∀ j ∈ Finset.range (k' + 1),
          (-1 : ℝ) ^ (k' - j) * (k'.choose j : ℝ) * ((j : ℝ) + 1) ^ d =
          ∑ r ∈ Finset.range (d + 1),
            (d.choose r : ℝ) * ((-1 : ℝ) ^ (k' - j) * (k'.choose j : ℝ) * (j : ℝ) ^ r) := by
        intro j _
        rw [add_pow (j : ℝ) 1 d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [one_pow, mul_one]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hzero : ∀ r ∈ Finset.range (d + 1),
          (∑ j ∈ Finset.range (k' + 1),
            (d.choose r : ℝ) * ((-1 : ℝ) ^ (k' - j) * (k'.choose j : ℝ) * (j : ℝ) ^ r)) = 0 := by
        intro r hr
        have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← Finset.mul_sum, forwardDiff_pow_eq_zero (lt_of_le_of_lt hrd hdk'), mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]

lemma deltaSeq_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : deltaSeq n k = 0 := by
  rw [deltaSeq_reflect]
  have hexp : ∀ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (i : ℝ) ^ r) := by
    intro i _
    rw [Nat.cast_add, Nat.cast_one, add_pow (i : ℝ) 1 n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [one_pow, mul_one]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← Finset.mul_sum, forwardDiff_pow_eq_zero (lt_of_le_of_lt hrn hnk), mul_zero]

lemma newton_eval_nat (n m : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * deltaSeq n k) =
      ((m + 1 : ℕ) : ℝ) ^ n := by
  have htrunc : (∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * deltaSeq n k) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * deltaSeq n k := by
    have h1 : (∑ k ∈ Finset.range (min n m + 1), (m.choose k : ℝ) * deltaSeq n k) =
        ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * deltaSeq n k := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      have hkm : m < k := by
        simp only [Finset.mem_range] at hk hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hkm, Nat.cast_zero, zero_mul]
    have h2 : (∑ k ∈ Finset.range (min n m + 1), (m.choose k : ℝ) * deltaSeq n k) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * deltaSeq n k := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      have hkn : n < k := by
        simp only [Finset.mem_range] at hk hnot
        omega
      rw [deltaSeq_eq_zero_of_lt hkn, mul_zero]
    exact h1.symm.trans h2
  rw [htrunc]
  simp_rw [deltaSeq_reflect, Finset.mul_sum]
  have hpad : ∀ k ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.range (k + 1),
        (m.choose k : ℝ) * ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)) =
      ∑ i ∈ Finset.range (m + 1),
        if i ≤ k then
          ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
            ((-1 : ℝ) ^ (k - i) * ((m - i).choose (k - i) : ℝ))
        else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun i => i ≤ k) = Finset.range (k + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (m.choose k : ℝ) * (k.choose i : ℝ) =
        (m.choose i : ℝ) * ((m - i).choose (k - i) : ℝ) := by
      exact_mod_cast Nat.choose_mul hik
    calc
      (m.choose k : ℝ) * ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)
        = ((m.choose k : ℝ) * (k.choose i : ℝ)) * (-1 : ℝ) ^ (k - i) *
            ((i + 1 : ℕ) : ℝ) ^ n := by ring
      _ = ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
            ((-1 : ℝ) ^ (k - i) * ((m - i).choose (k - i) : ℝ)) := by
          rw [hch]; ring
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ k ∈ Finset.range (m + 1),
        if i ≤ k then
          ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
            ((-1 : ℝ) ^ (k - i) * ((m - i).choose (k - i) : ℝ))
        else 0) =
      if i = m then ((m + 1 : ℕ) : ℝ) ^ n else 0 := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hshift : (∑ k ∈ Finset.range (m + 1),
        if i ≤ k then
          ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
            ((-1 : ℝ) ^ (k - i) * ((m - i).choose (k - i) : ℝ))
        else 0) =
        ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
          ∑ r ∈ Finset.range (m - i + 1), (-1 : ℝ) ^ r * ((m - i).choose r : ℝ) := by
      rw [Finset.mul_sum, show m + 1 = i + (m - i + 1) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range i,
          if i ≤ x then
            ((i + 1 : ℕ) : ℝ) ^ n * (m.choose i : ℝ) *
              ((-1 : ℝ) ^ (x - i) * ((m - i).choose (x - i) : ℝ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxi : ¬ i ≤ x := not_le.mpr (Finset.mem_range.mp hx)
        rw [if_neg hxi]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_pos (Nat.le_add_right i r), Nat.add_sub_cancel_left]
    rw [hshift, alt_sum_choose (m - i)]
    by_cases heq : i = m
    · subst heq; simp
    · have hne : m - i ≠ 0 := by omega
      rw [if_neg hne, mul_zero, if_neg heq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (Nat.lt_succ_self m))]

lemma choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  by_cases hkm : k ≤ m
  · rw [← Nat.sum_range_choose m]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm)]
    exact Nat.zero_le _

lemma summable_choose_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq2 : 2 * q < 1) (k : ℕ) :
    Summable (fun m : ℕ => (m.choose k : ℝ) * q ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_geometric_of_lt_one (by positivity) hq2)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 m)
  exact_mod_cast choose_le_two_pow m k

lemma tsum_choose_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq2 : 2 * q < 1) :
    ∀ k : ℕ, (∑' m : ℕ, (m.choose k : ℝ) * q ^ m) = q ^ k / (1 - q) ^ (k + 1)
  | 0 => by
    have hq1 : q < 1 := by linarith
    simp [tsum_geometric_of_lt_one hq0 hq1, div_eq_inv_mul]
  | k + 1 => by
    let S := ∑' m : ℕ, (m.choose (k + 1) : ℝ) * q ^ m
    have hsum1 := summable_choose_mul_pow hq0 hq2 (k + 1)
    have hsum0 := summable_choose_mul_pow hq0 hq2 k
    have hstep : S = q * (q ^ k / (1 - q) ^ (k + 1) + S) := by
      calc
        S = ((0 : ℕ).choose (k + 1) : ℝ) * q ^ 0 +
            ∑' m : ℕ, (((m + 1).choose (k + 1) : ℕ) : ℝ) * q ^ (m + 1) :=
          hsum1.tsum_eq_zero_add
        _ = ∑' m : ℕ, q * ((m.choose k : ℝ) * q ^ m + (m.choose (k + 1) : ℝ) * q ^ m) := by
          simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add]
          congr 1
          ext m
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        _ = q * ((∑' m : ℕ, (m.choose k : ℝ) * q ^ m) + S) := by
          rw [tsum_mul_left, hsum0.tsum_add hsum1]
        _ = q * (q ^ k / (1 - q) ^ (k + 1) + S) := by
          rw [tsum_choose_mul_pow hq0 hq2 k]
    have h1q : 1 - q ≠ 0 := by linarith
    have heq : (1 - q) * S = q ^ (k + 1) / (1 - q) ^ (k + 1) := by
      calc
        (1 - q) * S = S - q * S := by ring
        _ = q * (q ^ k / (1 - q) ^ (k + 1) + S) - q * S := congrArg (· - q * S) hstep
        _ = (q * q ^ k) / (1 - q) ^ (k + 1) := by ring
        _ = q ^ (k + 1) / (1 - q) ^ (k + 1) := by rw [← pow_succ' q k]
    calc
      S = ((1 - q) * S) / (1 - q) := by field_simp [h1q]
      _ = (q ^ (k + 1) / (1 - q) ^ (k + 1)) / (1 - q) := by rw [heq]
      _ = q ^ (k + 1) / (1 - q) ^ (k + 1 + 1) := by
        rw [div_div, ← pow_succ]

lemma Q_div_hasSum (n : ℕ) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-(m + 1 : ℝ)))
      (Q n / (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ)) := by
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let q : ℝ := Real.exp (-1)
  have hq_eq : q = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hq0 : 0 ≤ q := (Real.exp_pos (-1)).le
  have hq2 : 2 * q < 1 := by
    rw [hq_eq, ← div_eq_mul_inv, div_lt_one he_pos]
    exact he2
  have hratio : q / (1 - q) = 1 / (Real.exp 1 - 1) := by
    rw [hq_eq]
    field_simp [he_pos.ne', he1_pos.ne']
  have hQ_alg : Q n / (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1), deltaSeq n k * q * (q ^ k / (1 - q) ^ (k + 1)) := by
    unfold Q
    have hfirst : (-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) +
        ∑ k ∈ Finset.range (n + 1), (Real.exp 1 - 1) ^ (n - k) * deltaSeq n k) /
          (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          ((Real.exp 1 - 1) ^ (n - k) / (Real.exp 1 - 1) ^ (n + 1)) * deltaSeq n k := by
      have hne : (Real.exp 1 - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ he1_pos.ne'
      rw [add_div, Finset.sum_div]
      have hcancel : -(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) /
          (Real.exp 1 - 1) ^ (n + 1) = -(n.factorial : ℝ) := by
        field_simp [hne]
      rw [hcancel]
      have hsum_eq : (∑ k ∈ Finset.range (n + 1),
          (Real.exp 1 - 1) ^ (n - k) * deltaSeq n k / (Real.exp 1 - 1) ^ (n + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            ((Real.exp 1 - 1) ^ (n - k) / (Real.exp 1 - 1) ^ (n + 1)) * deltaSeq n k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsum_eq]
      ring
    change (-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) +
        ∑ k ∈ Finset.range (n + 1), (Real.exp 1 - 1) ^ (n - k) * deltaSeq n k) /
          (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ) = _
    rw [hfirst]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_split : (Real.exp 1 - 1) ^ (n + 1) =
        (Real.exp 1 - 1) ^ (n - k) * (Real.exp 1 - 1) ^ (k + 1) := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
    have h1 : (Real.exp 1 - 1) ^ (n - k) / (Real.exp 1 - 1) ^ (n + 1) =
        (1 / (Real.exp 1 - 1)) ^ (k + 1) := by
      rw [hpow_split, one_div_pow]
      have hne1 : (Real.exp 1 - 1) ^ (n - k) ≠ 0 := pow_ne_zero _ he1_pos.ne'
      have hne2 : (Real.exp 1 - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ he1_pos.ne'
      field_simp [hne1, hne2]
    have h2 : q * (q ^ k / (1 - q) ^ (k + 1)) = (q / (1 - q)) ^ (k + 1) := by
      rw [div_pow, ← mul_div_assoc, ← pow_succ']
    rw [h1, ← hratio, ← h2]
    ring
  rw [hQ_alg]
  have hhas : ∀ k ∈ Finset.range (n + 1),
      HasSum (fun m : ℕ => (deltaSeq n k * q) * ((m.choose k : ℝ) * q ^ m))
        (deltaSeq n k * q * (q ^ k / (1 - q) ^ (k + 1))) := by
    intro k _
    rw [← tsum_choose_mul_pow hq0 hq2 k]
    exact (summable_choose_mul_pow hq0 hq2 k).hasSum.mul_left (deltaSeq n k * q)
  have hfun : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-(m + 1 : ℝ))) =
      fun m : ℕ => ∑ k ∈ Finset.range (n + 1), (deltaSeq n k * q) * ((m.choose k : ℝ) * q ^ m) := by
    ext m
    have hq_pow : q ^ (m + 1) = Real.exp (-(m + 1 : ℝ)) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    symm
    calc
      (∑ k ∈ Finset.range (n + 1), (deltaSeq n k * q) * ((m.choose k : ℝ) * q ^ m))
        = (∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * deltaSeq n k) * q ^ (m + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ']
          ring
      _ = ((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-(m + 1 : ℝ)) := by
          rw [newton_eval_nat n m, hq_pow]
  rw [hfun]
  exact hasSum_sum hhas

-- Piece 2: Fourier Transform of Truncated Gamma Profile

noncomputable def profile (n : ℕ) (x : ℝ) : ℂ :=
  (((max x 0) ^ n * Real.exp (-max x 0) : ℝ) : ℂ)

lemma continuous_profile (n : ℕ) : Continuous (profile n) := by
  unfold profile
  have hm : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  exact Complex.continuous_ofReal.comp ((hm.pow n).mul (Real.continuous_exp.comp hm.neg))

lemma profile_of_nonpos {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    profile n x = 0 := by
  simp [profile, max_eq_right hx, zero_pow hn]

lemma profile_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    profile n x = ((x ^ n * Real.exp (-x) : ℝ) : ℂ) := by
  simp [profile, max_eq_left hx]

lemma profile_isBigO_cocompact {n : ℕ} (hn : n ≠ 0) :
    profile n =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atBot.mpr ⟨-1, fun x hx => ?_⟩⟩
    rw [profile_of_nonpos hn (by linarith), norm_zero, one_mul]
    positivity
  · rw [Asymptotics.isBigO_iff]
    have htend := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)
    have hev : ∀ᶠ x : ℝ in atTop, x ^ (n + 2) * Real.exp (-x) < 1 :=
      htend.eventually (Iio_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    refine ⟨1, eventually_atTop.mpr ⟨max B 1, fun x hx => ?_⟩⟩
    have hxB : B ≤ x := (le_max_left B 1).trans hx
    have hx1 : (1 : ℝ) ≤ x := (le_max_right B 1).trans hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [profile_of_nonneg n hx0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      abs_of_pos hx0, one_mul]
    have hbd := (hB x hxB).le
    have hsplit : x ^ n * Real.exp (-x) =
        (x ^ (n + 2) * Real.exp (-x)) * x ^ (-2 : ℝ) := by
      have hp : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
      rw [hp, pow_add x n 2]
      field_simp [hx0.ne']
    rw [hsplit]
    exact mul_le_of_le_one_left (by positivity) hbd

noncomputable def antiderivPoly (n : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1),
    ((n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m))) * (x : ℂ) ^ m

noncomputable def antiderivFun (n : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  -antiderivPoly n c x * Complex.exp (-c * (x : ℂ))

lemma hasDerivAt_antiderivFun (n : ℕ) {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (antiderivFun n c) ((x : ℂ) ^ n * Complex.exp (-c * (x : ℂ))) x := by
  have hexp_c : HasDerivAt (fun z : ℂ => Complex.exp (-c * z))
      (Complex.exp (-c * (x : ℂ)) * (-c)) (x : ℂ) := by
    have hlin : HasDerivAt (fun z : ℂ => -c * z) (-c) (x : ℂ) := by
      simpa [mul_one] using (hasDerivAt_id (x : ℂ)).const_mul (-c)
    exact (Complex.hasDerivAt_exp (-c * (x : ℂ))).comp (x : ℂ) hlin
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-c * (y : ℂ)))
      (Complex.exp (-c * (x : ℂ)) * (-c)) x :=
    hexp_c.comp_ofReal
  let dP : ℂ := ∑ j ∈ Finset.range n,
    ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n - j))) * (x : ℂ) ^ j
  have hP : HasDerivAt (antiderivPoly n c) dP x := by
    unfold antiderivPoly
    have hsum : HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m))) * (y : ℂ) ^ m)
        (∑ m ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m))) *
            ((m : ℂ) * (x : ℂ) ^ (m - 1))) x := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      exact (((hasDerivAt_pow m (x : ℂ)).const_mul
        ((n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m)))).comp_ofReal)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hcn_ne : c ^ (n - j) ≠ 0 := pow_ne_zero _ hc
    rw [Nat.factorial_succ, Nat.cast_mul, show n + 1 - (j + 1) = n - j by omega]
    field_simp [hj_ne, hjf_ne, hcn_ne]
  have hprod := (hP.neg).mul hexp
  refine hprod.congr_deriv ?_
  have hcP : c * antiderivPoly n c x - dP = (x : ℂ) ^ n := by
    unfold antiderivPoly
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hc_cancel : ∀ j ∈ Finset.range n,
        c * (((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) * (x : ℂ) ^ j) =
        ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n - j))) * (x : ℂ) ^ j := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hcn_ne : c ^ (n - j) ≠ 0 := pow_ne_zero _ hc
      rw [hsub, pow_succ]
      field_simp [hc, hjf_ne, hcn_ne]
    rw [Finset.sum_congr rfl hc_cancel]
    have htop : c * (((n.factorial : ℂ) / ((n.factorial : ℂ) * c ^ (n + 1 - n))) * (x : ℂ) ^ n) =
        (x : ℂ) ^ n := by
      have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [show n + 1 - n = 1 by omega, pow_one]
      field_simp [hc, hnf_ne]
    rw [htop]
    dsimp only [dP]
    ring
  calc
    -dP * Complex.exp (-c * (x : ℂ)) +
        -antiderivPoly n c x * (Complex.exp (-c * (x : ℂ)) * -c)
      = (c * antiderivPoly n c x - dP) * Complex.exp (-c * (x : ℂ)) := by ring
    _ = (x : ℂ) ^ n * Complex.exp (-c * (x : ℂ)) := by rw [hcP]

lemma fourier_profile_eq {n : ℕ} (hn : n ≠ 0) (w : ℝ) :
    𝓕 (profile n) w =
      (n.factorial : ℂ) / (1 + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ (n + 1) := by
  let c : ℂ := 1 + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
  have hcre : c.re = 1 := by
    have hce : c = (1 : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    rw [hce]
    simp
  have hc_ne : c ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hcre
    norm_num at hcre
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_real : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Ioi 0) := by
    have hgam := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    refine hgam.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  let g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • profile n v
  have hg_cont : Continuous g := by
    have hlin : Continuous (fun v : ℝ => (↑(-2 * Real.pi * v * w) : ℂ) * Complex.I) := by
      fun_prop
    simp only [g, smul_eq_mul]
    exact (Complex.continuous_exp.comp hlin).mul (continuous_profile n)
  have hg_Iic : ∀ v ∈ Iic (0 : ℝ), g v = 0 := by
    intro v hv
    dsimp only [g]
    rw [profile_of_nonpos hn hv, smul_zero]
  have hg_Ioi_eq : ∀ v ∈ Ioi (0 : ℝ), g v = (v : ℂ) ^ n * Complex.exp (-c * (v : ℂ)) := by
    intro v hv
    have hv0 : 0 ≤ v := le_of_lt hv
    dsimp only [g]
    rw [smul_eq_mul, profile_of_nonneg n hv0]
    push_cast
    rw [mul_comm _ ((v : ℂ) ^ n * _), mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [c]
    ring
  have hg_Ioi_int : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hint_real hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 ≤ v := le_of_lt hv
    dsimp only [g]
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      profile_of_nonneg n hv0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_comm]
  have hsplit_int : (∫ v : ℝ, g v) = ∫ v in Ioi (0 : ℝ), g v := by
    have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
    have hIic_int : IntegrableOn g (Iic 0) := by
      have hz : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Iic 0) := integrableOn_zero
      exact hz.congr_fun (fun v hv => (hg_Iic v hv).symm) measurableSet_Iic
    rw [← setIntegral_univ, huniv,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hg_Ioi_int]
    have hz_val : (∫ v in Iic (0 : ℝ), g v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic hg_Iic, integral_zero]
    rw [hz_val, zero_add]
  change (∫ v : ℝ, g v) = (n.factorial : ℂ) / c ^ (n + 1)
  rw [hsplit_int, setIntegral_congr_fun measurableSet_Ioi hg_Ioi_eq]
  have hf'_int : IntegrableOn (fun v : ℝ => (v : ℂ) ^ n * Complex.exp (-c * (v : ℂ))) (Ioi 0) :=
    hg_Ioi_int.congr_fun hg_Ioi_eq measurableSet_Ioi
  have htend : Tendsto (antiderivFun n c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_tend : Tendsto
        (fun x : ℝ => ∑ m ∈ Finset.range (n + 1),
          ‖(n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m))‖ *
            (x ^ m * Real.exp (-x)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (n + 1)) (fun m _ =>
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul
          ‖(n.factorial : ℂ) / ((m.factorial : ℂ) * c ^ (n + 1 - m))‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum_tend
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    have hx0 : 0 ≤ x := hx
    unfold antiderivFun antiderivPoly
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre_cx : (-c * (x : ℂ)).re = -x := by
      have hce : -c * (x : ℂ) = ((-x : ℝ) : ℂ) + ((-2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      rw [hce]; simp
    rw [hre_cx]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, mul_assoc]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hasDerivAt_antiderivFun n hc_ne x) hf'_int htend]
  unfold antiderivFun antiderivPoly
  rw [Finset.sum_range_succ']
  have hz_sum : (∑ k ∈ Finset.range n,
      (n.factorial : ℂ) / (((k + 1).factorial : ℂ) * c ^ (n + 1 - (k + 1))) *
        (((0 : ℝ) : ℂ) ^ (k + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hz_sum]
  simp

-- Piece 3 & 4: Poisson Summation at 0, Mode Extraction, and Telescoping Tail Bound

lemma norm_one_add_two_pi_I_mul (w : ℝ) :
    ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)‖ =
      Real.sqrt (1 + 4 * Real.pi ^ 2 * w ^ 2) := by
  let z : ℂ := (1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
  have hz : z = ((1 : ℝ) : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]; push_cast; ring
  have hsq : ‖z‖ ^ 2 = 1 + 4 * Real.pi ^ 2 * w ^ 2 := by
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = (Complex.normSq z : ℂ) := by
      simpa using (Complex.mul_conj' z).symm.trans (Complex.mul_conj z)
    have h2 : ‖z‖ ^ 2 = Complex.normSq z := Complex.ofReal_injective h1
    rw [h2, hz, Complex.normSq_add_mul_I]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg z)]

lemma re_one_add_two_pi_I_pow (n : ℕ) :
    (((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1)).re = P n := by
  have hexp : ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hexp, Complex.re_sum]
  have hre_term : ∀ k : ℕ,
      (((n + 1).choose k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ k).re =
      if k % 2 = 0 then
        (-1 : ℝ) ^ (k / 2) * ((n + 1).choose k : ℝ) * (2 * Real.pi) ^ k
      else 0 := by
    intro k
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ k =
        (((2 * Real.pi) ^ k : ℝ) : ℂ) * Complex.I ^ k := by
      rw [mul_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_pow]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hmod : (2 * j) % 2 = 0 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      have hI : Complex.I ^ (2 * j) = ((-1 : ℂ) ^ j) := by
        rw [pow_mul, Complex.I_sq]
      rw [if_pos hmod, hdiv, hpow, hI]
      have hreal : (((n + 1).choose (2 * j) : ℂ) *
          ((((2 * Real.pi) ^ (2 * j) : ℝ) : ℂ) * (-1 : ℂ) ^ j)) =
          (((-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.ofReal_re]
    · have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
      have hI : Complex.I ^ (2 * j + 1) = ((-1 : ℂ) ^ j) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]
      rw [if_neg hmod, hpow, hI]
      have him : (((n + 1).choose (2 * j + 1) : ℂ) *
          ((((2 * Real.pi) ^ (2 * j + 1) : ℝ) : ℂ) * ((-1 : ℂ) ^ j * Complex.I))) =
          (((-1 : ℝ) ^ j * ((n + 1).choose (2 * j + 1) : ℝ) *
            (2 * Real.pi) ^ (2 * j + 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [him, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp_rw [hre_term]
  rw [← Finset.sum_filter]
  unfold P
  have hP_filt : (∑ j ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j)) =
      ∑ j ∈ (Finset.range (n + 2)).filter (fun j => 2 * j < n + 2),
        (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
    have hgt : n + 1 < 2 * j := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
  rw [hP_filt]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, by omega⟩
  · intro j₁ _ j₂ _ heq
    omega
  · intro k hk
    obtain ⟨hkr, hk0⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkr
    refine ⟨k / 2, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro j _
    rw [show (2 * j) / 2 = j by omega]

lemma mode_one_pair_re (n : ℕ) :
    ((n.factorial : ℂ) / ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ)) ^ (n + 1) +
      (n.factorial : ℂ) / ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ)) ^ (n + 1)).re =
      2 * (n.factorial : ℝ) * P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by
  let z : ℂ := ((1 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hz1 : (1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) = z := by
    dsimp only [z]; push_cast; ring
  have hz2 : (1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z]
  have hznorm : z * starRingEnd ℂ z = ((1 + 4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_add_mul_I]
    push_cast
    ring
  have hz_ne : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [z] at this
  have hzc_ne : starRingEnd ℂ z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [z] at this
  rw [hz1, hz2]
  have hcomb : (n.factorial : ℂ) / z ^ (n + 1) +
      (n.factorial : ℂ) / (starRingEnd ℂ z) ^ (n + 1) =
      ((n.factorial : ℂ) * ((starRingEnd ℂ (z ^ (n + 1))) + z ^ (n + 1))) /
        (((1 + 4 * Real.pi ^ 2) ^ (n + 1) : ℝ) : ℂ) := by
    rw [div_add_div _ _ (pow_ne_zero _ hz_ne) (pow_ne_zero _ hzc_ne),
      ← mul_pow, hznorm, ← Complex.ofReal_pow, map_pow]
    ring
  rw [hcomb, Complex.div_ofReal_re]
  congr 1
  have hre_z : (z ^ (n + 1)).re = P n := by
    have hzeq : z = (1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    rw [hzeq, re_one_add_two_pi_I_pow]
  have hre_num : ((n.factorial : ℂ) * (starRingEnd ℂ (z ^ (n + 1)) + z ^ (n + 1))).re =
      (n.factorial : ℝ) * ((starRingEnd ℂ (z ^ (n + 1))).re + (z ^ (n + 1)).re) := by
    rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re]
  rw [hre_num, Complex.conj_re, hre_z]
  ring

lemma summable_fourier_modes {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun j : ℤ =>
      (n.factorial : ℂ) / (1 + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) ^ (n + 1)) := by
  refine Summable.of_norm ?_
  have hcomp : Summable (fun j : ℤ =>
      (n.factorial : ℝ) * |(j : ℝ)| ^ (-2 : ℝ) + if j = 0 then (n.factorial : ℝ) else 0) :=
    ((Real.summable_abs_int_rpow one_lt_two).mul_left (n.factorial : ℝ)).add
      (hasSum_ite_eq (0 : ℤ) (n.factorial : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hcomp
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · rw [if_neg hj0, add_zero]
    have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |j| := Int.one_le_abs hj0
      exact_mod_cast h1
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hnorm_ge : |(j : ℝ)| ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)‖ := by
      rw [← Complex.ofReal_intCast j, norm_one_add_two_pi_I_mul (j : ℝ)]
      have hsq : |(j : ℝ)| ^ 2 ≤ 1 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by
        rw [sq_abs]
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
        have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg (j : ℝ)
        nlinarith
      calc
        |(j : ℝ)| = Real.sqrt (|(j : ℝ)| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    have hpow_ge : |(j : ℝ)| ^ 2 ≤
        ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)‖ ^ (n + 1) := by
      have h1 : |(j : ℝ)| ^ 2 ≤ |(j : ℝ)| ^ (n + 1) :=
        pow_le_pow_right₀ hj_abs (by omega)
      have h2 : |(j : ℝ)| ^ (n + 1) ≤
          ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)‖ ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hnorm_ge (n + 1)
      exact h1.trans h2
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hrpow : |(j : ℝ)| ^ (-2 : ℝ) = (|(j : ℝ)| ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_ge

lemma tail_ratio_le_seven_div (k : ℕ) (hk : 1 ≤ k) :
    (1 + 4 * Real.pi ^ 2) / Real.sqrt (1 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ≤
      (7 / 2 : ℝ) * (2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hnum : 1 + 4 * Real.pi ^ 2 ≤ 14 * Real.pi := by nlinarith
  have hden : 2 * Real.pi * (k : ℝ) ≤ Real.sqrt (1 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    have hnonneg : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    nlinarith
  calc
    (1 + 4 * Real.pi ^ 2) / Real.sqrt (1 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2)
      ≤ (1 + 4 * Real.pi ^ 2) / (2 * Real.pi * (k : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (14 * Real.pi) / (2 * Real.pi * (k : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (7 / 2 : ℝ) * (2 / (k : ℝ)) := by
        field_simp [Real.pi_pos.ne', hk_pos.ne']
        ring

lemma two_div_pow_summable_and_le_two {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun m : ℕ => (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1)) ∧
      (∑' m : ℕ, (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1)) ≤ 2 := by
  let g : ℕ → ℝ := fun j => 4 / (((j : ℝ) + 2) * ((j : ℝ) + 3))
  have hterm_le : ∀ j : ℕ, (2 / ((j + 3 : ℕ) : ℝ)) ^ (n + 1) ≤ g j - g (j + 1) := by
    intro j
    have hj3_pos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
    have hle1 : 2 / ((j + 3 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hj3_pos]
      have : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 j
      linarith
    have hpow3 : (2 / ((j + 3 : ℕ) : ℝ)) ^ (n + 1) ≤ (2 / ((j + 3 : ℕ) : ℝ)) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) hle1 (by omega)
    refine hpow3.trans ?_
    dsimp only [g]
    have hcast : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    have hc1 : (((j + 1 : ℕ) : ℝ) + 2) = (j : ℝ) + 3 := by push_cast; ring
    have hc2 : (((j + 1 : ℕ) : ℝ) + 3) = (j : ℝ) + 4 := by push_cast; ring
    rw [hcast, hc1, hc2]
    have hd1 : (0 : ℝ) < ((j : ℝ) + 2) * ((j : ℝ) + 3) := by positivity
    have hd2 : (0 : ℝ) < ((j : ℝ) + 3) * ((j : ℝ) + 4) := by positivity
    have htel : 4 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) -
        4 / (((j : ℝ) + 3) * ((j : ℝ) + 4)) =
        8 / (((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4)) := by
      field_simp [hd1.ne', hd2.ne']
      ring
    rw [htel, div_pow]
    have hnum8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [hnum8]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hg_nonneg : ∀ j : ℕ, 0 ≤ g j - g (j + 1) := fun j =>
    (by positivity : 0 ≤ (2 / ((j + 3 : ℕ) : ℝ)) ^ (n + 1)).trans (hterm_le j)
  have htel_sum : Summable (fun j : ℕ => g j - g (j + 1)) :=
    summable_of_sum_range_le hg_nonneg (fun N => by
      rw [Finset.sum_range_sub' g N]
      exact sub_le_self (g 0) (by dsimp [g]; positivity))
  have hsub_sum : Summable (fun j : ℕ => (2 / ((j + 3 : ℕ) : ℝ)) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le htel_sum
  have hfull_sum : Summable (fun m : ℕ => (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1)) := by
    rw [← summable_nat_add_iff 1]
    exact hsub_sum
  refine ⟨hfull_sum, ?_⟩
  rw [hfull_sum.tsum_eq_zero_add]
  have h0 : (2 / ((0 + 2 : ℕ) : ℝ)) ^ (n + 1) = 1 := by norm_num
  rw [h0]
  have htail_bd : (∑' m : ℕ, (2 / ((m + 1 + 2 : ℕ) : ℝ)) ^ (n + 1)) ≤ 2 / 3 := by
    refine le_of_tendsto' hsub_sum.hasSum.tendsto_sum_nat (fun N => ?_)
    calc
      (∑ j ∈ Finset.range N, (2 / ((j + 3 : ℕ) : ℝ)) ^ (n + 1))
        ≤ ∑ j ∈ Finset.range N, (g j - g (j + 1)) := Finset.sum_le_sum fun j _ => hterm_le j
      _ = g 0 - g N := Finset.sum_range_sub' g N
      _ ≤ g 0 := sub_le_self (g 0) (by dsimp [g]; positivity)
      _ = 2 / 3 := by dsimp [g]; norm_num
  linarith only [htail_bd]

theorem prove_H1 : OMA.R_mse_5133875_R1.H1 := by
  dsimp only [OMA.R_mse_5133875_R1.H1]
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let L : ℝ := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n + 1) /
    (1 + 4 * Real.pi ^ 2) ^ (n + 1)
  change |Q n / L - P n| ≤ 2 * (7 / 2 : ℝ) ^ (n + 1)
  let mode : ℤ → ℂ := fun j =>
    (n.factorial : ℂ) / (1 + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) ^ (n + 1)
  have hsum_mode : Summable mode := summable_fourier_modes hn
  have hFf : ∀ j : ℤ, 𝓕 (profile n) (j : ℝ) = mode j := fun j => fourier_profile_eq hn0 j
  have hsum_Ff : Summable (fun j : ℤ => 𝓕 (profile n) (j : ℝ)) := by
    simp_rw [hFf]; exact hsum_mode
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_profile n) one_lt_two (profile_isBigO_cocompact hn0) hsum_Ff 0
  have hfour0 : ∀ j : ℤ, fourier j ((0 : ℝ) : UnitAddCircle) = 1 := fun j => by
    rw [fourier_coe_apply]; simp
  simp only [zero_add, hFf, hfour0, mul_one] at hpoisson
  -- Evaluate LHS of Poisson summation at 0
  let S_Q : ℝ := Q n / (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ)
  have hpos_sum : HasSum (fun m : ℕ => profile n (((m : ℤ) + 1 : ℤ) : ℝ)) (S_Q : ℂ) := by
    have hfun_pos : (fun m : ℕ => profile n (((m : ℤ) + 1 : ℤ) : ℝ)) =
        fun m : ℕ => Complex.ofRealCLM (((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-(m + 1 : ℝ))) := by
      ext m
      have hm_eq : (((m : ℤ) + 1 : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hm_eq, profile_of_nonneg n (by positivity)]
      simp [Complex.ofRealCLM]
    rw [hfun_pos]
    exact Complex.ofRealCLM.hasSum (Q_div_hasSum n)
  have hneg_sum : HasSum (fun m : ℕ => profile n ((-((m : ℤ) + 1) : ℤ) : ℝ)) (0 : ℂ) := by
    have hfun_neg : (fun m : ℕ => profile n ((-((m : ℤ) + 1) : ℤ) : ℝ)) = fun _ => 0 := by
      ext m
      apply profile_of_nonpos hn0
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      linarith
    rw [hfun_neg]
    exact hasSum_zero
  have hzero_val : profile n 0 = 0 :=
    profile_of_nonpos hn0 le_rfl
  have hLHS_eq : (∑' k : ℤ, profile n (k : ℝ)) = (S_Q : ℂ) := by
    have h := HasSum.of_add_one_of_neg_add_one (f := fun k : ℤ => profile n (k : ℝ))
      hpos_sum hneg_sum
    simpa [hzero_val] using h.tsum_eq
  -- Split RHS into mode 0, modes ±1, and tail |j| ≥ 2
  let pair : ℕ → ℂ := fun m => mode (m : ℤ) + mode (-(m : ℤ))
  have hsum_pair : Summable pair := hsum_mode.nat_add_neg
  have hpair_tsum : (∑' m : ℕ, pair m) = (∑' j : ℤ, mode j) + mode 0 :=
    tsum_nat_add_neg hsum_mode
  have hpeel2 : (∑ i ∈ Finset.range 2, pair i) + (∑' m : ℕ, pair (m + 2)) = ∑' m : ℕ, pair m :=
    hsum_pair.sum_add_tsum_nat_add 2
  have hrange2 : (∑ i ∈ Finset.range 2, pair i) = (mode 0 + mode 0) + (mode 1 + mode (-1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [pair]
  have hRHS_split : (S_Q : ℂ) = mode 0 + (mode 1 + mode (-1)) + ∑' m : ℕ, pair (m + 2) := by
    have h1 : (mode 0 + mode 0) + (mode 1 + mode (-1)) + ∑' m : ℕ, pair (m + 2) =
        (S_Q : ℂ) + mode 0 := by
      rw [← hrange2, hpeel2, hpair_tsum, ← hpoisson, hLHS_eq]
    calc
      (S_Q : ℂ) = ((S_Q : ℂ) + mode 0) - mode 0 := by ring
      _ = ((mode 0 + mode 0) + (mode 1 + mode (-1)) + ∑' m : ℕ, pair (m + 2)) - mode 0 := by
          rw [← h1]
      _ = mode 0 + (mode 1 + mode (-1)) + ∑' m : ℕ, pair (m + 2) := by ring
  have hmode0_re : (mode 0).re = (n.factorial : ℝ) := by
    dsimp only [mode]
    simp
  have hmode1_re : (mode 1 + mode (-1)).re =
      2 * (n.factorial : ℝ) * P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by
    dsimp only [mode]
    simpa using mode_one_pair_re n
  have hre_eq : S_Q = (n.factorial : ℝ) +
      2 * (n.factorial : ℝ) * P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1) +
      (∑' m : ℕ, pair (m + 2)).re := by
    have h := congrArg Complex.re hRHS_split
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, hmode0_re, hmode1_re] at h
    exact h
  have htail_re : Q n / (Real.exp 1 - 1) ^ (n + 1) -
      2 * (n.factorial : ℝ) * P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1) =
      (∑' m : ℕ, pair (m + 2)).re := by
    dsimp only [S_Q] at hre_eq
    linarith
  -- Express Q n / L - P n in terms of the tail sum
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hden_pos : (0 : ℝ) < (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by positivity
  let K : ℝ := (1 + 4 * Real.pi ^ 2) ^ (n + 1) / (2 * (n.factorial : ℝ))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hdiff_eq : Q n / L - P n = K * (∑' m : ℕ, pair (m + 2)).re := by
    rw [← htail_re]
    dsimp only [L, K]
    have hne_e : (Real.exp 1 - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ he1_pos.ne'
    field_simp [hne_e, hnf_pos.ne', hden_pos.ne']
  rw [hdiff_eq, abs_mul, abs_of_pos hK_pos]
  -- Bound each tail pair norm
  have hK_pair_le : ∀ m : ℕ,
      K * ‖pair (m + 2)‖ ≤
        (7 / 2 : ℝ) ^ (n + 1) * (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1) := by
    intro m
    let w : ℝ := ((m + 2 : ℕ) : ℝ)
    let D : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2 * w ^ 2)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hnorm_pos : ‖mode ((m + 2 : ℕ) : ℤ)‖ = (n.factorial : ℝ) / D ^ (n + 1) := by
      dsimp only [mode, D, w]
      rw [norm_div, norm_pow, Complex.norm_natCast, Int.cast_natCast,
        ← Complex.ofReal_natCast, norm_one_add_two_pi_I_mul]
    have hnorm_neg : ‖mode (-((m + 2 : ℕ) : ℤ))‖ = (n.factorial : ℝ) / D ^ (n + 1) := by
      dsimp only [mode, D, w]
      rw [norm_div, norm_pow, Complex.norm_natCast, Int.cast_neg, Int.cast_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg, norm_one_add_two_pi_I_mul, neg_sq]
    have hpair_bd : ‖pair (m + 2)‖ ≤ 2 * (n.factorial : ℝ) / D ^ (n + 1) := by
      calc
        ‖pair (m + 2)‖ ≤ ‖mode ((m + 2 : ℕ) : ℤ)‖ + ‖mode (-((m + 2 : ℕ) : ℤ))‖ :=
          norm_add_le _ _
        _ = (n.factorial : ℝ) / D ^ (n + 1) + (n.factorial : ℝ) / D ^ (n + 1) := by
          rw [hnorm_pos, hnorm_neg]
        _ = 2 * (n.factorial : ℝ) / D ^ (n + 1) := by ring
    calc
      K * ‖pair (m + 2)‖
        ≤ K * (2 * (n.factorial : ℝ) / D ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hpair_bd hK_pos.le
      _ = ((1 + 4 * Real.pi ^ 2) / D) ^ (n + 1) := by
          dsimp only [K]
          rw [div_pow]
          field_simp [hnf_pos.ne', (pow_pos hD_pos (n + 1)).ne']
      _ ≤ ((7 / 2 : ℝ) * (2 / w)) ^ (n + 1) := by
          exact pow_le_pow_left₀ (by positivity)
            (tail_ratio_le_seven_div (m + 2) (by omega)) (n + 1)
      _ = (7 / 2 : ℝ) ^ (n + 1) * (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1) := by
          rw [mul_pow]
  obtain ⟨h2_sum, h2_le⟩ := two_div_pow_summable_and_le_two hn
  have hmaj_sum : Summable (fun m : ℕ =>
      (7 / 2 : ℝ) ^ (n + 1) * (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1)) :=
    h2_sum.mul_left ((7 / 2 : ℝ) ^ (n + 1))
  have hnorm_sum : Summable (fun m : ℕ => ‖pair (m + 2)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hmaj_sum.mul_left K⁻¹)
    calc
      ‖pair (m + 2)‖ = K⁻¹ * (K * ‖pair (m + 2)‖) := by field_simp [hK_pos.ne']
      _ ≤ K⁻¹ * ((7 / 2 : ℝ) ^ (n + 1) * (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (hK_pair_le m) (inv_nonneg.mpr hK_pos.le)
  calc
    K * |(∑' m : ℕ, pair (m + 2)).re|
      ≤ K * ‖∑' m : ℕ, pair (m + 2)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hK_pos.le
    _ ≤ K * (∑' m : ℕ, ‖pair (m + 2)‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) hK_pos.le
    _ = ∑' m : ℕ, K * ‖pair (m + 2)‖ := (tsum_mul_left).symm
    _ ≤ ∑' m : ℕ, (7 / 2 : ℝ) ^ (n + 1) * (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1) :=
        (hnorm_sum.mul_left K).tsum_le_tsum hK_pair_le hmaj_sum
    _ = (7 / 2 : ℝ) ^ (n + 1) * ∑' m : ℕ, (2 / ((m + 2 : ℕ) : ℝ)) ^ (n + 1) :=
        tsum_mul_left
    _ ≤ (7 / 2 : ℝ) ^ (n + 1) * 2 :=
        mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = 2 * (7 / 2 : ℝ) ^ (n + 1) := by ring


end Mse5133875H1

theorem OMA.solution : OMA.R_mse_5133875_R1.H1 :=
  Mse5133875H1.prove_H1
