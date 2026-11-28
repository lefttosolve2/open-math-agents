import OMAStatements.S_oeis_a369425
import Mathlib

namespace LTS_A369425

open Finset PowerSeries OMA.S_oeis_a369425

noncomputable def P : PowerSeries ℤ := (1 + X) * invOneSub

noncomputable def series (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => 2 * A142978 n k

theorem coeff_shift (n : ℕ) (s : PowerSeries ℤ) :
    coeff n (X * s) = if 1 ≤ n then coeff (n-1) s else 0 := by
  simpa using coeff_X_pow_mul' s 1 n

theorem inv_identity : (1 - X) * invOneSub = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, coeff_shift, coeff_one]
  cases n <;> simp [invOneSub]

theorem choose_row (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (n+2), (Nat.choose (n+1) i : ℤ) * f i) =
      ∑ i ∈ range (n+1), (Nat.choose n i : ℤ) * (f i + f (i+1)) := by
  rw [sum_range_succ' (n := n+1)]
  have h : (∑ i ∈ range (n+1), (Nat.choose (n+1) (i+1) : ℤ) * f (i+1)) =
      (∑ i ∈ range (n+1), (Nat.choose n i : ℤ) * f (i+1)) +
        ∑ i ∈ range (n+1), (Nat.choose n (i+1) : ℤ) * f (i+1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ', Nat.cast_add]
    ring
  have hlast : (∑ i ∈ range (n+1), (Nat.choose n (i+1) : ℤ) * f (i+1)) + f 0 =
      ∑ i ∈ range (n+1), (Nat.choose n i : ℤ) * f i := by
    rw [sum_range_succ, sum_range_succ' (n := n), Nat.choose_succ_self, Nat.choose_zero_right]
    simp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, h, mul_add, sum_add_distrib]
  rw [add_assoc, hlast, add_comm]

theorem pick_diff (n k : ℕ) :
    A142978 (n+1) (k+1) = A142978 (n+1) k +
      ∑ i ∈ range (n+1), (Nat.choose n i : ℤ) * Nat.choose (k+i) n := by
  unfold A142978
  simp only [Nat.add_sub_cancel, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show k+1+i = k+i+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem picks_step (n k : ℕ) :
    A142978 (n+2) (k+1) = A142978 (n+2) k + A142978 (n+1) (k+1) + A142978 (n+1) k := by
  rw [pick_diff (n+1) k, choose_row]
  have h :
      (∑ i ∈ range (n+1), (Nat.choose n i : ℤ) *
        ((Nat.choose (k+i) (n+1) : ℤ) + Nat.choose (k+(i+1)) (n+1))) =
      A142978 (n+1) (k+1) + A142978 (n+1) k := by
    unfold A142978
    simp only [Nat.add_sub_cancel]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show k+(i+1) = k+1+i by omega]
    ring
  rw [h]
  exact (add_assoc _ _ _).symm

theorem series_step (k : ℕ) :
    series (k+1) * (1-X) = series k * (1+X) + 2*X := by
  rw [mul_comm (series (k+1)), mul_comm (series k), sub_mul, add_mul, one_mul, one_mul, two_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_shift, series, coeff_mk, coeff_X]
  rcases n with _ | _ | n
  · norm_num [A142978]
  · norm_num [A142978, Nat.choose_one_right] <;> ring
  · have h := picks_step n k
    simp
    linarith

theorem series_base : series 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [series, coeff_mk, map_zero, A142978, zero_add]
  have h : (∑ i ∈ range n, (Nat.choose (n-1) i : ℤ) * Nat.choose i n) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [h, mul_zero]

theorem p_mul : P * (1-X) = 1+X := by
  unfold P
  calc
    _ = (1+X) * ((1-X)*invOneSub) := by ring
    _ = _ := by rw [inv_identity, mul_one]

theorem series_identity (k : ℕ) : series k + 1 = P^k := by
  induction k with
  | zero => simp [series_base]
  | succ k ih =>
      have hn : (1 - X : PowerSeries ℤ) ≠ 0 := by
        intro h
        have h' := congrArg (constantCoeff (R := ℤ)) h
        simp at h'
      apply mul_right_cancel₀ hn
      calc
        _ = series (k+1)*(1-X) + (1-X) := by ring
        _ = (series k+1)*(1+X) := by rw [series_step]; ring
        _ = _ := by rw [ih, pow_succ, mul_assoc, p_mul]

theorem p_sub_one : P - 1 = 2*X*invOneSub := by
  unfold P
  have h := inv_identity
  linear_combination h

theorem telescoping (k : ℕ) : P^k - 1 = ∑ i ∈ range k, P^i*(P-1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← ih, pow_succ]; ring

theorem nr_coeff (i d : ℕ) :
    coeff (d+1) (P^i*(P-1)) = 2*coeff d (invOneSub*P^i) := by
  rw [p_sub_one, show P^i*(2*X*invOneSub) = X*(invOneSub*P^i)+X*(invOneSub*P^i) by ring]
  simp [coeff_shift, two_mul]

theorem picks_coeff (d k : ℕ) :
    A142978 (d+1) k = ∑ i ∈ range k, coeff d (invOneSub*P^i) := by
  have h := congrArg (coeff (R := ℤ) (d+1)) (series_identity k)
  simp only [map_add, series, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, add_zero] at h
  have h' := congrArg (coeff (R := ℤ) (d+1)) (telescoping k)
  simp only [map_sub, map_sum, coeff_one, Nat.succ_ne_zero, if_false, sub_zero, nr_coeff, ← mul_sum] at h'
  omega

def tri (m : ℕ) : ℕ := m*(m+1)/2

theorem double_tri (m : ℕ) : 2 * tri m = m*(m+1) := by
  have he : (m*(m+1))%2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show m%2=0 ∨ m%2=1 by omega) with h | h
    · simp [h]
    · have h' : (m+1)%2=0 := by omega
      simp [h']
  unfold tri
  omega

theorem le_tri (m : ℕ) : m ≤ tri m := by
  cases m with
  | zero => simp [tri]
  | succ m =>
      have h := double_tri (m+1)
      nlinarith

theorem threshold (m k : ℕ) : m ≤ A003056 k ↔ tri m ≤ k := by
  let s := Nat.sqrt (1+8*k)
  have hs : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have h : (2*m+1)^2 = 8*tri m+1 := by nlinarith [double_tri m]
  change m ≤ (s-1)/2 ↔ tri m ≤ k
  rw [show (m ≤ (s-1)/2) ↔ 2*m+1 ≤ s by omega]
  change (2*m+1 ≤ Nat.sqrt (1+8*k)) ↔ tri m ≤ k
  rw [Nat.le_sqrt', h]
  omega

theorem one_to (n : ℕ) (f : ℕ → ℤ) :
    (∑ m ∈ Icc 1 n, f m) = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_range_succ, ih]

noncomputable def block (i n : ℕ) : ℤ :=
  if tri (i+1) ≤ n then ∑ j ∈ range (n-tri (i+1)+1), coeff j (invOneSub*P^i) else 0

theorem block_sum (i n : ℕ) :
    (∑ k ∈ Icc (tri (i+1)) n, coeff (n-k) (invOneSub*P^i)) = block i n := by
  by_cases h : tri (i+1) ≤ n
  · unfold block
    rw [if_pos h]
    refine sum_bij (fun k _ => n-k) ?_ ?_ ?_ ?_
    · intro k hk
      have hh := mem_Icc.mp hk
      exact mem_range.mpr (by omega)
    · intro a ha b hb hab
      have ha' := (mem_Icc.mp ha).2
      have hb' := (mem_Icc.mp hb).2
      omega
    · intro j hj
      have hj' := mem_range.mp hj
      refine ⟨n-j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rfl
  · simp [block, h, Icc_eq_empty_of_lt (Nat.lt_of_not_ge h)]

theorem b_blocks (n : ℕ) : b n = ∑ i ∈ range n, block i n := by
  unfold b
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ i ∈ range (A003056 k), coeff (n-k) (invOneSub*P^i) := by
      exact sum_congr rfl fun k _ => picks_coeff (n-k) (A003056 k)
    _ = ∑ k ∈ Icc 1 n, ∑ i ∈ range n,
        if tri (i+1) ≤ k then coeff (n-k) (invOneSub*P^i) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      have hq : A003056 k ≤ n :=
        (le_tri _).trans (((threshold _ _).mp le_rfl).trans (mem_Icc.mp hk).2)
      have h : (range n).filter (fun i => tri (i+1) ≤ k) = range (A003056 k) := by
        ext i
        simp only [mem_filter, mem_range, ← threshold (i+1) k]
        omega
      rw [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← block_sum]
      congr 1
      ext k
      simp only [mem_filter, mem_Icc]
      have h := le_tri (i+1)
      omega

theorem block_diff (i n : ℕ) (hn : 1 ≤ n) :
    block i n - block i (n-2) = coeff n (X ^ tri (i+1) * P^(i+1)) := by
  rw [coeff_X_pow_mul']
  have ht0 : 1 ≤ tri (i+1) := (by omega : 1 ≤ i+1).trans (le_tri _)
  by_cases ht : tri (i+1) ≤ n
  · rw [if_pos ht, show P^(i+1) = (1+X)*(invOneSub*P^i) by rw [pow_succ]; unfold P; ring,
      add_mul, one_mul, map_add, coeff_shift]
    unfold block
    rw [if_pos ht]
    by_cases h2 : tri (i+1) ≤ n-2
    · rw [if_pos h2, if_pos (by omega : 1 ≤ n-tri (i+1))]
      rw [show n-tri (i+1)+1 = (n-2-tri (i+1)+1)+1+1 by omega, sum_range_succ,
        sum_range_succ, show n-2-tri (i+1)+1 = n-tri (i+1)-1 by omega,
        show n-2-tri (i+1)+2 = n-tri (i+1) by omega]
      ring
    · rw [if_neg h2, sub_zero]
      have hd : n-tri (i+1) = 0 ∨ n-tri (i+1) = 1 := by omega
      rcases hd with hd | hd
      · simp [hd]
      · simp [hd, sum_range_succ, add_comm]
  · have h2 : ¬ tri (i+1) ≤ n-2 := by omega
    simp [block, ht, h2]

theorem identity (n : ℕ) (hn : 1 ≤ n) : a n = b n - b (n-2) := by
  have hExtend : (∑ i ∈ range (n-2), block i (n-2)) = ∑ i ∈ range n, block i (n-2) := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi => ?_
    have h : ¬ tri (i+1) ≤ n-2 := by
      have hh := le_tri (i+1)
      simp only [mem_range, not_lt] at hi
      omega
    simp [block, h]
  unfold a
  rw [one_to, b_blocks, b_blocks, hExtend, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact (block_diff i n hn).symm

end LTS_A369425

open OMA.S_oeis_a369425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369425.main := by
  exact LTS_A369425.identity
