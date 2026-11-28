import OMAStatements.S_oeis_a284488
import Mathlib

namespace OMA.A284488

open OMA.S_oeis_a284488 Filter Topology

lemma expand_zero (k : ℕ) : block (k + 1) false =
    block k false ++ (block k false ++ (block k true ++ (block k true ++ []))) := rfl

lemma expand_one (k : ℕ) : block (k + 1) true =
    block k true ++ (block k true ++ (block k false ++ (block k false ++
    (block k true ++ (block k true ++ (block k false ++ (block k false ++
    (block k true ++ (block k true ++ []))))))))) := rfl

lemma nested (k : ℕ) : (block k false).IsPrefix (block (k + 1) false) := by
  rw [expand_zero]
  exact ⟨_, rfl⟩

lemma block_split (k m : ℕ) (b : Bool) :
    block (m + k) b = (block m b).flatMap (block k) := by
  induction m generalizing b with
  | zero => simp [block]
  | succ m ih =>
    simp only [Nat.succ_add, block, List.flatMap_assoc]
    congr 1
    funext x
    exact ih x

lemma sizes (k : ℕ) (b : Bool) :
    4 ^ k ≤ (block k b).length ∧ (block k b).length ≤ 10 ^ k := by
  induction k generalizing b with
  | zero => cases b <;> simp [block]
  | succ k ih =>
    have hz := ih false
    have ho := ih true
    cases b <;> simp only [expand_zero, expand_one, List.length_append, List.length_nil, pow_succ] <;> omega

lemma enough_zeros (k : ℕ) (b : Bool) : k ≤ (block k b).count false := by
  induction k generalizing b with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases k with
    | zero => cases b <;> decide
    | succ j =>
      have hz := ih false
      have ho := ih true
      cases b with
      | false => rw [expand_zero]; simp only [List.count_append, List.count_nil]; omega
      | true => rw [expand_one]; simp only [List.count_append, List.count_nil]; omega

lemma end_spec (w : List Bool) (n : ℕ) (h : n ≤ w.count false) :
    n ≤ endOfZero n w ∧ endOfZero n w ≤ w.length ∧
    (w.take (endOfZero n w)).count false = n := by
  induction w generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using h
    simp [hn, endOfZero]
  | cons b xs ih =>
    cases n with
    | zero => simp [endOfZero]
    | succ n =>
      cases b with
      | false =>
        have h' : n ≤ xs.count false := by simpa [List.count_cons] using h
        obtain ⟨h1,h2,h3⟩ := ih n h'
        simp [endOfZero, h1, h2, h3]
      | true =>
        have h' : n + 1 ≤ xs.count false := by simpa [List.count_cons] using h
        obtain ⟨h1,h2,h3⟩ := ih (n + 1) h'
        simp [endOfZero, h2, h3]
        omega

lemma first_eight :
    (List.range 8).map (fun i => a (i + 1)) = [1,2,5,6,11,12,15,16] := by
  decide

lemma block_bound (b : Bool) : 2 * (block 1 b).count false ≤ (block 1 b).length := by
  cases b <;> decide

lemma block_len (b : Bool) : (block 1 b).length ≤ 10 := by
  cases b <;> decide

lemma prefix_bound (w : List Bool) (n : ℕ) :
    2 * ((w.flatMap (block 1)).take n).count false ≤ ((w.flatMap (block 1)).take n).length + 10 := by
  induction w generalizing n with
  | nil => simp
  | cons b xs ih =>
    rw [List.flatMap_cons]
    by_cases hs : n ≤ (block 1 b).length
    · rw [List.take_append_of_le_length hs]
      have hlen : ((block 1 b).take n).length ≤ (block 1 b).length := by simp [List.length_take]
      have hb := block_len b
      have hc : ((block 1 b).take n).count false ≤ ((block 1 b).take n).length := List.count_le_length
      omega
    · have hl : (block 1 b).length ≤ n := by omega
      rw [List.take_append, List.take_of_length_le hl]
      simp only [List.count_append, List.length_append]
      have hb := block_bound b
      have hr := ih (n - (block 1 b).length)
      omega

lemma estimate (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ a n + 10 := by
  obtain ⟨_, hlen, hcount⟩ := end_spec (block n false) n (enough_zeros n false)
  change a n ≤ (block n false).length at hlen
  change ((block n false).take (a n)).count false = n at hcount
  have ht := prefix_bound (block (n - 1) false) (a n)
  rw [← block_split, Nat.sub_add_cancel hn] at ht
  simpa only [hcount, List.length_take, Nat.min_eq_left hlen] using ht

end OMA.A284488

open OMA.S_oeis_a284488 OMA.A284488 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284488.main) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1/30 : ℝ) (by norm_num)
  let n := max N 100
  have hn : 100 ≤ n := le_max_right N 100
  have hnr : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hclose := hN n (le_max_left N 100)
  rw [Real.dist_eq] at hclose
  have hr := (abs_lt.mp hclose).2
  have hlen : 2 * (n : ℝ) ≤ a n + 10 := by exact_mod_cast estimate n (by omega)
  have hratio : 19/10 ≤ (a n : ℝ) / n := (le_div_iff₀ hpos).mpr (by linarith)
  have hs : Real.sqrt 13 < 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg (13 : ℝ)]
  linarith
