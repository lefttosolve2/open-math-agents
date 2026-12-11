import OMAStatements.S_oeis_a176042

namespace OMA.S_oeis_a176042
namespace H

def base : List Nat := (List.range 137).map (fun s => if s = 0 then 1 else 0)

def sm (r : List Nat) (hi s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sm r hi s k + r.getD (s - k*hi) 0

def row : Nat → List Nat
  | 0 => base
  | hi+1 => if hi + 1 < 3 then base else
      (List.range 137).map (fun s => sm (row hi) (hi+1) s (s/(hi+1)+1))

def a' (n : Nat) : Nat :=
  if n % 2 = 1 then (row n).getD (n * (n - 1) / 2) 0 else (row n).getD (n * (n - 2) / 2) 0

lemma sm_eq (r : List Nat) (hi s k : Nat) :
    sm r hi s k = ∑ j ∈ Finset.range k, r.getD (s - j*hi) 0 := by
  induction k with
  | zero => simp [sm]
  | succ k ih => simp [sm, Finset.sum_range_succ, ih]

lemma cnt_sum (hi : Nat) (h : 3 ≤ hi) : ∀ s,
    cnt hi s = ∑ k ∈ Finset.range (s/hi+1), cnt (hi-1) (s - k*hi) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < hi
    · rw [Nat.div_eq_of_lt hs]
      simp only [zero_add, Finset.sum_range_one, zero_mul, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos s with rfl | s0
      · rw [cnt.eq_1, cnt.eq_1]; simp
      · rw [cnt.eq_1 hi s, if_neg (by omega), if_neg (by omega), if_pos hs]
    · rw [cnt.eq_1 hi s, if_neg (by omega), if_neg (by omega), if_neg hs, ih (s-hi) (by omega)]
      have : s/hi = (s-hi)/hi + 1 := Nat.div_eq_sub_div (by omega) (by omega)
      rw [this, Finset.sum_range_succ' _ ((s-hi)/hi+1)]
      simp only [zero_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [add_mul, one_mul]; omega

lemma base_get (s : Nat) (hs : s ≤ 136) : base.getD s 0 = if s = 0 then 1 else 0 := by
  simp [base, List.getD_eq_getElem?_getD, List.getElem?_range (show s < 137 by omega)]

lemma key : ∀ hi s, s ≤ 136 → (row hi).getD s 0 = cnt hi s := by
  intro hi
  induction hi with
  | zero =>
    intro s hs
    rw [row, base_get s hs, cnt.eq_1]; simp
  | succ hi ih =>
    intro s hs
    by_cases h : hi + 1 < 3
    · rw [row, if_pos h, base_get s hs, cnt.eq_1]
      by_cases s0 : s = 0 <;> simp [s0, h]
    · rw [row, if_neg h, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show s < 137 by omega)]
      simp only [Option.map_some, Option.getD_some, sm_eq]
      rw [cnt_sum (hi+1) (by omega)]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih _ (by omega)]
      simp

lemma a_eq (n : Nat) (hn : n ≤ 17) : a n = a' n := by
  unfold a a'
  split_ifs
  · rw [key]
    have : n * (n - 1) ≤ 17 * 16 := Nat.mul_le_mul hn (by omega)
    omega
  · rw [key]
    have : n * (n - 2) ≤ 17 * 16 := Nat.mul_le_mul hn (by omega)
    omega

end H
end OMA.S_oeis_a176042

theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  simp only [OMA.S_oeis_a176042.H.a_eq _ (by norm_num : (3:Nat) ≤ 17),
    OMA.S_oeis_a176042.H.a_eq 4 (by norm_num), OMA.S_oeis_a176042.H.a_eq 5 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 6 (by norm_num), OMA.S_oeis_a176042.H.a_eq 7 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 8 (by norm_num), OMA.S_oeis_a176042.H.a_eq 9 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 10 (by norm_num), OMA.S_oeis_a176042.H.a_eq 11 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 12 (by norm_num), OMA.S_oeis_a176042.H.a_eq 13 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 14 (by norm_num), OMA.S_oeis_a176042.H.a_eq 15 (by norm_num),
    OMA.S_oeis_a176042.H.a_eq 16 (by norm_num), OMA.S_oeis_a176042.H.a_eq 17 (by norm_num)]
  decide +kernel
