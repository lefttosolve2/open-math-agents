import OMAReductions.R_mo_168099_R1

namespace OMA.CubeBinomial

open Finset

/- The ratio between successive levels of the upper tail is at most
   (n - d)/(d + 1). Summing after clearing denominators keeps everything in ℕ. -/
private theorem tail_bound (d n : ℕ) (hdn : d ≤ n) (hr : n - d ≤ d + 1) :
    (d + 1 - (n - d)) * (∑ i ∈ Icc d n, n.choose i) ≤ (d + 1) * n.choose d := by
  have shifted :
      (d + 1) * (∑ i ∈ Ico d n, n.choose (i + 1)) ≤
        (n - d) * (∑ i ∈ Icc d n, n.choose i) := by
    calc
      _ ≤ (n - d) * (∑ i ∈ Ico d n, n.choose i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hdi := (Finset.mem_Ico.mp hi).1
        calc
          _ ≤ (i + 1) * n.choose (i + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (n - i) * n.choose i := by
            rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum_of_subset
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le⟩
  have split_tail :
      (∑ i ∈ Icc d n, n.choose i) = n.choose d + ∑ i ∈ Ico d n, n.choose (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot
      (show d < n + 1 by omega), Finset.sum_Ico_add' n.choose d n 1]
  let T := ∑ i ∈ Icc d n, n.choose i
  refine Nat.le_of_add_le_add_right (show _ + (n - d) * T ≤ _ + (n - d) * T from ?_)
  calc
    _ = (d + 1) * T := by rw [← add_mul, Nat.sub_add_cancel hr]
    _ = (d + 1) * n.choose d + (d + 1) * (∑ i ∈ Ico d n, n.choose (i + 1)) := by
      rw [← mul_add, ← split_tail]
    _ ≤ _ := Nat.add_le_add_left shifted _

/- Below the cutoff, the gain from adding a coordinate pays for twice
   the entire upper tail. Here q is the number of omitted coordinates. -/
private theorem tail_twice (d n : ℕ) (hd : 6 ≤ d) (hdn : d ≤ n)
    (hsmall : 5 * (n + 1) ≤ 7 * d + 4) :
    2 * (∑ i ∈ Icc d n, n.choose i) ≤ (n + 1).choose d := by
  let q := n + 1 - d
  let K := d + 1 - (n - d)
  have hq : 5 * q ≤ 2 * d + 4 := by dsimp [q]; omega
  have hquad : q * q + 2 * d * q ≤ d * d + 2 * d := by
    by_cases h : 8 ≤ d
    · have hp := Nat.mul_le_mul hq (show 5 * q + 10 * d ≤ 12 * d + 4 by omega)
      nlinarith only [hp, Nat.mul_le_mul_right (d + 2) h]
    · have h3 : q ≤ 3 := by omega
      have hp := Nat.mul_le_mul h3 (show q + 2 * d ≤ 3 + 2 * d by omega)
      nlinarith only [hp, hd, Nat.mul_le_mul_right d hd]
  have hK : K + q = d + 2 := by dsimp [K, q]; omega
  have hmult : 2 * q * (d + 1) ≤ K * (n + 1) := by
    have hprod : (K + q) * (d + q) = (d + 2) * (d + q) := by rw [hK]
    rw [show n + 1 = d + q by dsimp [q]; omega]
    nlinarith only [hprod, hquad]
  have hk : 0 < K := by dsimp [K]; omega
  have hpos : 0 < q := by dsimp [q]; omega
  have ht := tail_bound d n hdn (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hk hpos)
  calc
    _ = 2 * q * (K * (∑ i ∈ Icc d n, n.choose i)) := by ring
    _ ≤ 2 * q * ((d + 1) * n.choose d) := Nat.mul_le_mul_left _ ht
    _ = 2 * q * (d + 1) * n.choose d := by ring
    _ ≤ K * (n + 1) * n.choose d := Nat.mul_le_mul_right _ hmult
    _ = K * (n.choose d * (n + 1)) := by ring
    _ = K * q * (n + 1).choose d := by
      rw [Nat.choose_mul_succ_eq]
      dsimp [q]
      ring

private theorem diagonal (m k a b : ℕ) (h : a * (k + 1) ≤ b * (m + 1)) :
    a * m.choose k ≤ b * (m + 1).choose (k + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < k + 1 by omega)
  calc
    _ = a * (k + 1) * m.choose k := by ring
    _ ≤ b * (m + 1) * m.choose k := Nat.mul_le_mul_right _ h
    _ = _ := by rw [mul_assoc, Nat.add_one_mul_choose_eq, mul_assoc]

private theorem horizontal (m k a b : ℕ) (hk : k ≤ m)
    (h : a * (m + 1 - k) ≤ b * (m + 1)) :
    a * m.choose k ≤ b * (m + 1).choose k := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < m + 1 - k by omega)
  calc
    _ = a * (m + 1 - k) * m.choose k := by ring
    _ ≤ b * (m + 1) * m.choose k := Nat.mul_le_mul_right _ h
    _ = b * (m.choose k * (m + 1)) := by ring
    _ = _ := by rw [Nat.choose_mul_succ_eq, mul_assoc]

/- Near the cutoff, three diagonal moves and one horizontal move gain
   a factor of at least eight. The two products of lower bounds are
   (7/5)^3 · 3 and (3/2)^2 · (7/5) · (13/5). -/
private theorem four_steps (k m : ℕ) (hk : 6 ≤ k)
    (hl : 7 * k + 6 ≤ 5 * m) (hu : 5 * m ≤ 7 * k + 10) :
    8 * m.choose k ≤ (m + 4).choose (k + 3) := by
  have h3 : 7 * (m + 2).choose (k + 2) ≤ 5 * (m + 3).choose (k + 3) :=
    diagonal (m + 2) (k + 2) 7 5 (by omega)
  by_cases h : 2 * (m + 4 - (k + 3)) ≤ k + 3
  · have h1 := diagonal m k 7 5 (by omega)
    have h2 : 7 * (m + 1).choose (k + 1) ≤ 5 * (m + 2).choose (k + 2) :=
      diagonal (m + 1) (k + 1) 7 5 (by omega)
    have h4 : 3 * (m + 3).choose (k + 3) ≤ 1 * (m + 4).choose (k + 3) :=
      horizontal (m + 3) (k + 3) 3 1 (by omega) (by omega)
    omega
  · have h1 := diagonal m k 3 2 (by omega)
    have h2 : 3 * (m + 1).choose (k + 1) ≤ 2 * (m + 2).choose (k + 2) :=
      diagonal (m + 1) (k + 1) 3 2 (by omega)
    have h4 : 13 * (m + 3).choose (k + 3) ≤ 5 * (m + 4).choose (k + 3) :=
      horizontal (m + 3) (k + 3) 13 5 (by omega) (by omega)
    omega

private theorem large_rank (d : ℕ) :
    ∀ m : ℕ, 6 ≤ d → 7 * d + 5 ≤ 5 * m → 2 ^ (d + 1) ≤ m.choose d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd hm
    by_cases h : d ≤ 8
    · interval_cases d
      · exact (show 2 ^ (6 + 1) ≤ (10 : ℕ).choose 6 by decide).trans
          (Nat.choose_le_choose _ (by omega))
      · exact (show 2 ^ (7 + 1) ≤ (11 : ℕ).choose 7 by decide).trans
          (Nat.choose_le_choose _ (by omega))
      · exact (show 2 ^ (8 + 1) ≤ (13 : ℕ).choose 8 by decide).trans
          (Nat.choose_le_choose _ (by omega))
    let k := d - 3
    let t := (7 * d + 9) / 5 - 4
    have hk : 6 ≤ k := by dsimp [k]; omega
    have hl : 7 * k + 6 ≤ 5 * t := by dsimp [k, t]; omega
    have hu : 5 * t ≤ 7 * k + 10 := by dsimp [k, t]; omega
    have prev := ih k (by dsimp [k]; omega) t hk (by omega)
    have he : d = k + 3 := by dsimp [k]; omega
    have ht : t + 4 ≤ m := by dsimp [t]; omega
    calc
      _ = 8 * 2 ^ (k + 1) := by
        rw [show d + 1 = 3 + (k + 1) by omega, pow_add]
        rfl
      _ ≤ 8 * t.choose k := Nat.mul_le_mul_left _ prev
      _ ≤ (t + 4).choose (k + 3) := four_steps k t hk hl hu
      _ ≤ m.choose d := by rw [← he]; exact Nat.choose_le_choose _ ht

/-- One more coordinate gives at least twice as many rank-d sets as
    the required number of leaves, for every depth at least three. -/
theorem rank_capacity : ∀ d n : ℕ, 3 ≤ d →
    2 ^ d ≤ ∑ i ∈ Finset.Icc d n, n.choose i → 2 ^ (d + 1) ≤ (n + 1).choose d := by
  intro d n hd leaves
  have hdn : d ≤ n := by
    by_contra! h
    rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty] at leaves
    exact (Nat.not_le_of_lt (by positivity : 0 < 2 ^ d)) leaves
  by_cases h : d ≤ 5
  · interval_cases d
    · by_cases hn : 5 ≤ n
      · exact (show 2 ^ (3 + 1) ≤ (6 : ℕ).choose 3 by decide).trans
          (Nat.choose_le_choose _ (by omega))
      · have : n ≤ 4 := by omega
        interval_cases n <;> revert leaves <;> decide
    · by_cases hn : 6 ≤ n
      · exact (show 2 ^ (4 + 1) ≤ (7 : ℕ).choose 4 by decide).trans
          (Nat.choose_le_choose _ (by omega))
      · have : n ≤ 5 := by omega
        interval_cases n <;> revert leaves <;> decide
    · by_cases hn : 8 ≤ n
      · exact (show 2 ^ (5 + 1) ≤ (9 : ℕ).choose 5 by decide).trans
          (Nat.choose_le_choose _ (by omega))
      · have : n ≤ 7 := by omega
        interval_cases n <;> revert leaves <;> decide
  by_cases hs : 5 * (n + 1) ≤ 7 * d + 4
  · rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 leaves).trans (tail_twice d n (by omega) hdn hs)
  · exact large_rank d (n + 1) (by omega) (by omega)

end OMA.CubeBinomial

theorem OMA.solution : OMA.R_mo_168099_R1.H1 :=
  OMA.CubeBinomial.rank_capacity
