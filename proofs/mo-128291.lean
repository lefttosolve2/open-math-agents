import OMAStatements.S_mo_128291

open Finset

private lemma sum_alt_choose (k : ℕ) (x : ℚ) :
    ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * x ^ r = (1 - x) ^ k := by
  have h := add_pow (-x) (1 : ℚ) k
  simp only [one_pow, mul_one, neg_add_eq_sub] at h
  rw [h]
  refine sum_congr rfl fun r _ => ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma sum_alt_choose_mul (k : ℕ) (hk : 1 ≤ k) (x : ℚ) :
    ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * (r : ℚ) * x ^ r =
      -(k : ℚ) * x * (1 - x) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  calc
    ∑ t ∈ range (m + 1), (-1 : ℚ) ^ (t + 1) * ((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) * x ^ (t + 1)
      = ∑ t ∈ range (m + 1), (-((m + 1 : ℕ) : ℚ) * x) *
          ((-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t) := by
        refine sum_congr rfl fun t _ => ?_
        have hc : ((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose t : ℚ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m t).symm
        calc
          (-1 : ℚ) ^ (t + 1) * ((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) * x ^ (t + 1)
            = (-1 : ℚ) ^ (t + 1) * (((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ)) * x ^ (t + 1) := by ring
          _ = (-1 : ℚ) ^ (t + 1) * (((m + 1 : ℕ) : ℚ) * (m.choose t : ℚ)) * x ^ (t + 1) := by rw [hc]
          _ = (-((m + 1 : ℕ) : ℚ) * x) * ((-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t) := by
            rw [pow_succ (-1 : ℚ) t, pow_succ x t]
            ring
    _ = -((m + 1 : ℕ) : ℚ) * x * ∑ t ∈ range (m + 1), (-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t := by
      rw [← mul_sum]
    _ = -((m + 1 : ℕ) : ℚ) * x * (1 - x) ^ m := by rw [sum_alt_choose]

private lemma sum_alt_choose_mul_pred (k : ℕ) (hk : 2 ≤ k) (x : ℚ) :
    ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * (r : ℚ) * ((r : ℚ) - 1) * x ^ r =
      (k : ℚ) * ((k : ℚ) - 1) * x ^ 2 * (1 - x) ^ (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel, sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [sum_range_succ']
  simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
  simp only [add_assoc, show (1 + 1 : ℕ) = 2 from rfl]
  calc
    ∑ t ∈ range (m + 1),
        (-1 : ℚ) ^ (t + 2) * ((m + 2).choose (t + 2) : ℚ) * ((t + 2 : ℕ) : ℚ) *
          (((t + 2 : ℕ) : ℚ) - 1) * x ^ (t + 2)
      = ∑ t ∈ range (m + 1), (((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) - 1) * x ^ 2) *
          ((-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t) := by
        refine sum_congr rfl fun t _ => ?_
        have hc1 : ((m + 2).choose (t + 2) : ℚ) * ((t + 2 : ℕ) : ℚ) =
            ((m + 2 : ℕ) : ℚ) * ((m + 1).choose (t + 1) : ℚ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (t + 1)).symm
        have hc2 : ((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) =
            ((m + 1 : ℕ) : ℚ) * (m.choose t : ℚ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m t).symm
        have htm : (((t + 2 : ℕ) : ℚ) - 1) = ((t + 1 : ℕ) : ℚ) := by push_cast; ring
        have hmm : (((m + 2 : ℕ) : ℚ) - 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [htm, hmm]
        calc
          (-1 : ℚ) ^ (t + 2) * ((m + 2).choose (t + 2) : ℚ) * ((t + 2 : ℕ) : ℚ) *
              ((t + 1 : ℕ) : ℚ) * x ^ (t + 2)
            = (-1 : ℚ) ^ (t + 2) * (((m + 2).choose (t + 2) : ℚ) * ((t + 2 : ℕ) : ℚ)) *
                ((t + 1 : ℕ) : ℚ) * x ^ (t + 2) := by ring
          _ = (-1 : ℚ) ^ (t + 2) * ((m + 2 : ℕ) : ℚ) *
                (((m + 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ)) * x ^ (t + 2) := by
              rw [hc1]; ring
          _ = (-1 : ℚ) ^ (t + 2) * ((m + 2 : ℕ) : ℚ) *
                (((m + 1 : ℕ) : ℚ) * (m.choose t : ℚ)) * x ^ (t + 2) := by rw [hc2]
          _ = (((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * x ^ 2) *
                ((-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t) := by
              rw [pow_add (-1 : ℚ) t 2, pow_add x t 2]
              norm_num
              ring
    _ = (((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) - 1) * x ^ 2) *
          ∑ t ∈ range (m + 1), (-1 : ℚ) ^ t * (m.choose t : ℚ) * x ^ t := by
      rw [← mul_sum]
    _ = ((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) - 1) * x ^ 2 * (1 - x) ^ m := by
      rw [sum_alt_choose]

private lemma inner_sum_eval (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) *
        (((n - k + r : ℕ) : ℚ) + (m : ℚ)) * ((n - k + r : ℕ) : ℚ) *
        ((((n - k : ℕ) : ℚ) / (n : ℚ)) ^ r) =
      -((k : ℚ) ^ (k - 1) * ((n - k : ℕ) : ℚ) / (n : ℚ) ^ (k - 1)) := by
  set j : ℚ := ((n - k : ℕ) : ℚ)
  set x : ℚ := j / (n : ℚ)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjn : j + (k : ℚ) = (n : ℚ) := by
    dsimp [j]
    exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ n))
  have h1x : 1 - x = (k : ℚ) / (n : ℚ) := by
    dsimp [x]
    field_simp
    linarith [hjn]
  have hsplit : ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) *
      (((n - k + r : ℕ) : ℚ) + (m : ℚ)) * ((n - k + r : ℕ) : ℚ) * x ^ r =
      j * (j + (m : ℚ)) * ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * x ^ r +
      (2 * j + (m : ℚ) + 1) * ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * (r : ℚ) * x ^ r +
      ∑ r ∈ range (k + 1), (-1 : ℚ) ^ r * (k.choose r : ℚ) * (r : ℚ) * ((r : ℚ) - 1) * x ^ r := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have hnr : ((n - k + r : ℕ) : ℚ) = j + (r : ℚ) := by push_cast; rfl
    rw [hnr]
    ring
  rw [hsplit]
  by_cases hk2 : 2 ≤ k
  · rw [sum_alt_choose, sum_alt_choose_mul k hk, sum_alt_choose_mul_pred k hk2, h1x]
    obtain ⟨t, ht⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    rw [show k - 2 = t by omega]
    have hk1 : k - 1 = t + 1 := by omega
    rw [hk1]
    have hpowk : ((k : ℚ) / (n : ℚ)) ^ k = ((k : ℚ) / (n : ℚ)) ^ 2 * ((k : ℚ) / (n : ℚ)) ^ t := by
      rw [ht, add_comm, pow_add]
    have hpowk1 : ((k : ℚ) / (n : ℚ)) ^ (t + 1) = ((k : ℚ) / (n : ℚ)) * ((k : ℚ) / (n : ℚ)) ^ t := by
      rw [pow_succ']
    rw [hpowk, hpowk1]
    have hrhs_pow : (k : ℚ) ^ (t + 1) * j / (n : ℚ) ^ (t + 1) =
        ((k : ℚ) / (n : ℚ)) * ((k : ℚ) / (n : ℚ)) ^ t * j := by
      rw [pow_succ', pow_succ', div_pow]
      ring
    rw [hrhs_pow]
    have hj_eq : j = (n : ℚ) - (k : ℚ) := by linarith [hjn]
    dsimp [x]
    rw [hj_eq]
    field_simp
    ring
  · have hk1 : k = 1 := by omega
    subst hk1
    simp only [Nat.sub_self, pow_zero, one_mul, sum_range_succ, range_one, sum_singleton,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_one, mul_one, mul_zero,
      sub_self, zero_mul, add_zero]
    dsimp [x]
    have hj_eq : j = (n : ℚ) - 1 := by
      dsimp [j]
      exact_mod_cast (show n - 1 = n - 1 from rfl)
    have hns : (n : ℚ) - 1 = ((n - 1 : ℕ) : ℚ) := by
      have : 1 ≤ n := hn
      rw [Nat.cast_sub this, Nat.cast_one]
    dsimp [j] at *
    rw [← hns]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_128291.main := by
  intro n m hn hm
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℕ → ℕ → ℚ := fun s j =>
    ((s : ℚ) + (m : ℚ)) * (n.choose s : ℚ) *
      ((-1 : ℚ) ^ (s - j) * (s.choose j : ℚ) * ((j : ℚ) / (n : ℚ)) ^ (s + m - 1)) * (s : ℚ) / (n : ℚ)
  have h1 : ∑ s ∈ Icc 1 n, ((s : ℚ) + m) * (n.choose s : ℚ) *
      (∑ i ∈ range (s + 1), (-1 : ℚ) ^ i * (s.choose i : ℚ) * (((s - i : ℕ) : ℚ) / n) ^ (s + m - 1)) *
      (s : ℚ) / n =
      ∑ s ∈ Icc 1 n, ∑ j ∈ Icc 1 s, F s j := by
    refine sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hrefl : ∑ i ∈ range (s + 1), (-1 : ℚ) ^ i * (s.choose i : ℚ) * (((s - i : ℕ) : ℚ) / n) ^ (s + m - 1) =
        ∑ j ∈ range (s + 1), (-1 : ℚ) ^ (s - j) * (s.choose j : ℚ) * ((j : ℚ) / n) ^ (s + m - 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have his : i ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self his, Nat.choose_symm his]
    have hsplit0 : ∑ j ∈ range (s + 1), (-1 : ℚ) ^ (s - j) * (s.choose j : ℚ) * ((j : ℚ) / n) ^ (s + m - 1) =
        ∑ j ∈ Icc 1 s, (-1 : ℚ) ^ (s - j) * (s.choose j : ℚ) * ((j : ℚ) / n) ^ (s + m - 1) := by
      have hset : range (s + 1) = insert 0 (Icc 1 s) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      have hnot : (0 : ℕ) ∉ Icc 1 s := by simp
      rw [hset, sum_insert hnot]
      have hz : s + m - 1 ≠ 0 := by omega
      simp [hz]
    rw [hrefl, hsplit0, mul_sum, sum_mul, sum_div]
  have hswap : ∑ s ∈ Icc 1 n, ∑ j ∈ Icc 1 s, F s j = ∑ j ∈ Icc 1 n, ∑ s ∈ Icc j n, F s j := by
    calc
      ∑ s ∈ Icc 1 n, ∑ j ∈ Icc 1 s, F s j
        = ∑ s ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if j ≤ s then F s j else 0) := by
          refine sum_congr rfl fun s hs => ?_
          have hsn : s ≤ n := (mem_Icc.mp hs).2
          rw [← sum_filter]
          congr 1
          ext j; simp only [mem_Icc, mem_filter]; omega
      _ = ∑ j ∈ Icc 1 n, ∑ s ∈ Icc 1 n, (if j ≤ s then F s j else 0) := sum_comm
      _ = ∑ j ∈ Icc 1 n, ∑ s ∈ Icc j n, F s j := by
          refine sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          rw [← sum_filter]
          congr 1
          ext s; simp only [mem_Icc, mem_filter]; omega
  have hj_eval : ∀ j ∈ Icc 1 n, ∑ s ∈ Icc j n, F s j =
      if j = n then (n : ℚ) + (m : ℚ)
      else -(((n - j : ℕ) : ℚ) ^ (n - j - 1) * (n.choose (n - j) : ℚ) * (j : ℚ) ^ (j + m) /
        (n : ℚ) ^ (n + m - 1)) := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
    have hre : ∑ s ∈ Icc j n, F s j = ∑ r ∈ range (n - j + 1), F (j + r) j := by
      have hic : Icc j n = Ico j (n + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
      rw [hic, sum_Ico_eq_sum_range]
      have hlen : n + 1 - j = n - j + 1 := by omega
      rw [hlen]
    rw [hre]
    split_ifs with hjeq
    · subst hjeq
      simp only [Nat.sub_self, zero_add, range_one, sum_singleton, F, add_zero, Nat.choose_self,
        Nat.cast_one, pow_zero, one_mul]
      rw [div_self hn0, one_pow, mul_one, mul_one, mul_div_cancel_right₀ _ hn0]
    · have hk1 : 1 ≤ n - j := by omega
      have hkn : n - j ≤ n - 1 := by omega
      have hnj : j = n - (n - j) := by omega
      have hfact : ∑ r ∈ range (n - j + 1), F (j + r) j =
          ((n.choose (n - j) : ℚ) * ((j : ℚ) / (n : ℚ)) ^ (j + m - 1) / (n : ℚ)) *
            ∑ r ∈ range (n - j + 1), (-1 : ℚ) ^ r * ((n - j).choose r : ℚ) *
              (((n - (n - j) + r : ℕ) : ℚ) + (m : ℚ)) * ((n - (n - j) + r : ℕ) : ℚ) *
              ((((n - (n - j) : ℕ) : ℚ) / (n : ℚ)) ^ r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        dsimp [F]
        have hch : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
          rw [Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left]
        have hchq : (n.choose (j + r) : ℚ) * ((j + r).choose j : ℚ) =
            (n.choose (n - j) : ℚ) * ((n - j).choose r : ℚ) := by
          have hsym : n.choose (n - j) = n.choose j := Nat.choose_symm hjn
          rw [hsym]
          exact_mod_cast hch
        have hp : ((j : ℚ) / (n : ℚ)) ^ (j + r + m - 1) =
            ((j : ℚ) / (n : ℚ)) ^ (j + m - 1) * ((j : ℚ) / (n : ℚ)) ^ r := by
          rw [← pow_add, show j + m - 1 + r = j + r + m - 1 by omega]
        have hjr : n - (n - j) + r = j + r := by omega
        have hj0 : n - (n - j) = j := by omega
        rw [Nat.add_sub_cancel_left, hjr, hj0, hp]
        have hreorg : ((j + r : ℕ) : ℚ) + (m : ℚ) = ((j + r : ℕ) : ℚ) + (m : ℚ) := rfl
        calc
          ((j + r : ℕ) + (m : ℚ)) * (n.choose (j + r) : ℚ) *
              ((-1 : ℚ) ^ r * ((j + r).choose j : ℚ) * (((j : ℚ) / (n : ℚ)) ^ (j + m - 1) * ((j : ℚ) / (n : ℚ)) ^ r)) *
              ((j + r : ℕ) : ℚ) / (n : ℚ)
            = (((j + r : ℕ) : ℚ) + (m : ℚ)) * ((n.choose (j + r) : ℚ) * ((j + r).choose j : ℚ)) *
                (-1 : ℚ) ^ r * (((j : ℚ) / (n : ℚ)) ^ (j + m - 1) * ((j : ℚ) / (n : ℚ)) ^ r) *
                ((j + r : ℕ) : ℚ) / (n : ℚ) := by field_simp
          _ = (((j + r : ℕ) : ℚ) + (m : ℚ)) * ((n.choose (n - j) : ℚ) * ((n - j).choose r : ℚ)) *
                (-1 : ℚ) ^ r * (((j : ℚ) / (n : ℚ)) ^ (j + m - 1) * ((j : ℚ) / (n : ℚ)) ^ r) *
                ((j + r : ℕ) : ℚ) / (n : ℚ) := by rw [hchq]
          _ = ((n.choose (n - j) : ℚ) * ((j : ℚ) / (n : ℚ)) ^ (j + m - 1) / (n : ℚ)) *
                ((-1 : ℚ) ^ r * ((n - j).choose r : ℚ) * (((j + r : ℕ) : ℚ) + (m : ℚ)) *
                ((j + r : ℕ) : ℚ) * ((j : ℚ) / (n : ℚ)) ^ r) := by field_simp
      rw [hfact, inner_sum_eval n m (n - j) hn hk1 hkn, ← hnj]
      have hpow_n : (n : ℚ) ^ (n - j - 1) * (n : ℚ) ^ (j + m - 1) * (n : ℚ) = (n : ℚ) ^ (n + m - 1) := by
        rw [← pow_add, ← pow_succ, show n - j - 1 + (j + m - 1) + 1 = n + m - 1 by omega]
      have hpow_j : (j : ℚ) ^ (j + m - 1) * (j : ℚ) = (j : ℚ) ^ (j + m) := by
        rw [← pow_succ, show j + m - 1 + 1 = j + m by omega]
      rw [div_pow]
      have hn1 : (n : ℚ) ^ (n - j - 1) ≠ 0 := pow_ne_zero _ hn0
      have hn2 : (n : ℚ) ^ (j + m - 1) ≠ 0 := pow_ne_zero _ hn0
      have hn3 : (n : ℚ) ^ (n + m - 1) ≠ 0 := pow_ne_zero _ hn0
      calc
        (n.choose (n - j) : ℚ) * ((j : ℚ) ^ (j + m - 1) / (n : ℚ) ^ (j + m - 1)) / (n : ℚ) *
            -(((n - j : ℕ) : ℚ) ^ (n - j - 1) * (j : ℚ) / (n : ℚ) ^ (n - j - 1))
          = -(((n - j : ℕ) : ℚ) ^ (n - j - 1) * (n.choose (n - j) : ℚ) *
              ((j : ℚ) ^ (j + m - 1) * (j : ℚ)) /
              ((n : ℚ) ^ (n - j - 1) * (n : ℚ) ^ (j + m - 1) * (n : ℚ))) := by
            field_simp
        _ = -(((n - j : ℕ) : ℚ) ^ (n - j - 1) * (n.choose (n - j) : ℚ) * (j : ℚ) ^ (j + m) /
              (n : ℚ) ^ (n + m - 1)) := by rw [hpow_j, hpow_n]
  rw [h1, hswap]
  have htop : ∑ j ∈ Icc 1 n, ∑ s ∈ Icc j n, F s j =
      (n : ℚ) + m - ∑ j ∈ Icc 1 (n - 1),
        ((n - j : ℕ) : ℚ) ^ (n - j - 1) * (n.choose (n - j) : ℚ) * (j : ℚ) ^ (j + m) /
          (n : ℚ) ^ (n + m - 1) := by
    have hsplit_top : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hn_not : n ∉ Icc 1 (n - 1) := by simp; omega
    rw [sum_congr rfl hj_eval, hsplit_top, sum_insert hn_not, if_pos rfl]
    have hneg : ∑ j ∈ Icc 1 (n - 1),
        (if j = n then (n : ℚ) + ↑m
          else -(((n - j : ℕ) : ℚ) ^ (n - j - 1) * ↑(n.choose (n - j)) * ↑j ^ (j + m) / ↑n ^ (n + m - 1))) =
        -∑ j ∈ Icc 1 (n - 1),
          ((n - j : ℕ) : ℚ) ^ (n - j - 1) * ↑(n.choose (n - j)) * ↑j ^ (j + m) / ↑n ^ (n + m - 1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ n := by have := (mem_Icc.mp hj).2; omega
      rw [if_neg hne]
    rw [hneg]
    ring
  rw [htop]
  congr 1
  have hre_rhs : ∑ k ∈ Icc 1 n, (k : ℚ) ^ (k - 1) * (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) ^ (n + m - k) /
      (n : ℚ) ^ (n + m - 1) =
      ∑ k ∈ Icc 1 (n - 1), (k : ℚ) ^ (k - 1) * (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) ^ (n + m - k) /
        (n : ℚ) ^ (n + m - 1) := by
    have hsplit_top : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hn_not : n ∉ Icc 1 (n - 1) := by simp; omega
    rw [hsplit_top, sum_insert hn_not, Nat.sub_self, Nat.cast_zero]
    rw [zero_pow (by omega : n + m - n ≠ 0)]
    simp
  rw [hre_rhs]
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    simp only [mem_Icc]; omega
  · intro a ha b hb hab
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    omega
  · intro k hk
    have := mem_Icc.mp hk
    refine ⟨n - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    have hjm : j + m = n + m - (n - j) := by omega
    have hnj : n - (n - j) = j := by omega
    rw [← hjm, hnj]
