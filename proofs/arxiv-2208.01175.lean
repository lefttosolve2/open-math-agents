import OMAStatements.S_arxiv_2208_01175

theorem OMA.X_arxiv_2208_01175.a_zero (n : ℕ) : OMA.S_arxiv_2208_01175.a n 0 = 1 := by
  unfold OMA.S_arxiv_2208_01175.a
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl, _⟩
    rfl
  · rintro rfl
    simp

theorem OMA.X_arxiv_2208_01175.a_big (n k : ℕ) (h : n < k) : OMA.S_arxiv_2208_01175.a n k = 0 := by
  unfold OMA.S_arxiv_2208_01175.a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s hs ⟨hc, _⟩
  have := Finset.card_le_card (Finset.mem_powerset.1 hs)
  rw [Finset.card_range] at this
  omega

theorem OMA.X_arxiv_2208_01175.a_rec (n k : ℕ) :
    OMA.S_arxiv_2208_01175.a (n + 2) (k + 1) =
      OMA.S_arxiv_2208_01175.a (n + 1) (k + 1) + OMA.S_arxiv_2208_01175.a n k := by
  unfold OMA.S_arxiv_2208_01175.a
  set P := (Finset.range (n + 2)).powerset.filter
    (fun s => s.card = k + 1 ∧ ∀ i ∈ s, i + 1 ∉ s) with hP
  rw [← Finset.card_filter_add_card_filter_not (fun s => n + 1 ∉ s)]
  congr 1
  · congr 1
    ext s
    simp only [hP, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hs, hc, hi⟩, hn⟩
      refine ⟨fun x hx => ?_, hc, hi⟩
      have := Finset.mem_range.1 (hs hx)
      have : x ≠ n + 1 := fun h => hn (h ▸ hx)
      exact Finset.mem_range.2 (by omega)
    · rintro ⟨hs, hc, hi⟩
      refine ⟨⟨fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 (hs hx); omega), hc, hi⟩,
        fun h => by have := Finset.mem_range.1 (hs h); omega⟩
  · refine Finset.card_bij' (fun s _ => s.erase (n + 1)) (fun t _ => insert (n + 1) t) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [hP, Finset.mem_filter, Finset.mem_powerset, not_not] at hs ⊢
      obtain ⟨⟨hs, hc, hi⟩, hn⟩ := hs
      have hnn : n ∉ s := fun h => hi n h hn
      refine ⟨fun x hx => ?_, ?_, fun i hi' hi1 => ?_⟩
      · have hx1 := Finset.ne_of_mem_erase hx
        have hx2 := Finset.mem_of_mem_erase hx
        have := Finset.mem_range.1 (hs hx2)
        have : x ≠ n := fun h => hnn (h ▸ hx2)
        exact Finset.mem_range.2 (by omega)
      · rw [Finset.card_erase_of_mem hn, hc]
        rfl
      · exact hi i (Finset.mem_of_mem_erase hi') (Finset.mem_of_mem_erase hi1)
    · intro t ht
      simp only [hP, Finset.mem_filter, Finset.mem_powerset, not_not] at ht ⊢
      obtain ⟨hts, htc, hti⟩ := ht
      have hnt : n + 1 ∉ t := fun h => by have := Finset.mem_range.1 (hts h); omega
      refine ⟨⟨fun x hx => ?_, ?_, fun i hi' hi1 => ?_⟩, Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_range.2 (by omega)
        · have := Finset.mem_range.1 (hts hx)
          exact Finset.mem_range.2 (by omega)
      · rw [Finset.card_insert_of_notMem hnt, htc]
      · rcases Finset.mem_insert.1 hi' with rfl | hi'
        · rcases Finset.mem_insert.1 hi1 with h | h
          · omega
          · have := Finset.mem_range.1 (hts h)
            omega
        · rcases Finset.mem_insert.1 hi1 with h | h
          · have := Finset.mem_range.1 (hts hi')
            omega
          · exact hti i hi' h
    · intro s hs
      simp only [hP, Finset.mem_filter, not_not] at hs
      exact Finset.insert_erase hs.2
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      have hnt : n + 1 ∉ t := fun h => by have := Finset.mem_range.1 (ht.1 h); omega
      exact Finset.erase_insert hnt

theorem OMA.X_arxiv_2208_01175.a_one_one : OMA.S_arxiv_2208_01175.a 1 1 = 1 := by
  decide

theorem OMA.X_arxiv_2208_01175.R_ext {K : Type} [Field K] (q : K) (n N : ℕ) (hN : n + 1 ≤ N) :
    OMA.S_arxiv_2208_01175.R n q = ∑ k ∈ Finset.range N,
      (OMA.S_arxiv_2208_01175.a n k : K) * (q - 1) ^ ((n : ℤ) - 2 * k) * q ^ k := by
  unfold OMA.S_arxiv_2208_01175.R
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) (fun k hk hk' => ?_)
  rw [Finset.mem_range] at hk'
  rw [OMA.X_arxiv_2208_01175.a_big n k (by omega)]
  simp

theorem OMA.X_arxiv_2208_01175.R_rec {K : Type} [Field K] (q : K) (hq : q ≠ 1) (n : ℕ) :
    OMA.S_arxiv_2208_01175.R (n + 2) q =
      (q - 1) * OMA.S_arxiv_2208_01175.R (n + 1) q + q * OMA.S_arxiv_2208_01175.R n q := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  set T : ℕ → ℕ → K := fun m k =>
    (OMA.S_arxiv_2208_01175.a m k : K) * (q - 1) ^ ((m : ℤ) - 2 * k) * q ^ k with hT
  have h2 : OMA.S_arxiv_2208_01175.R (n + 2) q = ∑ k ∈ Finset.range (n + 3), T (n + 2) k :=
    OMA.X_arxiv_2208_01175.R_ext q (n + 2) (n + 3) le_rfl
  have h1 : OMA.S_arxiv_2208_01175.R (n + 1) q = ∑ k ∈ Finset.range (n + 3), T (n + 1) k :=
    OMA.X_arxiv_2208_01175.R_ext q (n + 1) (n + 3) (by omega)
  have h0 : OMA.S_arxiv_2208_01175.R n q = ∑ k ∈ Finset.range (n + 2), T n k :=
    OMA.X_arxiv_2208_01175.R_ext q n (n + 2) (by omega)
  have hterm : ∀ j : ℕ, T (n + 2) (j + 1) = (q - 1) * T (n + 1) (j + 1) + q * T n j := by
    intro j
    simp only [hT]
    rw [OMA.X_arxiv_2208_01175.a_rec]
    have e1 : ((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) + 1 := by
      push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * (j : ℤ) := by
      push_cast; ring
    rw [show ((OMA.S_arxiv_2208_01175.a (n + 1) (j + 1) + OMA.S_arxiv_2208_01175.a n j : ℕ) : K) =
      (OMA.S_arxiv_2208_01175.a (n + 1) (j + 1) : K) + (OMA.S_arxiv_2208_01175.a n j : K) by push_cast; ring]
    rw [add_mul, add_mul]
    congr 1
    · rw [e1, zpow_add_one₀ hq1]
      ring
    · rw [e2, pow_succ]
      ring
  have hterm0 : T (n + 2) 0 = (q - 1) * T (n + 1) 0 := by
    simp only [hT, OMA.X_arxiv_2208_01175.a_zero]
    push_cast
    rw [show ((n : ℤ) + 2 - 0) = ((n : ℤ) + 1 - 0) + 1 by ring, zpow_add_one₀ hq1]
    ring
  rw [h2, h1, h0, Finset.sum_range_succ', Finset.sum_range_succ' (fun k => T (n + 1) k)]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hterm0, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

theorem OMA.X_arxiv_2208_01175.I1 {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j + q * ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) =
      ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun j => q ^ (2 * j)) (m + 1),
      Finset.sum_range_succ (fun j => q ^ (2 * j)) (m + 2)]
    have o : (-q) ^ (2 * m + 3) = -(q ^ (2 * m + 3)) := Odd.neg_pow ⟨m + 1, by ring⟩ q
    have ev : (-q) ^ (2 * m + 3 + 1) = q ^ (2 * m + 3 + 1) := Even.neg_pow ⟨m + 2, by ring⟩ q
    rw [o, ev, ← ih]
    ring

theorem OMA.X_arxiv_2208_01175.I2 {K : Type} [Field K] (q : K) (m : ℕ) :
    (q - 1) ^ 2 * ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) + q * ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j =
      ∑ j ∈ Finset.range (2 * m + 5), (-q) ^ j := by
  induction m with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ m ih =>
    have o1 : (-q) ^ (2 * m + 3) = -(q ^ (2 * m + 3)) := Odd.neg_pow ⟨m + 1, by ring⟩ q
    have e1 : (-q) ^ (2 * m + 3 + 1) = q ^ (2 * m + 3 + 1) := Even.neg_pow ⟨m + 2, by ring⟩ q
    have o2 : (-q) ^ (2 * m + 5) = -(q ^ (2 * m + 5)) := Odd.neg_pow ⟨m + 2, by ring⟩ q
    have e2 : (-q) ^ (2 * m + 5 + 1) = q ^ (2 * m + 5 + 1) := Even.neg_pow ⟨m + 3, by ring⟩ q
    rw [show 2 * m + 5 = 2 * m + 3 + 1 + 1 by ring, Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 3 + 1),
      Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 3), o1, e1] at ih
    rw [show 2 * (m + 1) + 5 = (2 * m + 5) + 2 by ring, show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring,
      Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 5 + 1), Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 5),
      Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 3 + 1), Finset.sum_range_succ (fun j => (-q) ^ j) (2 * m + 3),
      Finset.sum_range_succ (fun j => q ^ (2 * j)) (m + 2)]
    have o2' : (-q) ^ (2 * m + 3 + 1 + 1) = -(q ^ (2 * m + 5)) := by
      rw [show 2 * m + 3 + 1 + 1 = 2 * m + 5 by ring]; exact o2
    have e2' : (-q) ^ (2 * m + 3 + 1 + 1 + 1) = q ^ (2 * m + 5 + 1) := by
      rw [show 2 * m + 3 + 1 + 1 + 1 = 2 * m + 5 + 1 by ring]; exact e2
    rw [o1, e1, o2', e2']
    linear_combination ih

open OMA.S_arxiv_2208_01175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175.main := by
  intro K _ q hq
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have key : ∀ m : ℕ, R (2 * m) q = ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) ∧
      (q - 1) * R (2 * m + 1) q = ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [OMA.X_arxiv_2208_01175.R_ext q 0 1 le_rfl]
        simp [OMA.X_arxiv_2208_01175.a_zero]
      · rw [OMA.X_arxiv_2208_01175.R_ext q 1 2 le_rfl]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.X_arxiv_2208_01175.a_zero,
          OMA.X_arxiv_2208_01175.a_one_one]
        push_cast
        rw [zpow_neg_one, zpow_one]
        field_simp
        ring
    | succ m ih =>
      obtain ⟨hA, hB⟩ := ih
      have hA' : R (2 * (m + 1)) q = ∑ j ∈ Finset.range (m + 1 + 1), q ^ (2 * j) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, OMA.X_arxiv_2208_01175.R_rec q hq, hB, hA,
          OMA.X_arxiv_2208_01175.I1]
      refine ⟨hA', ?_⟩
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, OMA.X_arxiv_2208_01175.R_rec q hq,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hA', mul_add, ← mul_assoc, ← mul_assoc,
        mul_comm (q - 1) q, mul_assoc q, hB, show 2 * (m + 1) + 3 = 2 * m + 5 by ring, ← sq,
        ← OMA.X_arxiv_2208_01175.I2]
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.2 (even_two_mul m))⟩
    rw [show 2 * m / 2 = m by omega]
    exact (key m).1
  · refine ⟨fun h => absurd h (Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)), fun _ => ?_⟩
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    exact (key m).2
