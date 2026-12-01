import OMAReductions.R_oeis_a333309_R1

theorem L1 : (13 / 5 : ℝ) < ((1 + Real.sqrt 5) / 2) ^ 2 ∧ ((1 + Real.sqrt 5) / 2) ^ 2 < (8 / 3 : ℝ) := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnon : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : (11 / 5 : ℝ) < Real.sqrt 5 := by
    by_contra h
    have hdiff : 0 ≤ (11 / 5 : ℝ) - Real.sqrt 5 :=
      sub_nonneg.mpr (le_of_not_gt h)
    have hsum : 0 ≤ (11 / 5 : ℝ) + Real.sqrt 5 :=
      add_nonneg (by norm_num) hnon
    have hprod := mul_nonneg hdiff hsum
    nlinarith only [hsq, hprod]
  have hhi : Real.sqrt 5 < (7 / 3 : ℝ) := by
    by_contra h
    have hdiff : 0 ≤ Real.sqrt 5 - (7 / 3 : ℝ) :=
      sub_nonneg.mpr (le_of_not_gt h)
    have hsum : 0 ≤ Real.sqrt 5 + (7 / 3 : ℝ) :=
      add_nonneg hnon (by norm_num)
    have hprod := mul_nonneg hdiff hsum
    nlinarith only [hsq, hprod]
  constructor
  · nlinarith only [hsq, hlo]
  · nlinarith only [hsq, hhi]

theorem L2 : ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a333309.w n : ℝ) + 1 ≤ (n : ℝ) * ((1 + Real.sqrt 5) / 2) ^ 2 ∧ (n : ℝ) * ((1 + Real.sqrt 5) / 2) ^ 2 < (OMA.S_oeis_a333309.w n : ℝ) + 2 := by
  intro n hn
  let a : ℝ := ((1 + Real.sqrt 5) / 2) ^ 2
  change (OMA.S_oeis_a333309.w n : ℝ) + 1 ≤ (n : ℝ) * a ∧
    (n : ℝ) * a < (OMA.S_oeis_a333309.w n : ℝ) + 2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : (13 / 5 : ℝ) < a := L1.1
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hx : (1 : ℝ) ≤ (n : ℝ) * a := by
    calc
      (1 : ℝ) ≤ a := by linarith only [ha]
      _ = 1 * a := (one_mul a).symm
      _ ≤ (n : ℝ) * a := mul_le_mul_of_nonneg_right hnR ha0
  have hx0 : 0 ≤ (n : ℝ) * a := by linarith only [hx]
  have hxCast : ((1 : ℕ) : ℝ) ≤ (n : ℝ) * a := by
    simpa only [Nat.cast_one] using hx
  have hf : 1 ≤ ⌊(n : ℝ) * a⌋₊ := by
    first
    | exact Nat.le_floor hxCast
    | exact (Nat.le_floor_iff hx0).2 hxCast
  have hw : OMA.S_oeis_a333309.w n + 1 = ⌊(n : ℝ) * a⌋₊ := by
    change (⌊(n : ℝ) * a⌋₊ - 1) + 1 = ⌊(n : ℝ) * a⌋₊
    exact Nat.sub_add_cancel hf
  have hwR : (OMA.S_oeis_a333309.w n : ℝ) + 1 = (⌊(n : ℝ) * a⌋₊ : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (congrArg (fun k : ℕ => (k : ℝ)) hw)
  constructor
  · rw [hwR]
    exact Nat.floor_le hx0
  · have hlt : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.lt_floor_add_one ((n : ℝ) * a))
    rw [← hwR] at hlt
    linarith only [hlt]

theorem L3 : OMA.S_oeis_a333309.w 1 = 1 ∧ OMA.S_oeis_a333309.w 2 = 4 ∧ OMA.S_oeis_a333309.w 3 = 6 ∧ OMA.S_oeis_a333309.w 4 = 9 := by
  have h1 := L2 1 (by decide)
  have h2 := L2 2 (by decide)
  have h3 := L2 3 (by decide)
  have h4 := L2 4 (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h2 h3 h4
  have r1l : (0 : ℝ) < (OMA.S_oeis_a333309.w 1 : ℝ) := by
    linarith only [L1.1, h1.2]
  have r1u : (OMA.S_oeis_a333309.w 1 : ℝ) < 2 := by
    linarith only [L1.2, h1.1]
  have r2l : (3 : ℝ) < (OMA.S_oeis_a333309.w 2 : ℝ) := by
    linarith only [L1.1, h2.2]
  have r2u : (OMA.S_oeis_a333309.w 2 : ℝ) < 5 := by
    linarith only [L1.2, h2.1]
  have r3l : (5 : ℝ) < (OMA.S_oeis_a333309.w 3 : ℝ) := by
    linarith only [L1.1, h3.2]
  have r3u : (OMA.S_oeis_a333309.w 3 : ℝ) < 7 := by
    linarith only [L1.2, h3.1]
  have r4l : (8 : ℝ) < (OMA.S_oeis_a333309.w 4 : ℝ) := by
    linarith only [L1.1, h4.2]
  have r4u : (OMA.S_oeis_a333309.w 4 : ℝ) < 10 := by
    linarith only [L1.2, h4.1]
  have n1l : 0 < OMA.S_oeis_a333309.w 1 := by exact_mod_cast r1l
  have n1u : OMA.S_oeis_a333309.w 1 < 2 := by exact_mod_cast r1u
  have n2l : 3 < OMA.S_oeis_a333309.w 2 := by exact_mod_cast r2l
  have n2u : OMA.S_oeis_a333309.w 2 < 5 := by exact_mod_cast r2u
  have n3l : 5 < OMA.S_oeis_a333309.w 3 := by exact_mod_cast r3l
  have n3u : OMA.S_oeis_a333309.w 3 < 7 := by exact_mod_cast r3u
  have n4l : 8 < OMA.S_oeis_a333309.w 4 := by exact_mod_cast r4l
  have n4u : OMA.S_oeis_a333309.w 4 < 10 := by exact_mod_cast r4u
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem L4 : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a333309.w n + 2 ≤ OMA.S_oeis_a333309.w (n + 1) ∧ OMA.S_oeis_a333309.w (n + 1) ≤ OMA.S_oeis_a333309.w n + 3 ∧ OMA.S_oeis_a333309.w n + 5 ≤ OMA.S_oeis_a333309.w (n + 2) := by
  intro n hn
  obtain ⟨hlo0, hhi0⟩ := L2 n hn
  obtain ⟨hlo1, hhi1⟩ := L2 (n + 1) (by omega)
  have hhi2 := (L2 (n + 2) (by omega)).2
  push_cast at hlo1 hhi1 hhi2
  rw [add_mul, one_mul] at hlo1 hhi1
  rw [add_mul, two_mul] at hhi2
  have hr1 : (OMA.S_oeis_a333309.w n : ℝ) + 1 <
      (OMA.S_oeis_a333309.w (n + 1) : ℝ) := by
    linarith only [hlo0, hhi1, L1.1]
  have hr2 : (OMA.S_oeis_a333309.w (n + 1) : ℝ) <
      (OMA.S_oeis_a333309.w n : ℝ) + 4 := by
    linarith only [hhi0, hlo1, L1.2]
  have hr3 : (OMA.S_oeis_a333309.w n : ℝ) + 4 <
      (OMA.S_oeis_a333309.w (n + 2) : ℝ) := by
    linarith only [hlo0, hhi2, L1.1]
  have h1 : OMA.S_oeis_a333309.w n + 1 < OMA.S_oeis_a333309.w (n + 1) := by
    exact_mod_cast hr1
  have h2 : OMA.S_oeis_a333309.w (n + 1) < OMA.S_oeis_a333309.w n + 4 := by
    exact_mod_cast hr2
  have h3 : OMA.S_oeis_a333309.w n + 4 < OMA.S_oeis_a333309.w (n + 2) := by
    exact_mod_cast hr3
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem L5 : ∀ i j : ℕ, 1 ≤ i → i ≤ j → OMA.S_oeis_a333309.w i + j ≤ OMA.S_oeis_a333309.w j + i := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base =>
    exact le_rfl
  | succ k hik ih =>
    have hk : 1 ≤ k := le_trans hi hik
    have hstep := (L4 k hk).1
    omega

theorem L6 : ∀ i j : ℕ, 1 ≤ i → i < j → OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j < OMA.S_oeis_a333309.w (i + j) ∧ OMA.S_oeis_a333309.w (i + j) ≤ OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j + 2 := by
  intro i j hi hij
  obtain ⟨hi₁, hi₂⟩ := L2 i hi
  obtain ⟨hj₁, hj₂⟩ := L2 j (by omega)
  obtain ⟨hs₁, hs₂⟩ := L2 (i + j) (by omega)
  push_cast at hs₁ hs₂
  rw [add_mul] at hs₁ hs₂
  have hlo :
      ((OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j : ℕ) : ℝ) <
        (OMA.S_oeis_a333309.w (i + j) : ℝ) := by
    push_cast
    linarith only [hi₁, hj₁, hs₂]
  have hhi :
      (OMA.S_oeis_a333309.w (i + j) : ℝ) <
        ((OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j + 3 : ℕ) : ℝ) := by
    push_cast
    linarith only [hi₂, hj₂, hs₁]
  constructor
  · exact_mod_cast hlo
  · have h : OMA.S_oeis_a333309.w (i + j) <
        OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j + 3 := by
      exact_mod_cast hhi
    omega

theorem L7 : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a333309.w (n + 1) = OMA.S_oeis_a333309.w n + 3 → OMA.S_oeis_a333309.w n ∈ OMA.S_oeis_a333309.T := by
  intro n hn hgap
  change 0 < OMA.S_oeis_a333309.w n ∧ OMA.S_oeis_a333309.w n ∉ OMA.S_oeis_a333309.S
  constructor
  · have hpos := L5 1 n (by omega) hn
    rw [L3.1] at hpos
    omega
  · intro hs
    change ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      OMA.S_oeis_a333309.w n = OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j at hs
    rcases hs with ⟨i, j, hi, hij, heq⟩
    obtain ⟨hlt, hle⟩ := L6 i j hi hij
    by_cases h : i + j ≤ n
    · have hmono := L5 (i + j) n (by omega) h
      omega
    · have hmono := L5 (n + 1) (i + j) (by omega) (by omega)
      omega

theorem L8 : ∀ x : ℕ, 6 ≤ x → ∃ n : ℕ, 3 ≤ n ∧ OMA.S_oeis_a333309.w n ≤ x ∧ OMA.S_oeis_a333309.w (n + 1) = OMA.S_oeis_a333309.w n + 3 ∧ ((x < OMA.S_oeis_a333309.w (n + 1) ∧ OMA.S_oeis_a333309.w (n + 2) = OMA.S_oeis_a333309.w (n + 1) + 3) ∨ (x < OMA.S_oeis_a333309.w (n + 2) ∧ OMA.S_oeis_a333309.w (n + 2) = OMA.S_oeis_a333309.w n + 5 ∧ OMA.S_oeis_a333309.w (n + 3) = OMA.S_oeis_a333309.w (n + 2) + 3)) := by
  classical
  intro x hx
  let w : ℕ → ℕ := OMA.S_oeis_a333309.w
  have hw1 : w 1 = 1 := L3.1
  have hw3 : w 3 = 6 := L3.2.2.1
  have hw4 : w 4 = 9 := L3.2.2.2
  let s := (Finset.range (x + 1)).filter
    (fun k => 3 ≤ k ∧ w k ≤ x ∧ w (k + 1) = w k + 3)
  have hmem (k : ℕ) :
      k ∈ s ↔ k < x + 1 ∧ 3 ≤ k ∧ w k ≤ x ∧ w (k + 1) = w k + 3 := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
  have hseed : 3 ∈ s := by
    apply (hmem 3).2
    refine ⟨by omega, le_rfl, by simpa only [hw3] using hx, ?_⟩
    change w 4 = w 3 + 3
    rw [hw4, hw3]
  have hs : s.Nonempty := ⟨3, hseed⟩
  let n := s.max' hs
  have hnmem : n ∈ s := Finset.max'_mem s hs
  obtain ⟨_, hn, hnx, hstep⟩ := (hmem n).1 hnmem
  have hlater (m : ℕ) (hm : n < m) (hmstep : w (m + 1) = w m + 3) :
      x < w m := by
    by_contra! hmx
    have hm3 : 3 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hbound : w 1 + m ≤ w m + 1 := L5 1 m (by omega) hm1
    have hmw : m ≤ w m := by omega
    have hmmem : m ∈ s := (hmem m).2 ⟨by omega, hm3, hmx, hmstep⟩
    have hle : m ≤ n := Finset.le_max' s m hmmem
    exact (Nat.not_le_of_lt hm) hle
  have hb :
      w (n + 1) + 2 ≤ w (n + 2) ∧
      w (n + 2) ≤ w (n + 1) + 3 ∧
      w (n + 1) + 5 ≤ w (n + 3) := L4 (n + 1) (by omega)
  obtain ⟨hlo, hup, hspan⟩ := hb
  have hnext : w (n + 3) ≤ w (n + 2) + 3 :=
    (L4 (n + 2) (by omega)).2.1
  refine ⟨n, hn, hnx, hstep, ?_⟩
  by_cases h : w (n + 2) = w (n + 1) + 3
  · exact Or.inl ⟨hlater (n + 1) (by omega) h, h⟩
  · have htwo : w (n + 2) = w (n + 1) + 2 := by omega
    have hthree : w (n + 3) = w (n + 2) + 3 := by omega
    have hfive : w (n + 2) = w n + 5 := by omega
    exact Or.inr ⟨hlater (n + 2) (by omega) hthree, hfive, hthree⟩

theorem L9 : ∀ x y : ℕ, x ∈ OMA.S_oeis_a333309.T → x < y → x < 6 → (∀ z : ℕ, x < z → z < y → z ∉ OMA.S_oeis_a333309.T) → y - x ≤ 3 := by
  intro x y _ hxy hx6 hbetween
  have h6 : 6 ∈ OMA.S_oeis_a333309.T := by
    have hgap : OMA.S_oeis_a333309.w 4 = OMA.S_oeis_a333309.w 3 + 3 := by
      rw [L3.2.2.2, L3.2.2.1]
    have ht := L7 3 (by omega) hgap
    rw [L3.2.2.1] at ht
    exact ht
  have hy6 : y ≤ 6 := by
    by_contra hy
    exact hbetween 6 hx6 (by omega) h6
  have hsmall : ∀ z : ℕ, 0 < z → z ≤ 4 → z ∈ OMA.S_oeis_a333309.T := by
    intro z hz hz4
    change 0 < z ∧ z ∉ OMA.S_oeis_a333309.S
    refine ⟨hz, ?_⟩
    intro hs
    change (∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      z = OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j) at hs
    rcases hs with ⟨i, j, hi, hij, hsum⟩
    have hwi := L5 1 i (by omega) hi
    have hwj := L5 2 j (by omega) (by omega)
    rw [L3.1] at hwi
    rw [L3.2.1] at hwj
    omega
  by_cases hx3 : x ≤ 3
  · have hnext := hsmall (x + 1) (by omega) (by omega)
    have hynext : y ≤ x + 1 := by
      by_contra hy
      exact hbetween (x + 1) (by omega) (by omega) hnext
    omega
  · omega

theorem L10_aux1 : ∀ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5) → ∃ k : ℕ, d = Nat.fib k := by
  rintro d (rfl | rfl | rfl | rfl)
  · exact ⟨1, by first | decide | rfl | simp [Nat.fib_add_two]⟩
  · exact ⟨3, by first | decide | rfl | simp [Nat.fib_add_two]⟩
  · exact ⟨4, by first | decide | rfl | simp [Nat.fib_add_two]⟩
  · exact ⟨5, by first | decide | rfl | simp [Nat.fib_add_two]⟩

theorem L10 : OMA.S_oeis_a333309.FibGaps OMA.S_oeis_a333309.T := by
  intro x y hx hy hxy hcons
  have hxT : 0 < x ∧ x ∉ OMA.S_oeis_a333309.S := hx
  have hyT : 0 < y ∧ y ∉ OMA.S_oeis_a333309.S := hy
  apply L10_aux1
  by_cases h6 : x < 6
  · have := L9 x y hx hxy h6 hcons
    omega
  · obtain ⟨n, hn3, hwx, hw1, hcase⟩ := L8 x (by omega)
    rcases hcase with ⟨hxa, h2⟩ | ⟨hxa, h2, h3⟩
    · have ha : OMA.S_oeis_a333309.w (n + 1) ∈ OMA.S_oeis_a333309.T :=
        L7 (n + 1) (by omega) h2
      have hle : y ≤ OMA.S_oeis_a333309.w (n + 1) :=
        Nat.le_of_not_lt (fun hc => hcons _ hxa hc ha)
      omega
    · have ha : OMA.S_oeis_a333309.w (n + 2) ∈ OMA.S_oeis_a333309.T :=
        L7 (n + 2) (by omega) h3
      have hle : y ≤ OMA.S_oeis_a333309.w (n + 2) :=
        Nat.le_of_not_lt (fun hc => hcons _ hxa hc ha)
      obtain ⟨h1, h2', -, -⟩ := L3
      have hS1 : OMA.S_oeis_a333309.w n + 1 ∈ OMA.S_oeis_a333309.S := by
        show ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
          OMA.S_oeis_a333309.w n + 1 = OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j
        exact ⟨1, n, le_refl 1, by omega, by omega⟩
      have hS4 : OMA.S_oeis_a333309.w n + 4 ∈ OMA.S_oeis_a333309.S := by
        show ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
          OMA.S_oeis_a333309.w n + 4 = OMA.S_oeis_a333309.w i + OMA.S_oeis_a333309.w j
        exact ⟨2, n, by norm_num, by omega, by omega⟩
      have hx1 : x ≠ OMA.S_oeis_a333309.w n + 1 := fun h => hxT.2 (by rw [h]; exact hS1)
      have hx4 : x ≠ OMA.S_oeis_a333309.w n + 4 := fun h => hxT.2 (by rw [h]; exact hS4)
      have hy1 : y ≠ OMA.S_oeis_a333309.w n + 1 := fun h => hyT.2 (by rw [h]; exact hS1)
      have hy4 : y ≠ OMA.S_oeis_a333309.w n + 4 := fun h => hyT.2 (by rw [h]; exact hS4)
      omega

theorem OMA.solution : OMA.R_oeis_a333309_R1.H2 := by
  change OMA.S_oeis_a333309.FibGaps OMA.S_oeis_a333309.T
  exact L10
