import OMAReductions.R_oeis_a140454_R1

private def isPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun d => decide (n % d ≠ 0))

private theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h d hd hs
    have hm : d ∈ List.range' 2 (n.sqrt - 1) := List.mem_range'_1.mpr ⟨hd, by omega⟩
    simpa only [decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero] using h d hm
  · intro h d hm
    obtain ⟨hd, hs⟩ := List.mem_range'_1.mp hm
    have hds : d ≤ n.sqrt := by omega
    simpa only [decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero] using h d hd hds

private def qualifying (p : ℕ) : Bool :=
  isPrime p && isPrime (p ^ 2 - 2)

private def count (s n : ℕ) : ℕ :=
  (List.range' s n).countP qualifying

private theorem count_eq (n : ℕ) : OMA.S_oeis_a140454.a n = count 0 (10 ^ n) := by
  calc
    OMA.S_oeis_a140454.a n =
        ((Finset.range (10 ^ n)).filter fun p => qualifying p = true).card := by
      unfold OMA.S_oeis_a140454.a
      apply congrArg Finset.card
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter, qualifying, Bool.and_eq_true_iff, isPrime_spec]
    _ = _ := by
      have hcheck (p : ℕ) : decide (qualifying p = true) = qualifying p := by
        cases qualifying p <;> rfl
      change ((List.range (10 ^ n)).filter (fun p => decide (qualifying p = true))).length = _
      simp only [count, hcheck, List.countP_eq_length_filter, List.range_eq_range']

private theorem count_append (s m n : ℕ) :
    count s (m + n) = count s m + count (s + m) n := by
  simp only [count, ← List.range'_append_1, List.countP_append]

private theorem count_step {m x y : ℕ} (hm : count 0 m = x) (hb : count m 100 = y) :
    count 0 (m + 100) = x + y := by
  have h := count_append 0 m 100
  rw [Nat.zero_add] at h
  exact h.trans (congrArg₂ Nat.add hm hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a140454_R1.H1 := by
  have c0 : count 0 10 = 4 := by decide +kernel
  have c1 : count 0 100 = 13 := by decide +kernel
  have c2 : count 100 100 = 7 := by decide +kernel
  have c3 : count 200 100 = 6 := by decide +kernel
  have c4 : count 300 100 = 3 := by decide +kernel
  have c5 : count 400 100 = 5 := by decide +kernel
  have c6 : count 500 100 = 4 := by decide +kernel
  have c7 : count 600 100 = 3 := by decide +kernel
  have c8 : count 700 100 = 8 := by decide +kernel
  have c9 : count 800 100 = 3 := by decide +kernel
  have c10 : count 900 100 = 0 := by decide +kernel
  have h2 : count 0 200 = 20 := count_step c1 c2
  have h3 : count 0 300 = 26 := count_step h2 c3
  have h4 : count 0 400 = 29 := count_step h3 c4
  have h5 : count 0 500 = 34 := count_step h4 c5
  have h6 : count 0 600 = 38 := count_step h5 c6
  have h7 : count 0 700 = 41 := count_step h6 c7
  have h8 : count 0 800 = 49 := count_step h7 c8
  have h9 : count 0 900 = 52 := count_step h8 c9
  have h10 : count 0 1000 = 52 := count_step h9 c10
  exact ⟨(count_eq 1).trans c0, (count_eq 2).trans c1, (count_eq 3).trans h10⟩
