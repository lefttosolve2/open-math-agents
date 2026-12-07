import OMAReductions.R_oeis_a159885_R1
/-!
A verified stopping-time test for ordinary Collatz steps. Each initial value only
needs to fall to a smaller positive integer. Strong induction then gives the
result for any predicate preserved when traversing a step backwards.
-/

private def stepC (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3*x+1

private def fallsBelow (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x => if x < n then true else fallsBelow n t (stepC x)

private theorem backtrack (P : ℕ → Prop)
    (back : ∀ x, 0 < x → P (stepC x) → P x) (n : ℕ)
    (ih : ∀ m, m < n → 0 < m → P m) (t x : ℕ) (hx : 0 < x)
    (h : fallsBelow n t x = true) : P x := by
  induction t generalizing x with
  | zero => simp [fallsBelow] at h
  | succ t ind =>
    rw [fallsBelow] at h
    split at h
    · exact ih x (by assumption) hx
    · exact back x hx (ind _ (by unfold stepC; split <;> omega) h)

private theorem block (b : ℕ)
    (h : (List.range 256).all (fun i => fallsBelow (b+i) 133 (b+i)) = true)
    (n : ℕ) (lo : b ≤ n) (hi : n < b + 256) : fallsBelow n 133 n = true := by
  have e := List.all_eq_true.mp h (n-b) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at e

private theorem stop0 (n : ℕ) (lo : 2 ≤ n) (hi : n < 258) :
    fallsBelow n 133 n = true :=
  block 2 (by decide +kernel) n lo hi

private theorem stop1 (n : ℕ) (lo : 258 ≤ n) (hi : n < 514) :
    fallsBelow n 133 n = true :=
  block 258 (by decide +kernel) n lo hi

private theorem stop2 (n : ℕ) (lo : 514 ≤ n) (hi : n < 770) :
    fallsBelow n 133 n = true :=
  block 514 (by decide +kernel) n lo hi

private theorem stop3 (n : ℕ) (lo : 770 ≤ n) (hi : n < 1026) :
    fallsBelow n 133 n = true :=
  block 770 (by decide +kernel) n lo hi

private theorem stop4 (n : ℕ) (lo : 1026 ≤ n) (hi : n < 1282) :
    fallsBelow n 133 n = true :=
  block 1026 (by decide +kernel) n lo hi

private theorem stop5 (n : ℕ) (lo : 1282 ≤ n) (hi : n < 1538) :
    fallsBelow n 133 n = true :=
  block 1282 (by decide +kernel) n lo hi

private theorem stop6 (n : ℕ) (lo : 1538 ≤ n) (hi : n < 1794) :
    fallsBelow n 133 n = true :=
  block 1538 (by decide +kernel) n lo hi

private theorem stop7 (n : ℕ) (lo : 1794 ≤ n) (hi : n < 2050) :
    fallsBelow n 133 n = true :=
  block 1794 (by decide +kernel) n lo hi

private theorem stop8 (n : ℕ) (lo : 2050 ≤ n) (hi : n < 2306) :
    fallsBelow n 133 n = true :=
  block 2050 (by decide +kernel) n lo hi

private theorem stop9 (n : ℕ) (lo : 2306 ≤ n) (hi : n < 2562) :
    fallsBelow n 133 n = true :=
  block 2306 (by decide +kernel) n lo hi

private theorem stop10 (n : ℕ) (lo : 2562 ≤ n) (hi : n < 2818) :
    fallsBelow n 133 n = true :=
  block 2562 (by decide +kernel) n lo hi

private theorem stop11 (n : ℕ) (lo : 2818 ≤ n) (hi : n < 3074) :
    fallsBelow n 133 n = true :=
  block 2818 (by decide +kernel) n lo hi

private theorem stop12 (n : ℕ) (lo : 3074 ≤ n) (hi : n < 3330) :
    fallsBelow n 133 n = true :=
  block 3074 (by decide +kernel) n lo hi

private theorem stop13 (n : ℕ) (lo : 3330 ≤ n) (hi : n < 3586) :
    fallsBelow n 133 n = true :=
  block 3330 (by decide +kernel) n lo hi

private theorem stop14 (n : ℕ) (lo : 3586 ≤ n) (hi : n < 3842) :
    fallsBelow n 133 n = true :=
  block 3586 (by decide +kernel) n lo hi

private theorem stop15 (n : ℕ) (lo : 3842 ≤ n) (hi : n < 4098) :
    fallsBelow n 133 n = true :=
  block 3842 (by decide +kernel) n lo hi

private theorem certified (P : ℕ → Prop) (base : P 1)
    (back : ∀ x, 0 < x → P (stepC x) → P x) (n : ℕ) (hn : 0 < n) (bound : n ≤ 4097) :
    P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · rwa [one]
    refine backtrack P back n (fun m hm hp => ih m hm hp (by omega)) 133 n hn ?_
    by_cases h0 : n < 258
    · exact stop0 n (by omega) h0
    by_cases h1 : n < 514
    · exact stop1 n (by omega) h1
    by_cases h2 : n < 770
    · exact stop2 n (by omega) h2
    by_cases h3 : n < 1026
    · exact stop3 n (by omega) h3
    by_cases h4 : n < 1282
    · exact stop4 n (by omega) h4
    by_cases h5 : n < 1538
    · exact stop5 n (by omega) h5
    by_cases h6 : n < 1794
    · exact stop6 n (by omega) h6
    by_cases h7 : n < 2050
    · exact stop7 n (by omega) h7
    by_cases h8 : n < 2306
    · exact stop8 n (by omega) h8
    by_cases h9 : n < 2562
    · exact stop9 n (by omega) h9
    by_cases h10 : n < 2818
    · exact stop10 n (by omega) h10
    by_cases h11 : n < 3074
    · exact stop11 n (by omega) h11
    by_cases h12 : n < 3330
    · exact stop12 n (by omega) h12
    by_cases h13 : n < 3586
    · exact stop13 n (by omega) h13
    by_cases h14 : n < 3842
    · exact stop14 n (by omega) h14
    exact stop15 n (by omega) (by omega)

private def stripTwos (x : ℕ) : ℕ := x / 2 ^ padicValNat 2 x

private theorem strip_double (x : ℕ) (hx : 0 < x) :
    stripTwos (2*x) = stripTwos x := by
  unfold stripTwos
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) hx.ne', padicValNat_self, pow_add,
    pow_one, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem strip_odd (x : ℕ) (hx : x % 2 ≠ 0) : stripTwos x = x := by
  simp [stripTwos, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ x by omega)]

private theorem strip_reaches (T : ℕ → ℕ)
    (ht : ∀ x, x % 2 ≠ 0 → T x = stripTwos (3*x+1))
    (n : ℕ) (hn : 0 < n) (bound : n ≤ 4097) :
    ∃ k : ℕ, (T^[k]) (stripTwos n) = 1 := by
  refine certified (fun x => ∃ k : ℕ, (T^[k]) (stripTwos x) = 1)
    ⟨0, strip_odd 1 (by decide)⟩ ?_ n hn bound
  intro x hx h
  unfold stepC at h
  split at h
  · have e : stripTwos x = stripTwos (x/2) := by
      calc
        _ = stripTwos (2*(x/2)) := congrArg stripTwos (by omega)
        _ = _ := strip_double _ (by omega)
    rwa [e]
  · rename_i ho
    obtain ⟨k,hk⟩ := h
    exact ⟨k+1, by rw [Function.iterate_succ_apply, strip_odd x ho, ht x ho, hk]⟩

open OMA.S_oeis_a159885

private theorem reaches_one (n : ℕ) (hi : n ≤ 2048) :
    ∃ k : ℕ, f^[k] (2*n+1) = 1 := by
  have step (x : ℕ) (hx : x % 2 ≠ 0) : f x = stripTwos (3*x+1) := by
    unfold f oddPart
    rw [Nat.factorization_def _ Nat.prime_two]
    change stripTwos (3*(x/2)+2) = stripTwos (3*x+1)
    rw [show 3*x+1 = 2*(3*(x/2)+2) by omega, strip_double _ (by omega)]
  have h := strip_reaches f step (2*n+1) (by omega) (by omega)
  rwa [strip_odd _ (by omega)] at h

theorem OMA.solution : OMA.R_oeis_a159885_R1.H1 := by
  intro n hn hi
  obtain ⟨k, hk⟩ := reaches_one n (by omega)
  refine ⟨k, ?_⟩
  rw [hk]
  unfold binWeight
  rw [Nat.digits_of_lt 2 1 (by decide) (by decide), List.sum_singleton]
  have hn0 : n ≠ 0 := by omega
  exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn0)).trans_le
    (List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)))
