import OMAReductions.R_oeis_a199920_R1_H2_R1

/-! Four-prime certificates for the second A199920 conjecture through 706.
The excluded index 319 is skipped explicitly. The entries store only k. -/

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 1600) &&
    (List.range 40).all (fun d => decide (d < 2 ∨ n ≤ d ∨ n % d ≠ 0))

private theorem trial_prime {n : ℕ} (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hu hdn
  have hs : n.sqrt < 40 := Nat.sqrt_lt.mpr h.1.2
  have hh := h.2 d (lt_of_le_of_lt hu hs)
  have hlt := Nat.sqrt_lt_self h.1.1
  have hz := Nat.mod_eq_zero_of_dvd hdn
  omega

private def good (n : ℕ) : Prop :=
  ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧ p.Prime ∧ (p + 6).Prime ∧
    (3 * k - 2 + n % 2).Prime ∧ (3 * k + 2 - n % 2).Prime

private def checkFour : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks =>
    (if n = 319 then true else
      decide (1 ≤ k ∧ k ≤ n) && trial (n-k) && trial (n-k+6) &&
      trial (3*k-2+n%2) && trial (3*k+2-n%2)) && checkFour (n+1) ks

private theorem soundFour (ks : List ℕ) (n : ℕ) (h : checkFour n ks = true) :
    ∀ i : ℕ, i < ks.length → n+i ≠ 319 → good (n+i) := by
  induction ks generalizing n with
  | nil => simp
  | cons k ks ih =>
    rw [checkFour, Bool.and_eq_true] at h
    intro i hi hn
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hn ⊢
      have hh := h.1
      rw [if_neg hn] at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨⟨⟨⟨lo,hi'⟩,a⟩,b⟩,c⟩,d⟩ := hh
      exact ⟨n-k,k,lo,by omega,trial_prime a,trial_prime b,trial_prime c,trial_prime d⟩
    | succ i =>
      rw [show n + i.succ = n + 1 + i by omega] at hn ⊢
      exact ih (n+1) h.2 i (by simpa using hi) hn

private theorem block0 (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 56) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [2, 3, 2, 3, 4, 5, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14,
     15, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 2, 3]
  have hc : checkFour 7 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 7 hc (n - 7) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block1 (n : ℕ) (lo : 57 ≤ n) (hi : n ≤ 106) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [4, 5, 6, 7, 14, 15, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14,
     15, 10, 23, 2, 3, 4, 5, 6, 7, 24, 55, 10, 27, 34, 13, 14, 15, 2, 3, 4, 5, 2, 3, 2, 3]
  have hc : checkFour 57 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 57 hc (n - 57) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block2 (n : ℕ) (lo : 107 ≤ n) (hi : n ≤ 156) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [4, 5, 2, 3, 4, 5, 6, 7, 14, 13, 10, 15, 36, 13, 14, 15, 20, 23, 24, 23, 20, 27, 46, 23, 24,
     35, 2, 3, 4, 5, 6, 7, 36, 33, 10, 35, 36, 13, 14, 15, 46, 65, 46, 43, 20, 55, 2, 3, 4, 5]
  have hc : checkFour 107 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 107 hc (n - 107) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block3 (n : ℕ) (lo : 157 ≤ n) (hi : n ≤ 206) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 10, 37, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14,
     15, 10, 27, 34, 13, 14, 15, 116, 23, 24, 35, 2, 3, 2, 3, 4, 5, 6, 7, 10, 35, 10, 13, 14, 13]
  have hc : checkFour 157 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 157 hc (n - 157) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block4 (n : ℕ) (lo : 207 ≤ n) (hi : n ≤ 256) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [14, 15, 36, 37, 20, 55, 20, 23, 24, 23, 24, 27, 46, 27, 64, 55, 50, 33, 2, 3, 4, 5, 2, 3, 4,
     5, 6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 10, 77, 94, 13, 14, 15, 76, 23, 24, 155, 2, 3, 4, 5]
  have hc : checkFour 207 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 207 hc (n - 207) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block5 (n : ℕ) (lo : 257 ≤ n) (hi : n ≤ 306) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [6, 7, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 2, 3, 4, 5, 6, 7, 2, 3, 4,
     5, 6, 7, 14, 15, 10, 37, 66, 13, 14, 15, 36, 23, 24, 33, 20, 27, 36, 23, 24, 75, 46, 27, 34, 35]
  have hc : checkFour 257 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 257 hc (n - 257) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block6 (n : ℕ) (lo : 307 ≤ n) (hi : n ≤ 356) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [36, 37, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 0, 13, 10, 15, 46, 13, 14, 15, 20, 65, 66, 23, 20,
     55, 2, 3, 4, 5, 6, 7, 76, 33, 10, 35, 36, 13, 14, 15, 36, 37, 2, 3, 4, 5, 6, 7, 2, 3]
  have hc : checkFour 307 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 307 hc (n - 307) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block7 (n : ℕ) (lo : 357 ≤ n) (hi : n ≤ 406) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [4, 5, 6, 7, 14, 15, 10, 33, 34, 13, 14, 15, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14,
     15, 10, 37, 2, 3, 4, 5, 6, 7, 24, 225, 10, 27, 64, 13, 14, 15, 46, 27, 34, 35, 20, 37, 94, 23]
  have hc : checkFour 357 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 357 hc (n - 357) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block8 (n : ℕ) (lo : 407 ≤ n) (hi : n ≤ 456) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [24, 35, 36, 27, 64, 65, 46, 103, 104, 33, 34, 35, 36, 37, 90, 55, 50, 77, 94, 43, 60, 55, 46, 77, 64,
     65, 50, 103, 2, 3, 4, 5, 6, 7, 94, 75, 10, 77, 2, 3, 4, 5, 6, 7, 104, 105, 10, 147, 144, 13]
  have hc : checkFour 407 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 407 hc (n - 407) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block9 (n : ℕ) (lo : 457 ≤ n) (hi : n ≤ 506) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [14, 15, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 36, 13, 10, 15, 90, 13, 14, 15, 20, 35, 36, 23, 20,
     205, 50, 23, 24, 43, 104, 27, 46, 33, 34, 35, 36, 33, 34, 35, 36, 37, 66, 43, 154, 155, 46, 43, 2, 3]
  have hc : checkFour 457 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 457 hc (n - 457) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block10 (n : ℕ) (lo : 507 ≤ n) (hi : n ≤ 556) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [4, 5, 6, 7, 50, 55, 10, 147, 364, 13, 14, 15, 76, 77, 60, 65, 20, 247, 64, 23, 24, 155, 426, 27, 200,
     75, 76, 77, 344, 33, 34, 35, 36, 37, 80, 285, 2, 3, 4, 5, 6, 7, 46, 93, 10, 205, 50, 13, 14, 15]
  have hc : checkFour 507 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 507 hc (n - 507) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block11 (n : ℕ) (lo : 557 ≤ n) (hi : n ≤ 606) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [174, 55, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 2, 3, 4, 5, 6, 7, 76, 23, 10,
     215, 20, 13, 14, 15, 24, 127, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 2, 3, 4, 5]
  have hc : checkFour 557 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 557 hc (n - 557) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block12 (n : ℕ) (lo : 607 ≤ n) (hi : n ≤ 656) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [6, 7, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 14, 15, 10, 23, 24, 13, 14, 15, 36, 23, 24,
     75, 20, 27, 34, 23, 24, 37, 46, 27, 34, 35, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 2, 3]
  have hc : checkFour 607 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 607 hc (n - 607) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem block13 (n : ℕ) (lo : 657 ≤ n) (hi : n ≤ 706) (hne : n ≠ 319) : good n := by
  let ks : List ℕ :=
    [4, 5, 6, 7, 14, 15, 10, 23, 24, 13, 14, 15, 76, 23, 24, 65, 20, 27, 34, 23, 24, 37, 2, 3, 4,
     5, 6, 7, 144, 33, 10, 35, 36, 13, 14, 15, 46, 93, 94, 43, 20, 105, 46, 23, 24, 55, 50, 27, 64, 65]
  have hc : checkFour 657 ks = true := by decide +kernel
  have hl : ks.length = 50 := by decide
  have hr := soundFour ks 657 hc (n - 657) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo] at hr

private theorem through706 (n : ℕ) (lo : 6 < n) (hne : n ≠ 319) (hi : n ≤ 706) : good n := by
  by_cases h0 : n ≤ 56
  · exact block0 n (by omega) h0 hne
  by_cases h1 : n ≤ 106
  · exact block1 n (by omega) h1 hne
  by_cases h2 : n ≤ 156
  · exact block2 n (by omega) h2 hne
  by_cases h3 : n ≤ 206
  · exact block3 n (by omega) h3 hne
  by_cases h4 : n ≤ 256
  · exact block4 n (by omega) h4 hne
  by_cases h5 : n ≤ 306
  · exact block5 n (by omega) h5 hne
  by_cases h6 : n ≤ 356
  · exact block6 n (by omega) h6 hne
  by_cases h7 : n ≤ 406
  · exact block7 n (by omega) h7 hne
  by_cases h8 : n ≤ 456
  · exact block8 n (by omega) h8 hne
  by_cases h9 : n ≤ 506
  · exact block9 n (by omega) h9 hne
  by_cases h10 : n ≤ 556
  · exact block10 n (by omega) h10 hne
  by_cases h11 : n ≤ 606
  · exact block11 n (by omega) h11 hne
  by_cases h12 : n ≤ 656
  · exact block12 n (by omega) h12 hne
  exact block13 n (by omega) hi hne

theorem OMA.solution : OMA.R_oeis_a199920_R1_H2_R1.H1 := by
  intro n lo hne hi
  exact through706 n lo hne (by omega)
