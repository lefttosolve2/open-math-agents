import OMAStatements.S_arxiv_2409_02338
import Mathlib

/-!
With `ρ + ρ' = s`, `ρ ρ' = 1` and `ρ ≠ ρ'`, the numbers `U n = (ρⁿ - ρ'ⁿ) / (ρ - ρ')` satisfy `U 0 = 0`,
`U 1 = 1`, `U (n + 2) = s U (n + 1) - U n`. When `s² = 1, 2, 3` the pair `(U n, U (n + 1))` returns to `(0, 1)`
after `6, 8, 12` steps, so `U` is periodic and the values at odd indices are read off the first period.
(`ρ = ρ'` would give `s² = 4`.)
-/

private lemma OMA.urec (ρ ρ' s : ℂ) (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (hne : ρ ≠ ρ') :
    (ρ ^ 0 - ρ' ^ 0) / (ρ - ρ') = 0 ∧ (ρ ^ 1 - ρ' ^ 1) / (ρ - ρ') = 1 ∧
    ∀ n : ℕ, (ρ ^ (n + 2) - ρ' ^ (n + 2)) / (ρ - ρ') =
      s * ((ρ ^ (n + 1) - ρ' ^ (n + 1)) / (ρ - ρ')) - (ρ ^ n - ρ' ^ n) / (ρ - ρ') := by
  have hd : ρ - ρ' ≠ 0 := sub_ne_zero.2 hne
  refine ⟨by simp, by rw [pow_one, pow_one]; exact div_self hd, fun n => ?_⟩
  have e1 : ρ ^ (n + 2) = s * ρ ^ (n + 1) - ρ ^ n := by
    linear_combination ρ ^ (n + 1) * h1 - ρ ^ n * h2
  have e2 : ρ' ^ (n + 2) = s * ρ' ^ (n + 1) - ρ' ^ n := by
    linear_combination ρ' ^ (n + 1) * h1 - ρ' ^ n * h2
  rw [e1, e2]
  field_simp
  ring

private lemma OMA.shift (U : ℕ → ℂ) (s : ℂ) (P : ℕ) (hrec : ∀ n, U (n + 2) = s * U (n + 1) - U n)
    (hP0 : U P = U 0) (hP1 : U (P + 1) = U 1) (j r : ℕ) : U (P * j + r) = U r := by
  have per : ∀ n, U (n + P) = U n ∧ U (n + 1 + P) = U (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [zero_add]; exact hP0, by rw [zero_add, add_comm]; exact hP1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : n + 1 + 1 + P = (n + P) + 2 := by omega
      have e2 : n + P + 1 = n + 1 + P := by omega
      have e3 : U (n + 1 + 1) = s * U (n + 1) - U n := hrec n
      rw [e, hrec (n + P), e2, ih.2, ih.1, e3]
  induction j with
  | zero => rw [mul_zero, zero_add]
  | succ j ih =>
    have e : P * (j + 1) + r = (P * j + r) + P := by ring
    rw [e, (per _).1, ih]

private lemma OMA.seq1 (U : ℕ → ℂ) (s : ℂ) (hs : s ^ 2 = 1) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = s * U (n + 1) - U n) (j : ℕ) :
    U (6 * j + 1) = 1 ∧ U (6 * j + 3) = 0 ∧ U (6 * j + 5) = -1 := by
  have u2 : U 2 = s := by rw [show U 2 = s * U 1 - U 0 from hrec 0, h1, h0]; ring
  have u3 : U 3 = 0 := by rw [show U 3 = s * U 2 - U 1 from hrec 1, u2, h1]; linear_combination hs
  have u4 : U 4 = -s := by rw [show U 4 = s * U 3 - U 2 from hrec 2, u3, u2]; ring
  have u5 : U 5 = -1 := by
    rw [show U 5 = s * U 4 - U 3 from hrec 3, u4, u3]; linear_combination (-1 : ℂ) * hs
  have u6 : U 6 = 0 := by rw [show U 6 = s * U 5 - U 4 from hrec 4, u5, u4]; ring
  have u7 : U 7 = 1 := by rw [show U 7 = s * U 6 - U 5 from hrec 5, u6, u5]; ring
  have per := OMA.shift U s 6 hrec (u6.trans h0.symm) (u7.trans h1.symm) j
  exact ⟨(per 1).trans h1, (per 3).trans u3, (per 5).trans u5⟩

private lemma OMA.seq2 (U : ℕ → ℂ) (s : ℂ) (hs : s ^ 2 = 2) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = s * U (n + 1) - U n) (j : ℕ) :
    U (8 * j + 1) = 1 ∧ U (8 * j + 3) = 1 ∧ U (8 * j + 5) = -1 ∧ U (8 * j + 7) = -1 := by
  have u2 : U 2 = s := by rw [show U 2 = s * U 1 - U 0 from hrec 0, h1, h0]; ring
  have u3 : U 3 = 1 := by rw [show U 3 = s * U 2 - U 1 from hrec 1, u2, h1]; linear_combination hs
  have u4 : U 4 = 0 := by rw [show U 4 = s * U 3 - U 2 from hrec 2, u3, u2]; ring
  have u5 : U 5 = -1 := by rw [show U 5 = s * U 4 - U 3 from hrec 3, u4, u3]; ring
  have u6 : U 6 = -s := by rw [show U 6 = s * U 5 - U 4 from hrec 4, u5, u4]; ring
  have u7 : U 7 = -1 := by
    rw [show U 7 = s * U 6 - U 5 from hrec 5, u6, u5]; linear_combination (-1 : ℂ) * hs
  have u8 : U 8 = 0 := by rw [show U 8 = s * U 7 - U 6 from hrec 6, u7, u6]; ring
  have u9 : U 9 = 1 := by rw [show U 9 = s * U 8 - U 7 from hrec 7, u8, u7]; ring
  have per := OMA.shift U s 8 hrec (u8.trans h0.symm) (u9.trans h1.symm) j
  exact ⟨(per 1).trans h1, (per 3).trans u3, (per 5).trans u5, (per 7).trans u7⟩

private lemma OMA.seq3 (U : ℕ → ℂ) (s : ℂ) (hs : s ^ 2 = 3) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = s * U (n + 1) - U n) (j : ℕ) :
    U (12 * j + 1) = 1 ∧ U (12 * j + 3) = 2 ∧ U (12 * j + 5) = 1 ∧ U (12 * j + 7) = -1 ∧
      U (12 * j + 9) = -2 ∧ U (12 * j + 11) = -1 := by
  have u2 : U 2 = s := by rw [show U 2 = s * U 1 - U 0 from hrec 0, h1, h0]; ring
  have u3 : U 3 = 2 := by rw [show U 3 = s * U 2 - U 1 from hrec 1, u2, h1]; linear_combination hs
  have u4 : U 4 = s := by rw [show U 4 = s * U 3 - U 2 from hrec 2, u3, u2]; ring
  have u5 : U 5 = 1 := by rw [show U 5 = s * U 4 - U 3 from hrec 3, u4, u3]; linear_combination hs
  have u6 : U 6 = 0 := by rw [show U 6 = s * U 5 - U 4 from hrec 4, u5, u4]; ring
  have u7 : U 7 = -1 := by rw [show U 7 = s * U 6 - U 5 from hrec 5, u6, u5]; ring
  have u8 : U 8 = -s := by rw [show U 8 = s * U 7 - U 6 from hrec 6, u7, u6]; ring
  have u9 : U 9 = -2 := by
    rw [show U 9 = s * U 8 - U 7 from hrec 7, u8, u7]; linear_combination (-1 : ℂ) * hs
  have u10 : U 10 = -s := by rw [show U 10 = s * U 9 - U 8 from hrec 8, u9, u8]; ring
  have u11 : U 11 = -1 := by
    rw [show U 11 = s * U 10 - U 9 from hrec 9, u10, u9]; linear_combination (-1 : ℂ) * hs
  have u12 : U 12 = 0 := by rw [show U 12 = s * U 11 - U 10 from hrec 10, u11, u10]; ring
  have u13 : U 13 = 1 := by rw [show U 13 = s * U 12 - U 11 from hrec 11, u12, u11]; ring
  have per := OMA.shift U s 12 hrec (u12.trans h0.symm) (u13.trans h1.symm) j
  exact ⟨(per 1).trans h1, (per 3).trans u3, (per 5).trans u5, (per 7).trans u7, (per 9).trans u9,
    (per 11).trans u11⟩

private lemma OMA.setup (ρ ρ' s c : ℂ) (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (hs : s ^ 2 = c)
    (hc : c ≠ 4) :
    ∃ U : ℕ → ℂ, (∀ n, U n = (ρ ^ n - ρ' ^ n) / (ρ - ρ')) ∧ U 0 = 0 ∧ U 1 = 1 ∧
      ∀ n, U (n + 2) = s * U (n + 1) - U n := by
  have hne : ρ ≠ ρ' := by
    intro h
    subst h
    apply hc
    rw [← hs, ← h1]
    linear_combination 4 * h2
  obtain ⟨u0, u1, urec⟩ := OMA.urec ρ ρ' s h1 h2 hne
  exact ⟨fun n => (ρ ^ n - ρ' ^ n) / (ρ - ρ'), fun _ => rfl, u0, u1, urec⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2 hev s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨U, hU, h0, h1', hrec⟩ := OMA.setup ρ ρ' s 1 h1 h2 hs2 (by norm_num)
    have key := OMA.seq1 U s hs2 h0 h1' hrec
    obtain ⟨t, ht⟩ := hev
    rw [← hU (k - 1)]
    obtain ⟨j, hj | hj | hj⟩ : ∃ j, t = 3 * j + 1 ∨ t = 3 * j + 2 ∨ t = 3 * j + 3 :=
      ⟨(t - 1) / 3, by omega⟩
    · have e : k - 1 = 6 * j + 1 := by omega
      have m : k % 6 = 2 := by omega
      rw [e, (key j).1]
      simp [m]
    · have e : k - 1 = 6 * j + 3 := by omega
      have m : k % 6 = 4 := by omega
      rw [e, (key j).2.1]
      simp [m]
    · have e : k - 1 = 6 * j + 5 := by omega
      have m : k % 6 = 0 := by omega
      rw [e, (key j).2.2]
      simp [m]
  · intro k hk2 hev s hs ρ ρ' h1 h2
    have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · exact hr
      · rw [neg_sq]; exact hr
    obtain ⟨U, hU, h0, h1', hrec⟩ := OMA.setup ρ ρ' s 2 h1 h2 hs2 (by norm_num)
    have key := OMA.seq2 U s hs2 h0 h1' hrec
    obtain ⟨t, ht⟩ := hev
    rw [← hU (k - 1)]
    obtain ⟨j, hj | hj | hj | hj⟩ :
        ∃ j, t = 4 * j + 1 ∨ t = 4 * j + 2 ∨ t = 4 * j + 3 ∨ t = 4 * j + 4 := ⟨(t - 1) / 4, by omega⟩
    · have e : k - 1 = 8 * j + 1 := by omega
      have m : k % 8 = 2 := by omega
      rw [e, (key j).1]
      simp [m]
    · have e : k - 1 = 8 * j + 3 := by omega
      have m : k % 8 = 4 := by omega
      rw [e, (key j).2.1]
      simp [m]
    · have e : k - 1 = 8 * j + 5 := by omega
      have m : k % 8 = 6 := by omega
      rw [e, (key j).2.2.1]
      simp [m]
    · have e : k - 1 = 8 * j + 7 := by omega
      have m : k % 8 = 0 := by omega
      rw [e, (key j).2.2.2]
      simp [m]
  · intro k hk2 hev s hs ρ ρ' h1 h2
    have hr : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · exact hr
      · rw [neg_sq]; exact hr
    obtain ⟨U, hU, h0, h1', hrec⟩ := OMA.setup ρ ρ' s 3 h1 h2 hs2 (by norm_num)
    have key := OMA.seq3 U s hs2 h0 h1' hrec
    obtain ⟨t, ht⟩ := hev
    rw [← hU (k - 1)]
    obtain ⟨j, hj | hj | hj | hj | hj | hj⟩ :
        ∃ j, t = 6 * j + 1 ∨ t = 6 * j + 2 ∨ t = 6 * j + 3 ∨ t = 6 * j + 4 ∨ t = 6 * j + 5 ∨
          t = 6 * j + 6 := ⟨(t - 1) / 6, by omega⟩
    · have e : k - 1 = 12 * j + 1 := by omega
      have m : k % 12 = 2 := by omega
      rw [e, (key j).1]
      simp [m]
    · have e : k - 1 = 12 * j + 3 := by omega
      have m : k % 12 = 4 := by omega
      rw [e, (key j).2.1]
      simp [m]
    · have e : k - 1 = 12 * j + 5 := by omega
      have m : k % 12 = 6 := by omega
      rw [e, (key j).2.2.1]
      simp [m]
    · have e : k - 1 = 12 * j + 7 := by omega
      have m : k % 12 = 8 := by omega
      rw [e, (key j).2.2.2.1]
      simp [m]
    · have e : k - 1 = 12 * j + 9 := by omega
      have m : k % 12 = 10 := by omega
      rw [e, (key j).2.2.2.2.1]
      simp [m]
    · have e : k - 1 = 12 * j + 11 := by omega
      have m : k % 12 = 0 := by omega
      rw [e, (key j).2.2.2.2.2]
      simp [m]
