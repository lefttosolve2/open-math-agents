import OMAReductions.R_oeis_a100801_R1

open OMA.S_oeis_a100801

private def digsumB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 0 else m % 10 + digsumB fuel (m / 10)

private lemma digsumB_eq : ∀ (fuel m : ℕ), m < 10 ^ fuel → digsumB fuel m = (Nat.digits 10 m).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [digsumB]
  | succ fuel ih =>
    intro m hm
    simp only [digsumB]
    split_ifs with hm0
    · subst hm0; simp
    · have hlt : m / 10 < 10 ^ fuel := by
        have : 10 ^ (fuel + 1) = 10 * 10 ^ fuel := by ring
        omega
      rw [Nat.digits_def' (by omega) (by omega), List.sum_cons, ih (m / 10) hlt]

private def stepB (m : ℕ) : ℕ := m + digsumB 6 m

private lemma stepB_eq (m : ℕ) (hm : m < 10 ^ 6) : stepB m = digitSumStep m := by
  unfold stepB digitSumStep
  rw [digsumB_eq 6 m hm]

private def runCheck (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x % n = 0)
  | fuel + 1, x => decide (x < 10 ^ 6) && runCheck n fuel (stepB x)

private lemma runCheck_sound (n : ℕ) : ∀ (fuel x : ℕ),
    runCheck n fuel x = true → n ∣ digitSumStep^[fuel] x := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [runCheck, decide_eq_true_eq] at h
    exact Nat.dvd_of_mod_eq_zero h
  | succ f ih =>
    intro x h
    simp only [runCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, ← stepB_eq x h.1]
    exact ih (stepB x) h.2

private def witnesses : List ℕ := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 32, 3, 12, 36, 3, 31, 10, 2, 71, 8,
  8, 8, 11, 8, 67, 8, 3, 35, 35, 10, 31, 53, 22, 45, 38, 4, 59, 70, 44, 27,
  27, 19, 44, 36, 5, 14, 47, 42, 33, 66, 16, 33, 42, 11, 105, 151, 5, 92, 69, 7,
  7, 48, 6, 23, 20, 22, 7, 62, 22, 145, 7, 7, 20, 7, 58, 7, 184, 44, 68, 108,
  8, 114, 114, 33, 182, 80, 11, 159, 80, 9, 276, 46, 11, 26, 60, 37, 155, 26, 19, 307,
  212, 13, 123, 158, 13, 98, 265, 11, 35, 32, 56, 32, 13, 56, 52, 32, 12, 13, 113, 34,
  32, 84, 34, 41, 32, 13, 97, 188, 103, 13, 58, 13, 148, 13, 14, 272, 103, 13, 359, 356,
  111, 13, 96, 27, 64, 13, 38, 355, 13, 47, 296, 102, 29, 13, 47, 38, 38, 233, 40, 351,
  38, 15, 239, 121, 91, 13, 47, 78, 178, 448, 16, 189, 47, 53, 82, 152, 17, 82, 359, 17,
  127, 263, 17, 38, 120, 103, 173, 88, 33, 53, 99, 105, 99, 213, 92, 444, 479, 133, 395, 348
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: rest => decide (0 < k) && runCheck n k n && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List ℕ),
    checkFrom i L = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n := by
  intro i L
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons k tl ih =>
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hkpos, hrun⟩, hrest⟩
    by_cases hni : n = i
    · subst hni; exact ⟨k, hkpos, runCheck_sound n k n hrun⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 1 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 200 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a100801_R1.H1 := by
  intro n hpos hle
  have h := checkFrom_sound 1 witnesses witnesses_ok n hpos
  rw [witnesses_len] at h
  exact h (by omega)
