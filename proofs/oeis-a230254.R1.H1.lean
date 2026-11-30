import OMAReductions.R_oeis_a230254_R1

-- Problem: Step H1 of A230254
-- Credit: @abjiang22

private def checkOdd (m d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if m < d * d then true
    else if m % d == 0 then false
    else checkOdd m (d + 2) fuel

private lemma checkOdd_sound (m d fuel : ℕ) (hd : d % 2 = 1)
    (hprev : ∀ x, 2 ≤ x → x < d → ¬ x ∣ m) (h2 : ¬ 2 ∣ m)
    (h : checkOdd m d fuel = true) :
    ∀ x, 2 ≤ x → x * x ≤ m → ¬ x ∣ m := by
  induction fuel generalizing d with
  | zero => simp [checkOdd] at h
  | succ fuel ih =>
    simp only [checkOdd] at h
    by_cases hlt : m < d * d
    · intro x hx hsq
      have : x < d := by nlinarith
      exact hprev x hx this
    · simp only [hlt, ↓reduceIte] at h
      by_cases hdiv : m % d = 0
      · simp [hdiv] at h
      · have hdivb : (m % d == 0) = false := beq_false_of_ne hdiv
        simp only [hdivb, Bool.false_eq_true, ↓reduceIte] at h
        apply ih (d + 2) (by omega)
        · intro x hx hxd
          by_cases h1 : x < d
          · exact hprev x hx h1
          · by_cases h2x : x = d
            · subst h2x
              intro hdv
              exact hdiv (Nat.dvd_iff_mod_eq_zero.mp hdv)
            · have h3 : x = d + 1 := by omega
              subst h3
              intro hdv
              have : 2 ∣ d + 1 := by omega
              exact h2 (dvd_trans this hdv)
        · exact h

private def isPrimeFast (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 then true
  else if m % 2 == 0 then false
  else checkOdd m 3 130

private lemma isPrimeFast_sound (m : ℕ) (h : isPrimeFast m = true) : Nat.Prime m := by
  simp only [isPrimeFast] at h
  by_cases hlt : m < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    by_cases h2 : m = 2
    · subst h2; exact Nat.prime_two
    · have h2b : (m == 2) = false := beq_false_of_ne h2
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hev : m % 2 = 0
      · simp [hev] at h
      · have hevb : (m % 2 == 0) = false := beq_false_of_ne hev
        simp only [hevb, Bool.false_eq_true, ↓reduceIte] at h
        have hnd2 : ¬ 2 ∣ m := fun hd => hev (Nat.dvd_iff_mod_eq_zero.mp hd)
        have hno := checkOdd_sound m 3 130 (by decide)
          (fun x hx hlt3 => by
            have : x = 2 := by omega
            subst this
            exact hnd2) hnd2 h
        by_contra hnp
        have hmf := Nat.minFac_sq_le_self (by omega) hnp
        have hmf2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
        exact hno m.minFac hmf2 (by simpa [sq] using hmf) (Nat.minFac_dvd m)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let q := n - p
    (p ≤ n) && isPrimeFast p && (((p + 1) * q) % 2 == 0) &&
      isPrimeFast ((p + 1) * q / 2 + 1) && checkAll (n + 1) ps

private lemma checkAll_sound (start : ℕ) (ps : List ℕ) (h : checkAll start ps = true) :
    ∀ n, start ≤ n → n < start + ps.length →
      ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  induction ps generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons p ps ih =>
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hle, hp⟩, hdiv⟩, hval⟩, hrest⟩
    intro n h1 h2
    by_cases hEq : n = start
    · subst hEq
      exact ⟨p, n - p, Nat.add_sub_of_le hle, isPrimeFast_sound p hp,
        Nat.dvd_of_mod_eq_zero hdiv, isPrimeFast_sound _ hval⟩
    · exact ih (start + 1) hrest n (by omega) (by simp at h2; omega)

private def chunk1 : List ℕ :=
[
  3, 3, 2, 5, 3, 3, 2, 3, 3, 11, 2, 5, 7, 3, 3, 5, 7, 3, 2, 3, 3, 5, 2, 5, 11,
  3, 2, 5, 3, 3, 7, 7, 3, 5, 3, 3, 19, 5, 2, 11, 3, 29, 2, 3, 11, 11, 2, 3, 7, 3,
  2, 5, 3, 3, 11, 3, 47, 13, 11, 11, 7, 5, 2, 7, 3, 5, 2, 3, 3, 11, 2, 5, 7, 3, 3,
  5, 7, 3, 19, 11, 3, 5, 2, 11, 11, 3, 47, 7, 3, 3, 2, 5, 23, 5, 3, 3, 7, 3, 2, 13,
  7, 59, 2, 5, 3, 5, 2, 11, 7, 11, 3, 5, 3, 3, 11, 3, 47, 5, 2, 3, 19, 19, 11, 5, 3,
  5, 2, 3, 11, 11, 2, 17, 11, 3, 3, 11, 79, 3, 2, 3, 3, 5, 7, 17, 11, 3, 2, 5, 23, 11,
  2, 7, 3, 5, 3, 3, 7, 3, 2, 13, 11, 47, 19, 5, 3, 13, 7, 3, 7, 23, 47, 7, 3, 3, 23,
  3, 59, 11, 2, 11, 7, 5, 2, 5, 11, 3, 2, 17, 3, 11, 3, 5, 7, 3, 11, 7, 7, 3, 19, 3
]

private lemma chunk1_ok : checkAll 4 chunk1 = true := by decide +kernel

private lemma chunk1_len : chunk1.length = 200 := by decide +kernel

private def chunk2 : List ℕ :=
[
  47, 5, 2, 3, 23, 5, 2, 5, 3, 3, 7, 5, 11, 11, 3, 3, 7, 7, 2, 13, 3, 5, 2, 3, 11,
  5, 19, 3, 11, 3, 2, 5, 3, 29, 31, 7, 59, 5, 3, 41, 11, 7, 2, 5, 3, 5, 2, 5, 3, 11,
  2, 5, 7, 3, 11, 7, 7, 5, 7, 3, 3, 7, 2, 5, 11, 7, 107, 17, 7, 3, 2, 5, 3, 11, 19,
  5, 7, 3, 2, 23, 3, 59, 7, 3, 3, 5, 2, 3, 19, 11, 2, 7, 3, 5, 11, 3, 47, 11, 3, 3,
  11, 7, 2, 5, 11, 3, 2, 3, 3, 29, 7, 17, 7, 5, 3, 7, 19, 11, 11, 3, 3, 19, 2, 5, 43,
  3, 47, 7, 3, 3, 2, 5, 11, 5, 19, 3, 59, 3, 11, 11, 3, 5, 11, 7, 3, 5, 2, 5, 7, 3,
  47, 5, 19, 3, 11, 5, 359, 5, 2, 11, 7, 7, 2, 5, 11, 3, 7, 11, 3, 13, 3, 47, 19, 5, 3,
  5, 7, 3, 2, 3, 11, 17, 2, 3, 19, 3, 47, 11, 11, 11, 7, 5, 3, 13, 131, 23, 79, 3, 2, 13
]

private lemma chunk2_ok : checkAll 204 chunk2 = true := by decide +kernel

private lemma chunk2_len : chunk2.length = 200 := by decide +kernel

private def chunk3 : List ℕ :=
[
  19, 5, 2, 3, 3, 5, 2, 17, 7, 3, 2, 5, 3, 3, 59, 13, 59, 5, 2, 11, 7, 17, 71, 17, 11,
  3, 2, 3, 3, 41, 3, 5, 11, 5, 179, 5, 7, 3, 2, 3, 3, 5, 3, 5, 23, 17, 2, 7, 11, 29,
  7, 17, 3, 7, 3, 11, 79, 13, 2, 11, 11, 5, 11, 3, 71, 11, 79, 3, 7, 3, 2, 7, 3, 11, 11,
  3, 107, 5, 7, 11, 19, 7, 2, 5, 3, 5, 2, 3, 11, 13, 2, 5, 43, 11, 3, 5, 7, 3, 2, 11,
  83, 7, 2, 3, 23, 3, 47, 7, 3, 3, 2, 5, 47, 11, 3, 3, 7, 5, 3, 13, 7, 107, 2, 3, 3,
  7, 47, 5, 31, 3, 3, 7, 19, 3, 11, 7, 47, 5, 2, 71, 31, 5, 3, 5, 3, 3, 2, 3, 71, 11,
  2, 137, 11, 3, 23, 5, 7, 3, 7, 11, 3, 17, 7, 3, 11, 5, 2, 5, 19, 11, 2, 7, 11, 7, 3,
  3, 7, 7, 23, 11, 3, 5, 2, 5, 3, 5, 2, 5, 7, 3, 11, 79, 3, 5, 19, 3, 59, 5, 7, 3
]

private lemma chunk3_ok : checkAll 404 chunk3 = true := by decide +kernel

private lemma chunk3_len : chunk3.length = 200 := by decide +kernel

private def chunk4 : List ℕ :=
[
  7, 5, 2, 13, 11, 3, 47, 3, 11, 11, 2, 5, 7, 3, 3, 13, 19, 3, 43, 11, 23, 5, 2, 3, 19,
  5, 179, 5, 3, 11, 11, 17, 71, 7, 83, 11, 19, 3, 3, 11, 3, 17, 2, 3, 3, 5, 19, 3, 11, 3,
  3, 5, 3, 11, 23, 7, 47, 7, 2, 3, 11, 7, 2, 5, 11, 5, 107, 5, 11, 13, 2, 5, 7, 5, 11,
  7, 7, 5, 2, 3, 23, 7, 3, 11, 19, 3, 2, 17, 7, 3, 2, 7, 11, 13, 19, 5, 59, 5, 2, 11,
  7, 29, 7, 3, 23, 5, 2, 11, 23, 43, 2, 5, 3, 3, 11, 3, 419, 7, 3, 11, 43, 5, 2, 11, 3,
  3, 2, 5, 3, 23, 7, 137, 7, 11, 3, 5, 19, 47, 23, 3, 3, 5, 2, 3, 11, 3, 2, 5, 3, 23,
  2, 5, 167, 7, 3, 17, 19, 5, 11, 11, 3, 5, 7, 5, 3, 5, 2, 11, 7, 19, 3, 5, 11, 3, 11,
  3, 107, 11, 2, 29, 7, 5, 3, 5, 3, 17, 127, 7, 3, 19, 3, 5, 23, 5, 11, 5, 67, 3, 2, 3
]

private lemma chunk4_ok : checkAll 604 chunk4 = true := by decide +kernel

private lemma chunk4_len : chunk4.length = 200 := by decide +kernel

private def chunk5 : List ℕ :=
[
  11, 37, 3, 3, 11, 3, 2, 7, 3, 3, 7, 37, 3, 5, 71, 17, 7, 3, 2, 23, 23, 29, 2, 5, 11,
  5, 19, 3, 7, 11, 2, 7, 3, 3, 19, 5, 59, 17, 11, 11, 11, 5, 11, 7, 11, 3, 7, 3, 3, 13,
  2, 5, 47, 3, 59, 13, 7, 11, 2, 3, 3, 7, 2, 47, 23, 3, 2, 7, 7, 3, 7, 17, 3, 5, 31,
  3, 47, 29, 2, 11, 23, 29, 2, 5, 83, 7, 7, 3, 7, 19, 3, 5, 3, 3, 11, 5, 179, 5, 7, 3,
  71, 7, 23, 5, 3, 5, 7, 5, 11, 11, 3, 5, 7, 11, 3, 11, 19, 5, 2, 19, 11, 7, 3, 5, 11,
  17, 47, 7, 7, 3, 2, 5, 3, 5, 3, 3, 7, 3, 3, 19, 47, 17, 43, 3, 11, 5, 2, 11, 11, 3,
  2, 5, 3, 5, 11, 3, 59, 11, 7, 29, 31, 7, 2, 5, 3, 3, 2, 19, 83, 31, 2, 17, 7, 3, 3,
  7, 59, 11, 2, 13, 11, 17, 7, 11, 31, 3, 2, 11, 3, 29, 2, 5, 3, 17, 11, 3, 19
]

private lemma chunk5_ok : checkAll 804 chunk5 = true := by decide +kernel

private lemma chunk5_len : chunk5.length = 197 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a230254_R1.H1 := by
  intro n hn1 hn2
  by_cases h1 : n < 204
  · exact checkAll_sound 4 chunk1 chunk1_ok n (by omega) (by rw [chunk1_len]; omega)
  · by_cases h2 : n < 404
    · exact checkAll_sound 204 chunk2 chunk2_ok n (by omega) (by rw [chunk2_len]; omega)
    · by_cases h3 : n < 604
      · exact checkAll_sound 404 chunk3 chunk3_ok n (by omega) (by rw [chunk3_len]; omega)
      · by_cases h4 : n < 804
        · exact checkAll_sound 604 chunk4 chunk4_ok n (by omega) (by rw [chunk4_len]; omega)
        · exact checkAll_sound 804 chunk5 chunk5_ok n (by omega) (by rw [chunk5_len]; omega)
