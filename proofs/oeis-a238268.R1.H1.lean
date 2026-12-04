import OMAReductions.R_oeis_a238268_R1

namespace OMA.R_oeis_a238268_R1_Sol

private def noDivUpTo (m : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 1 => (d + 1 == m || m % (d + 1) != 0) && noDivUpTo m d

private lemma noDivUpTo_spec (m k d : ℕ) (h : noDivUpTo m k = true)
    (hd2 : 2 ≤ d) (hdk : d ≤ k) (hdm : d ≠ m) : m % d ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [noDivUpTo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · rcases h.1 with heq | hne
        · exact absurd heq hdm
        · exact hne
      · exact ih h.2 (by omega)

private def isPrimeB (m : ℕ) : Bool :=
  (2 ≤ m) && noDivUpTo m 17

private lemma isPrimeB_sound (m : ℕ) (hm : m ≤ 300) (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hpos : 0 < m := by omega
  have hd_prime : m.minFac.Prime := Nat.minFac_prime hm1
  have hd2 : 2 ≤ m.minFac := hd_prime.two_le
  have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hd_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hpos hnp
  have hd_le : m.minFac ≤ 17 := by nlinarith
  have hd_ne : m.minFac ≠ m := by nlinarith
  have hmod : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  exact noDivUpTo_spec m 17 m.minFac h.2 hd2 hd_le hd_ne hmod

private def isPPB (m : ℕ) : Bool :=
  isPrimeB m || ((m % 2 == 0) && isPrimeB (m / 2))

private lemma isPPB_sound (m : ℕ) (hm : m ≤ 300) (h : isPPB m = true) :
    OMA.S_oeis_a238268.PP m := by
  simp only [isPPB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with hp | ⟨heven, hp2⟩
  · exact Or.inl (isPrimeB_sound m hm hp)
  · right
    refine ⟨m / 2, isPrimeB_sound (m / 2) (by omega) hp2, ?_⟩
    omega

private def hasDecompUp (n a : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => ((a ≤ n) && isPPB a && isPPB (n - a)) || hasDecompUp n (a + 1) fuel

private lemma hasDecompUp_sound (n a fuel : ℕ) (hn : n ≤ 300)
    (h : hasDecompUp n a fuel = true) :
    ∃ x y : ℕ, OMA.S_oeis_a238268.PP x ∧ OMA.S_oeis_a238268.PP y ∧ n = x + y := by
  induction fuel generalizing a with
  | zero => simp [hasDecompUp] at h
  | succ fuel ih =>
    simp only [hasDecompUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨han, ha⟩, hb⟩ | hrest
    · exact ⟨a, n - a, isPPB_sound a (by omega) ha, isPPB_sound (n - a) (by omega) hb, by omega⟩
    · exact ih (a + 1) hrest

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => hasDecompUp lo 2 lo && checkRange (lo + 1) count

private lemma checkRange_sound (lo count n : ℕ) (h : checkRange lo count = true)
    (hlo : lo ≤ n) (hhi : n < lo + count) :
    hasDecompUp n 2 n = true := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private lemma check_all : checkRange 4 297 = true := by
  decide +kernel

end OMA.R_oeis_a238268_R1_Sol

theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n hle hge
  have hdec := OMA.R_oeis_a238268_R1_Sol.checkRange_sound 4 297 n
    OMA.R_oeis_a238268_R1_Sol.check_all hge (by omega)
  exact OMA.R_oeis_a238268_R1_Sol.hasDecompUp_sound n 2 n hle hdec
