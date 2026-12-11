import OMAReductions.R_mse_1148543_R2

-- Proof of mse-1148543.R2.H2
-- Standalone kernel-verified divisor and wheel-6 primality witness table for 1000 <= p < 10000.

namespace OMA.P_mse_1148543_R2_H2

private def check6k (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (p % (6 * k + 5) != 0) && (p % (6 * k + 7) != 0) && check6k p k

private lemma check6k_sound (p : ℕ) :
    ∀ m, check6k p m = true →
      ∀ k, k < m → ¬ (6 * k + 5) ∣ p ∧ ¬ (6 * k + 7) ∣ p
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, h, k, hk => by
    simp only [check6k, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact check6k_sound p m h.2 k hlt
    · simpa only [Nat.dvd_iff_mod_eq_zero] using h.1

private def isPrimeWheel (steps p : ℕ) : Bool :=
  (5 ≤ p) && (p < (6 * steps + 5) * (6 * steps + 5)) &&
    (p % 2 != 0) && (p % 3 != 0) && check6k p steps

private lemma isPrimeWheel_sound (steps p : ℕ) (h : isPrimeWheel steps p = true) :
    Nat.Prime p := by
  simp only [isPrimeWheel, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp5, hplt⟩, h2⟩, h3⟩, h6⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hq_prime : p.minFac.Prime := Nat.minFac_prime hp1
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_sq : p.minFac * p.minFac ≤ p := by
    have hq_ne : p.minFac ≠ p := fun heq => hnp (heq ▸ hq_prime)
    have hq_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) hq_ne
    have hdiv_gt : 1 < p / p.minFac := by
      have hmul : p.minFac * (p / p.minFac) = p := Nat.mul_div_cancel' hq_dvd
      have hpos : 0 < p.minFac := hq_prime.pos
      by_contra hle
      have : p / p.minFac ≤ 1 := by omega
      have : p ≤ p.minFac := by
        calc p = p.minFac * (p / p.minFac) := hmul.symm
          _ ≤ p.minFac * 1 := Nat.mul_le_mul_left _ this
          _ = p.minFac := Nat.mul_one _
      omega
    have hle_div : p.minFac ≤ p / p.minFac :=
      Nat.minFac_le_of_dvd (by omega : 2 ≤ p / p.minFac) (Nat.div_dvd_of_dvd hq_dvd)
    calc p.minFac * p.minFac ≤ p.minFac * (p / p.minFac) := Nat.mul_le_mul_left _ hle_div
      _ = p := Nat.mul_div_cancel' hq_dvd
  have hq_lt_bound : p.minFac < 6 * steps + 5 := by
    by_contra hge
    have hge' : 6 * steps + 5 ≤ p.minFac := Nat.le_of_not_lt hge
    have : (6 * steps + 5) * (6 * steps + 5) ≤ p.minFac * p.minFac :=
      Nat.mul_le_mul hge' hge'
    omega
  have hq2 : p.minFac ≠ 2 := by
    intro heq
    rw [heq] at hq_dvd
    exact h2 (Nat.mod_eq_zero_of_dvd hq_dvd)
  have hq3 : p.minFac ≠ 3 := by
    intro heq
    rw [heq] at hq_dvd
    exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)
  have hq_not_even : ¬ 2 ∣ p.minFac := by
    intro hd
    rcases hq_prime.eq_one_or_self_of_dvd 2 hd with h1 | hself
    · omega
    · exact hq2 hself.symm
  have hq_not_three : ¬ 3 ∣ p.minFac := by
    intro hd
    rcases hq_prime.eq_one_or_self_of_dvd 3 hd with h1 | hself
    · omega
    · exact hq3 hself.symm
  have hq_ge2 : 2 ≤ p.minFac := hq_prime.two_le
  have hmod2 : p.minFac % 2 ≠ 0 := fun hm => hq_not_even (Nat.dvd_of_mod_eq_zero hm)
  have hmod3 : p.minFac % 3 ≠ 0 := fun hm => hq_not_three (Nat.dvd_of_mod_eq_zero hm)
  have hmod6 : p.minFac % 6 = 1 ∨ p.minFac % 6 = 5 := by omega
  rcases hmod6 with h1 | h5
  · have hq7 : 7 ≤ p.minFac := by omega
    have hk_lt : (p.minFac - 7) / 6 < steps := by omega
    have hq_eq : 6 * ((p.minFac - 7) / 6) + 7 = p.minFac := by omega
    exact (check6k_sound p steps h6 ((p.minFac - 7) / 6) hk_lt).2 (hq_eq.symm ▸ hq_dvd)
  · have hk_lt : p.minFac / 6 < steps := by omega
    have hq_eq : 6 * (p.minFac / 6) + 5 = p.minFac := by omega
    exact (check6k_sound p steps h6 (p.minFac / 6) hk_lt).1 (hq_eq.symm ▸ hq_dvd)

private def checkEntry (k code : ℕ) : Bool :=
  let p := 6 * k + 5
  let tag := code % 3
  let val := code / 3
  if tag == 0 then
    (1 < val) && (val < p) && (p % val == 0)
  else if tag == 1 then
    (1 < val) && (val < p + 2) && ((p + 2) % val == 0)
  else
    let r := p + (p + 2) - val
    (val < r) && (val != p) && isPrimeWheel 5 val && isPrimeWheel 23 r

private lemma checkEntry_sound (k code : ℕ) (h : checkEntry k code = true)
    (hp : (6 * k + 5).Prime) (hp2 : (6 * k + 5 + 2).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = (6 * k + 5) + ((6 * k + 5) + 2) ∧ q ≠ 6 * k + 5 := by
  dsimp only [checkEntry] at h
  by_cases ht0 : code % 3 = 0
  · simp only [ht0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases hp.eq_one_or_self_of_dvd (code / 3) (Nat.dvd_of_mod_eq_zero h.2) with h1 | hself <;> omega
  · by_cases ht1 : code % 3 = 1
    · simp only [ht1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases hp2.eq_one_or_self_of_dvd (code / 3) (Nat.dvd_of_mod_eq_zero h.2) with h1 | hself <;> omega
    · simp only [ht0, ht1, beq_iff_eq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨hlt, hne⟩, hq⟩, hr⟩ := h
      exact ⟨code / 3, 6 * k + 5 + (6 * k + 5 + 2) - code / 3,
        isPrimeWheel_sound 5 _ hq, isPrimeWheel_sound 23 _ hr,
        hlt, by omega, hne⟩

private def totalLen : List (List ℕ) → ℕ
  | [] => 0
  | c :: rest => c.length + totalLen rest

private def checkRange : ℕ → List ℕ → Bool
  | _, [] => true
  | k, code :: rest => checkEntry k code && checkRange (k + 1) rest

private lemma checkRange_sound :
    ∀ cs lo, checkRange lo cs = true →
      ∀ k, lo ≤ k → k < lo + cs.length →
        (6 * k + 5).Prime → (6 * k + 5 + 2).Prime →
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = (6 * k + 5) + ((6 * k + 5) + 2) ∧ q ≠ 6 * k + 5
  | [], _, _, _, hlo, hlt, _, _ => by simp at hlt; omega
  | code :: rest, lo, h, k, hlo, hlt, hp, hp2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact checkEntry_sound lo code h.1 hp hp2
    · apply checkRange_sound rest (lo + 1) h.2 k (by omega) _ hp hp2
      simp only [List.length_cons] at hlt
      omega

private def checkChunks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | lo, c :: rest => checkRange lo c && checkChunks (lo + c.length) rest

private lemma checkChunks_sound :
    ∀ cs lo, checkChunks lo cs = true →
      ∀ k, lo ≤ k → k < lo + totalLen cs →
        (6 * k + 5).Prime → (6 * k + 5 + 2).Prime →
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = (6 * k + 5) + ((6 * k + 5) + 2) ∧ q ≠ 6 * k + 5
  | [], _, _, _, hlo, hlt, _, _ => by simp [totalLen] at hlt; omega
  | c :: rest, lo, h, k, hlo, hlt, hp, hp2 => by
    simp only [checkChunks, Bool.and_eq_true] at h
    simp only [totalLen] at hlt
    by_cases hltc : k < lo + c.length
    · exact checkRange_sound c lo h.1 k hlo hltc hp hp2
    · exact checkChunks_sound rest (lo + c.length) h.2 k (by omega) (by omega) hp hp2

private def chunks : List (List ℕ) := [
  [21, 57, 16, 113, 15, 113, 51, 21, 113, 15, 113, 33, 87, 39, 15, 125, 22, 16, 34, 15, 57, 21, 33, 51, 15, 113, 39, 16, 21, 15, 22, 88, 16, 33, 15, 21, 70, 16, 113, 15, 51, 87, 21, 40, 15, 93, 161, 16, 113, 15, 143, 22, 39, 143, 15, 33, 21, 51, 57, 15, 88, 112, 16, 21, 15, 39, 33, 69, 52, 15, 21, 113, 16, 34, 15, 131, 93, 21, 39, 15, 113, 113, 16, 58, 15, 52, 111, 16, 33, 15, 69, 21, 16, 22, 15, 34, 57, 16, 21, 15],
  [22, 143, 16, 113, 15, 21, 34, 93, 51, 15, 33, 113, 21, 69, 15, 57, 113, 39, 88, 15, 113, 33, 16, 111, 15, 51, 21, 123, 87, 15, 39, 113, 33, 21, 15, 22, 69, 16, 93, 15, 21, 130, 51, 33, 15, 131, 113, 21, 94, 15, 34, 70, 16, 57, 15, 125, 39, 87, 113, 15, 111, 21, 16, 22, 15, 33, 161, 16, 21, 15, 129, 113, 57, 40, 15, 21, 33, 16, 58, 15, 113, 113, 21, 34, 15, 143, 87, 33, 125, 15, 125, 57, 16, 51, 15, 39, 21, 111, 33, 15],
  [93, 142, 16, 21, 15, 69, 161, 16, 39, 15, 21, 131, 16, 129, 15, 87, 34, 21, 113, 15, 33, 39, 16, 113, 15, 40, 22, 51, 69, 15, 125, 21, 16, 22, 15, 58, 124, 16, 21, 15, 22, 94, 33, 70, 15, 21, 112, 39, 57, 15, 123, 69, 21, 33, 15, 52, 129, 16, 125, 15, 39, 51, 93, 88, 15, 113, 21, 57, 22, 15, 130, 111, 16, 21, 15, 33, 113, 16, 51, 15, 21, 131, 16, 112, 15, 113, 33, 21, 125, 15, 40, 123, 16, 93, 15, 51, 22, 33, 161, 15],
  [125, 21, 87, 22, 15, 57, 52, 16, 21, 15, 22, 141, 39, 130, 15, 21, 40, 16, 124, 15, 69, 88, 21, 52, 15, 39, 34, 16, 113, 15, 33, 87, 123, 143, 15, 70, 21, 16, 39, 15, 52, 33, 129, 21, 15, 111, 51, 16, 34, 15, 21, 39, 33, 113, 15, 93, 130, 21, 141, 15, 87, 113, 57, 33, 15, 94, 69, 16, 40, 15, 34, 21, 159, 123, 15, 161, 131, 39, 21, 15, 51, 57, 111, 113, 15, 21, 93, 16, 125, 15, 39, 52, 21, 125, 15, 125, 33, 51, 131, 15],
  [57, 22, 16, 39, 15, 141, 21, 33, 22, 15, 125, 113, 69, 21, 15, 22, 39, 93, 33, 15, 21, 113, 16, 113, 15, 159, 113, 21, 129, 15, 113, 51, 16, 177, 15, 69, 22, 16, 57, 15, 33, 21, 39, 22, 15, 113, 40, 87, 21, 15, 22, 33, 141, 184, 15, 21, 111, 57, 69, 15, 160, 113, 21, 58, 15, 51, 88, 16, 39, 15, 113, 129, 16, 33, 15, 185, 21, 16, 159, 15, 34, 39, 51, 21, 15, 22, 131, 16, 113, 15, 21, 34, 177, 111, 15, 33, 123, 21, 40, 15],
  [125, 58, 16, 143, 15, 87, 33, 39, 125, 15, 93, 21, 16, 22, 15, 113, 51, 33, 21, 15, 39, 113, 16, 124, 15, 21, 131, 69, 33, 15, 111, 159, 21, 39, 15, 34, 143, 123, 113, 15, 113, 93, 16, 161, 15, 131, 21, 16, 22, 15, 33, 177, 57, 21, 15, 183, 143, 129, 58, 15, 21, 33, 16, 87, 15, 70, 160, 21, 34, 15, 113, 57, 33, 69, 15, 184, 22, 16, 123, 15, 125, 21, 16, 33, 15, 39, 113, 16, 21, 15, 57, 113, 87, 141, 15, 21, 69, 16, 39, 15],
  [129, 51, 21, 93, 15, 33, 113, 16, 131, 15, 177, 39, 16, 94, 15, 40, 21, 16, 51, 15, 125, 87, 16, 21, 15, 22, 201, 33, 57, 15, 21, 113, 16, 161, 15, 51, 184, 21, 33, 15, 141, 111, 69, 129, 15, 34, 22, 57, 202, 15, 39, 21, 51, 22, 15, 143, 34, 16, 21, 15, 33, 161, 16, 39, 15, 21, 57, 16, 143, 15, 113, 33, 21, 214, 15, 94, 39, 183, 111, 15, 40, 22, 33, 113, 15, 57, 21, 141, 69, 15, 159, 58, 16, 21, 15, 22, 93, 213, 88, 15],
  [21, 123, 39, 51, 15, 113, 40, 21, 87, 15, 58, 69, 16, 143, 15, 33, 22, 16, 142, 15, 51, 21, 16, 57, 15, 160, 33, 93, 21, 15, 22, 52, 16, 34, 15, 21, 113, 33, 183, 15, 113, 39, 21, 159, 15, 40, 143, 16, 33, 15, 143, 22, 111, 113, 15, 34, 21, 69, 93, 15, 201, 57, 16, 21, 15, 22, 87, 39, 213, 15, 21, 51, 129, 113, 15, 131, 113, 21, 160, 15, 39, 33, 16, 123, 15, 88, 22, 177, 51, 15, 113, 21, 33, 39, 15, 87, 159, 16, 21, 15],
  [22, 112, 16, 33, 15, 21, 39, 16, 131, 15, 34, 113, 21, 125, 15, 129, 52, 16, 57, 15, 93, 22, 51, 40, 15, 33, 21, 201, 141, 15, 94, 160, 39, 21, 15, 22, 33, 57, 112, 15, 21, 70, 16, 219, 15, 39, 177, 21, 113, 15, 52, 93, 16, 87, 15, 113, 51, 16, 33, 15, 183, 21, 16, 111, 15, 123, 161, 16, 21, 15, 22, 39, 69, 51, 15, 21, 34, 16, 113, 15, 33, 58, 21, 143, 15, 178, 214, 16, 40, 15, 51, 33, 16, 185, 15, 69, 21, 39, 22, 15],
  [111, 129, 33, 21, 15, 177, 123, 51, 143, 15, 21, 87, 16, 33, 15, 130, 219, 21, 69, 15, 34, 183, 141, 39, 15, 125, 237, 16, 113, 15, 88, 21, 57, 22, 15, 33, 39, 111, 21, 15, 87, 51, 16, 161, 15, 21, 33, 123, 125, 15, 113, 57, 21, 34, 15, 159, 70, 33, 51, 15, 113, 201, 39, 113, 15, 143, 21, 16, 33, 15, 57, 113, 16, 21, 15, 39, 58, 16, 131, 15, 21, 213, 183, 202, 15, 94, 34, 21, 39, 15, 33, 113, 51, 113, 15, 58, 22, 16, 87, 15],
  [142, 21, 16, 22, 15, 237, 93, 16, 21, 15, 69, 111, 33, 220, 15, 21, 141, 16, 40, 15, 52, 179, 21, 33, 15, 70, 51, 39, 201, 15, 129, 22, 16, 69, 15, 113, 21, 93, 22, 15, 39, 34, 16, 21, 15, 33, 57, 16, 111, 15, 21, 161, 213, 39, 15, 113, 33, 21, 131, 15, 51, 159, 219, 141, 15, 57, 39, 33, 93, 15, 123, 21, 16, 129, 15, 88, 113, 51, 21, 15, 22, 113, 177, 40, 15, 21, 220, 16, 52, 15, 58, 131, 21, 113, 15, 201, 34, 16, 125, 15],
  [33, 22, 69, 57, 15, 39, 21, 16, 22, 15, 141, 33, 16, 21, 15, 22, 129, 16, 39, 15, 21, 178, 33, 213, 15, 69, 131, 21, 51, 15, 93, 39, 16, 33, 15, 219, 22, 16, 124, 15, 34, 21, 16, 87, 15, 51, 221, 16, 21, 15, 22, 34, 123, 268, 15, 21, 52, 39, 125, 15, 57, 93, 21, 237, 15, 183, 33, 159, 143, 15, 39, 69, 87, 34, 15, 249, 21, 33, 22, 15, 178, 113, 16, 21, 15, 22, 70, 16, 33, 15, 21, 88, 93, 123, 15, 34, 39, 21, 57, 15],
  [177, 87, 129, 179, 15, 113, 22, 16, 219, 15, 33, 21, 16, 51, 15, 113, 130, 57, 21, 15, 159, 33, 39, 93, 15, 21, 183, 16, 34, 15, 51, 143, 21, 111, 15, 39, 57, 16, 113, 15, 69, 22, 237, 33, 15, 129, 21, 51, 39, 15, 34, 141, 16, 21, 15, 57, 131, 16, 249, 15, 21, 39, 16, 69, 15, 33, 113, 21, 238, 15, 111, 143, 267, 159, 15, 123, 33, 16, 40, 15, 58, 21, 16, 22, 15, 93, 69, 33, 21, 15, 22, 40, 16, 57, 15, 21, 201, 16, 33, 15],
  [39, 70, 21, 125, 15, 34, 161, 111, 160, 15, 125, 22, 57, 39, 15, 51, 21, 87, 177, 15, 33, 237, 16, 21, 15, 22, 39, 16, 113, 15, 21, 33, 51, 125, 15, 113, 213, 21, 34, 15, 113, 249, 33, 40, 15, 141, 87, 93, 183, 15, 57, 21, 39, 33, 15, 69, 40, 123, 21, 15, 22, 267, 16, 201, 15, 21, 51, 16, 184, 15, 70, 34, 21, 113, 15, 33, 142, 177, 39, 15, 125, 111, 16, 51, 15, 202, 21, 16, 57, 15, 143, 39, 141, 21, 15, 22, 250, 33, 123, 15],
  [21, 69, 16, 113, 15, 185, 113, 21, 33, 15, 383, 52, 16, 58, 15, 34, 22, 39, 111, 15, 268, 21, 16, 22, 15, 124, 57, 219, 21, 15, 33, 130, 159, 87, 15, 21, 177, 16, 125, 15, 93, 33, 21, 39, 15, 57, 113, 69, 34, 15, 267, 51, 33, 113, 15, 111, 21, 16, 22, 15, 129, 143, 87, 21, 15, 22, 291, 16, 51, 15, 21, 93, 16, 40, 15, 178, 323, 21, 213, 15, 123, 34, 39, 57, 15, 33, 141, 16, 125, 15, 184, 21, 111, 69, 15, 39, 33, 201, 21, 15]
]

private lemma chunks_len : totalLen chunks = 1500 := rfl

private lemma chunks_ok : checkChunks 166 chunks = true := by decide

theorem main : OMA.R_mse_1148543_R2.H2 := by
  intro p hp hp2 h12 hlo hhi
  have hnot2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | hself <;> omega
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
  have hnot3' : ¬ 3 ∣ (p + 2) := by
    intro hd
    rcases hp2.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
  have hm2 : p % 2 = 1 := by
    have : p % 2 ≠ 0 := fun hm => hnot2 (Nat.dvd_of_mod_eq_zero hm)
    omega
  have hm3 : p % 3 = 2 := by
    have h1 : p % 3 ≠ 0 := fun hm => hnot3 (Nat.dvd_of_mod_eq_zero hm)
    have h2 : (p + 2) % 3 ≠ 0 := fun hm => hnot3' (Nat.dvd_of_mod_eq_zero hm)
    omega
  have hmod6 : p % 6 = 5 := by omega
  have hk_eq : 6 * (p / 6) + 5 = p := by omega
  have hres := checkChunks_sound chunks 166 chunks_ok (p / 6) (by omega)
    (by rw [chunks_len]; omega) (hk_eq.symm ▸ hp) (hk_eq.symm ▸ hp2)
  simpa only [hk_eq] using hres

end OMA.P_mse_1148543_R2_H2

theorem OMA.solution : OMA.R_mse_1148543_R2.H2 :=
  OMA.P_mse_1148543_R2_H2.main
