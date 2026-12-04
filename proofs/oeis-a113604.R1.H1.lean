import OMAReductions.R_oeis_a113604_R1

-- Step oeis-a113604.R1.H1: hypothesis H1 of reduction oeis-a113604.R1
-- Credit: @pankajarm
-- H1 := ∀ n : ℕ, n ≤ 200 → 1 ≤ n → vanishes n → 3 ∣ n

namespace OMA_oeis_a113604_R1_H1

open OMA.S_oeis_a113604

private def dsum3 (k : ℕ) : ℕ :=
  k % 10 + (k / 10) % 10 + (k / 100) % 10

private lemma digits_sum_eq_dsum3 (k : ℕ) (hk : k < 1000) :
    (Nat.digits 10 k).sum = dsum3 k := by
  unfold dsum3
  by_cases h0 : k = 0
  · subst h0; decide
  · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h0), List.sum_cons]
    by_cases h1 : k / 10 = 0
    · rw [h1]; simp; omega
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h1), List.sum_cons]
      have hdiv : k / 10 / 10 = k / 100 := by omega
      rw [hdiv]
      by_cases h2 : k / 100 = 0
      · rw [h2]; simp
      · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h2), List.sum_cons]
        have h3 : k / 100 / 10 = 0 := by omega
        rw [h3]; simp; omega

private def fFast (k : ℕ) : ℕ := k + dsum3 k

private lemma fFast_eq_f (k : ℕ) (hk : k < 1000) : fFast k = f k := by
  unfold fFast f
  rw [digits_sum_eq_dsum3 k hk]

private def isPrimeSmall (p : ℕ) : Bool :=
  Nat.ble 2 p &&
  (Nat.beq p 2 || Nat.beq (p % 2) 0 == false) &&
  (Nat.beq p 3 || Nat.beq (p % 3) 0 == false) &&
  (Nat.beq p 5 || Nat.beq (p % 5) 0 == false) &&
  (Nat.beq p 7 || Nat.beq (p % 7) 0 == false) &&
  (Nat.beq p 11 || Nat.beq (p % 11) 0 == false) &&
  (Nat.beq p 13 || Nat.beq (p % 13) 0 == false) &&
  (Nat.beq p 17 || Nat.beq (p % 17) 0 == false)

private lemma isPrimeSmall_sound (p : ℕ) (hp : p < 361) (h : isPrimeSmall p = true) :
    p.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
    beq_iff_eq, Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h2, hd2⟩, hd3⟩, hd5⟩, hd7⟩, hd11⟩, hd13⟩, hd17⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro m hm_ge2 hm_sqrt hm_dvd
  have hm_sq : m * m ≤ p := (Nat.le_sqrt).mp hm_sqrt
  have hmin_le : m ≤ 18 := by
    by_contra hgt
    have hm19 : 19 ≤ m := by omega
    have : 19 * 19 ≤ m * m := Nat.mul_le_mul hm19 hm19
    omega
  have hm_lt : m < p := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm_ge2
    omega
  have hp_dvd : ∀ q : ℕ, q ∣ m → q < p → p % q = 0 := fun q hq _ =>
    Nat.mod_eq_zero_of_dvd (hq.trans hm_dvd)
  have hm_cases : 2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 11 ∣ m ∨ 13 ∣ m ∨ 17 ∣ m := by
    interval_cases m <;> decide
  rcases hm_cases with hq | hq | hq | hq | hq | hq | hq
  · have hmod := hp_dvd 2 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd2 with rfl | hne2
    · omega
    · exact hne2 hmod
  · have hmod := hp_dvd 3 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd3 with rfl | hne3
    · omega
    · exact hne3 hmod
  · have hmod := hp_dvd 5 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd5 with rfl | hne5
    · omega
    · exact hne5 hmod
  · have hmod := hp_dvd 7 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd7 with rfl | hne7
    · omega
    · exact hne7 hmod
  · have hmod := hp_dvd 11 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd11 with rfl | hne11
    · omega
    · exact hne11 hmod
  · have hmod := hp_dvd 13 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd13 with rfl | hne13
    · omega
    · exact hne13 hmod
  · have hmod := hp_dvd 17 hq (by have := Nat.le_of_dvd (by omega) hq; omega)
    rcases hd17 with rfl | hne17
    · omega
    · exact hne17 hmod

private def hitsPrime : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    match Nat.blt x 361 with
    | false => false
    | true =>
      match isPrimeSmall x with
      | true => true
      | false => hitsPrime fuel (fFast x)

private lemma hitsPrime_sound : ∀ fuel x : ℕ, hitsPrime fuel x = true → ∃ k : ℕ, (f^[k] x).Prime
  | 0, _, h => by simp [hitsPrime] at h
  | fuel + 1, x, h => by
    unfold hitsPrime at h
    cases hlt : Nat.blt x 361
    · rw [hlt] at h; simp at h
    · rw [hlt] at h
      have hx : x < 361 := Nat.blt_eq.mp hlt
      cases hp : isPrimeSmall x
      · rw [hp] at h
        obtain ⟨k, hk⟩ := hitsPrime_sound fuel (fFast x) h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, ← fFast_eq_f x (by omega)]
        exact hk
      · exact ⟨0, by simpa using isPrimeSmall_sound x hx hp⟩

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => Nat.beq lo 0 || Nat.beq (lo % 3) 0 || hitsPrime 15 lo
  | d + 1, lo, hi =>
    let mid := (lo + hi) / 2
    checkRange d lo mid && checkRange d (mid + 1) hi

private lemma checkRange_sound : ∀ d lo hi : ℕ, hi - lo < 2 ^ d → checkRange d lo hi = true →
    ∀ n : ℕ, lo ≤ n → n ≤ hi → n = 0 ∨ 3 ∣ n ∨ hitsPrime 15 n = true
  | 0, lo, hi, hlen, h, n, h1, h2 => by
    have hEq : n = lo := by omega
    subst hEq
    unfold checkRange at h
    simp only [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with (rfl | hmod) | hhit
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hmod))
    · exact Or.inr (Or.inr hhit)
  | d + 1, lo, hi, hlen, h, n, h1, h2 => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hle : n ≤ mid
    · exact checkRange_sound d lo mid (by omega) h.1 n h1 hle
    · exact checkRange_sound d (mid + 1) hi (by omega) h.2 n (by omega) h2

private theorem check200_ok : checkRange 8 0 200 = true := rfl

end OMA_oeis_a113604_R1_H1

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn200 hn1 hvan
  have hres := OMA_oeis_a113604_R1_H1.checkRange_sound 8 0 200 (by omega)
    OMA_oeis_a113604_R1_H1.check200_ok n (by omega) hn200
  rcases hres with h0 | h3 | hhit
  · omega
  · exact h3
  · exfalso
    obtain ⟨k, hk⟩ := OMA_oeis_a113604_R1_H1.hitsPrime_sound 15 n hhit
    exact hvan k hk
