import OMAReductions.R_oeis_a133154_R1

-- Step oeis-a133154.R1.H1: hypothesis H1 of reduction oeis-a133154.R1
-- Credit: @walterreade

namespace OeisA133154R1H1

private def mTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 11, 0, 0, 0, 2, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 8, 0, 5, 0, 0, 0, 0, 0, 26, 0, 0, 0, 2, 0, 2, 0, 0, 0, 9, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 6, 0, 14, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2, 0, 13, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 22, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 44, 0, 7, 0, 0, 0, 16, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 22, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 26, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 2, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 9, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 7, 0, 9, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 10, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 16, 0, 0, 0, 9, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 14, 0, 0, 0, 62, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 4, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 17, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 34, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 31, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 6, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 15, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 15, 0, 0, 0, 0, 0, 3, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 13, 0, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 10, 0, 12, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 6, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 10, 0, 2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 11, 0, 0, 0, 6, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 16, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0, 9, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 10, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 0, 11, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 17, 0, 7, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 0, 3, 0]

private def checkPowLoop (p m : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | i, cur, fuel + 1 =>
      let nxt := (cur * m) % p
      ((nxt + i) % p != 0) && ((nxt + (i - 1)) % p != 0) && checkPowLoop p m (i + 1) nxt fuel

private lemma checkPowLoop_spec (p m : ℕ) :
    ∀ fuel i cur, cur = m ^ (i - 1) % p → 1 ≤ i → checkPowLoop p m i cur fuel = true →
      ∀ j, i ≤ j → j < i + fuel → (¬ p ∣ m ^ j + j) ∧ (¬ p ∣ m ^ j + (j - 1))
  | 0, i, _, _, _, _, j, hj1, hj2 => by omega
  | fuel + 1, i, cur, hcur, hi1, h, j, hj1, hj2 => by
    simp only [checkPowLoop, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hnxt : (cur * m) % p = m ^ i % p := by
      rw [hcur, Nat.mod_mul_mod, ← pow_succ, show i - 1 + 1 = i by omega]
    by_cases hj : j = i
    · subst hj
      constructor
      · intro hd
        have h0 : (m ^ j + j) % p = 0 := Nat.mod_eq_zero_of_dvd hd
        have h0' : ((cur * m) % p + j) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, hnxt, ← Nat.add_mod]; exact h0
        exact h.1.1 h0'
      · intro hd
        have h0 : (m ^ j + (j - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hd
        have h0' : ((cur * m) % p + (j - 1)) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, hnxt, ← Nat.add_mod]; exact h0
        exact h.1.2 h0'
    · exact checkPowLoop_spec p m fuel (i + 1) ((cur * m) % p) hnxt (by omega) h.2 j (by omega) (by omega)

private def okPrime (p m : ℕ) : Bool :=
  if m == 0 then true else
  (2 ≤ m) && (m ≤ p - 1) && checkPowLoop p m 1 (1 % p) (p - 2)

private def checkList (f : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, v :: rest => f i v && checkList f (i + 1) rest

private lemma checkList_spec (f : ℕ → ℕ → Bool) :
    ∀ (l : List ℕ) (base i : ℕ), checkList f base l = true → i < l.length →
      f (base + i) (l.getD i 0) = true
  | [], _, _, _, hi => by simp at hi
  | v :: rest, base, 0, h, _ => by
    simp only [checkList, Bool.and_eq_true] at h
    simpa using h.1
  | v :: rest, base, i + 1, h, hi => by
    simp only [checkList, Bool.and_eq_true] at h
    have hrec := checkList_spec f rest (base + 1) i h.2 (by simp only [List.length_cons] at hi; omega)
    rw [show base + 1 + i = base + (i + 1) by omega] at hrec
    simpa using hrec

private def noOddDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => decide (n < d * d)
  | fuel + 1 => if n < d * d then true else (n % d != 0) && noOddDivFrom n (d + 2) fuel

private lemma noOddDivFrom_of_prime {n : ℕ} (hp : n.Prime) :
    ∀ fuel d, 3 ≤ d → n < (d + 2 * fuel) * (d + 2 * fuel) → noOddDivFrom n d fuel = true
  | 0, d, _, hsq => by simp only [noOddDivFrom, decide_eq_true_eq]; nlinarith
  | fuel + 1, d, hd3, hsq => by
    simp only [noOddDivFrom]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, noOddDivFrom_of_prime hp fuel (d + 2) (by omega) (by nlinarith)⟩
      intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · omega
      · subst h2; nlinarith

private def okPos (p m : ℕ) : Bool :=
  if 7 ≤ p && (p % 2 != 0) && noOddDivFrom p 3 22 then m != 0 else true

private lemma mTab_len : mTab.length = 2001 := by decide +kernel
private lemma checkAllPos : checkList okPos 0 mTab = true := by decide +kernel

private lemma c0 : checkList okPrime 0 (mTab.take 700) = true := by decide +kernel
private lemma c1 : checkList okPrime 700 ((mTab.drop 700).take 650) = true := by decide +kernel
private lemma c2 : checkList okPrime 1350 (mTab.drop 1350) = true := by decide +kernel

private lemma checkAllPrime (p : ℕ) (hp : p ≤ 2000) : okPrime p (mTab.getD p 0) = true := by
  by_cases h0 : p < 700
  · have hs := checkList_spec okPrime (mTab.take 700) 0 p c0 (by rw [List.length_take, mTab_len]; omega)
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h0, ← List.getD_eq_getElem?_getD] at hs
    exact hs
  · by_cases h1 : p < 1350
    · have hs := checkList_spec okPrime ((mTab.drop 700).take 650) 700 (p - 700) c1
        (by rw [List.length_take, List.length_drop, mTab_len]; omega)
      rw [show 700 + (p - 700) = p by omega, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show 700 + (p - 700) = p by omega, ← List.getD_eq_getElem?_getD] at hs
      exact hs
    · have hs := checkList_spec okPrime (mTab.drop 1350) 1350 (p - 1350) c2
        (by rw [List.length_drop, mTab_len]; omega)
      rw [show 1350 + (p - 1350) = p by omega, List.getD_eq_getElem?_getD,
        List.getElem?_drop, show 1350 + (p - 1350) = p by omega, ← List.getD_eq_getElem?_getD] at hs
      exact hs

end OeisA133154R1H1

theorem OMA.solution : OMA.R_oeis_a133154_R1.H1 := by
  intro p hle hp h7
  have hpos := OeisA133154R1H1.checkList_spec OeisA133154R1H1.okPos OeisA133154R1H1.mTab 0 p
    OeisA133154R1H1.checkAllPos (by rw [OeisA133154R1H1.mTab_len]; omega)
  rw [Nat.zero_add] at hpos
  have hodd : p % 2 ≠ 0 := by
    rcases hp.eq_two_or_odd with h2 | ho
    · omega
    · omega
  have hodd_b : (p % 2 != 0) = true := bne_iff_ne.mpr hodd
  have hno := OeisA133154R1H1.noOddDivFrom_of_prime hp 22 3 (by omega) (by omega)
  simp only [OeisA133154R1H1.okPos, h7, decide_true, hodd_b, hno, Bool.true_and, ite_true,
    bne_iff_ne, ne_eq] at hpos
  have hchk := OeisA133154R1H1.checkAllPrime p hle
  simp only [OeisA133154R1H1.okPrime, show (OeisA133154R1H1.mTab.getD p 0 == 0) = false from
    beq_false_of_ne hpos, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hchk
  set m := OeisA133154R1H1.mTab.getD p 0
  refine ⟨m, by omega, hchk.1.2, OMA.R_oeis_a133154_R1.from_period hp h7 hchk.1.1 hchk.1.2 ?_⟩
  intro i hi1 hip
  exact OeisA133154R1H1.checkPowLoop_spec p m (p - 2) 1 (1 % p) (by simp) (by omega) hchk.2 i hi1 (by omega)
