import OMAReductions.R_oeis_a339676_R1_H2_R1_H3_R1

namespace OMA.Proof_oeis_a339676_R1_H2_R1_H3_R1_H2

open OMA.S_oeis_a339676

private def digits10Aux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 10) :: digits10Aux fuel (n / 10)

private theorem digits10Aux_eq (fuel n : ℕ) (h : n < 10 ^ fuel) :
    digits10Aux fuel n = Nat.digits 10 n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    dsimp only [digits10Aux]
    decide
  | succ fuel ih =>
    dsimp only [digits10Aux]
    by_cases h0 : n = 0
    · subst h0
      rw [if_pos rfl]
      decide
    · rw [if_neg h0, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h0)]
      congr 1
      apply ih (n / 10)
      have hpow : 10 ^ (fuel + 1) = 10 ^ fuel * 10 := pow_succ 10 fuel
      omega

private def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then listEq as bs else false
  | _, _ => false

private theorem listEq_refl (l : List ℕ) : listEq l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    dsimp only [listEq]
    rw [if_pos rfl]
    exact ih

private def notPalList (ds : List ℕ) : Bool :=
  !(listEq ds.reverse ds)

private def notPalBool (fuel m : ℕ) : Bool :=
  notPalList (digits10Aux fuel m)

private theorem notPal_of_bool (fuel m : ℕ) (hm : m < 10 ^ fuel)
    (hb : notPalBool fuel m = true) : ¬ IsPalindrome m := by
  intro hpal
  unfold IsPalindrome at hpal
  rw [← digits10Aux_eq fuel m hm] at hpal
  have h1 : listEq (digits10Aux fuel m).reverse (digits10Aux fuel m) = true := by
    rw [hpal]
    exact listEq_refl _
  dsimp only [notPalBool, notPalList] at hb
  rw [h1] at hb
  cases hb

private def checkExpLoop (fuel n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur => notPalBool fuel cur && checkExpLoop fuel n rem (cur * n)

private theorem checkExpLoop_sound (fuel n rem cur : ℕ)
    (h : checkExpLoop fuel n rem cur = true) :
    ∀ i < rem, notPalBool fuel (cur * n ^ i) = true := by
  induction rem generalizing cur with
  | zero =>
    intro i hi
    omega
  | succ rem ih =>
    dsimp only [checkExpLoop] at h
    rw [Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero =>
      rw [pow_zero, mul_one]
      exact h.1
    | succ j =>
      have hj := ih (cur * n) h.2 j (by omega)
      rw [pow_succ', ← mul_assoc]
      exact hj

private def checkBases (fuel kLo kCnt : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, cnt + 1 => checkExpLoop fuel n kCnt (n ^ kLo) && checkBases fuel kLo kCnt (n + 1) cnt

private theorem checkBases_sound (fuel kLo kCnt nLo cnt : ℕ)
    (h : checkBases fuel kLo kCnt nLo cnt = true) :
    ∀ n, nLo ≤ n → n < nLo + cnt → ∀ k, kLo ≤ k → k < kLo + kCnt →
      notPalBool fuel (n ^ k) = true := by
  induction cnt generalizing nLo with
  | zero =>
    intro n h1 h2
    omega
  | succ cnt ih =>
    dsimp only [checkBases] at h
    rw [Bool.and_eq_true] at h
    intro n h1 h2 k hk1 hk2
    by_cases hn : n = nLo
    · subst hn
      have hi : k - kLo < kCnt := by omega
      have hres := checkExpLoop_sound fuel n kCnt (n ^ kLo) h.1 (k - kLo) hi
      have heq : n ^ kLo * n ^ (k - kLo) = n ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hk1]
      rwa [heq] at hres
    · exact ih (nLo + 1) h.2 n (by omega) (by omega) k hk1 hk2

private theorem chk_0 : checkBases 80 23 18 2 6 = true := by decide +kernel
private theorem chk_1 : checkBases 80 23 18 8 6 = true := by decide +kernel
private theorem chk_2 : checkBases 80 23 18 14 6 = true := by decide +kernel
private theorem chk_3 : checkBases 80 23 18 20 6 = true := by decide +kernel

end OMA.Proof_oeis_a339676_R1_H2_R1_H3_R1_H2

open OMA.Proof_oeis_a339676_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H3_R1.H2 := by
  intro n k hn0 hn1 hk0 hk1
  have hlt : n ^ k < 10 ^ 80 := by
    have h1 : n ^ k ≤ 25 ^ k := Nat.pow_le_pow_left hn1 k
    have h2 : 25 ^ k ≤ 25 ^ 40 := Nat.pow_le_pow_right (by decide : 0 < 25) hk1
    have h3 : 25 ^ 40 < 10 ^ 80 := by norm_num
    exact (h1.trans h2).trans_lt h3
  apply notPal_of_bool 80 (n ^ k) hlt
  by_cases h1 : n < 8
  · exact checkBases_sound 80 23 18 2 6 chk_0 n (by omega) h1 k hk0 (by omega)
  · by_cases h2 : n < 14
    · exact checkBases_sound 80 23 18 8 6 chk_1 n (by omega) h2 k hk0 (by omega)
    · by_cases h3 : n < 20
      · exact checkBases_sound 80 23 18 14 6 chk_2 n (by omega) h3 k hk0 (by omega)
      · exact checkBases_sound 80 23 18 20 6 chk_3 n (by omega) (by omega) k hk0 (by omega)
