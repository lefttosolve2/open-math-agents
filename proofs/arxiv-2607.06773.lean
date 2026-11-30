import OMAStatements.S_arxiv_2607_06773

-- Proof (Doğa Özden and Claude) of Lemma 2 of arXiv:2607.06773 (Becher–Lew Deveali).
-- Let h = ν₂(r²−1). If 2^k ∣ r^d − 1 with d ≥ 1 then 2^(k+1−h) ∣ d: for d even by the
-- lifting-the-exponent lemma ν₂(r^d−1) + 1 = ν₂(r+1) + ν₂(r−1) + ν₂(d) = h + ν₂(d); for d odd
-- since r^d − 1 = (r−1)·(odd), giving 2^(k+1) ∣ (r+1)(r−1). Two exponents n < n' with
-- ℓ r^n ≡ ℓ r^n' have 2^k ∣ r^(n'−n) − 1, so all solutions in [0, 2^k) are congruent modulo
-- 2^(k+1−h); hence there are at most 2^k / 2^(k+1−h) = 2^(h−1) of them.

namespace OMA.P2607_06773

open Finset

theorem key (k r d : ℕ) (hr : 3 ≤ r) (hodd : Odd r) (hd : 1 ≤ d) (hdiv : 2 ^ k ∣ r ^ d - 1) :
    2 ^ (k + 1 - padicValNat 2 (r ^ 2 - 1)) ∣ d := by
  have h2r : ¬ 2 ∣ r := by
    rintro ⟨c, hc⟩; obtain ⟨e, he⟩ := hodd; omega
  have hsplit : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    have : r ^ 2 = r * r := by ring
    rw [this]
    zify [show 1 ≤ r * r by nlinarith, show 1 ≤ r by omega]
    ring
  have hh : padicValNat 2 (r ^ 2 - 1) = padicValNat 2 (r + 1) + padicValNat 2 (r - 1) := by
    rw [hsplit, padicValNat.mul (by omega) (by omega)]
  have hpos : r ^ d - 1 ≠ 0 := by
    have : r ≤ r ^ d := Nat.le_self_pow (by omega) r
    omega
  have hk : k ≤ padicValNat 2 (r ^ d - 1) := (padicValNat_dvd_iff_le hpos).1 hdiv
  rcases Nat.even_or_odd d with hev | hod
  · have lte := padicValNat.pow_two_sub_pow (x := r) (y := 1) (by omega)
      (by obtain ⟨e, he⟩ := hodd; exact ⟨e, by omega⟩) h2r (n := d) (by omega) hev
    rw [one_pow] at lte
    have hv : k + 1 - padicValNat 2 (r ^ 2 - 1) ≤ padicValNat 2 d := by omega
    exact (pow_dvd_pow 2 hv).trans pow_padicValNat_dvd
  · -- r^d - 1 = (r - 1) * S with S odd
    set S := ∑ i ∈ range d, r ^ i with hS
    have hgeom : (r - 1) * S = r ^ d - 1 := by
      have h1 : ((r : ℤ) - 1) * ∑ i ∈ range d, (r : ℤ) ^ i = (r : ℤ) ^ d - 1 := mul_geom_sum _ _
      have : (((r - 1) * S : ℕ) : ℤ) = ((r ^ d - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast [hS]
        exact h1
      exact_mod_cast this
    have hSodd : ¬ 2 ∣ S := by
      intro h
      have h0 : ((S : ℕ) : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 S).2 h
      have hr1 : ((r : ℕ) : ZMod 2) = 1 := by
        obtain ⟨e, he⟩ := hodd
        rw [he]; push_cast
        rw [show (2 : ZMod 2) = 0 from rfl]; ring
      have hd1 : ((d : ℕ) : ZMod 2) = 1 := by
        obtain ⟨e, he⟩ := hod
        rw [he]; push_cast
        rw [show (2 : ZMod 2) = 0 from rfl]; ring
      rw [hS] at h0
      push_cast at h0
      rw [hr1] at h0
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
      rw [hd1] at h0
      exact one_ne_zero h0
    have hcop : Nat.Coprime (2 ^ k) S := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 (by
      rw [Nat.odd_iff]; omega))
    have hdvd1 : 2 ^ k ∣ r - 1 := by
      rw [← hgeom] at hdiv
      exact hcop.dvd_of_dvd_mul_right hdiv
    have hdvd2 : 2 ^ (k + 1) ∣ r ^ 2 - 1 := by
      rw [hsplit, pow_succ, mul_comm (2 ^ k) 2]
      exact mul_dvd_mul (by obtain ⟨e, he⟩ := hodd; exact ⟨e + 1, by omega⟩) hdvd1
    have hle := (padicValNat_dvd_iff_le (by
      have : 9 ≤ r ^ 2 := by nlinarith
      omega)).1 hdvd2
    rw [show k + 1 - padicValNat 2 (r ^ 2 - 1) = 0 by omega, pow_zero]
    exact one_dvd d

theorem main_proof (k r : ℕ) (ℓ A : ℤ) (hk : 1 ≤ k) (hr : 3 ≤ r) (hodd : Odd r) (hℓ : Odd ℓ) :
    ((range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]).card ≤
      2 ^ (padicValNat 2 (r ^ 2 - 1) - 1) := by
  set h := padicValNat 2 (r ^ 2 - 1) with hh
  set Sol := (range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k] with hSol
  have hh1 : 1 ≤ h := by
    have hne : r ^ 2 - 1 ≠ 0 := by
      have : 9 ≤ r ^ 2 := by nlinarith
      omega
    have : 2 ^ 1 ∣ r ^ 2 - 1 := by
      obtain ⟨e, he⟩ := hodd
      refine ⟨2 * e * e + 2 * e, ?_⟩
      rw [he]
      have : (2 * e + 1) ^ 2 = 2 * (2 * e * e + 2 * e) + 1 := by ring
      omega
    exact (padicValNat_dvd_iff_le hne).1 this
  by_cases hkh : k + 1 ≤ h
  · calc Sol.card ≤ (range (2 ^ k)).card := card_filter_le _ _
      _ = 2 ^ k := card_range _
      _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · push_neg at hkh
    set D := 2 ^ (k + 1 - h) with hD
    have hDpos : 0 < D := by positivity
    have hsplitk : 2 ^ k = D * 2 ^ (h - 1) := by
      rw [hD, ← pow_add]; congr 1; omega
    have hrodd : Odd (r : ℤ) := by exact_mod_cast hodd
    -- differences of solutions are divisible by D
    have hdiff : ∀ n ∈ Sol, ∀ n' ∈ Sol, n < n' → D ∣ n' - n := by
      intro n hn n' hn' hlt
      rw [hSol, mem_filter] at hn hn'
      have hc : (2 : ℤ) ^ k ∣ ℓ * (r : ℤ) ^ n' - ℓ * (r : ℤ) ^ n := (hn.2.trans hn'.2.symm).dvd
      have hfac : ℓ * (r : ℤ) ^ n' - ℓ * (r : ℤ) ^ n =
          ((r : ℤ) ^ (n' - n) - 1) * (ℓ * (r : ℤ) ^ n) := by
        rw [show n' = n + (n' - n) by omega, pow_add]
        rw [show n + (n' - n) - n = n' - n by omega]
        ring
      rw [hfac] at hc
      have hcop : IsCoprime ((2 : ℤ) ^ k) (ℓ * (r : ℤ) ^ n) := by
        apply IsCoprime.pow_left
        rw [Prime.coprime_iff_not_dvd Int.prime_two]
        rw [← even_iff_two_dvd, Int.not_even_iff_odd]
        exact hℓ.mul (hrodd.pow)
      have hz : (2 : ℤ) ^ k ∣ (r : ℤ) ^ (n' - n) - 1 := hcop.dvd_of_dvd_mul_right hc
      have hn1 : ((r ^ (n' - n) - 1 : ℕ) : ℤ) = (r : ℤ) ^ (n' - n) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
      rw [← hn1] at hz
      have hz' : 2 ^ k ∣ r ^ (n' - n) - 1 := by exact_mod_cast hz
      exact key k r (n' - n) hr hodd (by omega) hz'
    have hinj : Set.InjOn (fun n => n / D) Sol := by
      intro n hn n' hn' heq
      simp only at heq
      have e1 := Nat.div_add_mod n D
      have e2 := Nat.div_add_mod n' D
      have m1 := Nat.mod_lt n hDpos
      have m2 := Nat.mod_lt n' hDpos
      rw [heq] at e1
      set t := D * (n' / D)
      rcases lt_trichotomy n n' with hlt | heq' | hgt
      · have := Nat.le_of_dvd (by omega) (hdiff n hn n' hn' hlt)
        omega
      · exact heq'
      · have := Nat.le_of_dvd (by omega) (hdiff n' hn' n hn hgt)
        omega
    have hmaps : ∀ n ∈ Sol, n / D ∈ range (2 ^ (h - 1)) := by
      intro n hn
      rw [hSol, mem_filter, mem_range] at hn
      rw [mem_range, Nat.div_lt_iff_lt_mul hDpos]
      rw [hsplitk] at hn
      linarith [hn.1, mul_comm D (2 ^ (h - 1))]
    calc Sol.card = (Sol.image fun n => n / D).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (2 ^ (h - 1))).card := card_le_card (by
          intro y hy
          rw [mem_image] at hy
          obtain ⟨n, hn, rfl⟩ := hy
          exact hmaps n hn)
      _ = 2 ^ (h - 1) := card_range _

end OMA.P2607_06773

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main :=
  fun k r ℓ A hk hr hodd hℓ => OMA.P2607_06773.main_proof k r ℓ A hk hr hodd hℓ
