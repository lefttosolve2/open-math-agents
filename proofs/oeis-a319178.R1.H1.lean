import OMAReductions.R_oeis_a319178_R1

/-!
# Proof of OMA.R_oeis_a319178_R1.H1

Proves `0 < a n` for `8 ≤ n ≤ 3000` by supplying an explicit witness `p ∈ [5, n]` with
`p.Prime`, `(2 * n - p).Prime`, `3 < p`, `3 < 2 * n - p`, and `(p - 6).Prime ∨ (2 * n - p - 6).Prime`,
certified via a fast verified trial-division primality check `isPrimeBool`.
-/

namespace OMA.R_oeis_a319178_R1.Proof

open OMA.S_oeis_a319178

private def noDivStep (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else decide (n % d ≠ 0) && noDivStep n k (d + 2)

private lemma noDivStep_sound (n : ℕ) (hodd : n % 2 = 1) :
    ∀ k d : ℕ, Odd d → noDivStep n k d = true →
    ∀ m : ℕ, d ≤ m → m < d + 2 * k → m * m ≤ n → ¬ (m ∣ n)
  | 0, _, _, _, m, hdm, hlt, _ => by omega
  | k + 1, d, hd, hchk, m, hdm, hlt, hmsq => by
    intro hdvd
    unfold noDivStep at hchk
    by_cases hgt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hgt] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hmd : m = d
      · subst hmd
        exact hchk.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · by_cases hmd1 : m = d + 1
        · subst hmd1
          rcases hd with ⟨t, rfl⟩
          have h2 : 2 ∣ 2 * t + 1 + 1 := ⟨t + 1, by omega⟩
          have h2n : 2 ∣ n := h2.trans hdvd
          have := Nat.mod_eq_zero_of_dvd h2n
          omega
        · exact noDivStep_sound n hodd k (d + 2) (by rcases hd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩)
            hchk.2 m (by omega) (by omega) hmsq hdvd

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivStep n (Nat.sqrt n + 1) 3

private lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases h2 : n < 2
  · rw [if_pos h2] at h; simp at h
  rw [if_neg h2] at h
  by_cases heq2 : n = 2
  · subst heq2; exact Nat.prime_two
  rw [if_neg heq2] at h
  by_cases heven : n % 2 = 0
  · rw [if_pos heven] at h; simp at h
  rw [if_neg heven] at h
  have hodd : n % 2 = 1 := by omega
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hm_dvd
  have hq_ne1 : n / n.minFac ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hmul
    exact hnp (hmul ▸ hm_prime)
  have hq_pos : 0 < n / n.minFac := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
  have hq_dvd : (n / n.minFac) ∣ n := Nat.div_dvd_of_dvd hm_dvd
  have choose_fac : ∀ f : ℕ, 2 ≤ f → f ∣ n → f * f ≤ n → False := by
    intro f hf2 hfdvd hfsq
    have hfne : f ≠ 2 := by
      intro hfeq; rw [hfeq] at hfdvd; exact heven (Nat.mod_eq_zero_of_dvd hfdvd)
    have hf3 : 3 ≤ f := by omega
    have hlt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
    have hflt : f < Nat.sqrt n + 1 := by
      by_contra hge
      have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ f * f := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact noDivStep_sound n hodd (Nat.sqrt n + 1) 3 ⟨1, rfl⟩ h f hf3 (by omega) hfsq hfdvd
  by_cases hle : n.minFac ≤ n / n.minFac
  · exact choose_fac n.minFac hm_prime.two_le hm_dvd (le_trans (Nat.mul_le_mul_left _ hle) hmul.le)
  · exact choose_fac (n / n.minFac) (by omega) hq_dvd (le_trans (Nat.mul_le_mul_right _ (by omega)) hmul.le)

private def checkWit (n p : ℕ) : Bool :=
  if n < 8 then true
  else decide (5 ≤ p ∧ p ≤ n ∧ 3 < p ∧ 3 < 2 * n - p) &&
    isPrimeBool p && isPrimeBool (2 * n - p) &&
    (isPrimeBool (p - 6) || isPrimeBool (2 * n - p - 6))

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => checkWit n p && checkFrom (n + 1) ps

private lemma checkWit_sound {n p : ℕ} (hn : 8 ≤ n) (h : checkWit n p = true) :
    p ∈ Finset.Icc 5 n ∧ IsCounted n p := by
  have h8 : ¬ n < 8 := by omega
  simp only [checkWit, if_neg h8, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h5, hpn, hp3, hq3⟩, hp⟩, hq⟩, hp6 | hq6⟩
  · exact ⟨Finset.mem_Icc.mpr ⟨h5, hpn⟩, isPrimeBool_sound hp, hp3, isPrimeBool_sound hq, hq3, Or.inl (isPrimeBool_sound hp6)⟩
  · exact ⟨Finset.mem_Icc.mpr ⟨h5, hpn⟩, isPrimeBool_sound hp, hp3, isPrimeBool_sound hq, hq3, Or.inr (isPrimeBool_sound hq6)⟩

private lemma checkFrom_sound : ∀ (base : ℕ) (L : List ℕ),
    checkFrom base L = true →
    ∀ j, j < L.length → 8 ≤ base + j →
    ∃ p, p ∈ Finset.Icc 5 (base + j) ∧ IsCounted (base + j) p
  | _, [], _, _, hj, _ => by simp at hj
  | base, p :: ps, h, j, hj, hn => by
    simp only [checkFrom, Bool.and_eq_true] at h
    cases j with
    | zero => exact ⟨p, by simpa using checkWit_sound hn h.1⟩
    | succ j' =>
      have := checkFrom_sound (base + 1) ps h.2 j' (by simpa using hj) (by omega)
      simpa [add_assoc, add_left_comm, add_comm] using this

private def wc0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 31, 11, 5, 7, 17, 5, 7, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 5, 7, 17, 5, 7, 23, 11, 13, 5, 7, 19, 5, 7, 31, 11, 11, 13, 17, 17]
private lemma wc0_len : wc0.length = 100 := rfl
private theorem wc0_ok : checkFrom 0 wc0 = true := by decide +kernel

private def wc1 : List ℕ := [19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 53, 5, 7, 5, 7, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 5, 7, 43, 5, 7, 37, 11, 5, 7, 17, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 31, 17, 19, 31, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 61, 23, 5, 7, 29, 11, 13, 59, 17, 19, 5, 7, 13, 5, 7, 19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 7, 19]
private lemma wc1_len : wc1.length = 100 := rfl
private theorem wc1_ok : checkFrom 100 wc1 = true := by decide +kernel

private def wc2 : List ℕ := [11, 13, 31, 17, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 11, 11, 13, 17, 17, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 43, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 67, 11, 13, 31, 17, 11, 13, 11, 13, 19, 17, 11, 13, 5, 7, 19, 11, 13, 37, 17, 19, 43, 11, 11, 13, 17, 17, 19, 23, 23, 109, 29, 5, 7, 47, 11, 13, 53, 17, 19, 5, 7, 73, 5, 7, 31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 5]
private lemma wc2_len : wc2.length = 100 := rfl
private theorem wc2_ok : checkFrom 200 wc2 = true := by decide +kernel

private def wc3 : List ℕ := [7, 79, 5, 7, 31, 11, 5, 7, 17, 5, 7, 23, 5, 7, 11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 5, 7, 13, 5, 7, 19, 5, 7, 37, 11, 11, 13, 17, 17, 19, 23, 11, 13, 5, 7, 19, 11, 13, 37, 17, 11, 13, 23, 17, 19, 11, 13, 43, 17, 11, 13, 23, 17, 19, 11, 13, 43, 17, 5, 7, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 5, 7, 23, 11, 13, 11, 13, 19, 17, 11, 13, 11, 13, 19, 17, 19, 37, 23, 11]
private lemma wc3_len : wc3.length = 100 := rfl
private theorem wc3_ok : checkFrom 300 wc3 = true := by decide +kernel

private def wc4 : List ℕ := [13, 29, 17, 19, 11, 13, 43, 17, 19, 61, 11, 11, 13, 17, 17, 19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 43, 17, 19, 31, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 73, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 79, 23, 29, 31, 29, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 11, 13, 37, 17, 11, 13, 5, 7, 19, 5, 7, 43, 11, 13, 109, 17, 19, 37, 23, 11, 13, 5, 7, 19, 5, 7, 73, 11, 13, 79]
private lemma wc4_len : wc4.length = 100 := rfl
private theorem wc4_ok : checkFrom 400 wc4 = true := by decide +kernel

private def wc5 : List ℕ := [17, 5, 7, 23, 11, 13, 29, 17, 19, 41, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 11, 11, 13, 17, 17, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 43, 47, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 67, 11, 13, 31, 17, 5, 7, 23, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 31, 47, 29, 31, 11, 11, 13, 17, 17, 19, 11, 13, 109, 17, 11, 13, 23, 17, 19, 5, 7, 43, 5]
private lemma wc5_len : wc5.length = 100 := rfl
private theorem wc5_ok : checkFrom 500 wc5 = true := by decide +kernel

private def wc6 : List ℕ := [7, 73, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 11, 13, 5, 7, 19, 5, 7, 37, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 11, 13, 41, 17, 19, 11, 13, 37, 17, 19, 43, 23, 47, 37, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 73, 47, 29, 31, 53, 43, 37, 47, 41, 43, 5, 7, 73, 5, 7, 79, 11, 13, 61, 17, 11, 13, 23, 17]
private lemma wc6_len : wc6.length = 100 := rfl
private theorem wc6_ok : checkFrom 600 wc6 = true := by decide +kernel

private def wc7 : List ℕ := [19, 29, 23, 79, 41, 11, 13, 41, 17, 19, 11, 13, 43, 17, 19, 103, 23, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 73, 17, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 11, 13, 47, 17, 19, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 43, 17, 19, 31, 11, 13, 37, 17, 19, 43, 11, 13, 67, 17, 11, 13, 23, 17, 19, 29, 5, 7, 47, 11, 13, 5, 7, 19, 11, 13, 43, 17, 11, 13, 11, 13, 19, 17, 11, 13, 11, 13, 19]
private lemma wc7_len : wc7.length = 100 := rfl
private theorem wc7_ok : checkFrom 700 wc7 = true := by decide +kernel

private def wc8 : List ℕ := [17, 19, 37, 23, 11, 13, 5, 7, 19, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 11, 13, 43, 17, 19, 31, 23, 43, 37, 29, 5, 7, 53, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 29, 29, 31, 83, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 61, 17, 19, 31, 11, 11, 13, 17, 17, 19, 11, 13, 79, 17, 5, 7, 23, 5, 7, 29, 5, 7, 47, 11, 13, 53, 17, 19, 47, 23, 31, 53, 5, 7, 59, 5, 7, 11]
private lemma wc8_len : wc8.length = 100 := rfl
private theorem wc8_ok : checkFrom 800 wc8 = true := by decide +kernel

private def wc9 : List ℕ := [11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 11, 13, 37, 17, 19, 43, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 23, 67, 11, 13, 73, 17, 19, 37, 23, 5, 7, 29, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 31, 17, 19, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61, 23, 31, 61, 11, 11, 13, 17, 17, 19, 23, 23, 79, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 103, 5, 7, 37, 11, 13, 43, 17, 5]
private lemma wc9_len : wc9.length = 100 := rfl
private theorem wc9_ok : checkFrom 900 wc9 = true := by decide +kernel

private def wc10 : List ℕ := [7, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 11, 13, 29, 17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17, 19, 43, 23, 11, 13, 29, 17, 19, 5, 7, 61, 11, 13, 67, 17, 19, 37, 5, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 97, 17, 19, 31, 11, 11, 13, 17, 17, 19, 23, 23, 109, 11, 5, 7, 17, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 31, 17, 11, 13, 23, 17, 19, 29, 23, 43, 47, 11, 13, 53, 17, 19]
private lemma wc10_len : wc10.length = 100 := rfl
private theorem wc10_ok : checkFrom 1000 wc10 = true := by decide +kernel

private def wc11 : List ℕ := [47, 23, 43, 53, 29, 67, 59, 11, 13, 5, 7, 19, 11, 13, 67, 17, 11, 13, 23, 17, 19, 29, 23, 43, 5, 7, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 29, 23, 37, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 19, 31, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 73, 5, 7, 37, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 79, 17, 19, 31, 23, 5, 7, 29, 5, 7, 11, 5, 7, 17]
private lemma wc11_len : wc11.length = 100 := rfl
private theorem wc11_ok : checkFrom 1100 wc11 = true := by decide +kernel

private def wc12 : List ℕ := [11, 13, 5, 7, 19, 11, 13, 31, 17, 19, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61, 23, 11, 13, 5, 7, 19, 11, 13, 73, 17, 19, 79, 11, 13, 37, 17, 5, 7, 23, 11, 13, 11, 13, 19, 17, 19, 109, 23, 29, 31, 29, 61, 37, 53, 11, 13, 59, 17, 19, 47, 23, 139, 53, 11, 13, 59, 17, 19, 11, 13, 43, 17, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 43, 53, 29, 31, 11, 13, 37, 17, 19]
private lemma wc12_len : wc12.length = 100 := rfl
private theorem wc12_ok : checkFrom 1200 wc12 = true := by decide +kernel

private def wc13 : List ℕ := [43, 11, 11, 13, 17, 17, 19, 23, 23, 61, 11, 13, 67, 17, 11, 13, 11, 13, 19, 17, 19, 103, 11, 13, 109, 17, 19, 37, 23, 11, 13, 29, 17, 19, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 5, 7, 29, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17, 11, 13, 11, 13, 19, 17, 19, 43, 23, 11, 13, 29, 17, 19, 11, 13, 43, 17, 19, 67]
private lemma wc13_len : wc13.length = 100 := rfl
private theorem wc13_ok : checkFrom 1300 wc13 = true := by decide +kernel

private def wc14 : List ℕ := [11, 5, 7, 17, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 11, 13, 31, 17, 19, 37, 23, 11, 13, 5, 7, 19, 11, 13, 61, 17, 5, 7, 23, 11, 13, 11, 13, 19, 17, 19, 79, 23, 29, 31, 11, 13, 37, 17, 11, 13, 23, 17, 19, 5, 7, 79, 5, 7, 61, 11, 13, 37, 17, 11, 13, 23, 17, 19, 11, 13, 109, 17, 19, 151, 11, 13, 37, 17, 19, 43, 23, 11, 13, 5, 7, 19, 5, 7, 181, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29]
private lemma wc14_len : wc14.length = 100 := rfl
private theorem wc14_ok : checkFrom 1400 wc14 = true := by decide +kernel

private def wc15 : List ℕ := [29, 199, 41, 37, 37, 11, 11, 13, 17, 17, 19, 11, 13, 73, 17, 11, 13, 11, 13, 19, 17, 19, 43, 23, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 29, 5, 7, 53, 11, 13, 59, 17, 19, 47, 11, 13, 5, 7, 19, 11, 13, 37, 17, 19, 43, 23, 47, 37, 29, 11, 13, 113, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37, 11, 13, 43, 17, 19, 37, 23, 43, 43, 29, 47, 103, 53, 5, 7, 11, 11, 13, 17, 17, 19, 23, 5, 7, 29, 11]
private lemma wc15_len : wc15.length = 100 := rfl
private theorem wc15_ok : checkFrom 1500 wc15 = true := by decide +kernel

private def wc16 : List ℕ := [13, 11, 13, 19, 17, 19, 43, 5, 7, 31, 11, 13, 37, 17, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 29, 23, 37, 47, 29, 43, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 83, 23, 37, 41, 29, 43, 47, 47, 37, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 23, 11, 13, 11, 13, 19, 17, 19, 37, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37]
private lemma wc16_len : wc16.length = 100 := rfl
private theorem wc16_ok : checkFrom 1600 wc16 = true := by decide +kernel

private def wc17 : List ℕ := [11, 11, 13, 17, 17, 19, 23, 23, 43, 5, 7, 79, 11, 13, 37, 17, 19, 43, 23, 47, 67, 29, 11, 13, 59, 17, 19, 41, 23, 67, 11, 13, 73, 17, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 29, 29, 31, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 5, 7, 59, 11, 13, 173, 17, 19, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 11, 11, 13, 17]
private lemma wc17_len : wc17.length = 100 := rfl
private theorem wc17_ok : checkFrom 1700 wc17 = true := by decide +kernel

private def wc18 : List ℕ := [17, 19, 11, 13, 37, 17, 19, 43, 23, 5, 7, 29, 11, 13, 5, 7, 19, 11, 13, 67, 17, 5, 7, 23, 5, 7, 29, 11, 13, 191, 17, 19, 41, 23, 31, 11, 13, 31, 17, 19, 37, 5, 7, 13, 11, 13, 19, 17, 19, 61, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 29, 11, 13, 53, 17, 19, 59, 23, 31, 47, 29, 31, 5, 7, 37, 11, 11, 13, 17, 17, 19, 11, 13, 61, 17, 19]
private lemma wc18_len : wc18.length = 100 := rfl
private theorem wc18_ok : checkFrom 1800 wc18 = true := by decide +kernel

private def wc19 : List ℕ := [61, 23, 11, 13, 5, 7, 19, 11, 13, 79, 17, 19, 127, 23, 59, 37, 11, 11, 13, 17, 17, 19, 11, 13, 79, 17, 19, 157, 23, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 109, 17, 19, 31, 23, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 29, 23, 37, 53, 11, 13, 5, 7, 19, 5, 7, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 23, 11, 13, 11, 13, 19, 17, 19, 37, 23, 29, 43, 29, 11, 13, 53, 17, 19, 59, 23, 73, 47, 29, 67]
private lemma wc19_len : wc19.length = 100 := rfl
private theorem wc19_ok : checkFrom 1900 wc19 = true := by decide +kernel

private def wc20 : List ℕ := [11, 13, 37, 17, 19, 43, 5, 7, 13, 5, 7, 19, 5, 7, 109, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 109, 41, 29, 31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 79, 5, 7, 31, 11, 13, 37, 17, 19, 43, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 11, 13, 47, 17, 19, 53, 23, 37, 5, 7, 13, 5, 7, 19, 11, 13, 43, 17, 19, 61, 23, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 73, 29, 11, 13, 53, 17, 19, 59]
private lemma wc20_len : wc20.length = 100 := rfl
private theorem wc20_ok : checkFrom 2000 wc20 = true := by decide +kernel

private def wc21 : List ℕ := [23, 43, 47, 29, 79, 53, 11, 13, 59, 17, 19, 5, 7, 67, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 11, 13, 43, 17, 11, 13, 23, 17, 19, 29, 23, 79, 53, 29, 67, 41, 43, 37, 47, 11, 13, 53, 17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17, 5, 7, 23, 11, 13, 29, 17, 19, 11, 13, 157, 17, 19, 31, 23, 59]
private lemma wc21_len : wc21.length = 100 := rfl
private theorem wc21_ok : checkFrom 2100 wc21 = true := by decide +kernel

private def wc22 : List ℕ := [37, 5, 7, 43, 11, 13, 73, 17, 19, 79, 11, 13, 61, 17, 19, 67, 11, 11, 13, 17, 17, 19, 23, 23, 109, 29, 5, 7, 47, 11, 13, 5, 7, 19, 5, 7, 109, 11, 13, 31, 17, 19, 37, 23, 31, 43, 11, 11, 13, 17, 17, 19, 11, 13, 61, 17, 19, 67, 23, 5, 7, 29, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 29, 31, 37, 11, 11, 13, 17, 17, 19, 23, 5, 7, 29, 11, 13, 59, 17, 19, 107, 23, 43, 11, 13, 31]
private lemma wc22_len : wc22.length = 100 := rfl
private theorem wc22_ok : checkFrom 2200 wc22 = true := by decide +kernel

private def wc23 : List ℕ := [17, 5, 7, 23, 5, 7, 29, 11, 13, 137, 17, 19, 101, 23, 31, 47, 11, 13, 53, 17, 19, 59, 23, 43, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 11, 13, 29, 17, 19, 5, 7, 31, 11, 13, 31, 17, 19, 37, 11, 13, 43, 17, 19, 73, 11, 13, 61, 17, 19, 61, 23, 37, 67, 11, 5, 7, 17, 11, 13, 11, 13, 19, 17, 19, 97, 23, 29, 31, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 23, 127, 53, 29, 61, 59, 5, 7, 5]
private lemma wc23_len : wc23.length = 100 := rfl
private theorem wc23_ok : checkFrom 2300 wc23 = true := by decide +kernel

private def wc24 : List ℕ := [7, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 23, 11, 13, 11, 13, 19, 17, 19, 37, 23, 11, 13, 29, 17, 19, 53, 23, 43, 59, 29, 73, 47, 53, 37, 53, 11, 13, 59, 17, 19, 5, 7, 73, 11, 13, 79, 17, 19, 37, 11, 13, 43, 17, 19, 79, 23, 5, 7, 29, 11, 13, 47, 17, 19, 11, 13, 73, 17, 19, 31, 5, 7, 13, 5, 7, 19, 11, 13, 157, 17, 5, 7, 23, 11, 13, 29, 17, 19, 5, 7, 13, 11, 13, 19, 17, 19, 37, 23, 5]
private lemma wc24_len : wc24.length = 100 := rfl
private theorem wc24_ok : checkFrom 2400 wc24 = true := by decide +kernel

private def wc25 : List ℕ := [7, 29, 5, 7, 71, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37, 11, 13, 43, 17, 19, 37, 11, 13, 43, 17, 11, 13, 23, 17, 19, 29, 23, 73, 47, 11, 13, 5, 7, 19, 11, 13, 43, 17, 19, 109, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 47, 17, 19, 53, 23, 31, 47, 29, 31, 53, 41, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61, 23, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19]
private lemma wc25_len : wc25.length = 100 := rfl
private theorem wc25_ok : checkFrom 2500 wc25 = true := by decide +kernel

private def wc26 : List ℕ := [11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 11, 13, 53, 17, 19, 59, 23, 37, 47, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 79, 23, 29, 31, 29, 31, 37, 11, 13, 43, 17, 19, 73, 5, 7, 79, 11, 11, 13, 17, 17, 19, 23, 23, 73, 5, 7, 79, 5, 7, 37, 11, 13, 43, 17, 19, 97, 23, 11, 13, 29, 17, 19, 11, 13, 67, 17, 19, 73, 23, 11, 13, 11, 13, 19, 17, 19, 139, 23, 29, 199, 29, 59, 37, 53, 37, 43, 5, 7, 73, 5]
private lemma wc26_len : wc26.length = 100 := rfl
private theorem wc26_ok : checkFrom 2600 wc26 = true := by decide +kernel

private def wc27 : List ℕ := [7, 79, 5, 7, 199, 11, 13, 67, 17, 5, 7, 23, 5, 7, 11, 11, 13, 17, 17, 19, 23, 5, 7, 29, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 59, 29, 31, 5, 7, 37, 5, 7, 13, 11, 13, 19, 17, 19, 61, 23, 29, 61, 5, 7, 13, 11, 13, 19, 17, 19, 79, 11, 5, 7, 17, 11, 13, 11, 13, 19, 17, 19, 73, 23, 29, 31, 29, 43, 37, 47, 5, 7, 53, 5, 7, 47, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17]
private lemma wc27_len : wc27.length = 100 := rfl
private theorem wc27_ok : checkFrom 2700 wc27 = true := by decide +kernel

private def wc28 : List ℕ := [19, 11, 13, 37, 17, 19, 43, 23, 43, 37, 29, 53, 43, 53, 37, 61, 59, 11, 13, 47, 17, 19, 53, 23, 67, 11, 5, 7, 17, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 31, 17, 19, 31, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 5, 7, 37, 11, 13, 43, 17, 19, 37, 23, 53, 43, 29, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 59, 29, 31, 89, 41, 37, 47, 11, 13, 11, 13, 19]
private lemma wc28_len : wc28.length = 100 := rfl
private theorem wc28_ok : checkFrom 2800 wc28 = true := by decide +kernel

private def wc29 : List ℕ := [17, 11, 13, 23, 17, 19, 5, 7, 37, 5, 7, 43, 11, 13, 37, 17, 5, 7, 23, 11, 13, 29, 17, 19, 41, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37, 5, 7, 43, 11, 13, 37, 17, 19, 43, 23, 47, 73, 29, 11, 13, 11, 13, 19, 17, 19, 67, 11, 13, 73, 17, 19, 37, 23, 11, 13, 29, 17, 19, 47, 23, 109, 53, 29, 103, 47, 107, 37, 5, 7, 43, 11, 13]
private lemma wc29_len : wc29.length = 101 := rfl
private theorem wc29_ok : checkFrom 2900 wc29 = true := by decide +kernel

private lemma wit_exists {n : ℕ} (h8 : 8 ≤ n) (hn : n ≤ 3000) :
    ∃ p, p ∈ Finset.Icc 5 n ∧ IsCounted n p := by
  by_cases h0 : n < 100
  · have res := checkFrom_sound 0 wc0 wc0_ok (n - 0) (by rw [wc0_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h1 : n < 200
  · have res := checkFrom_sound 100 wc1 wc1_ok (n - 100) (by rw [wc1_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h2 : n < 300
  · have res := checkFrom_sound 200 wc2 wc2_ok (n - 200) (by rw [wc2_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h3 : n < 400
  · have res := checkFrom_sound 300 wc3 wc3_ok (n - 300) (by rw [wc3_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h4 : n < 500
  · have res := checkFrom_sound 400 wc4 wc4_ok (n - 400) (by rw [wc4_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h5 : n < 600
  · have res := checkFrom_sound 500 wc5 wc5_ok (n - 500) (by rw [wc5_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h6 : n < 700
  · have res := checkFrom_sound 600 wc6 wc6_ok (n - 600) (by rw [wc6_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h7 : n < 800
  · have res := checkFrom_sound 700 wc7 wc7_ok (n - 700) (by rw [wc7_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h8 : n < 900
  · have res := checkFrom_sound 800 wc8 wc8_ok (n - 800) (by rw [wc8_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h9 : n < 1000
  · have res := checkFrom_sound 900 wc9 wc9_ok (n - 900) (by rw [wc9_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h10 : n < 1100
  · have res := checkFrom_sound 1000 wc10 wc10_ok (n - 1000) (by rw [wc10_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h11 : n < 1200
  · have res := checkFrom_sound 1100 wc11 wc11_ok (n - 1100) (by rw [wc11_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h12 : n < 1300
  · have res := checkFrom_sound 1200 wc12 wc12_ok (n - 1200) (by rw [wc12_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h13 : n < 1400
  · have res := checkFrom_sound 1300 wc13 wc13_ok (n - 1300) (by rw [wc13_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h14 : n < 1500
  · have res := checkFrom_sound 1400 wc14 wc14_ok (n - 1400) (by rw [wc14_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h15 : n < 1600
  · have res := checkFrom_sound 1500 wc15 wc15_ok (n - 1500) (by rw [wc15_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h16 : n < 1700
  · have res := checkFrom_sound 1600 wc16 wc16_ok (n - 1600) (by rw [wc16_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h17 : n < 1800
  · have res := checkFrom_sound 1700 wc17 wc17_ok (n - 1700) (by rw [wc17_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h18 : n < 1900
  · have res := checkFrom_sound 1800 wc18 wc18_ok (n - 1800) (by rw [wc18_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h19 : n < 2000
  · have res := checkFrom_sound 1900 wc19 wc19_ok (n - 1900) (by rw [wc19_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h20 : n < 2100
  · have res := checkFrom_sound 2000 wc20 wc20_ok (n - 2000) (by rw [wc20_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h21 : n < 2200
  · have res := checkFrom_sound 2100 wc21 wc21_ok (n - 2100) (by rw [wc21_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h22 : n < 2300
  · have res := checkFrom_sound 2200 wc22 wc22_ok (n - 2200) (by rw [wc22_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h23 : n < 2400
  · have res := checkFrom_sound 2300 wc23 wc23_ok (n - 2300) (by rw [wc23_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h24 : n < 2500
  · have res := checkFrom_sound 2400 wc24 wc24_ok (n - 2400) (by rw [wc24_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h25 : n < 2600
  · have res := checkFrom_sound 2500 wc25 wc25_ok (n - 2500) (by rw [wc25_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h26 : n < 2700
  · have res := checkFrom_sound 2600 wc26 wc26_ok (n - 2600) (by rw [wc26_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h27 : n < 2800
  · have res := checkFrom_sound 2700 wc27 wc27_ok (n - 2700) (by rw [wc27_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h28 : n < 2900
  · have res := checkFrom_sound 2800 wc28 wc28_ok (n - 2800) (by rw [wc28_len]; omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  have res := checkFrom_sound 2900 wc29 wc29_ok (n - 2900) (by rw [wc29_len]; omega) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at res

theorem H1_proof : OMA.R_oeis_a319178_R1.H1 := by
  intro n h8 hn
  obtain ⟨p, hp_mem, hp_cnt⟩ := wit_exists h8 hn
  classical
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hp_cnt⟩⟩

end OMA.R_oeis_a319178_R1.Proof

theorem OMA.solution : OMA.R_oeis_a319178_R1.H1 :=
  OMA.R_oeis_a319178_R1.Proof.H1_proof
