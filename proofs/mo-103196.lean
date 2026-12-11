import OMAStatements.S_mo_103196
import Mathlib

open OMA.S_mo_103196 Polynomial

private lemma add_self_zmod2 (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma add_self_poly (x : (ZMod 2)[X]) : x + x = 0 := by
  ext n
  simp only [coeff_add, coeff_zero]
  exact add_self_zmod2 (x.coeff n)

private lemma sq_plus_one : ((X + 1) * (X + 1) : (ZMod 2)[X]) = X ^ 2 + 1 := by
  have h : ((X + 1) * (X + 1) : (ZMod 2)[X]) = X * X + (X + X) + 1 := by
    simp only [add_mul, mul_add, one_mul, mul_one]; abel
  rw [h, ← pow_two, add_self_poly, add_zero]

private lemma sq2_plus_one : ((X ^ 2 + 1) * (X ^ 2 + 1) : (ZMod 2)[X]) = X ^ 4 + 1 := by
  have h : ((X ^ 2 + 1) * (X ^ 2 + 1) : (ZMod 2)[X]) = X ^ 2 * X ^ 2 + (X ^ 2 + X ^ 2) + 1 := by
    simp only [add_mul, mul_add, one_mul, mul_one]; abel
  rw [h, ← pow_two, ← pow_mul, add_self_poly, add_zero]

private lemma support4 (a b c d : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (X ^ a + X ^ b + X ^ c + X ^ d : (ZMod 2)[X]).support = ({a, b, c, d} : Finset ℕ) := by
  ext n
  simp only [mem_support_iff, coeff_add, coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    have ha : ¬(n = a) := fun he => hn (Or.inl he)
    have hb : ¬(n = b) := fun he => hn (Or.inr (Or.inl he))
    have hc : ¬(n = c) := fun he => hn (Or.inr (Or.inr (Or.inl he)))
    have hd : ¬(n = d) := fun he => hn (Or.inr (Or.inr (Or.inr he)))
    simp only [if_neg ha, if_neg hb, if_neg hc, if_neg hd] at h
    exact absurd (by decide : (0 + 0 + 0 + 0 : ZMod 2) = 0) h
  · intro h
    rcases h with h | h | h | h
    · have hb : ¬(n = b) := fun hnb => hab (h.symm.trans hnb)
      have hc : ¬(n = c) := fun hnc => hac (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => had (h.symm.trans hnd)
      rw [if_pos h, if_neg hb, if_neg hc, if_neg hd]
      decide
    · have ha : ¬(n = a) := fun hna => hab (hna.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hbc (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => hbd (h.symm.trans hnd)
      rw [if_neg ha, if_pos h, if_neg hc, if_neg hd]
      decide
    · have ha : ¬(n = a) := fun hna => hac (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbc (hnb.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hcd (h.symm.trans hnd)
      rw [if_neg ha, if_neg hb, if_pos h, if_neg hd]
      decide
    · have ha : ¬(n = a) := fun hna => had (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbd (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hcd (hnc.symm.trans h)
      rw [if_neg ha, if_neg hb, if_neg hc, if_pos h]
      decide

private lemma support5 (a b c d e : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (X ^ a + X ^ b + X ^ c + X ^ d + X ^ e : (ZMod 2)[X]).support
      = ({a, b, c, d, e} : Finset ℕ) := by
  ext n
  simp only [mem_support_iff, coeff_add, coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    have ha : ¬(n = a) := fun he => hn (Or.inl he)
    have hb : ¬(n = b) := fun he => hn (Or.inr (Or.inl he))
    have hc : ¬(n = c) := fun he => hn (Or.inr (Or.inr (Or.inl he)))
    have hd : ¬(n = d) := fun he => hn (Or.inr (Or.inr (Or.inr (Or.inl he))))
    have he2 : ¬(n = e) := fun hz => hn (Or.inr (Or.inr (Or.inr (Or.inr hz))))
    simp only [if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_neg he2] at h
    exact absurd (by decide : (0 + 0 + 0 + 0 + 0 : ZMod 2) = 0) h
  · intro h
    rcases h with h | h | h | h | h
    · have hb : ¬(n = b) := fun hnb => hab (h.symm.trans hnb)
      have hc : ¬(n = c) := fun hnc => hac (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => had (h.symm.trans hnd)
      have hf : ¬(n = e) := fun hne => hae (h.symm.trans hne)
      rw [if_pos h, if_neg hb, if_neg hc, if_neg hd, if_neg hf]
      decide
    · have ha : ¬(n = a) := fun hna => hab (hna.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hbc (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => hbd (h.symm.trans hnd)
      have hf : ¬(n = e) := fun hne => hbe (h.symm.trans hne)
      rw [if_neg ha, if_pos h, if_neg hc, if_neg hd, if_neg hf]
      decide
    · have ha : ¬(n = a) := fun hna => hac (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbc (hnb.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hcd (h.symm.trans hnd)
      have hf : ¬(n = e) := fun hne => hce (h.symm.trans hne)
      rw [if_neg ha, if_neg hb, if_pos h, if_neg hd, if_neg hf]
      decide
    · have ha : ¬(n = a) := fun hna => had (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbd (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hcd (hnc.symm.trans h)
      have hf : ¬(n = e) := fun hne => hde (h.symm.trans hne)
      rw [if_neg ha, if_neg hb, if_neg hc, if_pos h, if_neg hf]
      decide
    · have ha : ¬(n = a) := fun hna => hae (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbe (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hce (hnc.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hde (hnd.symm.trans h)
      rw [if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos h]
      decide

private lemma support6 (a b c d e f : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    (X ^ a + X ^ b + X ^ c + X ^ d + X ^ e + X ^ f : (ZMod 2)[X]).support
      = ({a, b, c, d, e, f} : Finset ℕ) := by
  ext n
  simp only [mem_support_iff, coeff_add, coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    have ha : ¬(n = a) := fun he => hn (Or.inl he)
    have hb : ¬(n = b) := fun he => hn (Or.inr (Or.inl he))
    have hc : ¬(n = c) := fun he => hn (Or.inr (Or.inr (Or.inl he)))
    have hd : ¬(n = d) := fun he => hn (Or.inr (Or.inr (Or.inr (Or.inl he))))
    have he2 : ¬(n = e) := fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
    have hf2 : ¬(n = f) := fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
    simp only [if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_neg he2, if_neg hf2] at h
    exact absurd (by decide : (0 + 0 + 0 + 0 + 0 + 0 : ZMod 2) = 0) h
  · intro h
    rcases h with h | h | h | h | h | h
    · have hb : ¬(n = b) := fun hnb => hab (h.symm.trans hnb)
      have hc : ¬(n = c) := fun hnc => hac (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => had (h.symm.trans hnd)
      have he2 : ¬(n = e) := fun hne => hae (h.symm.trans hne)
      have hf2 : ¬(n = f) := fun hnff => haf (h.symm.trans hnff)
      rw [if_pos h, if_neg hb, if_neg hc, if_neg hd, if_neg he2, if_neg hf2]
      decide
    · have ha : ¬(n = a) := fun hna => hab (hna.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hbc (h.symm.trans hnc)
      have hd : ¬(n = d) := fun hnd => hbd (h.symm.trans hnd)
      have he2 : ¬(n = e) := fun hne => hbe (h.symm.trans hne)
      have hf2 : ¬(n = f) := fun hnff => hbf (h.symm.trans hnff)
      rw [if_neg ha, if_pos h, if_neg hc, if_neg hd, if_neg he2, if_neg hf2]
      decide
    · have ha : ¬(n = a) := fun hna => hac (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbc (hnb.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hcd (h.symm.trans hnd)
      have he2 : ¬(n = e) := fun hne => hce (h.symm.trans hne)
      have hf2 : ¬(n = f) := fun hnff => hcf (h.symm.trans hnff)
      rw [if_neg ha, if_neg hb, if_pos h, if_neg hd, if_neg he2, if_neg hf2]
      decide
    · have ha : ¬(n = a) := fun hna => had (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbd (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hcd (hnc.symm.trans h)
      have he2 : ¬(n = e) := fun hne => hde (h.symm.trans hne)
      have hf2 : ¬(n = f) := fun hnff => hdf (h.symm.trans hnff)
      rw [if_neg ha, if_neg hb, if_neg hc, if_pos h, if_neg he2, if_neg hf2]
      decide
    · have ha : ¬(n = a) := fun hna => hae (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbe (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hce (hnc.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hde (hnd.symm.trans h)
      have hf2 : ¬(n = f) := fun hnff => hef (h.symm.trans hnff)
      rw [if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos h, if_neg hf2]
      decide
    · have ha : ¬(n = a) := fun hna => haf (hna.symm.trans h)
      have hb : ¬(n = b) := fun hnb => hbf (hnb.symm.trans h)
      have hc : ¬(n = c) := fun hnc => hcf (hnc.symm.trans h)
      have hd : ¬(n = d) := fun hnd => hdf (hnd.symm.trans h)
      have he2 : ¬(n = e) := fun hne => hef (hne.symm.trans h)
      rw [if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_neg he2, if_pos h]
      decide

private lemma card4 (a b c d : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  have s1 : a ∉ ({b, c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s2 : b ∉ ({c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s3 : c ∉ ({d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem s1, Finset.card_insert_of_notMem s2,
    Finset.card_insert_of_notMem s3, Finset.card_singleton]

private lemma card5 (a b c d e : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset ℕ).card = 5 := by
  have s1 : a ∉ ({b, c, d, e} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s2 : b ∉ ({c, d, e} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s3 : c ∉ ({d, e} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s4 : d ∉ ({e} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem s1, Finset.card_insert_of_notMem s2,
    Finset.card_insert_of_notMem s3, Finset.card_insert_of_notMem s4, Finset.card_singleton]

private lemma card6 (a b c d e f : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ({a, b, c, d, e, f} : Finset ℕ).card = 6 := by
  have s1 : a ∉ ({b, c, d, e, f} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s2 : b ∉ ({c, d, e, f} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s3 : c ∉ ({d, e, f} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s4 : d ∉ ({e, f} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have s5 : e ∉ ({f} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem s1, Finset.card_insert_of_notMem s2,
    Finset.card_insert_of_notMem s3, Finset.card_insert_of_notMem s4,
    Finset.card_insert_of_notMem s5, Finset.card_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  constructor
  · intro h
    have hc := congrArg (coeff · 0) h
    rw [coeff_add, coeff_X, coeff_one, coeff_zero] at hc
    rw [if_neg (by decide : ¬((1 : ℕ) = 0)), if_pos (rfl : (0 : ℕ) = 0), zero_add] at hc
    exact (by decide : ¬((1 : ZMod 2) = 0)) hc
  · have hf : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + X ^ 0 := by
      have e : f N = X ^ N + (X ^ 3 + X ^ 2 + X + 1) := by
        simp only [f]; abel
      rw [e, add_mul]
      have e2 : (X ^ N * (X + 1) : (ZMod 2)[X]) = X ^ (N + 1) + X ^ N := by
        rw [mul_add, mul_one, ← pow_succ]
      have e3 : ((X ^ 3 + X ^ 2 + X + 1) * (X + 1) : (ZMod 2)[X]) = X ^ 4 + X ^ 0 := by
        have fac : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) = (X ^ 2 + 1) * (X + 1) := by ring
        rw [pow_zero, fac, mul_assoc, sq_plus_one, sq2_plus_one]
      rw [e2, e3]; abel
    have hg : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + X ^ 0 := by
      have e : g N = X ^ N + (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
        simp only [g]; abel
      rw [e, add_mul]
      have e2 : (X ^ N * (X + 1) : (ZMod 2)[X]) = X ^ (N + 1) + X ^ N := by
        rw [mul_add, mul_one, ← pow_succ]
      have e3 : ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X + 1) : (ZMod 2)[X]) = X ^ 5 + X ^ 0 := by
        have hq : ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) : (ZMod 2)[X])
            = X * ((X ^ 2 + 1) * (X + 1)) + 1 := by ring
        rw [pow_zero, hq, add_mul, one_mul, mul_assoc, mul_assoc, sq_plus_one, sq2_plus_one,
          mul_add, mul_one]
        have h : (X * X ^ 4 : (ZMod 2)[X]) = X ^ 5 := by rw [← pow_succ']
        rw [h]
        have h2 : (X ^ 5 + X + (X + 1) : (ZMod 2)[X]) = X ^ 5 + (X + X) + 1 := by abel
        rw [h2, add_self_poly, add_zero]
      rw [e2, e3]; abel
    have hfe : f N = X ^ N + X ^ 3 + X ^ 2 + X ^ 1 + X ^ 0 := by
      simp only [f, pow_one, pow_zero]
    have hge : g N = X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X ^ 1 + X ^ 0 := by
      simp only [g, pow_one, pow_zero]
    have hfw1 : weight (f N * (X + 1)) = 4 := by
      rw [hf]
      show (X ^ (N + 1) + X ^ N + X ^ 4 + X ^ 0 : (ZMod 2)[X]).support.card = 4
      rw [support4 (N + 1) N 4 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        card4 (N + 1) N 4 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hgw1 : weight (g N * (X + 1)) = 4 := by
      rw [hg]
      show (X ^ (N + 1) + X ^ N + X ^ 5 + X ^ 0 : (ZMod 2)[X]).support.card = 4
      rw [support4 (N + 1) N 5 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        card4 (N + 1) N 5 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hfw : weight (f N) = 5 := by
      rw [hfe]
      show (X ^ N + X ^ 3 + X ^ 2 + X ^ 1 + X ^ 0 : (ZMod 2)[X]).support.card = 5
      rw [support5 N 3 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega),
        card5 N 3 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hgw : weight (g N) = 6 := by
      rw [hge]
      show (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X ^ 1 + X ^ 0 : (ZMod 2)[X]).support.card = 6
      rw [support6 N 4 3 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega),
        card6 N 4 3 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
    rw [hfw1, hgw1, hfw, hgw]
    decide
