import OMAReductions.R_oeis_a052999_R1
import Mathlib.NumberTheory.LucasPrimality

open OMA.S_oeis_a052999

private lemma nz_filter (p : ℕ) :
    nonzeroDigits p =
      (Nat.digits 10 p).filter (fun d => d != 0) := by
  unfold nonzeroDigits
  first
  | rfl
  | congr 1
    funext d
    by_cases hd : d = 0
    · subst d
      rfl
    · simp [hd]

private lemma sum_filter_nonzero (l : List ℕ) :
    (l.filter (fun d => d != 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 0
    · subst d
      simp [ih]
    · simp [hd, ih]

private lemma dvd_ofDigits_aux
    (d : ℕ) (l : List ℕ)
    (h : ∀ x ∈ l, d ∣ x) :
    d ∣ (Nat.ofDigits 10 l : ℕ) := by
  induction l with
  | nil =>
    simp [Nat.ofDigits]
  | cons a l ih =>
    change d ∣ a + 10 * (Nat.ofDigits 10 l : ℕ)
    have ha : d ∣ a := h a (by simp)
    have hl : ∀ x ∈ l, d ∣ x := by
      intro x hx
      exact h x (by simp [hx])
    exact Nat.dvd_add ha
      (Nat.dvd_mul_left_of_dvd (ih hl) 10)

private lemma dvd_of_nonzero_digits
    (d p : ℕ)
    (h : ∀ x ∈ nonzeroDigits p, d ∣ x) :
    d ∣ p := by
  rw [← Nat.ofDigits_digits 10 p]
  apply dvd_ofDigits_aux
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  · apply h
    rw [nz_filter]
    simp [hx, hz]

private lemma nz_ne_nil {p : ℕ} (hp : p ≠ 0) :
    nonzeroDigits p ≠ [] := by
  intro h
  have hz : 0 ∣ p :=
    dvd_of_nonzero_digits 0 p (by simp [h])
  exact hp (Nat.eq_zero_of_zero_dvd hz)

private lemma nz_digit_bounds
    {p d : ℕ} (h : d ∈ nonzeroDigits p) :
    0 < d ∧ d < 10 := by
  have hh : d ∈ Nat.digits 10 p ∧ d ≠ 0 := by
    simpa [nz_filter] using h
  exact ⟨by omega,
    Nat.digits_lt_base (by decide : 1 < 10) hh.1⟩

private lemma single_of_len
    (l : List ℕ)
    (hn : l ≠ [])
    (hl : l.length ≤ 1) :
    ∃ b : ℕ, l = [b] := by
  cases l with
  | nil =>
    exact (hn rfl).elim
  | cons b t =>
    cases t with
    | nil =>
      exact ⟨b, rfl⟩
    | cons c t =>
      simp only [List.length_cons] at hl
      omega

private lemma no_small_div
    {p : ℕ} (hp : p.Prime)
    (d : ℕ) (hd : 1 < d) (hdp : d < p) :
    ¬ d ∣ p := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with h | h <;>
    omega

/-
Kernel-computable modular exponentiation.
The first recursive argument bounds the number of binary digits.
Every intermediate arithmetic result is reduced modulo m.
-/

private def certPow (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
      (certPow m b k (e / 2) ^ 2 *
        (if e % 2 = 0 then 1 else b)) % m

private lemma certPow_spec
    (m b k e : ℕ) (he : e < 2 ^ k) :
    (certPow m b k e : ZMod m) =
      (b : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst e
    rw [certPow, ZMod.natCast_mod,
      Nat.cast_one, pow_zero]
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    rw [certPow, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_pow,
      ih (e / 2) hhalf, ← pow_mul]
    by_cases h : e % 2 = 0
    · have hh : e / 2 * 2 = e := by omega
      rw [if_pos h, Nat.cast_one, mul_one, hh]
    · have hh : e / 2 * 2 + 1 = e := by omega
      rw [if_neg h, ← pow_succ, hh]

private lemma certPow_mod (m b k e : ℕ) :
    certPow m b k e % m = certPow m b k e := by
  cases k <;> simp only [certPow, Nat.mod_mod]

private lemma prime_dvd_list_prod
    {q : ℕ} (hq : q.Prime) (l : List ℕ) :
    (∀ r ∈ l, r.Prime) →
      q ∣ l.prod → q ∈ l := by
  induction l with
  | nil =>
    intro hl hd
    simp only [List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons r l ih =>
    intro hl hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : r.Prime := hl r (by simp)
      rcases (Nat.dvd_prime hr).mp hd with h | h
      · exact (hq.ne_one h).elim
      · exact List.mem_cons.mpr (Or.inl h)
    · apply List.mem_cons.mpr
      right
      apply ih
      · intro s hs
        exact hl s (List.mem_cons.mpr (Or.inr hs))
      · exact hd

private lemma lucas_from_cert
    (p a k : ℕ) (l : List ℕ)
    (hk : p - 1 < 2 ^ k)
    (hfac : l.prod = p - 1)
    (hprime : ∀ q ∈ l, q.Prime)
    (hroot : certPow p a k (p - 1) = 1 % p)
    (hrest : ∀ q ∈ l,
      certPow p a k ((p - 1) / q) ≠ 1 % p) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← certPow_spec p a k (p - 1) hk,
      hroot, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd he
    have hdiv : q ∣ l.prod := by
      rw [hfac]
      exact hd
    have hmem : q ∈ l :=
      prime_dvd_list_prod hq l hprime hdiv
    have hkq : (p - 1) / q < 2 ^ k :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hk
    rw [← certPow_spec p a k ((p - 1) / q) hkq] at he
    have he' :
        (certPow p a k ((p - 1) / q) : ZMod p) =
          ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_one] using he
    have hm :=
      (ZMod.natCast_eq_natCast_iff'
        (certPow p a k ((p - 1) / q)) 1 p).mp he'
    rw [certPow_mod] at hm
    exact hrest q hmem hm

/-
Explicit recursive Lucas certificates.
The factor lists include multiplicities.
No computation constructs the unreduced large powers.
-/

set_option maxRecDepth 10000 in
private lemma cert_1613 : Nat.Prime 1613 := by
  apply lucas_from_cert 1613 3 11 [2, 2, 13, 31]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_752459 : Nat.Prime 752459 := by
  apply lucas_from_cert 752459 2 20 [2, 7, 71, 757]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_3511 : Nat.Prime 3511 := by
  apply lucas_from_cert 3511 7 12 [2, 3, 3, 3, 5, 13]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_35111 : Nat.Prime 35111 := by
  apply lucas_from_cert 35111 13 16 [2, 5, 3511]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3511
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_1474663 : Nat.Prime 1474663 := by
  apply lucas_from_cert 1474663 6 21 [2, 3, 7, 35111]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_35111
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_49081 : Nat.Prime 49081 := by
  apply lucas_from_cert 49081 11 16 [2, 2, 2, 3, 5, 409]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_13679 : Nat.Prime 13679 := by
  apply lucas_from_cert 13679 7 14 [2, 7, 977]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_191507 : Nat.Prime 191507 := by
  apply lucas_from_cert 191507 2 18 [2, 7, 13679]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_13679
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_413571622949 :
    Nat.Prime 413571622949 := by
  apply lucas_from_cert 413571622949 2 39
    [2, 2, 11, 49081, 191507]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_49081
    · exact cert_191507
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

set_option maxRecDepth 10000 in
private lemma cert_827143245899 :
    Nat.Prime 827143245899 := by
  apply lucas_from_cert 827143245899 2 40
    [2, 413571622949]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact cert_413571622949
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private lemma prime_big :
    Nat.Prime 80000000000000000000000000000003 := by
  apply lucas_from_cert
    80000000000000000000000000000003 2 106
    [2, 41, 659, 1613, 752459, 1474663, 827143245899]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1613
    · exact cert_752459
    · exact cert_1474663
    · exact cert_827143245899
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

set_option maxRecDepth 10000 in
private lemma big_digits :
    nonzeroDigits 80000000000000000000000000000003 =
      [3, 8] := by
  decide +kernel

private lemma perm_of_digits
    {a b q : ℕ}
    (h : nonzeroDigits q = [a, b] ∨
         nonzeroDigits q = [b, a]) :
    List.Perm [a, b] (nonzeroDigits q) := by
  rcases h with h | h
  · simpa only [h] using (List.Perm.refl [a, b])
  · simpa only [h] using (List.Perm.swap b a [])

private def PairWitness (a b : ℕ) : Prop :=
  ∃ r s : ℕ,
    r.Prime ∧ s.Prime ∧ r ≠ s ∧
      List.Perm [a, b] (nonzeroDigits r) ∧
      List.Perm [a, b] (nonzeroDigits s)

private lemma witness_from
    {a b : ℕ} (r s : ℕ)
    (hr : r.Prime)
    (hs : s.Prime)
    (hrs : r ≠ s)
    (hdr : nonzeroDigits r = [a, b] ∨
           nonzeroDigits r = [b, a])
    (hds : nonzeroDigits s = [a, b] ∨
           nonzeroDigits s = [b, a]) :
    PairWitness a b :=
  ⟨r, s, hr, hs, hrs,
    perm_of_digits hdr, perm_of_digits hds⟩

/-
The finite classification is split by the units digit.
Arithmetic contradictions are handled before constructing witnesses.
-/

set_option maxHeartbeats 8000000 in
private lemma pair_witnesses
    (a b : ℕ)
    (ha : a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9)
    (hb0 : 0 < b)
    (hb10 : b < 10)
    (h3 : (a + b) % 3 ≠ 0)
    (h77 : ¬ (a = 7 ∧ b = 7)) :
    PairWitness a b := by
  rcases ha with rfl | rfl | rfl | rfl
  · have hb :
        b = 1 ∨ b = 3 ∨ b = 4 ∨
        b = 6 ∨ b = 7 ∨ b = 9 := by
      omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness_from 11 101
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 13 31
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 41 401
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 61 601
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 17 71
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 19 109
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
  · have hb :
        b = 1 ∨ b = 2 ∨ b = 4 ∨
        b = 5 ∨ b = 7 ∨ b = 8 := by
      omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness_from 13 31
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 23 2003
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 43 4003
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 53 503
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 37 73
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 83
        80000000000000000000000000000003
        (by norm_num) prime_big (by decide)
        (by decide +kernel) (Or.inl big_digits)
  · have hb7 : b ≠ 7 := by
      intro he
      exact h77 ⟨rfl, he⟩
    have hb :
        b = 1 ∨ b = 3 ∨ b = 4 ∨
        b = 6 ∨ b = 9 := by
      omega
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact witness_from 17 71
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 37 73
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 47 4007
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 67 607
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 79 97
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
  · have hb :
        b = 1 ∨ b = 2 ∨ b = 4 ∨
        b = 5 ∨ b = 7 ∨ b = 8 := by
      omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness_from 19 109
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 29 200009
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 409 40009
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 59 509
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 79 97
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)
    · exact witness_from 89 809
        (by norm_num) (by norm_num) (by decide)
        (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma prime_two_digits
    (p : ℕ)
    (hp : p.Prime)
    (hp9 : 9 < p)
    (hlen : (nonzeroDigits p).length ≤ 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
      sameNonzeroDigits p q := by
  have hp0 : 0 < p := by omega

  have hm2 : p % 2 ≠ 0 := by
    intro h
    exact no_small_div hp 2 (by decide) (by omega)
      (Nat.dvd_of_mod_eq_zero h)

  have hm5 : p % 5 ≠ 0 := by
    intro h
    exact no_small_div hp 5 (by decide) (by omega)
      (Nat.dvd_of_mod_eq_zero h)

  have ha2 : (p % 10) % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 10)]
    exact hm2

  have ha5 : (p % 10) % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 10)]
    exact hm5

  have ha10 : p % 10 < 10 :=
    Nat.mod_lt p (by decide)

  have ha :
      p % 10 = 1 ∨ p % 10 = 3 ∨
      p % 10 = 7 ∨ p % 10 = 9 := by
    omega

  have ha0 : p % 10 ≠ 0 := by omega

  have hshape :
      nonzeroDigits p =
        p % 10 :: nonzeroDigits (p / 10) := by
    rw [nz_filter p, nz_filter (p / 10),
        Nat.digits_def' (by decide : 1 < 10) hp0]
    simp [ha0]

  have htail_nonempty :
      nonzeroDigits (p / 10) ≠ [] :=
    nz_ne_nil (by omega)

  have htail_len :
      (nonzeroDigits (p / 10)).length ≤ 1 := by
    rw [hshape] at hlen
    simp only [List.length_cons] at hlen
    omega

  obtain ⟨b, hb⟩ :=
    single_of_len
      (nonzeroDigits (p / 10))
      htail_nonempty htail_len

  have hdigits :
      nonzeroDigits p = [p % 10, b] := by
    rw [hshape, hb]

  have hbmem : b ∈ nonzeroDigits (p / 10) := by
    rw [hb]
    simp

  obtain ⟨hb0, hb10⟩ := nz_digit_bounds hbmem

  have hsum :
      (Nat.digits 10 p).sum = p % 10 + b := by
    have hs := sum_filter_nonzero (Nat.digits 10 p)
    rw [← nz_filter p, hdigits] at hs
    simpa using hs.symm

  have h3 : (p % 10 + b) % 3 ≠ 0 := by
    intro h
    apply no_small_div hp 3 (by decide) (by omega)
    apply (Nat.three_dvd_iff p).mpr
    rw [hsum]
    exact Nat.dvd_of_mod_eq_zero h

  have h77 : ¬ (p % 10 = 7 ∧ b = 7) := by
    rintro ⟨ha7, hb7⟩
    apply no_small_div hp 7 (by decide) (by omega)
    apply dvd_of_nonzero_digits
    have hdd : nonzeroDigits p = [7, 7] := by
      simpa [ha7, hb7] using hdigits
    intro d hd
    rw [hdd] at hd
    have hd7 : d = 7 := by
      simpa using hd
    simp [hd7]

  obtain ⟨r, s, hr, hs, hrs, hpr, hps⟩ :=
    pair_witnesses (p % 10) b
      ha hb0 hb10 h3 h77

  by_cases he : r = p
  · refine ⟨s, hs, ?_, ?_⟩
    · intro he'
      exact hrs (he.trans he'.symm)
    · change List.Perm (nonzeroDigits p)
        (nonzeroDigits s)
      rw [hdigits]
      exact hps
  · refine ⟨r, hr, he, ?_⟩
    change List.Perm (nonzeroDigits p)
      (nonzeroDigits r)
    rw [hdigits]
    exact hpr

theorem OMA.solution : OMA.R_oeis_a052999_R1.H2 := by
  intro n hn hlen

  have hinf : Set.Infinite {p : ℕ | p.Prime} :=
    Nat.infinite_setOfPred_prime

  have hp : (prime n).Prime := by
    unfold prime
    exact Nat.nth_mem_of_infinite hinf _

  have hbound : n - 1 ≤ prime n := by
    unfold prime
    apply Nat.le_nth
    intro hf
    exact (hinf hf).elim

  exact prime_two_digits (prime n) hp
    (by omega) hlen
