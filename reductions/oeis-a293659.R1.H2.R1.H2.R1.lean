import OMAReductions.R_oeis_a293659_R1_H2_R1

/-!
# A293659. Two cyclic runs force a large period

Credit: @JohnnyHBomb

Write the two-run word as d^a e^b with the longer run first. For a prime p
where 6 generates the multiplicative group, moving the cut through the
longer run visits every nonzero power of 6 once a ≥ p - 2. The two-block
formula forces p - 1 to divide either b or the total length. The former
would make both runs even, impossible modulo 7. This applies simultaneously
at the eight primes below. The proof also gives the general order criterion.
-/

namespace OMA.R_oeis_a293659_R1_H2_R1_H2_R1

/-- The two-run case remaining after the order sieve. -/
def H1 : Prop :=
  ∀ d e a b : ℕ, ((d = 1 ∧ e = 5) ∨ (d = 5 ∧ e = 1)) →
    0 < b → b ≤ a → Odd b → 2316298224240 ∣ a + b →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ a + 2 →
      IsPrimitiveRoot (6 : ZMod p) (p - 1) → p - 1 ∣ a + b) →
    ∃ shift, ¬ (Nat.ofDigits 6 ((List.replicate a d ++ List.replicate b e).rotate shift)).Prime

/-- The mixed words with no cyclic presentation as two runs. -/
def H2 : Prop :=
  ∀ (f g : ℕ) (tail : List ℕ),
    ((f = 1 ∧ g = 5) ∨ (f = 5 ∧ g = 1)) →
    (∀ digit ∈ tail, digit = 1 ∨ digit = 5) → 240 ∣ 32 + tail.length →
    let word := (List.replicate 16 f ++ List.replicate 16 g) ++ tail
    (¬ ∃ s d e a b : ℕ, ((d = 1 ∧ e = 5) ∨ (d = 5 ∧ e = 1)) ∧
      0 < b ∧ b ≤ a ∧ word.rotate s = List.replicate a d ++ List.replicate b e) →
    ∃ shift, ¬ (Nat.ofDigits 6 (word.rotate shift)).Prime

lemma block (p d k : ℕ) :
    5 * ((Nat.ofDigits 6 (List.replicate k d) : ℕ) : ZMod p) =
      (d : ZMod p) * (6^k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ]
    linear_combination 6 * ih

/-- The cut has t copies of d remaining before the e-block. -/
lemma cut (p d e a b t : ℕ) (ht : t ≤ a) :
    5 * ((Nat.ofDigits 6 ((List.replicate a d ++ List.replicate b e).rotate (a-t)) : ℕ) :
        ZMod p) =
      (d : ZMod p) * (6^(a+b) - 1) + ((e:ZMod p)-d) * (6^b - 1) * 6^t := by
  have hr : (List.replicate a d ++ List.replicate b e).rotate (a-t) =
      (List.replicate t d ++ List.replicate b e) ++ List.replicate (a-t) d := by
    have h : List.replicate a d = List.replicate (a-t) d ++ List.replicate t d := by
      rw [← List.replicate_add, Nat.sub_add_cancel ht]
    rw [h, List.append_assoc]
    simpa only [List.length_replicate] using
      (List.rotate_append_length_eq (List.replicate (a-t) d)
        (List.replicate t d ++ List.replicate b e))
  rw [hr]
  simp only [Nat.ofDigits_append, List.length_append, List.length_replicate, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h : (6 : ZMod p)^(a+b) = 6^(t+b)*6^(a-t) := by
    rw [← pow_add, show a+b = t+b+(a-t) by omega]
  rw [h, pow_add]
  linear_combination block p d t + (6:ZMod p)^t * block p e b +
    (6:ZMod p)^t * 6^b * block p d (a-t)

lemma big (w : List ℕ) (hl : 4 ≤ w.length) (hz : 0 ∉ w) :
    w.length + 2 < Nat.ofDigits 6 w := by
  have aux (l : List ℕ) (h : 0 ∉ l) : l.length ≤ Nat.ofDigits 6 l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.mem_cons, not_or] at h
      have := ih h.2
      rw [List.length_cons, Nat.ofDigits_cons]
      omega
  cases w with
  | nil => simp at hl
  | cons x w =>
    simp only [List.mem_cons, not_or] at hz
    have := aux w hz.2
    rw [List.length_cons] at hl
    rw [List.length_cons, Nat.ofDigits_cons]
    omega

lemma nonvanishing (w : List ℕ)
    (hp : ∀ s, (Nat.ofDigits 6 (w.rotate s)).Prime) (hlen : 4 ≤ w.length)
    (p : ℕ) (lo : 7 ≤ p) (hi : p ≤ w.length + 2) (s : ℕ) :
    5 * ((Nat.ofDigits 6 (w.rotate s) : ℕ) : ZMod p) ≠ 0 := by
  have hz := OMA.R_oeis_a293659_R1_H2_R1.nonzero_digits w hp
  have hlarge := big (w.rotate s) (by simpa using hlen)
    (by simpa only [List.mem_rotate] using hz)
  rw [List.length_rotate] at hlarge
  intro eq
  have hdiv : p ∣ 5 * Nat.ofDigits 6 (w.rotate s) :=
    (ZMod.natCast_eq_zero_iff _ p).mp (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact eq)
  have := (hp s).coprime_iff_not_dvd.mpr
    (show ¬ Nat.ofDigits 6 (w.rotate s) ∣ p from
      fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have hd := this.symm.dvd_of_dvd_mul_right hdiv
  have := Nat.le_of_dvd (by decide : 0 < 5) hd
  omega

lemma odd_shorter (d e a b : ℕ) (ha : 120 ≤ a) (period : 240 ∣ a+b)
    (hp : ∀ s, (Nat.ofDigits 6 ((List.replicate a d ++ List.replicate b e).rotate s)).Prime) :
    Odd b := by
  rw [Nat.odd_iff]
  by_contra hn
  have hb : 2 ∣ b := by omega
  have h : 2 ∣ a+b := dvd_trans (by decide : 2 ∣ 240) period
  have aux (n : ℕ) (he : 2 ∣ n) : (6 : ZMod 7)^n = 1 := by
    obtain ⟨k, rfl⟩ := he
    rw [pow_mul, show (6 : ZMod 7)^2 = 1 by decide, one_pow]
  apply nonvanishing _ hp (by simp; omega) 7 (by decide) (by simp; omega) (a-0)
  rw [cut 7 d e a b 0 (by omega), aux _ h, aux _ hb]
  ring

/-- A moving cut forces the full period of any primitive base modulus
small enough for the long run. -/
lemma force (d e a b : ℕ) (hde : (d = 1 ∧ e = 5) ∨ (d = 5 ∧ e = 1))
    (hb : Odd b)
    (hp : ∀ s, (Nat.ofDigits 6 ((List.replicate a d ++ List.replicate b e).rotate s)).Prime)
    (p : ℕ) (prime : p.Prime) (lo : 7 ≤ p) (hi : p ≤ a + 2)
    (gen : IsPrimitiveRoot (6 : ZMod p) (p - 1)) : p - 1 ∣ a+b := by
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero (p-1) := ⟨by omega⟩
  by_contra h
  have hL : (6 : ZMod p)^(a+b) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun eq => h (gen.dvd_of_pow_eq_one _ eq)
  have hB : (6 : ZMod p)^b - 1 ≠ 0 := by
    intro eq
    have hdiv := gen.dvd_of_pow_eq_one _ (sub_eq_zero.mp eq)
    have even : 2 ∣ p-1 := by
      obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
      omega
    have := even.trans hdiv
    have := Nat.odd_iff.mp hb
    omega
  have hd : (d:ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  have he : (e:ZMod p) - d ≠ 0 := by
    intro hz
    have heq : e % p = d % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp hz)
    rw [Nat.mod_eq_of_lt (by omega : e < p), Nat.mod_eq_of_lt (by omega : d < p)] at heq
    omega
  let u : ZMod p := d * (6^(a+b) - 1)
  let v : ZMod p := (e - (d : ZMod p)) * (6^b - 1)
  have hu : u ≠ 0 := mul_ne_zero hd hL
  have hv : v ≠ 0 := mul_ne_zero he hB
  have hz : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
  obtain ⟨t, ht, hit⟩ := gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  apply nonvanishing _ hp (by simp; omega) p lo (by simp; omega) (a-t)
  rw [cut p d e a b t (by omega)]
  change u + v * (6:ZMod p)^t = 0
  rw [hit, mul_div_cancel₀ _ hv, add_neg_cancel]

lemma primitive (p : ℕ) (hp : 1 < p)
    (test : (6 : ℕ)^(p-1) % p = 1)
    (small : ∀ i : Fin (p-1), (6 : ℕ)^i.val % p = 1 → i.val = 0) :
    IsPrimitiveRoot (6 : ZMod p) (p-1) := by
  have reflect (i : ℕ) : (6 : ZMod p)^i = 1 ↔ (6 : ℕ)^i % p = 1 := by
    have h := ZMod.natCast_eq_natCast_iff (6^i) 1 p
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt hp, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  have one := (reflect _).mpr test
  refine ⟨one, fun k hk => Nat.dvd_of_mod_eq_zero ?_⟩
  apply small ⟨k % (p-1), Nat.mod_lt k (by omega)⟩
  apply (reflect _).mp
  rw [← Nat.mod_add_div k (p-1), pow_add, pow_mul, one, one_pow, mul_one] at hk
  exact hk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma period_bound (a b : ℕ) (ha : 120 ≤ a) (period : 240 ∣ a+b)
    (all : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ a + 2 →
      IsPrimitiveRoot (6 : ZMod p) (p - 1) → p - 1 ∣ a+b) :
    2316298224240 ∣ a+b := by
  have bound : ∀ x : ℕ, x ≤ 120 → x ≤ a+2 := by omega
  have h59 : 58 ∣ a+b := all 59 (by decide) (by decide) (bound 59 (by decide))
    (primitive 59 (by decide) (by decide +kernel) (by decide +kernel))
  have h79 : 78 ∣ a+b := all 79 (by decide) (by decide) (bound 79 (by decide))
    (primitive 79 (by decide) (by decide +kernel) (by decide +kernel))
  have h83 : 82 ∣ a+b := all 83 (by decide) (by decide) (bound 83 (by decide))
    (primitive 83 (by decide) (by decide +kernel) (by decide +kernel))
  have h89 : 88 ∣ a+b := all 89 (by decide) (by decide) (bound 89 (by decide))
    (primitive 89 (by decide) (by decide +kernel) (by decide +kernel))
  have h103 : 102 ∣ a+b := all 103 (by decide) (by decide) (bound 103 (by decide))
    (primitive 103 (by decide) (by decide +kernel) (by decide +kernel))
  have h107 : 106 ∣ a+b := all 107 (by decide) (by decide) (bound 107 (by decide))
    (primitive 107 (by decide) (by decide +kernel) (by decide +kernel))
  have h109 : 108 ∣ a+b := all 109 (by decide) (by decide) (bound 109 (by decide))
    (primitive 109 (by decide) (by decide +kernel) (by decide +kernel))
  have h113 : 112 ∣ a+b := all 113 (by decide) (by decide) (bound 113 (by decide))
    (primitive 113 (by decide) (by decide +kernel) (by decide +kernel))
  have allDvd := (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd period h59) h79) h83) h89) h103) h107) h109) h113)
  exact dvd_trans (by decide +kernel) allDvd

theorem main : H1 → H2 → OMA.R_oeis_a293659_R1_H2_R1.H2 := by
  intro h1 h2 f g tail hfg digits period
  let w := (List.replicate 16 f ++ List.replicate 16 g) ++ tail
  by_cases h : ∃ s d e a b : ℕ, ((d = 1 ∧ e = 5) ∨ (d = 5 ∧ e = 1)) ∧
      0 < b ∧ b ≤ a ∧ w.rotate s = List.replicate a d ++ List.replicate b e
  · obtain ⟨s, d, e, a, b, hde, hb, hba, eq⟩ := h
    have len : 32 + tail.length = a+b := by
      simpa only [w, List.length_rotate, List.length_append, List.length_replicate]
        using congrArg List.length eq
    rw [len] at period
    have ha : 120 ≤ a := by
      have hle := Nat.le_of_dvd (by omega : 0 < a+b) period
      omega
    by_contra! primes
    have hp : ∀ t, (Nat.ofDigits 6 ((List.replicate a d ++ List.replicate b e).rotate t)).Prime := by
      intro t
      rw [← eq, List.rotate_rotate]
      exact primes (s+t)
    have hodd := odd_shorter d e a b ha period hp
    have hforce := force d e a b hde hodd hp
    obtain ⟨t,ht⟩ := h1 d e a b hde hb hba hodd (period_bound a b ha period hforce) hforce
    exact ht (hp t)
  · exact h2 f g tail hfg digits period h

end OMA.R_oeis_a293659_R1_H2_R1_H2_R1
