import OMAReductions.R_oeis_a336344_R1

-- Reduction oeis-a336344.R1.H2.R1 of step oeis-a336344.R1.H2
-- Credit: @rhgndf

/-!
# Numerators n with n % 4 = 2 in A336344: explicit witnesses on nine residue families

The step asks, for every n ≥ 71 with n % 4 = 2, for a k coprime to n with
cfLen (n^2) (k^2) = 2 * cfLen n k. Nine explicit witness families, each checked by running the
Euclidean algorithm symbolically along the residue class, settle the following classes:

* n % 32 = 14 or n % 32 = 22: k = (n - 4) / 2
* n % 9 = 4: k = 3                        * n % 9 = 2: k = (n + 1) / 3
* n % 27 = 6 or n % 27 = 9: k = (n - 3) / 3
* n % 27 = 12: k = (n + 3) / 3            * n % 27 = 26: k = n - 3
* n % 32 = 10 and n % 9 = 1: k = (n - 4) / 6

This is 13/24 of all n with n % 4 = 2. The remaining 11/24 is split, according to n modulo 9,
into the four hypotheses below. The two helper lemmas are the ones of reduction oeis-a336344.R1,
restated here.
-/

namespace OMA.R_oeis_a336344_R1_H2_R1
open OMA.S_oeis_a336344

/-- Residual class 3 ∣ n: n % 4 = 2, n % 32 not 14 or 22, n % 27 not 6, 9 or 12. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → n % 32 ≠ 14 → n % 32 ≠ 22 → n % 3 = 0 →
    n % 27 ≠ 6 → n % 27 ≠ 9 → n % 27 ≠ 12 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Residual class n % 9 = 1: n % 4 = 2, n % 32 not 10, 14 or 22. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → n % 32 ≠ 10 → n % 32 ≠ 14 → n % 32 ≠ 22 →
    n % 9 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Residual class n % 9 = 7: n % 4 = 2, n % 32 not 14 or 22. -/
def H3 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → n % 32 ≠ 14 → n % 32 ≠ 22 → n % 9 = 7 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Residual class n % 3 = 2: n % 4 = 2, n % 32 not 14 or 22, n % 9 not 2, n % 27 not 26. -/
def H4 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → n % 32 ≠ 14 → n % 32 ≠ 22 → n % 3 = 2 →
    n % 9 ≠ 2 → n % 27 ≠ 26 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- An integer at least two is a one-digit continued fraction. -/
lemma terminal (a : ℕ) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < a ∧ Nat.gcd a 1 = 1 ∧ cfLen a 1 = 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

/-- Prepending a positive quotient preserves coprimality and adds one digit. -/
lemma prepend (q : ℕ) (hq : 0 < q) {a b l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < q*a+b ∧ Nat.gcd (q*a+b) a = 1 ∧ cfLen (q*a+b) a = l+1 := by
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q*a+b) % a = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · obtain ⟨u, hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
    rw [hu, cfLen, ← hu, hm, hl]

/-- `prepend` with the dividend given explicitly. -/
lemma step (q a b c l : ℕ) (hq : 0 < q) (hc : c = q*a+b)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < c ∧ Nat.gcd c a = 1 ∧ cfLen c a = l+1 := by
  subst hc
  exact prepend q hq h

lemma res32_14 (t : ℕ) :
    1 ≤ (16*t+37) ∧ (16*t+37) ≤ (32*t+78) ∧ Nat.gcd (32*t+78) (16*t+37) = 1 ∧
    cfLen ((32*t+78)^2) ((16*t+37)^2) = 2 * cfLen (32*t+78) (16*t+37) := by
  have small0 := terminal (4) (by omega)
  have small1 := step (4*t+9) (4) (1) (16*t+37) 1 (by positivity) (by ring) small0
  have small2 := step (2) (16*t+37) (4) (32*t+78) 2 (by positivity) (by ring) small1
  have square0 := terminal (4) (by omega)
  have square1 := step (16*t+37) (4) (1) (64*t+149) 1 (by positivity) (by ring) square0
  have square2 := step (1) (64*t+149) (4) (64*t+153) 2 (by positivity) (by ring) square1
  have square3 := step (3) (64*t+153) (64*t+149) (256*t+608) 3 (by positivity) (by ring) square2
  have square4 := step (t+2) (256*t+608) (64*t+153) ((16*t+37)^2) 4 (by positivity) (by ring) square3
  have square5 := step (4) ((16*t+37)^2) (256*t+608) ((32*t+78)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res32_22 (t : ℕ) :
    1 ≤ (16*t+41) ∧ (16*t+41) ≤ (32*t+86) ∧ Nat.gcd (32*t+86) (16*t+41) = 1 ∧
    cfLen ((32*t+86)^2) ((16*t+41)^2) = 2 * cfLen (32*t+86) (16*t+41) := by
  have small0 := terminal (4) (by omega)
  have small1 := step (4*t+10) (4) (1) (16*t+41) 1 (by positivity) (by ring) small0
  have small2 := step (2) (16*t+41) (4) (32*t+86) 2 (by positivity) (by ring) small1
  have square0 := terminal (2) (by omega)
  have square1 := step (64*t+167) (2) (1) (128*t+335) 1 (by positivity) (by ring) square0
  have square2 := step (1) (128*t+335) (2) (128*t+337) 2 (by positivity) (by ring) square1
  have square3 := step (1) (128*t+337) (128*t+335) (256*t+672) 3 (by positivity) (by ring) square2
  have square4 := step (t+2) (256*t+672) (128*t+337) ((16*t+41)^2) 4 (by positivity) (by ring) square3
  have square5 := step (4) ((16*t+41)^2) (256*t+672) ((32*t+86)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res36_22 (t : ℕ) :
    1 ≤ (3) ∧ (3) ≤ (36*t+94) ∧ Nat.gcd (36*t+94) (3) = 1 ∧
    cfLen ((36*t+94)^2) ((3)^2) = 2 * cfLen (36*t+94) (3) := by
  have small0 := terminal (3) (by omega)
  have small1 := step (12*t+31) (3) (1) (36*t+94) 1 (by positivity) (by ring) small0
  have square0 := terminal (2) (by omega)
  have square1 := step (3) (2) (1) (7) 1 (by positivity) (by ring) square0
  have square2 := step (1) (7) (2) ((3)^2) 2 (by positivity) (by ring) square1
  have square3 := step (144*t^2+752*t+981) ((3)^2) (7) ((36*t+94)^2) 3 (by positivity) (by ring) square2
  exact ⟨by omega, by omega, small1.2.2.1, by rw [small1.2.2.2, square3.2.2.2]⟩

lemma res36_2 (t : ℕ) :
    1 ≤ (12*t+25) ∧ (12*t+25) ≤ (36*t+74) ∧ Nat.gcd (36*t+74) (12*t+25) = 1 ∧
    cfLen ((36*t+74)^2) ((12*t+25)^2) = 2 * cfLen (36*t+74) (12*t+25) := by
  have small0 := terminal (12*t+24) (by omega)
  have small1 := step (1) (12*t+24) (1) (12*t+25) 1 (by positivity) (by ring) small0
  have small2 := step (2) (12*t+25) (12*t+24) (36*t+74) 2 (by positivity) (by ring) small1
  have square0 := terminal (2*t+4) (by omega)
  have square1 := step (7) (2*t+4) (1) (14*t+29) 1 (by positivity) (by ring) square0
  have square2 := step (5) (14*t+29) (2*t+4) (72*t+149) 2 (by positivity) (by ring) square1
  have square3 := step (2*t+3) (72*t+149) (14*t+29) (144*t^2+528*t+476) 3 (by positivity) (by ring) square2
  have square4 := step (1) (144*t^2+528*t+476) (72*t+149) ((12*t+25)^2) 4 (by positivity) (by ring) square3
  have square5 := step (8) ((12*t+25)^2) (144*t^2+528*t+476) ((36*t+74)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res288_10 (t : ℕ) :
    1 ≤ (48*t+49) ∧ (48*t+49) ≤ (288*t+298) ∧ Nat.gcd (288*t+298) (48*t+49) = 1 ∧
    cfLen ((288*t+298)^2) ((48*t+49)^2) = 2 * cfLen (288*t+298) (48*t+49) := by
  have small0 := terminal (4) (by omega)
  have small1 := step (12*t+12) (4) (1) (48*t+49) 1 (by positivity) (by ring) small0
  have small2 := step (6) (48*t+49) (4) (288*t+298) 2 (by positivity) (by ring) small1
  have square0 := terminal (8) (by omega)
  have square1 := step (4*t+3) (8) (1) (32*t+25) 1 (by positivity) (by ring) square0
  have square2 := step (1) (32*t+25) (8) (32*t+33) 2 (by positivity) (by ring) square1
  have square3 := step (71) (32*t+33) (32*t+25) (2304*t+2368) 3 (by positivity) (by ring) square2
  have square4 := step (t+1) (2304*t+2368) (32*t+33) ((48*t+49)^2) 4 (by positivity) (by ring) square3
  have square5 := step (36) ((48*t+49)^2) (2304*t+2368) ((288*t+298)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res108_6 (t : ℕ) :
    1 ≤ (36*t+37) ∧ (36*t+37) ≤ (108*t+114) ∧ Nat.gcd (108*t+114) (36*t+37) = 1 ∧
    cfLen ((108*t+114)^2) ((36*t+37)^2) = 2 * cfLen (108*t+114) (36*t+37) := by
  have small0 := terminal (3) (by omega)
  have small1 := step (12*t+12) (3) (1) (36*t+37) 1 (by positivity) (by ring) small0
  have small2 := step (3) (36*t+37) (3) (108*t+114) 2 (by positivity) (by ring) small1
  have square0 := terminal (9) (by omega)
  have square1 := step (2*t+1) (9) (1) (18*t+10) 1 (by positivity) (by ring) square0
  have square2 := step (1) (18*t+10) (9) (18*t+19) 2 (by positivity) (by ring) square1
  have square3 := step (35) (18*t+19) (18*t+10) (648*t+675) 3 (by positivity) (by ring) square2
  have square4 := step (2*t+2) (648*t+675) (18*t+19) ((36*t+37)^2) 4 (by positivity) (by ring) square3
  have square5 := step (9) ((36*t+37)^2) (648*t+675) ((108*t+114)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res108_90 (t : ℕ) :
    1 ≤ (36*t+29) ∧ (36*t+29) ≤ (108*t+90) ∧ Nat.gcd (108*t+90) (36*t+29) = 1 ∧
    cfLen ((108*t+90)^2) ((36*t+29)^2) = 2 * cfLen (108*t+90) (36*t+29) := by
  have small0 := terminal (2) (by omega)
  have small1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) small0
  have small2 := step (12*t+9) (3) (2) (36*t+29) 2 (by positivity) (by ring) small1
  have small3 := step (3) (36*t+29) (3) (108*t+90) 3 (by positivity) (by ring) small2
  have square0 := terminal (3) (by omega)
  have square1 := step (18*t+14) (3) (1) (54*t+43) 1 (by positivity) (by ring) square0
  have square2 := step (2) (54*t+43) (3) (108*t+89) 2 (by positivity) (by ring) square1
  have square3 := step (2) (108*t+89) (54*t+43) (270*t+221) 3 (by positivity) (by ring) square2
  have square4 := step (1) (270*t+221) (108*t+89) (378*t+310) 4 (by positivity) (by ring) square3
  have square5 := step (1) (378*t+310) (270*t+221) (648*t+531) 5 (by positivity) (by ring) square4
  have square6 := step (2*t+1) (648*t+531) (378*t+310) ((36*t+29)^2) 6 (by positivity) (by ring) square5
  have square7 := step (9) ((36*t+29)^2) (648*t+531) ((108*t+90)^2) 7 (by positivity) (by ring) square6
  exact ⟨by omega, by omega, small3.2.2.1, by rw [small3.2.2.2, square7.2.2.2]⟩

lemma res108_66 (t : ℕ) :
    1 ≤ (36*t+59) ∧ (36*t+59) ≤ (108*t+174) ∧ Nat.gcd (108*t+174) (36*t+59) = 1 ∧
    cfLen ((108*t+174)^2) ((36*t+59)^2) = 2 * cfLen (108*t+174) (36*t+59) := by
  have small0 := terminal (2) (by omega)
  have small1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) small0
  have small2 := step (12*t+18) (3) (2) (36*t+56) 2 (by positivity) (by ring) small1
  have small3 := step (1) (36*t+56) (3) (36*t+59) 3 (by positivity) (by ring) small2
  have small4 := step (2) (36*t+59) (36*t+56) (108*t+174) 4 (by positivity) (by ring) small3
  have square0 := terminal (8) (by omega)
  have square1 := step (1) (8) (1) (9) 1 (by positivity) (by ring) square0
  have square2 := step (2*t+2) (9) (8) (18*t+26) 2 (by positivity) (by ring) square1
  have square3 := step (2) (18*t+26) (9) (36*t+61) 3 (by positivity) (by ring) square2
  have square4 := step (1) (36*t+61) (18*t+26) (54*t+87) 4 (by positivity) (by ring) square3
  have square5 := step (3) (54*t+87) (36*t+61) (198*t+322) 5 (by positivity) (by ring) square4
  have square6 := step (3) (198*t+322) (54*t+87) (648*t+1053) 6 (by positivity) (by ring) square5
  have square7 := step (2*t+2) (648*t+1053) (198*t+322) (1296*t^2+3600*t+2428) 7 (by positivity) (by ring) square6
  have square8 := step (1) (1296*t^2+3600*t+2428) (648*t+1053) ((36*t+59)^2) 8 (by positivity) (by ring) square7
  have square9 := step (8) ((36*t+59)^2) (1296*t^2+3600*t+2428) ((108*t+174)^2) 9 (by positivity) (by ring) square8
  exact ⟨by omega, by omega, small4.2.2.1, by rw [small4.2.2.2, square9.2.2.2]⟩

lemma res108_26 (t : ℕ) :
    1 ≤ (108*t+131) ∧ (108*t+131) ≤ (108*t+134) ∧ Nat.gcd (108*t+134) (108*t+131) = 1 ∧
    cfLen ((108*t+134)^2) ((108*t+131)^2) = 2 * cfLen (108*t+134) (108*t+131) := by
  have small0 := terminal (2) (by omega)
  have small1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) small0
  have small2 := step (36*t+43) (3) (2) (108*t+131) 2 (by positivity) (by ring) small1
  have small3 := step (1) (108*t+131) (3) (108*t+134) 3 (by positivity) (by ring) small2
  have square0 := terminal (27) (by omega)
  have square1 := step (2*t+2) (27) (1) (54*t+55) 1 (by positivity) (by ring) square0
  have square2 := step (2) (54*t+55) (27) (108*t+137) 2 (by positivity) (by ring) square1
  have square3 := step (2) (108*t+137) (54*t+55) (270*t+329) 3 (by positivity) (by ring) square2
  have square4 := step (1) (270*t+329) (108*t+137) (378*t+466) 4 (by positivity) (by ring) square3
  have square5 := step (1) (378*t+466) (270*t+329) (648*t+795) 5 (by positivity) (by ring) square4
  have square6 := step (18*t+21) (648*t+795) (378*t+466) ((108*t+131)^2) 6 (by positivity) (by ring) square5
  have square7 := step (1) ((108*t+131)^2) (648*t+795) ((108*t+134)^2) 7 (by positivity) (by ring) square6
  exact ⟨by omega, by omega, small3.2.2.1, by rw [small3.2.2.2, square7.2.2.2]⟩

lemma case_res32_14 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 32 = 14) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 32*((n - 78) / 32)+78 := by omega
  generalize (n - 78) / 32 = t at key
  subst key
  exact ⟨(16*t+37), res32_14 t⟩

lemma case_res32_22 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 32 = 22) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 32*((n - 86) / 32)+86 := by omega
  generalize (n - 86) / 32 = t at key
  subst key
  exact ⟨(16*t+41), res32_22 t⟩

lemma case_res36_22 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 9 = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 36*((n - 94) / 36)+94 := by omega
  generalize (n - 94) / 36 = t at key
  subst key
  exact ⟨(3), res36_22 t⟩

lemma case_res36_2 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 9 = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 36*((n - 74) / 36)+74 := by omega
  generalize (n - 74) / 36 = t at key
  subst key
  exact ⟨(12*t+25), res36_2 t⟩

lemma case_res288_10 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 32 = 10) (h1 : n % 9 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 288*((n - 298) / 288)+298 := by omega
  generalize (n - 298) / 288 = t at key
  subst key
  exact ⟨(48*t+49), res288_10 t⟩

lemma case_res108_6 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 27 = 6) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 108*((n - 114) / 108)+114 := by omega
  generalize (n - 114) / 108 = t at key
  subst key
  exact ⟨(36*t+37), res108_6 t⟩

lemma case_res108_90 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 27 = 9) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 108*((n - 90) / 108)+90 := by omega
  generalize (n - 90) / 108 = t at key
  subst key
  exact ⟨(36*t+29), res108_90 t⟩

lemma case_res108_66 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 27 = 12) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 108*((n - 174) / 108)+174 := by omega
  generalize (n - 174) / 108 = t at key
  subst key
  exact ⟨(36*t+59), res108_66 t⟩

lemma case_res108_26 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 2) (h1 : n % 27 = 26) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 108*((n - 134) / 108)+134 := by omega
  generalize (n - 134) / 108 = t at key
  subst key
  exact ⟨(108*t+131), res108_26 t⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336344_R1.H2 := by
  intro h1 h2 h3 h4 n hn h
  by_cases c0 : n % 32 = 14
  · exact case_res32_14 n hn c0
  by_cases c1 : n % 32 = 22
  · exact case_res32_22 n hn c1
  by_cases c2 : n % 9 = 4
  · exact case_res36_22 n hn h c2
  by_cases c3 : n % 9 = 2
  · exact case_res36_2 n hn h c3
  by_cases c4 : n % 32 = 10 ∧ n % 9 = 1
  · exact case_res288_10 n hn c4.1 c4.2
  by_cases c5 : n % 27 = 6
  · exact case_res108_6 n hn h c5
  by_cases c6 : n % 27 = 9
  · exact case_res108_90 n hn h c6
  by_cases c7 : n % 27 = 12
  · exact case_res108_66 n hn h c7
  by_cases c8 : n % 27 = 26
  · exact case_res108_26 n hn h c8
  by_cases d0 : n % 3 = 0
  · exact h1 n hn h c0 c1 d0 c5 c6 c7
  by_cases d1 : n % 9 = 1
  · exact h2 n hn h (fun e => c4 ⟨e, d1⟩) c0 c1 d1
  by_cases d2 : n % 9 = 7
  · exact h3 n hn h c0 c1 d2
  exact h4 n hn h c0 c1 (by omega) c3 c8

end OMA.R_oeis_a336344_R1_H2_R1
