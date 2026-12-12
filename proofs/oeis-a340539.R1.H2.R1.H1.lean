import OMAReductions.R_oeis_a340539_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Short certificates for bidirectional concatenation

For each degree we give explicit p,q. The four prime certificates
use Lucas' criterion, reusing certified factors of smaller numbers.
For each number from 10^(n-1) to p-1 a nontrivial factor proves
compositeness, so the leading prime really is the least one.
-/

open OMA.S_oeis_a340539

namespace BothWays

private def fp (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, e =>
    if e = 0 then 1 else
      let b := fp m a fuel (e/2)
      (b * b * (if e%2 = 0 then 1 else a)) % m

private lemma cast_fp (m a fuel e : ℕ) (he : e < 2^fuel) :
    (fp m a fuel e : ZMod m) = (a : ZMod m)^e := by
  induction fuel generalizing e with
  | zero =>
    have h : e = 0 := by simp only [pow_zero] at he; omega
    simp [fp,h]
  | succ k ih =>
    have red (z : ℕ) : ((z%m : ℕ) : ZMod m) = (z : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
    by_cases h : e = 0
    · simp [fp,h]
    rw [pow_succ] at he
    rw [fp, if_neg h]
    dsimp only
    rw [red, Nat.cast_mul, Nat.cast_mul, ih _ (by omega)]
    split
    · rw [Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · rw [← pow_add, ← pow_succ]
      congr 1
      omega

private def primes : List ℕ → Prop
  | [] => True
  | q::qs => q.Prime ∧ primes qs

private lemma findFactor (qs : List ℕ) (hp : primes qs) (r : ℕ) (hr : r.Prime)
    (hd : r ∣ qs.prod) : r ∈ qs := by
  induction qs with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons q qs ih =>
    rw [List.prod_cons, hr.dvd_mul] at hd
    rw [primes] at hp
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hr hp.1).mp h))
    · exact List.mem_cons.mpr (.inr (ih hp.2 h))

private def valid (m a k : ℕ) (qs : List ℕ) : Bool :=
  decide (m-1 < 2^k) && decide (qs.prod = m-1) &&
    decide (fp m a k (m-1) = 1) &&
    qs.all (fun q => decide (fp m a k ((m-1)/q) % m ≠ 1 % m))

private lemma cert (m a k : ℕ) (qs : List ℕ) (hp : primes qs)
    (h : valid m a k qs = true) : m.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨he,prod⟩,ha⟩,hv⟩ := h
  apply lucas_primality m (a : ZMod m)
  · rw [← cast_fp m a k _ he, ha, Nat.cast_one]
  · intro r hr hd
    have hm := findFactor qs hp r hr (prod.symm ▸ hd)
    have hw := hv r hm
    have hl := lt_of_le_of_lt (Nat.div_le_self (m-1) r) he
    rw [← cast_fp m a k _ hl, ← Nat.cast_one (R:=ZMod m), ne_eq, ZMod.natCast_eq_natCast_iff']
    exact hw

private def gaps : ℕ → List ℕ → Bool
  | _, [] => true
  | a, d::ds => decide (1 < d) && decide (d < a) && decide (d ∣ a) && gaps (a+1) ds

private lemma past {P : ℕ} (hp : P.Prime) (a : ℕ) (ds : List ℕ)
    (lo : a ≤ P) (h : gaps a ds = true) : a + ds.length ≤ P := by
  induction ds generalizing a with
  | nil => simpa using lo
  | cons d ds ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd,hda⟩,hv⟩,ht⟩ := h
    have hne : a ≠ P := by
      intro he
      subst a
      exact hda.ne ((Nat.dvd_prime_two_le hp hd).mp hv)
    have hh := ih (a+1) (Nat.lt_of_le_of_ne lo hne) ht
    rw [List.length_cons]
    omega

private def step (n : ℕ) : Prop :=
    ∀ P : ℕ, IsLeast {p : ℕ | p.Prime ∧ 10^(n-1) ≤ p} P → ∃ q : ℕ, Good n P q

private lemma atDegree (n p q : ℕ) (ds : List ℕ)
    (h : gaps (10^(n-1)) ds = true ∧ 10^(n-1)+ds.length = p ∧
      10^(n-1) ≤ p ∧ p < 10^n ∧ 10^(n-1) ≤ q ∧ q < 10^n)
    (hp : p.Prime) (hq : q.Prime) (hf : (p*10^n+q).Prime)
    (hr : (q*10^n+p).Prime) : step n := by
  intro P hP
  obtain ⟨hg,hlen,hpl,hpu,hql,hqu⟩ := h
  have hl := past hP.1.1 _ ds hP.1.2 hg
  rw [hlen] at hl
  have he : P = p := le_antisymm (hP.2 ⟨hp,hpl⟩) hl
  rw [he]
  exact ⟨q,hp,hq,hpl,hpu,hql,hqu,hf,hr⟩

private lemma p2 : Nat.Prime 5 :=
  cert _ 2 3 [2, 2] ⟨Nat.prime_two, Nat.prime_two, trivial⟩ (by decide +kernel)
private lemma p3 : Nat.Prime 11 :=
  cert _ 2 4 [2, 5] ⟨Nat.prime_two, p2, trivial⟩ (by decide +kernel)
private lemma p4 : Nat.Prime 23 :=
  cert _ 5 5 [2, 11] ⟨Nat.prime_two, p3, trivial⟩ (by decide +kernel)
private lemma p5 : Nat.Prime 17 :=
  cert _ 3 5 [2, 2, 2, 2] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, trivial⟩ (by decide +kernel)
private lemma p6 : Nat.Prime 1123 :=
  cert _ 2 11 [2, 3, 11, 17] ⟨Nat.prime_two, Nat.prime_three, p3, p5, trivial⟩ (by decide +kernel)
private lemma p7 : Nat.Prime 7 :=
  cert _ 3 3 [2, 3] ⟨Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p8 : Nat.Prime 2311 :=
  cert _ 3 12 [2, 3, 5, 7, 11] ⟨Nat.prime_two, Nat.prime_three, p2, p7, p3, trivial⟩ (by decide +kernel)

private theorem d2 : step 2 :=
  atDegree 2 11 23 [2]
    (by decide +kernel) p3 p4 p6 p8

private lemma p9 : Nat.Prime 101 :=
  cert _ 2 7 [2, 2, 5, 5] ⟨Nat.prime_two, Nat.prime_two, p2, p2, trivial⟩ (by decide +kernel)
private lemma p10 : Nat.Prime 13 :=
  cert _ 2 4 [2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p11 : Nat.Prime 53 :=
  cert _ 2 6 [2, 2, 13] ⟨Nat.prime_two, Nat.prime_two, p10, trivial⟩ (by decide +kernel)
private lemma p12 : Nat.Prime 107 :=
  cert _ 2 7 [2, 53] ⟨Nat.prime_two, p11, trivial⟩ (by decide +kernel)
private lemma p13 : Nat.Prime 41 :=
  cert _ 6 6 [2, 2, 2, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, trivial⟩ (by decide +kernel)
private lemma p14 : Nat.Prime 137 :=
  cert _ 3 8 [2, 2, 2, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, trivial⟩ (by decide +kernel)
private lemma p15 : Nat.Prime 101107 :=
  cert _ 3 17 [2, 3, 3, 41, 137] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p13, p14, trivial⟩ (by decide +kernel)
private lemma p16 : Nat.Prime 107101 :=
  cert _ 6 17 [2, 2, 3, 3, 5, 5, 7, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p7, p5, trivial⟩ (by decide +kernel)

private theorem d3 : step 3 :=
  atDegree 3 101 107 [2]
    (by decide +kernel) p9 p12 p15 p16

private lemma p17 : Nat.Prime 1009 :=
  cert _ 11 10 [2, 2, 2, 2, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, trivial⟩ (by decide +kernel)
private lemma p18 : Nat.Prime 37 :=
  cert _ 2 6 [2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p19 : Nat.Prime 149 :=
  cert _ 2 8 [2, 2, 37] ⟨Nat.prime_two, Nat.prime_two, p18, trivial⟩ (by decide +kernel)
private lemma p20 : Nat.Prime 1789 :=
  cert _ 6 11 [2, 2, 3, 149] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p19, trivial⟩ (by decide +kernel)
private lemma p21 : Nat.Prime 6007 :=
  cert _ 3 13 [2, 3, 7, 11, 13] ⟨Nat.prime_two, Nat.prime_three, p7, p3, p10, trivial⟩ (by decide +kernel)
private lemma p22 : Nat.Prime 360421 :=
  cert _ 2 19 [2, 2, 3, 5, 6007] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p21, trivial⟩ (by decide +kernel)
private lemma p23 : Nat.Prime 10091789 :=
  cert _ 2 24 [2, 2, 7, 360421] ⟨Nat.prime_two, Nat.prime_two, p7, p22, trivial⟩ (by decide +kernel)
private lemma p24 : Nat.Prime 19 :=
  cert _ 2 5 [2, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p25 : Nat.Prime 613 :=
  cert _ 2 10 [2, 2, 3, 3, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p26 : Nat.Prime 14713 :=
  cert _ 5 14 [2, 2, 2, 3, 613] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p25, trivial⟩ (by decide +kernel)
private lemma p27 : Nat.Prime 17891009 :=
  cert _ 3 25 [2, 2, 2, 2, 2, 2, 19, 14713] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p24, p26, trivial⟩ (by decide +kernel)

private theorem d4 : step 4 :=
  atDegree 4 1009 1789 [2, 7, 2, 17, 2, 3, 2, 19, 2]
    (by decide +kernel) p17 p20 p23 p27

private lemma p28 : Nat.Prime 61 :=
  cert _ 2 6 [2, 2, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p29 : Nat.Prime 5003 :=
  cert _ 2 13 [2, 41, 61] ⟨Nat.prime_two, p13, p28, trivial⟩ (by decide +kernel)
private lemma p30 : Nat.Prime 10007 :=
  cert _ 5 14 [2, 5003] ⟨Nat.prime_two, p29, trivial⟩ (by decide +kernel)
private lemma p31 : Nat.Prime 223 :=
  cert _ 3 8 [2, 3, 37] ⟨Nat.prime_two, Nat.prime_three, p18, trivial⟩ (by decide +kernel)
private lemma p32 : Nat.Prime 2677 :=
  cert _ 2 12 [2, 2, 3, 223] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p31, trivial⟩ (by decide +kernel)
private lemma p33 : Nat.Prime 10709 :=
  cert _ 2 14 [2, 2, 2677] ⟨Nat.prime_two, Nat.prime_two, p32, trivial⟩ (by decide +kernel)
private lemma p34 : Nat.Prime 307 :=
  cert _ 5 9 [2, 3, 3, 17] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p35 : Nat.Prime 29 :=
  cert _ 2 5 [2, 2, 7] ⟨Nat.prime_two, Nat.prime_two, p7, trivial⟩ (by decide +kernel)
private lemma p36 : Nat.Prime 59 :=
  cert _ 2 6 [2, 29] ⟨Nat.prime_two, p35, trivial⟩ (by decide +kernel)
private lemma p37 : Nat.Prime 1151 :=
  cert _ 17 11 [2, 5, 5, 23] ⟨Nat.prime_two, p2, p2, p4, trivial⟩ (by decide +kernel)
private lemma p38 : Nat.Prime 271637 :=
  cert _ 2 19 [2, 2, 59, 1151] ⟨Nat.prime_two, Nat.prime_two, p36, p37, trivial⟩ (by decide +kernel)
private lemma p39 : Nat.Prime 1000710709 :=
  cert _ 2 30 [2, 2, 3, 307, 271637] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p34, p38, trivial⟩ (by decide +kernel)
private lemma p40 : Nat.Prime 9923 :=
  cert _ 2 14 [2, 11, 11, 41] ⟨Nat.prime_two, p3, p3, p13, trivial⟩ (by decide +kernel)
private lemma p41 : Nat.Prime 17987 :=
  cert _ 5 15 [2, 17, 23, 23] ⟨Nat.prime_two, p5, p4, p4, trivial⟩ (by decide +kernel)
private lemma p42 : Nat.Prime 1070910007 :=
  cert _ 3 30 [2, 3, 9923, 17987] ⟨Nat.prime_two, Nat.prime_three, p40, p41, trivial⟩ (by decide +kernel)

private theorem d5 : step 5 :=
  atDegree 5 10007 10709 [2, 73, 2, 7, 2, 3, 2]
    (by decide +kernel) p30 p33 p39 p42

private lemma p43 : Nat.Prime 2381 :=
  cert _ 3 12 [2, 2, 5, 7, 17] ⟨Nat.prime_two, Nat.prime_two, p2, p7, p5, trivial⟩ (by decide +kernel)
private lemma p44 : Nat.Prime 100003 :=
  cert _ 2 17 [2, 3, 7, 2381] ⟨Nat.prime_two, Nat.prime_three, p7, p43, trivial⟩ (by decide +kernel)
private lemma p45 : Nat.Prime 43 :=
  cert _ 3 6 [2, 3, 7] ⟨Nat.prime_two, Nat.prime_three, p7, trivial⟩ (by decide +kernel)
private lemma p46 : Nat.Prime 97 :=
  cert _ 5 7 [2, 2, 2, 2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p47 : Nat.Prime 389 :=
  cert _ 2 9 [2, 2, 97] ⟨Nat.prime_two, Nat.prime_two, p46, trivial⟩ (by decide +kernel)
private lemma p48 : Nat.Prime 100363 :=
  cert _ 2 17 [2, 3, 43, 389] ⟨Nat.prime_two, Nat.prime_three, p45, p47, trivial⟩ (by decide +kernel)
private lemma p49 : Nat.Prime 71 :=
  cert _ 7 7 [2, 5, 7] ⟨Nat.prime_two, p2, p7, trivial⟩ (by decide +kernel)
private lemma p50 : Nat.Prime 971281 :=
  cert _ 14 20 [2, 2, 2, 2, 3, 3, 5, 19, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p24, p49, trivial⟩ (by decide +kernel)
private lemma p51 : Nat.Prime 11655373 :=
  cert _ 2 24 [2, 2, 3, 971281] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p50, trivial⟩ (by decide +kernel)
private lemma p52 : Nat.Prime 4545595471 :=
  cert _ 3 33 [2, 3, 5, 13, 11655373] ⟨Nat.prime_two, Nat.prime_three, p2, p10, p51, trivial⟩ (by decide +kernel)
private lemma p53 : Nat.Prime 100003100363 :=
  cert _ 2 37 [2, 11, 4545595471] ⟨Nat.prime_two, p3, p52, trivial⟩ (by decide +kernel)
private lemma p54 : Nat.Prime 761 :=
  cert _ 6 10 [2, 2, 2, 5, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p24, trivial⟩ (by decide +kernel)
private lemma p55 : Nat.Prime 809 :=
  cert _ 3 10 [2, 2, 2, 101] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p9, trivial⟩ (by decide +kernel)
private lemma p56 : Nat.Prime 4561959091 :=
  cert _ 2 33 [2, 3, 5, 13, 19, 761, 809] ⟨Nat.prime_two, Nat.prime_three, p2, p10, p24, p54, p55, trivial⟩ (by decide +kernel)
private lemma p57 : Nat.Prime 100363100003 :=
  cert _ 6 37 [2, 11, 4561959091] ⟨Nat.prime_two, p3, p56, trivial⟩ (by decide +kernel)

private theorem d6 : step 6 :=
  atDegree 6 100003 100363 [2, 11, 2]
    (by decide +kernel) p44 p48 p53 p57

private lemma p58 : Nat.Prime 83 :=
  cert _ 2 7 [2, 41] ⟨Nat.prime_two, p13, trivial⟩ (by decide +kernel)
private lemma p59 : Nat.Prime 167 :=
  cert _ 5 8 [2, 83] ⟨Nat.prime_two, p58, trivial⟩ (by decide +kernel)
private lemma p60 : Nat.Prime 499 :=
  cert _ 7 9 [2, 3, 83] ⟨Nat.prime_two, Nat.prime_three, p58, trivial⟩ (by decide +kernel)
private lemma p61 : Nat.Prime 166667 :=
  cert _ 2 18 [2, 167, 499] ⟨Nat.prime_two, p59, p60, trivial⟩ (by decide +kernel)
private lemma p62 : Nat.Prime 1000003 :=
  cert _ 2 20 [2, 3, 166667] ⟨Nat.prime_two, Nat.prime_three, p61, trivial⟩ (by decide +kernel)
private lemma p63 : Nat.Prime 73 :=
  cert _ 5 7 [2, 2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p64 : Nat.Prime 293 :=
  cert _ 2 9 [2, 2, 73] ⟨Nat.prime_two, Nat.prime_two, p63, trivial⟩ (by decide +kernel)
private lemma p65 : Nat.Prime 569 :=
  cert _ 3 10 [2, 2, 2, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p49, trivial⟩ (by decide +kernel)
private lemma p66 : Nat.Prime 1000303 :=
  cert _ 13 20 [2, 3, 293, 569] ⟨Nat.prime_two, Nat.prime_three, p64, p65, trivial⟩ (by decide +kernel)
private lemma p67 : Nat.Prime 11681 :=
  cert _ 3 14 [2, 2, 2, 2, 2, 5, 73] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p63, trivial⟩ (by decide +kernel)
private lemma p68 : Nat.Prime 257 :=
  cert _ 3 9 [2, 2, 2, 2, 2, 2, 2, 2] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, trivial⟩ (by decide +kernel)
private lemma p69 : Nat.Prime 4957 :=
  cert _ 2 13 [2, 2, 3, 7, 59] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p7, p36, trivial⟩ (by decide +kernel)
private lemma p70 : Nat.Prime 61149553 :=
  cert _ 5 26 [2, 2, 2, 2, 3, 257, 4957] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p68, p69, trivial⟩ (by decide +kernel)
private lemma p71 : Nat.Prime 10000031000303 :=
  cert _ 5 44 [2, 7, 11681, 61149553] ⟨Nat.prime_two, p7, p67, p70, trivial⟩ (by decide +kernel)
private lemma p72 : Nat.Prime 239 :=
  cert _ 7 8 [2, 7, 17] ⟨Nat.prime_two, p7, p5, trivial⟩ (by decide +kernel)
private lemma p73 : Nat.Prime 1913 :=
  cert _ 3 11 [2, 2, 2, 239] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p72, trivial⟩ (by decide +kernel)
private lemma p74 : Nat.Prime 463 :=
  cert _ 3 9 [2, 3, 7, 11] ⟨Nat.prime_two, Nat.prime_three, p7, p3, trivial⟩ (by decide +kernel)
private lemma p75 : Nat.Prime 85193 :=
  cert _ 3 17 [2, 2, 2, 23, 463] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p4, p74, trivial⟩ (by decide +kernel)
private lemma p76 : Nat.Prime 30689 :=
  cert _ 3 15 [2, 2, 2, 2, 2, 7, 137] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, p14, trivial⟩ (by decide +kernel)
private lemma p77 : Nat.Prime 10003031000003 :=
  cert _ 2 44 [2, 1913, 85193, 30689] ⟨Nat.prime_two, p73, p75, p76, trivial⟩ (by decide +kernel)

private theorem d7 : step 7 :=
  atDegree 7 1000003 1000303 [2, 101, 2]
    (by decide +kernel) p62 p66 p71 p77

private lemma p78 : Nat.Prime 67 :=
  cert _ 2 7 [2, 3, 11] ⟨Nat.prime_two, Nat.prime_three, p3, trivial⟩ (by decide +kernel)
private lemma p79 : Nat.Prime 1523 :=
  cert _ 2 11 [2, 761] ⟨Nat.prime_two, p54, trivial⟩ (by decide +kernel)
private lemma p80 : Nat.Prime 10000019 :=
  cert _ 6 24 [2, 7, 7, 67, 1523] ⟨Nat.prime_two, p7, p7, p78, p79, trivial⟩ (by decide +kernel)
private lemma p81 : Nat.Prime 127 :=
  cert _ 3 7 [2, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, trivial⟩ (by decide +kernel)
private lemma p82 : Nat.Prime 89 :=
  cert _ 3 7 [2, 2, 2, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p3, trivial⟩ (by decide +kernel)
private lemma p83 : Nat.Prime 179 :=
  cert _ 2 8 [2, 89] ⟨Nat.prime_two, p82, trivial⟩ (by decide +kernel)
private lemma p84 : Nat.Prime 10002521 :=
  cert _ 6 24 [2, 2, 2, 5, 11, 127, 179] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p3, p81, p83, trivial⟩ (by decide +kernel)
private lemma p85 : Nat.Prime 739 :=
  cert _ 3 10 [2, 3, 3, 41] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p13, trivial⟩ (by decide +kernel)
private lemma p86 : Nat.Prime 2957 :=
  cert _ 2 12 [2, 2, 739] ⟨Nat.prime_two, Nat.prime_two, p85, trivial⟩ (by decide +kernel)
private lemma p87 : Nat.Prime 229 :=
  cert _ 6 8 [2, 2, 3, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p24, trivial⟩ (by decide +kernel)
private lemma p88 : Nat.Prime 24733 :=
  cert _ 2 15 [2, 2, 3, 3, 3, 229] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p87, trivial⟩ (by decide +kernel)
private lemma p89 : Nat.Prime 7121 :=
  cert _ 3 13 [2, 2, 2, 2, 5, 89] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p82, trivial⟩ (by decide +kernel)
private lemma p90 : Nat.Prime 14243 :=
  cert _ 2 14 [2, 7121] ⟨Nat.prime_two, p89, trivial⟩ (by decide +kernel)
private lemma p91 : Nat.Prime 2818176953 :=
  cert _ 3 32 [2, 2, 2, 24733, 14243] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p88, p90, trivial⟩ (by decide +kernel)
private lemma p92 : Nat.Prime 1000001910002521 :=
  cert _ 7 50 [2, 2, 2, 3, 5, 2957, 2818176953] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p86, p91, trivial⟩ (by decide +kernel)
private lemma p93 : Nat.Prime 9241 :=
  cert _ 13 14 [2, 2, 2, 3, 5, 7, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p7, p3, trivial⟩ (by decide +kernel)
private lemma p94 : Nat.Prime 523 :=
  cert _ 2 10 [2, 3, 3, 29] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p35, trivial⟩ (by decide +kernel)
private lemma p95 : Nat.Prime 5231 :=
  cert _ 7 13 [2, 5, 523] ⟨Nat.prime_two, p2, p94, trivial⟩ (by decide +kernel)
private lemma p96 : Nat.Prime 7369 :=
  cert _ 7 13 [2, 2, 2, 3, 307] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p34, trivial⟩ (by decide +kernel)
private lemma p97 : Nat.Prime 3448693 :=
  cert _ 2 22 [2, 2, 3, 3, 13, 7369] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p10, p96, trivial⟩ (by decide +kernel)
private lemma p98 : Nat.Prime 1000252110000019 :=
  cert _ 2 50 [2, 3, 9241, 5231, 3448693] ⟨Nat.prime_two, Nat.prime_three, p93, p95, p97, trivial⟩ (by decide +kernel)

private theorem d8 : step 8 :=
  atDegree 8 10000019 10002521 [2, 11, 2, 13, 2, 3, 2, 941, 2, 23, 2, 3, 2, 421, 2, 5, 2, 3, 2]
    (by decide +kernel) p80 p84 p92 p98

private lemma p99 : Nat.Prime 491 :=
  cert _ 2 9 [2, 5, 7, 7] ⟨Nat.prime_two, p2, p7, p7, trivial⟩ (by decide +kernel)
private lemma p100 : Nat.Prime 4243 :=
  cert _ 2 13 [2, 3, 7, 101] ⟨Nat.prime_two, Nat.prime_three, p7, p9, trivial⟩ (by decide +kernel)
private lemma p101 : Nat.Prime 101833 :=
  cert _ 5 17 [2, 2, 2, 3, 4243] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p100, trivial⟩ (by decide +kernel)
private lemma p102 : Nat.Prime 100000007 :=
  cert _ 5 27 [2, 491, 101833] ⟨Nat.prime_two, p99, p101, trivial⟩ (by decide +kernel)
private lemma p103 : Nat.Prime 151 :=
  cert _ 6 8 [2, 3, 5, 5] ⟨Nat.prime_two, Nat.prime_three, p2, p2, trivial⟩ (by decide +kernel)
private lemma p104 : Nat.Prime 487 :=
  cert _ 3 9 [2, 3, 3, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p105 : Nat.Prime 100010321 :=
  cert _ 3 27 [2, 2, 2, 2, 5, 17, 151, 487] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p5, p103, p104, trivial⟩ (by decide +kernel)
private lemma p106 : Nat.Prime 3923 :=
  cert _ 2 12 [2, 37, 53] ⟨Nat.prime_two, p18, p11, trivial⟩ (by decide +kernel)
private lemma p107 : Nat.Prime 47 :=
  cert _ 5 6 [2, 23] ⟨Nat.prime_two, p4, trivial⟩ (by decide +kernel)
private lemma p108 : Nat.Prime 1129 :=
  cert _ 11 11 [2, 2, 2, 3, 47] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p107, trivial⟩ (by decide +kernel)
private lemma p109 : Nat.Prime 4517 :=
  cert _ 2 13 [2, 2, 1129] ⟨Nat.prime_two, Nat.prime_two, p108, trivial⟩ (by decide +kernel)
private lemma p110 : Nat.Prime 27103 :=
  cert _ 3 15 [2, 3, 4517] ⟨Nat.prime_two, Nat.prime_three, p109, trivial⟩ (by decide +kernel)
private lemma p111 : Nat.Prime 26289911 :=
  cert _ 7 25 [2, 5, 97, 27103] ⟨Nat.prime_two, p2, p46, p110, trivial⟩ (by decide +kernel)
private lemma p112 : Nat.Prime 106211240441 :=
  cert _ 3 37 [2, 2, 2, 5, 101, 26289911] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p9, p111, trivial⟩ (by decide +kernel)
private lemma p113 : Nat.Prime 100000007100010321 :=
  cert _ 13 57 [2, 2, 2, 2, 3, 5, 3923, 106211240441] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p106, p112, trivial⟩ (by decide +kernel)
private lemma p114 : Nat.Prime 853 :=
  cert _ 2 10 [2, 2, 3, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p49, trivial⟩ (by decide +kernel)
private lemma p115 : Nat.Prime 1327 :=
  cert _ 3 11 [2, 3, 13, 17] ⟨Nat.prime_two, Nat.prime_three, p10, p5, trivial⟩ (by decide +kernel)
private lemma p116 : Nat.Prime 131 :=
  cert _ 2 8 [2, 5, 13] ⟨Nat.prime_two, p2, p10, trivial⟩ (by decide +kernel)
private lemma p117 : Nat.Prime 14411 :=
  cert _ 2 14 [2, 5, 11, 131] ⟨Nat.prime_two, p2, p3, p116, trivial⟩ (by decide +kernel)
private lemma p118 : Nat.Prime 137611964813 :=
  cert _ 3 38 [2, 2, 7, 257, 1327, 14411] ⟨Nat.prime_two, Nat.prime_two, p7, p68, p115, p117, trivial⟩ (by decide +kernel)
private lemma p119 : Nat.Prime 275223929627 :=
  cert _ 2 39 [2, 137611964813] ⟨Nat.prime_two, p118, trivial⟩ (by decide +kernel)
private lemma p120 : Nat.Prime 100010321100000007 :=
  cert _ 3 57 [2, 3, 71, 853, 275223929627] ⟨Nat.prime_two, Nat.prime_three, p49, p114, p119, trivial⟩ (by decide +kernel)

private theorem d9 : step 9 :=
  atDegree 9 100000007 100010321 [2, 17, 2, 643, 2, 3, 2]
    (by decide +kernel) p102 p105 p113 p120

private lemma p121 : Nat.Prime 148721 :=
  cert _ 6 18 [2, 2, 2, 2, 5, 11, 13, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p3, p10, p10, trivial⟩ (by decide +kernel)
private lemma p122 : Nat.Prime 500000003 :=
  cert _ 2 29 [2, 41, 41, 148721] ⟨Nat.prime_two, p13, p13, p121, trivial⟩ (by decide +kernel)
private lemma p123 : Nat.Prime 1000000007 :=
  cert _ 5 30 [2, 500000003] ⟨Nat.prime_two, p122, trivial⟩ (by decide +kernel)
private lemma p124 : Nat.Prime 14153 :=
  cert _ 3 14 [2, 2, 2, 29, 61] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p35, p28, trivial⟩ (by decide +kernel)
private lemma p125 : Nat.Prime 169837 :=
  cert _ 5 18 [2, 2, 3, 14153] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p124, trivial⟩ (by decide +kernel)
private lemma p126 : Nat.Prime 10869569 :=
  cert _ 3 24 [2, 2, 2, 2, 2, 2, 169837] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p125, trivial⟩ (by decide +kernel)
private lemma p127 : Nat.Prime 1000000349 :=
  cert _ 2 30 [2, 2, 23, 10869569] ⟨Nat.prime_two, Nat.prime_two, p4, p126, trivial⟩ (by decide +kernel)
private lemma p128 : Nat.Prime 691 :=
  cert _ 3 10 [2, 3, 5, 23] ⟨Nat.prime_two, Nat.prime_three, p2, p4, trivial⟩ (by decide +kernel)
private lemma p129 : Nat.Prime 11057 :=
  cert _ 3 14 [2, 2, 2, 2, 691] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p128, trivial⟩ (by decide +kernel)
private lemma p130 : Nat.Prime 139 :=
  cert _ 2 8 [2, 3, 23] ⟨Nat.prime_two, Nat.prime_three, p4, trivial⟩ (by decide +kernel)
private lemma p131 : Nat.Prime 248533 :=
  cert _ 5 18 [2, 2, 3, 139, 149] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p130, p19, trivial⟩ (by decide +kernel)
private lemma p132 : Nat.Prime 408689 :=
  cert _ 3 19 [2, 2, 2, 2, 7, 41, 89] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, p13, p82, trivial⟩ (by decide +kernel)
private lemma p133 : Nat.Prime 817379 :=
  cert _ 2 20 [2, 408689] ⟨Nat.prime_two, p132, trivial⟩ (by decide +kernel)
private lemma p134 : Nat.Prime 10000000071000000349 :=
  cert _ 10 64 [2, 2, 3, 7, 53, 11057, 248533, 817379] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p7, p11, p129, p131, p133, trivial⟩ (by decide +kernel)
private lemma p135 : Nat.Prime 163 :=
  cert _ 2 8 [2, 3, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p136 : Nat.Prime 653 :=
  cert _ 2 10 [2, 2, 163] ⟨Nat.prime_two, Nat.prime_two, p135, trivial⟩ (by decide +kernel)
private lemma p137 : Nat.Prime 101869 :=
  cert _ 6 17 [2, 2, 3, 13, 653] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p10, p136, trivial⟩ (by decide +kernel)
private lemma p138 : Nat.Prime 13446709 :=
  cert _ 2 24 [2, 2, 3, 11, 101869] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, p137, trivial⟩ (by decide +kernel)
private lemma p139 : Nat.Prime 9463 :=
  cert _ 3 14 [2, 3, 19, 83] ⟨Nat.prime_two, Nat.prime_three, p24, p58, trivial⟩ (by decide +kernel)
private lemma p140 : Nat.Prime 681337 :=
  cert _ 7 20 [2, 2, 2, 3, 3, 9463] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p139, trivial⟩ (by decide +kernel)
private lemma p141 : Nat.Prime 19077437 :=
  cert _ 2 25 [2, 2, 7, 681337] ⟨Nat.prime_two, Nat.prime_two, p7, p140, trivial⟩ (by decide +kernel)
private lemma p142 : Nat.Prime 10000003491000000007 :=
  cert _ 5 64 [2, 3, 73, 89, 13446709, 19077437] ⟨Nat.prime_two, Nat.prime_three, p63, p82, p138, p141, trivial⟩ (by decide +kernel)

private theorem d10 : step 10 :=
  atDegree 10 1000000007 1000000349 [2, 7, 2, 23, 2, 3, 2]
    (by decide +kernel) p123 p127 p134 p142

private lemma p143 : Nat.Prime 521 :=
  cert _ 3 10 [2, 2, 2, 5, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p10, trivial⟩ (by decide +kernel)
private lemma p144 : Nat.Prime 109 :=
  cert _ 6 7 [2, 2, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p145 : Nat.Prime 9157 :=
  cert _ 6 14 [2, 2, 3, 7, 109] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p7, p144, trivial⟩ (by decide +kernel)
private lemma p146 : Nat.Prime 36629 :=
  cert _ 2 16 [2, 2, 9157] ⟨Nat.prime_two, Nat.prime_two, p145, trivial⟩ (by decide +kernel)
private lemma p147 : Nat.Prime 73259 :=
  cert _ 2 17 [2, 36629] ⟨Nat.prime_two, p146, trivial⟩ (by decide +kernel)
private lemma p148 : Nat.Prime 10000000019 :=
  cert _ 2 34 [2, 131, 521, 73259] ⟨Nat.prime_two, p116, p143, p147, trivial⟩ (by decide +kernel)
private lemma p149 : Nat.Prime 431 :=
  cert _ 7 9 [2, 5, 43] ⟨Nat.prime_two, p2, p45, trivial⟩ (by decide +kernel)
private lemma p150 : Nat.Prime 5039 :=
  cert _ 11 13 [2, 11, 229] ⟨Nat.prime_two, p3, p87, trivial⟩ (by decide +kernel)
private lemma p151 : Nat.Prime 10079 :=
  cert _ 11 14 [2, 5039] ⟨Nat.prime_two, p150, trivial⟩ (by decide +kernel)
private lemma p152 : Nat.Prime 10000000799 :=
  cert _ 37 34 [2, 431, 1151, 10079] ⟨Nat.prime_two, p149, p37, p151, trivial⟩ (by decide +kernel)
private lemma p153 : Nat.Prime 211 :=
  cert _ 2 8 [2, 3, 5, 7] ⟨Nat.prime_two, Nat.prime_three, p2, p7, trivial⟩ (by decide +kernel)
private lemma p154 : Nat.Prime 4643 :=
  cert _ 5 13 [2, 11, 211] ⟨Nat.prime_two, p3, p153, trivial⟩ (by decide +kernel)
private lemma p155 : Nat.Prime 2017 :=
  cert _ 5 11 [2, 2, 2, 2, 2, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, trivial⟩ (by decide +kernel)
private lemma p156 : Nat.Prime 8069 :=
  cert _ 2 13 [2, 2, 2017] ⟨Nat.prime_two, Nat.prime_two, p155, trivial⟩ (by decide +kernel)
private lemma p157 : Nat.Prime 16139 :=
  cert _ 2 14 [2, 8069] ⟨Nat.prime_two, p156, trivial⟩ (by decide +kernel)
private lemma p158 : Nat.Prime 3034133 :=
  cert _ 2 22 [2, 2, 47, 16139] ⟨Nat.prime_two, Nat.prime_two, p107, p157, trivial⟩ (by decide +kernel)
private lemma p159 : Nat.Prime 335341 :=
  cert _ 6 19 [2, 2, 3, 3, 3, 3, 3, 3, 5, 23] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p4, trivial⟩ (by decide +kernel)
private lemma p160 : Nat.Prime 2012047 :=
  cert _ 3 21 [2, 3, 335341] ⟨Nat.prime_two, Nat.prime_three, p159, trivial⟩ (by decide +kernel)
private lemma p161 : Nat.Prime 80481881 :=
  cert _ 3 27 [2, 2, 2, 5, 2012047] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p160, trivial⟩ (by decide +kernel)
private lemma p162 : Nat.Prime 1000000001910000000799 :=
  cert _ 6 70 [2, 3, 3, 7, 7, 4643, 3034133, 80481881] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, p7, p154, p158, p161, trivial⟩ (by decide +kernel)
private lemma p163 : Nat.Prime 562673 :=
  cert _ 3 20 [2, 2, 2, 2, 11, 23, 139] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p3, p4, p130, trivial⟩ (by decide +kernel)
private lemma p164 : Nat.Prime 113 :=
  cert _ 3 7 [2, 2, 2, 2, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, trivial⟩ (by decide +kernel)
private lemma p165 : Nat.Prime 227 :=
  cert _ 2 8 [2, 113] ⟨Nat.prime_two, p164, trivial⟩ (by decide +kernel)
private lemma p166 : Nat.Prime 397 :=
  cert _ 5 9 [2, 2, 3, 3, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, trivial⟩ (by decide +kernel)
private lemma p167 : Nat.Prime 180239 :=
  cert _ 11 18 [2, 227, 397] ⟨Nat.prime_two, p165, p166, trivial⟩ (by decide +kernel)
private lemma p168 : Nat.Prime 15140077 :=
  cert _ 2 24 [2, 2, 3, 7, 180239] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p7, p167, trivial⟩ (by decide +kernel)
private lemma p169 : Nat.Prime 8975915770067 :=
  cert _ 2 44 [2, 7, 17, 47, 53, 15140077] ⟨Nat.prime_two, p7, p5, p107, p11, p168, trivial⟩ (by decide +kernel)
private lemma p170 : Nat.Prime 1000000079910000000019 :=
  cert _ 2 70 [2, 3, 3, 11, 562673, 8975915770067] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, p163, p169, trivial⟩ (by decide +kernel)

private theorem d11 : step 11 :=
  atDegree 11 10000000019 10000000799 [2, 101, 2, 7, 2, 3, 2, 23, 2, 33889, 2, 3, 2, 18041, 2, 5, 2, 3, 2]
    (by decide +kernel) p148 p152 p162 p170

private lemma p171 : Nat.Prime 1543 :=
  cert _ 5 11 [2, 3, 257] ⟨Nat.prime_two, Nat.prime_three, p68, trivial⟩ (by decide +kernel)
private lemma p172 : Nat.Prime 5801 :=
  cert _ 3 13 [2, 2, 2, 5, 5, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, p35, trivial⟩ (by decide +kernel)
private lemma p173 : Nat.Prime 1543067 :=
  cert _ 2 21 [2, 7, 19, 5801] ⟨Nat.prime_two, p7, p24, p172, trivial⟩ (by decide +kernel)
private lemma p174 : Nat.Prime 100000000003 :=
  cert _ 2 37 [2, 3, 7, 1543, 1543067] ⟨Nat.prime_two, Nat.prime_three, p7, p171, p173, trivial⟩ (by decide +kernel)
private lemma p175 : Nat.Prime 173 :=
  cert _ 2 8 [2, 2, 43] ⟨Nat.prime_two, Nat.prime_two, p45, trivial⟩ (by decide +kernel)
private lemma p176 : Nat.Prime 347 :=
  cert _ 2 9 [2, 173] ⟨Nat.prime_two, p175, trivial⟩ (by decide +kernel)
private lemma p177 : Nat.Prime 2083 :=
  cert _ 2 12 [2, 3, 347] ⟨Nat.prime_two, Nat.prime_three, p176, trivial⟩ (by decide +kernel)
private lemma p178 : Nat.Prime 8001281 :=
  cert _ 6 23 [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 19, 47] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p7, p24, p107, trivial⟩ (by decide +kernel)
private lemma p179 : Nat.Prime 100000009939 :=
  cert _ 2 37 [2, 3, 2083, 8001281] ⟨Nat.prime_two, Nat.prime_three, p177, p178, trivial⟩ (by decide +kernel)
private lemma p180 : Nat.Prime 79 :=
  cert _ 3 7 [2, 3, 13] ⟨Nat.prime_two, Nat.prime_three, p10, trivial⟩ (by decide +kernel)
private lemma p181 : Nat.Prime 317 :=
  cert _ 2 9 [2, 2, 79] ⟨Nat.prime_two, Nat.prime_two, p180, trivial⟩ (by decide +kernel)
private lemma p182 : Nat.Prime 4871 :=
  cert _ 11 13 [2, 5, 487] ⟨Nat.prime_two, p2, p104, trivial⟩ (by decide +kernel)
private lemma p183 : Nat.Prime 19352833 :=
  cert _ 5 25 [2, 2, 2, 2, 2, 2, 2, 2, 3, 113, 223] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p164, p31, trivial⟩ (by decide +kernel)
private lemma p184 : Nat.Prime 5656058972581 :=
  cert _ 2 43 [2, 2, 3, 5, 4871, 19352833] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p182, p183, trivial⟩ (by decide +kernel)
private lemma p185 : Nat.Prime 1074651204790391 :=
  cert _ 7 50 [2, 5, 19, 5656058972581] ⟨Nat.prime_two, p2, p24, p184, trivial⟩ (by decide +kernel)
private lemma p186 : Nat.Prime 522280485528130027 :=
  cert _ 3 59 [2, 3, 3, 3, 3, 3, 1074651204790391] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p185, trivial⟩ (by decide +kernel)
private lemma p187 : Nat.Prime 331125827824834437119 :=
  cert _ 7 69 [2, 317, 522280485528130027] ⟨Nat.prime_two, p181, p186, trivial⟩ (by decide +kernel)
private lemma p188 : Nat.Prime 100000000003100000009939 :=
  cert _ 2 77 [2, 151, 331125827824834437119] ⟨Nat.prime_two, p103, p187, trivial⟩ (by decide +kernel)
private lemma p189 : Nat.Prime 3137 :=
  cert _ 3 12 [2, 2, 2, 2, 2, 2, 7, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, p7, trivial⟩ (by decide +kernel)
private lemma p190 : Nat.Prime 12689 :=
  cert _ 3 14 [2, 2, 2, 2, 13, 61] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p10, p28, trivial⟩ (by decide +kernel)
private lemma p191 : Nat.Prime 907 :=
  cert _ 2 10 [2, 3, 151] ⟨Nat.prime_two, Nat.prime_three, p103, trivial⟩ (by decide +kernel)
private lemma p192 : Nat.Prime 172331 :=
  cert _ 2 18 [2, 5, 19, 907] ⟨Nat.prime_two, p2, p24, p191, trivial⟩ (by decide +kernel)
private lemma p193 : Nat.Prime 12018363941 :=
  cert _ 2 34 [2, 2, 5, 11, 317, 172331] ⟨Nat.prime_two, Nat.prime_two, p2, p3, p181, p192, trivial⟩ (by decide +kernel)
private lemma p194 : Nat.Prime 101419888376369168357 :=
  cert _ 2 67 [2, 2, 53, 3137, 12689, 12018363941] ⟨Nat.prime_two, Nat.prime_two, p11, p189, p190, p193, trivial⟩ (by decide +kernel)
private lemma p195 : Nat.Prime 100000009939100000000003 :=
  cert _ 2 77 [2, 17, 29, 101419888376369168357] ⟨Nat.prime_two, p5, p35, p194, trivial⟩ (by decide +kernel)

private theorem d12 : step 12 :=
  atDegree 12 100000000003 100000009939 [2, 11, 2]
    (by decide +kernel) p174 p179 p188 p195

private lemma p196 : Nat.Prime 31 :=
  cert _ 3 5 [2, 3, 5] ⟨Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p197 : Nat.Prime 3907 :=
  cert _ 2 12 [2, 3, 3, 7, 31] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, p196, trivial⟩ (by decide +kernel)
private lemma p198 : Nat.Prime 250049 :=
  cert _ 3 18 [2, 2, 2, 2, 2, 2, 3907] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p197, trivial⟩ (by decide +kernel)
private lemma p199 : Nat.Prime 26005097 :=
  cert _ 5 25 [2, 2, 2, 13, 250049] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p10, p198, trivial⟩ (by decide +kernel)
private lemma p200 : Nat.Prime 1000000000039 :=
  cert _ 3 40 [2, 3, 13, 17, 29, 26005097] ⟨Nat.prime_two, Nat.prime_three, p10, p5, p35, p199, trivial⟩ (by decide +kernel)
private lemma p201 : Nat.Prime 103 :=
  cert _ 5 7 [2, 3, 17] ⟨Nat.prime_two, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p202 : Nat.Prime 401 :=
  cert _ 3 9 [2, 2, 2, 2, 5, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, trivial⟩ (by decide +kernel)
private lemma p203 : Nat.Prime 10427 :=
  cert _ 2 14 [2, 13, 401] ⟨Nat.prime_two, p10, p202, trivial⟩ (by decide +kernel)
private lemma p204 : Nat.Prime 83417 :=
  cert _ 3 17 [2, 2, 2, 10427] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p203, trivial⟩ (by decide +kernel)
private lemma p205 : Nat.Prime 51551707 :=
  cert _ 2 26 [2, 3, 103, 83417] ⟨Nat.prime_two, Nat.prime_three, p201, p204, trivial⟩ (by decide +kernel)
private lemma p206 : Nat.Prime 1000000012387 :=
  cert _ 2 40 [2, 3, 53, 61, 51551707] ⟨Nat.prime_two, Nat.prime_three, p11, p28, p205, trivial⟩ (by decide +kernel)
private lemma p207 : Nat.Prime 428369 :=
  cert _ 3 19 [2, 2, 2, 2, 41, 653] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p13, p136, trivial⟩ (by decide +kernel)
private lemma p208 : Nat.Prime 6301 :=
  cert _ 10 13 [2, 2, 3, 3, 5, 5, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p7, trivial⟩ (by decide +kernel)
private lemma p209 : Nat.Prime 1764281 :=
  cert _ 11 21 [2, 2, 2, 5, 7, 6301] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p7, p208, trivial⟩ (by decide +kernel)
private lemma p210 : Nat.Prime 619 :=
  cert _ 2 10 [2, 3, 103] ⟨Nat.prime_two, Nat.prime_three, p201, trivial⟩ (by decide +kernel)
private lemma p211 : Nat.Prime 100279 :=
  cert _ 3 17 [2, 3, 3, 3, 3, 619] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p210, trivial⟩ (by decide +kernel)
private lemma p212 : Nat.Prime 65582467 :=
  cert _ 3 26 [2, 3, 109, 100279] ⟨Nat.prime_two, Nat.prime_three, p144, p211, trivial⟩ (by decide +kernel)
private lemma p213 : Nat.Prime 29852122318996567 :=
  cert _ 5 55 [2, 3, 43, 1764281, 65582467] ⟨Nat.prime_two, Nat.prime_three, p45, p209, p212, trivial⟩ (by decide +kernel)
private lemma p214 : Nat.Prime 10000000000391000000012387 :=
  cert _ 2 84 [2, 17, 23, 428369, 29852122318996567] ⟨Nat.prime_two, p5, p4, p207, p213, trivial⟩ (by decide +kernel)
private lemma p215 : Nat.Prime 271 :=
  cert _ 6 9 [2, 3, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p216 : Nat.Prime 953 :=
  cert _ 3 10 [2, 2, 2, 7, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, p5, trivial⟩ (by decide +kernel)
private lemma p217 : Nat.Prime 505091 :=
  cert _ 6 19 [2, 5, 53, 953] ⟨Nat.prime_two, p2, p11, p216, trivial⟩ (by decide +kernel)
private lemma p218 : Nat.Prime 157 :=
  cert _ 5 8 [2, 2, 3, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p10, trivial⟩ (by decide +kernel)
private lemma p219 : Nat.Prime 23887 :=
  cert _ 3 15 [2, 3, 3, 1327] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p115, trivial⟩ (by decide +kernel)
private lemma p220 : Nat.Prime 95549 :=
  cert _ 2 17 [2, 2, 23887] ⟨Nat.prime_two, Nat.prime_two, p219, trivial⟩ (by decide +kernel)
private lemma p221 : Nat.Prime 35162033 :=
  cert _ 3 26 [2, 2, 2, 2, 23, 95549] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p4, p220, trivial⟩ (by decide +kernel)
private lemma p222 : Nat.Prime 2281031404777 :=
  cert _ 5 42 [2, 2, 2, 3, 3, 17, 53, 35162033] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p11, p221, trivial⟩ (by decide +kernel)
private lemma p223 : Nat.Prime 36528436916098879 :=
  cert _ 6 56 [2, 3, 17, 157, 2281031404777] ⟨Nat.prime_two, Nat.prime_three, p5, p218, p222, trivial⟩ (by decide +kernel)
private lemma p224 : Nat.Prime 10000000123871000000000039 :=
  cert _ 11 84 [2, 271, 505091, 36528436916098879] ⟨Nat.prime_two, p215, p217, p223, trivial⟩ (by decide +kernel)

private theorem d13 : step 13 :=
  atDegree 13 1000000000039 1000000012387 [2, 73, 2, 61, 2, 3, 2, 34519, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1601, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 23, 2, 3, 2, 53, 2]
    (by decide +kernel) p200 p206 p214 p224

private lemma p225 : Nat.Prime 193 :=
  cert _ 5 8 [2, 2, 2, 2, 2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p226 : Nat.Prime 14669 :=
  cert _ 2 14 [2, 2, 19, 193] ⟨Nat.prime_two, Nat.prime_two, p24, p225, trivial⟩ (by decide +kernel)
private lemma p227 : Nat.Prime 34981 :=
  cert _ 2 16 [2, 2, 3, 5, 11, 53] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p3, p11, trivial⟩ (by decide +kernel)
private lemma p228 : Nat.Prime 2500000000009 :=
  cert _ 11 42 [2, 2, 2, 3, 7, 29, 14669, 34981] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p7, p35, p226, p227, trivial⟩ (by decide +kernel)
private lemma p229 : Nat.Prime 10000000000037 :=
  cert _ 2 44 [2, 2, 2500000000009] ⟨Nat.prime_two, Nat.prime_two, p228, trivial⟩ (by decide +kernel)
private lemma p230 : Nat.Prime 233 :=
  cert _ 3 8 [2, 2, 2, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p35, trivial⟩ (by decide +kernel)
private lemma p231 : Nat.Prime 349 :=
  cert _ 2 9 [2, 2, 3, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p35, trivial⟩ (by decide +kernel)
private lemma p232 : Nat.Prime 683 :=
  cert _ 5 10 [2, 11, 31] ⟨Nat.prime_two, p3, p196, trivial⟩ (by decide +kernel)
private lemma p233 : Nat.Prime 45013 :=
  cert _ 2 16 [2, 2, 3, 11, 11, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, p3, p196, trivial⟩ (by decide +kernel)
private lemma p234 : Nat.Prime 10000000034573 :=
  cert _ 2 44 [2, 2, 233, 349, 683, 45013] ⟨Nat.prime_two, Nat.prime_two, p230, p231, p232, p233, trivial⟩ (by decide +kernel)
private lemma p235 : Nat.Prime 1277 :=
  cert _ 2 11 [2, 2, 11, 29] ⟨Nat.prime_two, Nat.prime_two, p3, p35, trivial⟩ (by decide +kernel)
private lemma p236 : Nat.Prime 30649 :=
  cert _ 7 15 [2, 2, 2, 3, 1277] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p235, trivial⟩ (by decide +kernel)
private lemma p237 : Nat.Prime 306491 :=
  cert _ 2 19 [2, 5, 30649] ⟨Nat.prime_two, p2, p236, trivial⟩ (by decide +kernel)
private lemma p238 : Nat.Prime 4001 :=
  cert _ 3 12 [2, 2, 2, 2, 2, 5, 5, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, p2, trivial⟩ (by decide +kernel)
private lemma p239 : Nat.Prime 32009 :=
  cert _ 3 15 [2, 2, 2, 4001] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p238, trivial⟩ (by decide +kernel)
private lemma p240 : Nat.Prime 1408397 :=
  cert _ 3 21 [2, 2, 11, 32009] ⟨Nat.prime_two, Nat.prime_two, p3, p239, trivial⟩ (by decide +kernel)
private lemma p241 : Nat.Prime 46747 :=
  cert _ 2 16 [2, 3, 3, 7, 7, 53] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, p7, p11, trivial⟩ (by decide +kernel)
private lemma p242 : Nat.Prime 7219 :=
  cert _ 2 13 [2, 3, 3, 401] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p202, trivial⟩ (by decide +kernel)
private lemma p243 : Nat.Prime 851843 :=
  cert _ 2 20 [2, 59, 7219] ⟨Nat.prime_two, p36, p242, trivial⟩ (by decide +kernel)
private lemma p244 : Nat.Prime 20444233 :=
  cert _ 11 25 [2, 2, 2, 3, 851843] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p243, trivial⟩ (by decide +kernel)
private lemma p245 : Nat.Prime 193052725130303 :=
  cert _ 5 48 [2, 101, 46747, 20444233] ⟨Nat.prime_two, p9, p241, p244, trivial⟩ (by decide +kernel)
private lemma p246 : Nat.Prime 1000000000003710000000034573 :=
  cert _ 5 90 [2, 2, 3, 306491, 1408397, 193052725130303] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p237, p240, p245, trivial⟩ (by decide +kernel)
private lemma p247 : Nat.Prime 1901 :=
  cert _ 2 11 [2, 2, 5, 5, 19] ⟨Nat.prime_two, Nat.prime_two, p2, p2, p24, trivial⟩ (by decide +kernel)
private lemma p248 : Nat.Prime 181 :=
  cert _ 2 8 [2, 2, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p249 : Nat.Prime 10861 :=
  cert _ 2 14 [2, 2, 3, 5, 181] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p248, trivial⟩ (by decide +kernel)
private lemma p250 : Nat.Prime 7561 :=
  cert _ 13 13 [2, 2, 2, 3, 3, 3, 5, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p7, trivial⟩ (by decide +kernel)
private lemma p251 : Nat.Prime 419 :=
  cert _ 2 9 [2, 11, 19] ⟨Nat.prime_two, p3, p24, trivial⟩ (by decide +kernel)
private lemma p252 : Nat.Prime 2557 :=
  cert _ 2 12 [2, 2, 3, 3, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p49, trivial⟩ (by decide +kernel)
private lemma p253 : Nat.Prime 4973 :=
  cert _ 2 13 [2, 2, 11, 113] ⟨Nat.prime_two, Nat.prime_two, p3, p164, trivial⟩ (by decide +kernel)
private lemma p254 : Nat.Prime 2291034693371 :=
  cert _ 2 42 [2, 5, 43, 419, 2557, 4973] ⟨Nat.prime_two, p2, p45, p251, p252, p253, trivial⟩ (by decide +kernel)
private lemma p255 : Nat.Prime 1000000003457310000000000037 :=
  cert _ 2 90 [2, 2, 3, 233, 1901, 10861, 7561, 2291034693371] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p230, p247, p249, p250, p254, trivial⟩ (by decide +kernel)

private theorem d14 : step 14 :=
  atDegree 14 10000000000037 10000000034573 [2, 11, 2, 13, 2, 3, 2, 167, 2, 47, 2, 3, 2, 83, 2, 5, 2, 3, 2, 211, 2, 349, 2, 3, 2, 5, 2, 37, 2, 3, 2, 23, 2, 71, 2, 3, 2]
    (by decide +kernel) p229 p234 p246 p255

private lemma p256 : Nat.Prime 547 :=
  cert _ 2 10 [2, 3, 7, 13] ⟨Nat.prime_two, Nat.prime_three, p7, p10, trivial⟩ (by decide +kernel)
private lemma p257 : Nat.Prime 78721 :=
  cert _ 7 17 [2, 2, 2, 2, 2, 2, 2, 3, 5, 41] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p13, trivial⟩ (by decide +kernel)
private lemma p258 : Nat.Prime 48492137 :=
  cert _ 3 26 [2, 2, 2, 7, 11, 78721] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p7, p3, p257, trivial⟩ (by decide +kernel)
private lemma p259 : Nat.Prime 100000000000031 :=
  cert _ 19 47 [2, 5, 13, 29, 547, 48492137] ⟨Nat.prime_two, p2, p10, p35, p256, p258, trivial⟩ (by decide +kernel)
private lemma p260 : Nat.Prime 373 :=
  cert _ 2 9 [2, 2, 3, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p196, trivial⟩ (by decide +kernel)
private lemma p261 : Nat.Prime 1299533 :=
  cert _ 2 21 [2, 2, 13, 67, 373] ⟨Nat.prime_two, Nat.prime_two, p10, p78, p260, trivial⟩ (by decide +kernel)
private lemma p262 : Nat.Prime 284090909131 :=
  cert _ 2 39 [2, 3, 3, 5, 7, 347, 1299533] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p7, p176, p261, trivial⟩ (by decide +kernel)
private lemma p263 : Nat.Prime 100000000014113 :=
  cert _ 3 47 [2, 2, 2, 2, 2, 11, 284090909131] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p3, p262, trivial⟩ (by decide +kernel)
private lemma p264 : Nat.Prime 7993 :=
  cert _ 5 13 [2, 2, 2, 3, 3, 3, 37] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p18, trivial⟩ (by decide +kernel)
private lemma p265 : Nat.Prime 4021 :=
  cert _ 2 12 [2, 2, 3, 5, 67] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p78, trivial⟩ (by decide +kernel)
private lemma p266 : Nat.Prime 53802113923 :=
  cert _ 2 36 [2, 3, 3, 3, 31, 7993, 4021] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p196, p264, p265, trivial⟩ (by decide +kernel)
private lemma p267 : Nat.Prime 35803 :=
  cert _ 14 16 [2, 3, 3, 3, 3, 13, 17] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p10, p5, trivial⟩ (by decide +kernel)
private lemma p268 : Nat.Prime 2543 :=
  cert _ 5 12 [2, 31, 41] ⟨Nat.prime_two, p196, p13, trivial⟩ (by decide +kernel)
private lemma p269 : Nat.Prime 671353 :=
  cert _ 10 20 [2, 2, 2, 3, 11, 2543] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, p268, trivial⟩ (by decide +kernel)
private lemma p270 : Nat.Prime 199598692915537 :=
  cert _ 15 48 [2, 2, 2, 2, 3, 173, 35803, 671353] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p175, p267, p269, trivial⟩ (by decide +kernel)
private lemma p271 : Nat.Prime 100000000000031100000000014113 :=
  cert _ 5 97 [2, 2, 2, 2, 2, 3, 97, 53802113923, 199598692915537] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p46, p266, p270, trivial⟩ (by decide +kernel)
private lemma p272 : Nat.Prime 2545187 :=
  cert _ 2 22 [2, 7, 137, 1327] ⟨Nat.prime_two, p7, p14, p115, trivial⟩ (by decide +kernel)
private lemma p273 : Nat.Prime 359 :=
  cert _ 7 9 [2, 179] ⟨Nat.prime_two, p83, trivial⟩ (by decide +kernel)
private lemma p274 : Nat.Prime 719 :=
  cert _ 11 10 [2, 359] ⟨Nat.prime_two, p273, trivial⟩ (by decide +kernel)
private lemma p275 : Nat.Prime 3067 :=
  cert _ 2 12 [2, 3, 7, 73] ⟨Nat.prime_two, Nat.prime_three, p7, p63, trivial⟩ (by decide +kernel)
private lemma p276 : Nat.Prime 4410347 :=
  cert _ 2 23 [2, 719, 3067] ⟨Nat.prime_two, p274, p275, trivial⟩ (by decide +kernel)
private lemma p277 : Nat.Prime 2895773 :=
  cert _ 2 22 [2, 2, 11, 11, 31, 193] ⟨Nat.prime_two, Nat.prime_two, p3, p3, p196, p225, trivial⟩ (by decide +kernel)
private lemma p278 : Nat.Prime 2055998831 :=
  cert _ 23 31 [2, 5, 71, 2895773] ⟨Nat.prime_two, p2, p49, p277, trivial⟩ (by decide +kernel)
private lemma p279 : Nat.Prime 17467766068177 :=
  cert _ 5 44 [2, 2, 2, 2, 3, 3, 59, 2055998831] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p36, p278, trivial⟩ (by decide +kernel)
private lemma p280 : Nat.Prime 100000000014113100000000000031 :=
  cert _ 7 97 [2, 3, 5, 17, 2545187, 4410347, 17467766068177] ⟨Nat.prime_two, Nat.prime_three, p2, p5, p272, p276, p279, trivial⟩ (by decide +kernel)

private theorem d15 : step 15 :=
  atDegree 15 100000000000031 100000000014113 [2, 29, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 173, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 73, 2, 3, 2]
    (by decide +kernel) p259 p263 p271 p280

private lemma p281 : Nat.Prime 9901 :=
  cert _ 2 14 [2, 2, 3, 3, 5, 5, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p3, trivial⟩ (by decide +kernel)
private lemma p282 : Nat.Prime 965250965251 :=
  cert _ 2 40 [2, 3, 3, 3, 5, 5, 5, 11, 13, 101, 9901] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p2, p2, p3, p10, p9, p281, trivial⟩ (by decide +kernel)
private lemma p283 : Nat.Prime 1000000000000037 :=
  cert _ 2 50 [2, 2, 7, 37, 965250965251] ⟨Nat.prime_two, Nat.prime_two, p7, p18, p282, trivial⟩ (by decide +kernel)
private lemma p284 : Nat.Prime 9049 :=
  cert _ 7 14 [2, 2, 2, 3, 13, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p10, p35, trivial⟩ (by decide +kernel)
private lemma p285 : Nat.Prime 13859 :=
  cert _ 2 14 [2, 13, 13, 41] ⟨Nat.prime_two, p10, p10, p13, trivial⟩ (by decide +kernel)
private lemma p286 : Nat.Prime 1000000000019441 :=
  cert _ 3 50 [2, 2, 2, 2, 5, 7, 29, 491, 9049, 13859] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p7, p35, p99, p284, p285, trivial⟩ (by decide +kernel)
private lemma p287 : Nat.Prime 997 :=
  cert _ 7 10 [2, 2, 3, 83] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p58, trivial⟩ (by decide +kernel)
private lemma p288 : Nat.Prime 7894247 :=
  cert _ 5 23 [2, 37, 107, 997] ⟨Nat.prime_two, p18, p12, p287, trivial⟩ (by decide +kernel)
private lemma p289 : Nat.Prime 241 :=
  cert _ 7 8 [2, 2, 2, 2, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p290 : Nat.Prime 780671 :=
  cert _ 11 20 [2, 5, 11, 47, 151] ⟨Nat.prime_two, p2, p3, p107, p103, trivial⟩ (by decide +kernel)
private lemma p291 : Nat.Prime 281 :=
  cert _ 3 9 [2, 2, 2, 5, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p7, trivial⟩ (by decide +kernel)
private lemma p292 : Nat.Prime 563 :=
  cert _ 2 10 [2, 281] ⟨Nat.prime_two, p291, trivial⟩ (by decide +kernel)
private lemma p293 : Nat.Prime 157606075873 :=
  cert _ 15 38 [2, 2, 2, 2, 2, 3, 3, 7, 7, 83, 239, 563] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p7, p7, p58, p72, p292, trivial⟩ (by decide +kernel)
private lemma p294 : Nat.Prime 59304553557484077407 :=
  cert _ 5 66 [2, 241, 780671, 157606075873] ⟨Nat.prime_two, p289, p290, p293, trivial⟩ (by decide +kernel)
private lemma p295 : Nat.Prime 10000000000000371000000000019441 :=
  cert _ 7 103 [2, 2, 2, 2, 3, 5, 89, 7894247, 59304553557484077407] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p82, p288, p294, trivial⟩ (by decide +kernel)
private lemma p296 : Nat.Prime 11503 :=
  cert _ 3 14 [2, 3, 3, 3, 3, 71] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p49, trivial⟩ (by decide +kernel)
private lemma p297 : Nat.Prime 69019 :=
  cert _ 2 17 [2, 3, 11503] ⟨Nat.prime_two, Nat.prime_three, p296, trivial⟩ (by decide +kernel)
private lemma p298 : Nat.Prime 311 :=
  cert _ 17 9 [2, 5, 31] ⟨Nat.prime_two, p2, p196, trivial⟩ (by decide +kernel)
private lemma p299 : Nat.Prime 53591 :=
  cert _ 13 16 [2, 5, 23, 233] ⟨Nat.prime_two, p2, p4, p230, trivial⟩ (by decide +kernel)
private lemma p300 : Nat.Prime 593 :=
  cert _ 3 10 [2, 2, 2, 2, 37] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p18, trivial⟩ (by decide +kernel)
private lemma p301 : Nat.Prime 3559 :=
  cert _ 3 12 [2, 3, 593] ⟨Nat.prime_two, Nat.prime_three, p300, trivial⟩ (by decide +kernel)
private lemma p302 : Nat.Prime 185069 :=
  cert _ 2 18 [2, 2, 13, 3559] ⟨Nat.prime_two, Nat.prime_two, p10, p301, trivial⟩ (by decide +kernel)
private lemma p303 : Nat.Prime 5867 :=
  cert _ 5 13 [2, 7, 419] ⟨Nat.prime_two, p7, p251, trivial⟩ (by decide +kernel)
private lemma p304 : Nat.Prime 105607 :=
  cert _ 3 17 [2, 3, 3, 5867] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p303, trivial⟩ (by decide +kernel)
private lemma p305 : Nat.Prime 1056071 :=
  cert _ 7 21 [2, 5, 105607] ⟨Nat.prime_two, p2, p304, trivial⟩ (by decide +kernel)
private lemma p306 : Nat.Prime 38018557 :=
  cert _ 2 26 [2, 2, 3, 3, 1056071] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p305, trivial⟩ (by decide +kernel)
private lemma p307 : Nat.Prime 3770692945362799031 :=
  cert _ 7 62 [2, 5, 53591, 185069, 38018557] ⟨Nat.prime_two, p2, p299, p302, p306, trivial⟩ (by decide +kernel)
private lemma p308 : Nat.Prime 12073969969856622814007737 :=
  cert _ 5 84 [2, 2, 2, 3, 3, 11, 13, 311, 3770692945362799031] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, p10, p298, p307, trivial⟩ (by decide +kernel)
private lemma p309 : Nat.Prime 10000000000194411000000000000037 :=
  cert _ 2 103 [2, 2, 3, 69019, 12073969969856622814007737] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p297, p308, trivial⟩ (by decide +kernel)

private theorem d16 : step 16 :=
  atDegree 16 1000000000000037 1000000000019441 [2, 7, 2, 14902357, 2, 3, 2, 47, 2, 179, 2, 3, 2, 1091, 2, 5, 2, 3, 2, 1151, 2, 47293, 2, 3, 2, 5, 2, 13, 2, 3, 2, 191, 2, 34843, 2, 3, 2]
    (by decide +kernel) p283 p286 p295 p309

end BothWays

open BothWays

theorem OMA.solution : OMA.R_oeis_a340539_R1_H2_R1.H1 := by
  intro n P hl hu hP
  interval_cases n
  · exact d2 P hP
  · exact d3 P hP
  · exact d4 P hP
  · exact d5 P hP
  · exact d6 P hP
  · exact d7 P hP
  · exact d8 P hP
  · exact d9 P hP
  · exact d10 P hP
  · exact d11 P hP
  · exact d12 P hP
  · exact d13 P hP
  · exact d14 P hP
  · exact d15 P hP
  · exact d16 P hP
