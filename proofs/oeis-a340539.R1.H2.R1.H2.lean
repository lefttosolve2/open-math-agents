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
private lemma p3 : Nat.Prime 13 :=
  cert _ 2 4 [2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p4 : Nat.Prime 53 :=
  cert _ 2 6 [2, 2, 13] ⟨Nat.prime_two, Nat.prime_two, p3, trivial⟩ (by decide +kernel)
private lemma p5 : Nat.Prime 7 :=
  cert _ 3 3 [2, 3] ⟨Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p6 : Nat.Prime 29 :=
  cert _ 2 5 [2, 2, 7] ⟨Nat.prime_two, Nat.prime_two, p5, trivial⟩ (by decide +kernel)
private lemma p7 : Nat.Prime 349 :=
  cert _ 2 9 [2, 2, 3, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p6, trivial⟩ (by decide +kernel)
private lemma p8 : Nat.Prime 313 :=
  cert _ 10 9 [2, 2, 2, 3, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, trivial⟩ (by decide +kernel)
private lemma p9 : Nat.Prime 1879 :=
  cert _ 6 11 [2, 3, 313] ⟨Nat.prime_two, Nat.prime_three, p8, trivial⟩ (by decide +kernel)
private lemma p10 : Nat.Prime 37 :=
  cert _ 2 6 [2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p11 : Nat.Prime 33301 :=
  cert _ 2 16 [2, 2, 3, 3, 5, 5, 37] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p10, trivial⟩ (by decide +kernel)
private lemma p12 : Nat.Prime 599419 :=
  cert _ 2 20 [2, 3, 3, 33301] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p11, trivial⟩ (by decide +kernel)
private lemma p13 : Nat.Prime 2397677 :=
  cert _ 2 22 [2, 2, 599419] ⟨Nat.prime_two, Nat.prime_two, p12, trivial⟩ (by decide +kernel)
private lemma p14 : Nat.Prime 27031410499 :=
  cert _ 7 35 [2, 3, 1879, 2397677] ⟨Nat.prime_two, Nat.prime_three, p9, p13, trivial⟩ (by decide +kernel)
private lemma p15 : Nat.Prime 10000000000000061 :=
  cert _ 2 54 [2, 2, 5, 53, 349, 27031410499] ⟨Nat.prime_two, Nat.prime_two, p2, p4, p7, p14, trivial⟩ (by decide +kernel)
private lemma p16 : Nat.Prime 11 :=
  cert _ 2 4 [2, 5] ⟨Nat.prime_two, p2, trivial⟩ (by decide +kernel)
private lemma p17 : Nat.Prime 23 :=
  cert _ 5 5 [2, 11] ⟨Nat.prime_two, p16, trivial⟩ (by decide +kernel)
private lemma p18 : Nat.Prime 2393 :=
  cert _ 3 12 [2, 2, 2, 13, 23] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p3, p17, trivial⟩ (by decide +kernel)
private lemma p19 : Nat.Prime 19 :=
  cert _ 2 5 [2, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p20 : Nat.Prime 17 :=
  cert _ 3 5 [2, 2, 2, 2] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, trivial⟩ (by decide +kernel)
private lemma p21 : Nat.Prime 59 :=
  cert _ 2 6 [2, 29] ⟨Nat.prime_two, p6, trivial⟩ (by decide +kernel)
private lemma p22 : Nat.Prime 709 :=
  cert _ 2 10 [2, 2, 3, 59] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p21, trivial⟩ (by decide +kernel)
private lemma p23 : Nat.Prime 530333 :=
  cert _ 2 20 [2, 2, 11, 17, 709] ⟨Nat.prime_two, Nat.prime_two, p16, p20, p22, trivial⟩ (by decide +kernel)
private lemma p24 : Nat.Prime 6363997 :=
  cert _ 5 23 [2, 2, 3, 530333] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p23, trivial⟩ (by decide +kernel)
private lemma p25 : Nat.Prime 1145519461 :=
  cert _ 2 31 [2, 2, 3, 3, 5, 6363997] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p24, trivial⟩ (by decide +kernel)
private lemma p26 : Nat.Prime 522356874217 :=
  cert _ 5 39 [2, 2, 2, 3, 19, 1145519461] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p19, p25, trivial⟩ (by decide +kernel)
private lemma p27 : Nat.Prime 10000000000010249 :=
  cert _ 3 54 [2, 2, 2, 2393, 522356874217] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p18, p26, trivial⟩ (by decide +kernel)
private lemma p28 : Nat.Prime 31 :=
  cert _ 3 5 [2, 3, 5] ⟨Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p29 : Nat.Prime 41 :=
  cert _ 6 6 [2, 2, 2, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, trivial⟩ (by decide +kernel)
private lemma p30 : Nat.Prime 4969 :=
  cert _ 11 13 [2, 2, 2, 3, 3, 3, 23] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p17, trivial⟩ (by decide +kernel)
private lemma p31 : Nat.Prime 143017759 :=
  cert _ 3 28 [2, 3, 3, 3, 13, 41, 4969] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p3, p29, p30, trivial⟩ (by decide +kernel)
private lemma p32 : Nat.Prime 113 :=
  cert _ 3 7 [2, 2, 2, 2, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, trivial⟩ (by decide +kernel)
private lemma p33 : Nat.Prime 631 :=
  cert _ 3 10 [2, 3, 3, 5, 7] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p5, trivial⟩ (by decide +kernel)
private lemma p34 : Nat.Prime 103 :=
  cert _ 5 7 [2, 3, 17] ⟨Nat.prime_two, Nat.prime_three, p20, trivial⟩ (by decide +kernel)
private lemma p35 : Nat.Prime 83 :=
  cert _ 2 7 [2, 41] ⟨Nat.prime_two, p29, trivial⟩ (by decide +kernel)
private lemma p36 : Nat.Prime 127 :=
  cert _ 3 7 [2, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p37 : Nat.Prime 12396217 :=
  cert _ 5 24 [2, 2, 2, 3, 7, 7, 83, 127] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p5, p35, p36, trivial⟩ (by decide +kernel)
private lemma p38 : Nat.Prime 12768103511 :=
  cert _ 7 34 [2, 5, 103, 12396217] ⟨Nat.prime_two, p2, p34, p37, trivial⟩ (by decide +kernel)
private lemma p39 : Nat.Prime 4566586888578482329 :=
  cert _ 23 62 [2, 2, 2, 3, 11, 19, 113, 631, 12768103511] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p16, p19, p32, p33, p38, trivial⟩ (by decide +kernel)
private lemma p40 : Nat.Prime 850340136054426964285714285723 :=
  cert _ 2 100 [2, 3, 7, 31, 143017759, 4566586888578482329] ⟨Nat.prime_two, Nat.prime_three, p5, p28, p31, p39, trivial⟩ (by decide +kernel)
private lemma p41 : Nat.Prime 1000000000000006110000000000010249 :=
  cert _ 11 110 [2, 2, 2, 3, 7, 7, 850340136054426964285714285723] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p5, p40, trivial⟩ (by decide +kernel)
private lemma p42 : Nat.Prime 163 :=
  cert _ 2 8 [2, 3, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p43 : Nat.Prime 653 :=
  cert _ 2 10 [2, 2, 163] ⟨Nat.prime_two, Nat.prime_two, p42, trivial⟩ (by decide +kernel)
private lemma p44 : Nat.Prime 79 :=
  cert _ 3 7 [2, 3, 13] ⟨Nat.prime_two, Nat.prime_three, p3, trivial⟩ (by decide +kernel)
private lemma p45 : Nat.Prime 2687 :=
  cert _ 5 12 [2, 17, 79] ⟨Nat.prime_two, p20, p44, trivial⟩ (by decide +kernel)
private lemma p46 : Nat.Prime 131 :=
  cert _ 2 8 [2, 5, 13] ⟨Nat.prime_two, p2, p3, trivial⟩ (by decide +kernel)
private lemma p47 : Nat.Prime 811 :=
  cert _ 3 10 [2, 3, 3, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p48 : Nat.Prime 49720789 :=
  cert _ 7 26 [2, 2, 3, 3, 13, 131, 811] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, p46, p47, trivial⟩ (by decide +kernel)
private lemma p49 : Nat.Prime 181 :=
  cert _ 2 8 [2, 2, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p50 : Nat.Prime 5431 :=
  cert _ 3 13 [2, 3, 5, 181] ⟨Nat.prime_two, Nat.prime_three, p2, p49, trivial⟩ (by decide +kernel)
private lemma p51 : Nat.Prime 2758949 :=
  cert _ 2 22 [2, 2, 127, 5431] ⟨Nat.prime_two, Nat.prime_two, p36, p50, trivial⟩ (by decide +kernel)
private lemma p52 : Nat.Prime 277 :=
  cert _ 5 9 [2, 2, 3, 23] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p17, trivial⟩ (by decide +kernel)
private lemma p53 : Nat.Prime 18427 :=
  cert _ 2 15 [2, 3, 37, 83] ⟨Nat.prime_two, Nat.prime_three, p10, p35, trivial⟩ (by decide +kernel)
private lemma p54 : Nat.Prime 4073214643 :=
  cert _ 2 32 [2, 3, 7, 19, 277, 18427] ⟨Nat.prime_two, Nat.prime_three, p5, p19, p52, p53, trivial⟩ (by decide +kernel)
private lemma p55 : Nat.Prime 1000000000001024910000000000000061 :=
  cert _ 7 110 [2, 2, 3, 5, 17, 653, 2687, 49720789, 2758949, 4073214643] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p20, p43, p45, p48, p51, p54, trivial⟩ (by decide +kernel)

private theorem d17 : step 17 :=
  atDegree 17 10000000000000061 10000000000010249 [2, 353, 2, 7, 2, 3, 2, 53, 2, 197, 2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 17, 2, 3, 2, 59509631, 2, 1830629, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 1750733, 2, 3, 2, 5, 2, 5953, 2, 3, 2]
    (by decide +kernel) p15 p27 p41 p55

private lemma p56 : Nat.Prime 61 :=
  cert _ 2 6 [2, 2, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p57 : Nat.Prime 73 :=
  cert _ 5 7 [2, 2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p58 : Nat.Prime 65701 :=
  cert _ 6 17 [2, 2, 3, 3, 5, 5, 73] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p57, trivial⟩ (by decide +kernel)
private lemma p59 : Nat.Prime 43 :=
  cert _ 3 6 [2, 3, 7] ⟨Nat.prime_two, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p60 : Nat.Prime 331 :=
  cert _ 3 9 [2, 3, 5, 11] ⟨Nat.prime_two, Nat.prime_three, p2, p16, trivial⟩ (by decide +kernel)
private lemma p61 : Nat.Prime 149 :=
  cert _ 2 8 [2, 2, 37] ⟨Nat.prime_two, Nat.prime_two, p10, trivial⟩ (by decide +kernel)
private lemma p62 : Nat.Prime 2087 :=
  cert _ 5 12 [2, 7, 149] ⟨Nat.prime_two, p5, p61, trivial⟩ (by decide +kernel)
private lemma p63 : Nat.Prime 594085421 :=
  cert _ 3 30 [2, 2, 5, 43, 331, 2087] ⟨Nat.prime_two, Nat.prime_two, p2, p59, p60, p62, trivial⟩ (by decide +kernel)
private lemma p64 : Nat.Prime 100000000000000003 :=
  cert _ 2 57 [2, 3, 7, 61, 65701, 594085421] ⟨Nat.prime_two, Nat.prime_three, p5, p56, p58, p63, trivial⟩ (by decide +kernel)
private lemma p65 : Nat.Prime 487 :=
  cert _ 3 9 [2, 3, 3, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p66 : Nat.Prime 193 :=
  cert _ 5 8 [2, 2, 2, 2, 2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p67 : Nat.Prime 227 :=
  cert _ 2 8 [2, 113] ⟨Nat.prime_two, p32, trivial⟩ (by decide +kernel)
private lemma p68 : Nat.Prime 87623 :=
  cert _ 5 17 [2, 193, 227] ⟨Nat.prime_two, p66, p67, trivial⟩ (by decide +kernel)
private lemma p69 : Nat.Prime 525739 :=
  cert _ 2 20 [2, 3, 87623] ⟨Nat.prime_two, Nat.prime_three, p68, trivial⟩ (by decide +kernel)
private lemma p70 : Nat.Prime 15772171 :=
  cert _ 3 24 [2, 3, 5, 525739] ⟨Nat.prime_two, Nat.prime_three, p2, p69, trivial⟩ (by decide +kernel)
private lemma p71 : Nat.Prime 100000000000005067 :=
  cert _ 2 57 [2, 3, 3, 13, 23, 41, 59, 487, 15772171] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, p17, p29, p21, p65, p70, trivial⟩ (by decide +kernel)
private lemma p72 : Nat.Prime 547 :=
  cert _ 2 10 [2, 3, 7, 13] ⟨Nat.prime_two, Nat.prime_three, p5, p3, trivial⟩ (by decide +kernel)
private lemma p73 : Nat.Prime 5471 :=
  cert _ 7 13 [2, 5, 547] ⟨Nat.prime_two, p2, p72, trivial⟩ (by decide +kernel)
private lemma p74 : Nat.Prime 1507591 :=
  cert _ 3 21 [2, 3, 3, 5, 7, 2393] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p5, p18, trivial⟩ (by decide +kernel)
private lemma p75 : Nat.Prime 485444303 :=
  cert _ 5 29 [2, 7, 23, 1507591] ⟨Nat.prime_two, p5, p17, p74, trivial⟩ (by decide +kernel)
private lemma p76 : Nat.Prime 3866940578174129 :=
  cert _ 3 52 [2, 2, 2, 2, 7, 13, 5471, 485444303] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, p3, p73, p75, trivial⟩ (by decide +kernel)
private lemma p77 : Nat.Prime 67 :=
  cert _ 2 7 [2, 3, 11] ⟨Nat.prime_two, Nat.prime_three, p16, trivial⟩ (by decide +kernel)
private lemma p78 : Nat.Prime 13021451 :=
  cert _ 2 24 [2, 5, 5, 13, 13, 23, 67] ⟨Nat.prime_two, p2, p2, p3, p3, p17, p77, trivial⟩ (by decide +kernel)
private lemma p79 : Nat.Prime 101 :=
  cert _ 2 7 [2, 2, 5, 5] ⟨Nat.prime_two, Nat.prime_two, p2, p2, trivial⟩ (by decide +kernel)
private lemma p80 : Nat.Prime 10303 :=
  cert _ 3 14 [2, 3, 17, 101] ⟨Nat.prime_two, Nat.prime_three, p20, p79, trivial⟩ (by decide +kernel)
private lemma p81 : Nat.Prime 362933479 :=
  cert _ 3 29 [2, 3, 3, 19, 103, 10303] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p19, p34, p80, trivial⟩ (by decide +kernel)
private lemma p82 : Nat.Prime 113422092313392697 :=
  cert _ 10 57 [2, 2, 2, 3, 13021451, 362933479] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p78, p81, trivial⟩ (by decide +kernel)
private lemma p83 : Nat.Prime 680532553880356183 :=
  cert _ 3 60 [2, 3, 113422092313392697] ⟨Nat.prime_two, Nat.prime_three, p82, trivial⟩ (by decide +kernel)
private lemma p84 : Nat.Prime 100000000000000003100000000000005067 :=
  cert _ 2 117 [2, 19, 3866940578174129, 680532553880356183] ⟨Nat.prime_two, p19, p76, p83, trivial⟩ (by decide +kernel)
private lemma p85 : Nat.Prime 829 :=
  cert _ 2 10 [2, 2, 3, 3, 23] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p17, trivial⟩ (by decide +kernel)
private lemma p86 : Nat.Prime 144247 :=
  cert _ 3 18 [2, 3, 29, 829] ⟨Nat.prime_two, Nat.prime_three, p6, p85, trivial⟩ (by decide +kernel)
private lemma p87 : Nat.Prime 104723323 :=
  cert _ 2 27 [2, 3, 11, 11, 144247] ⟨Nat.prime_two, Nat.prime_three, p16, p16, p86, trivial⟩ (by decide +kernel)
private lemma p88 : Nat.Prime 111006722381 :=
  cert _ 3 37 [2, 2, 5, 53, 104723323] ⟨Nat.prime_two, Nat.prime_two, p2, p4, p87, trivial⟩ (by decide +kernel)
private lemma p89 : Nat.Prime 1117 :=
  cert _ 2 11 [2, 2, 3, 3, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p28, trivial⟩ (by decide +kernel)
private lemma p90 : Nat.Prime 521 :=
  cert _ 3 10 [2, 2, 2, 5, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p3, trivial⟩ (by decide +kernel)
private lemma p91 : Nat.Prime 3457 :=
  cert _ 7 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p92 : Nat.Prime 64839493 :=
  cert _ 2 26 [2, 2, 3, 3, 521, 3457] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p90, p91, trivial⟩ (by decide +kernel)
private lemma p93 : Nat.Prime 433 :=
  cert _ 5 9 [2, 2, 2, 2, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p94 : Nat.Prime 367 :=
  cert _ 6 9 [2, 3, 61] ⟨Nat.prime_two, Nat.prime_three, p56, trivial⟩ (by decide +kernel)
private lemma p95 : Nat.Prime 1312393 :=
  cert _ 5 21 [2, 2, 2, 3, 149, 367] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p61, p94, trivial⟩ (by decide +kernel)
private lemma p96 : Nat.Prime 7874359 :=
  cert _ 11 23 [2, 3, 1312393] ⟨Nat.prime_two, Nat.prime_three, p95, trivial⟩ (by decide +kernel)
private lemma p97 : Nat.Prime 54553559153 :=
  cert _ 3 36 [2, 2, 2, 2, 433, 7874359] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p93, p96, trivial⟩ (by decide +kernel)
private lemma p98 : Nat.Prime 23706482732968049233159 :=
  cert _ 6 75 [2, 3, 1117, 64839493, 54553559153] ⟨Nat.prime_two, Nat.prime_three, p89, p92, p97, trivial⟩ (by decide +kernel)
private lemma p99 : Nat.Prime 100000000000005067100000000000000003 :=
  cert _ 5 117 [2, 19, 111006722381, 23706482732968049233159] ⟨Nat.prime_two, p19, p88, p98, trivial⟩ (by decide +kernel)

private theorem d18 : step 18 :=
  atDegree 18 100000000000000003 100000000000005067 [2, 11, 2]
    (by decide +kernel) p64 p71 p84 p99

private lemma p100 : Nat.Prime 1427 :=
  cert _ 2 11 [2, 23, 31] ⟨Nat.prime_two, p17, p28, trivial⟩ (by decide +kernel)
private lemma p101 : Nat.Prime 191 :=
  cert _ 19 8 [2, 5, 19] ⟨Nat.prime_two, p2, p19, trivial⟩ (by decide +kernel)
private lemma p102 : Nat.Prime 234931 :=
  cert _ 3 18 [2, 3, 5, 41, 191] ⟨Nat.prime_two, Nat.prime_three, p2, p29, p101, trivial⟩ (by decide +kernel)
private lemma p103 : Nat.Prime 8740842787 :=
  cert _ 2 34 [2, 3, 3, 3, 13, 53, 234931] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p3, p4, p102, trivial⟩ (by decide +kernel)
private lemma p104 : Nat.Prime 52445056723 :=
  cert _ 11 36 [2, 3, 8740842787] ⟨Nat.prime_two, Nat.prime_three, p103, trivial⟩ (by decide +kernel)
private lemma p105 : Nat.Prime 1000000000000000003 :=
  cert _ 2 60 [2, 3, 17, 131, 1427, 52445056723] ⟨Nat.prime_two, Nat.prime_three, p20, p46, p100, p104, trivial⟩ (by decide +kernel)
private lemma p106 : Nat.Prime 463 :=
  cert _ 3 9 [2, 3, 7, 11] ⟨Nat.prime_two, Nat.prime_three, p5, p16, trivial⟩ (by decide +kernel)
private lemma p107 : Nat.Prime 29633 :=
  cert _ 3 15 [2, 2, 2, 2, 2, 2, 463] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p106, trivial⟩ (by decide +kernel)
private lemma p108 : Nat.Prime 35089 :=
  cert _ 11 16 [2, 2, 2, 2, 3, 17, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p20, p59, trivial⟩ (by decide +kernel)
private lemma p109 : Nat.Prime 109 :=
  cert _ 6 7 [2, 2, 3, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p110 : Nat.Prime 185519 :=
  cert _ 11 18 [2, 23, 37, 109] ⟨Nat.prime_two, p17, p10, p109, trivial⟩ (by decide +kernel)
private lemma p111 : Nat.Prime 1000000000000009153 :=
  cert _ 5 60 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 29633, 35089, 185519] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p107, p108, p110, trivial⟩ (by decide +kernel)
private lemma p112 : Nat.Prime 211 :=
  cert _ 2 8 [2, 3, 5, 7] ⟨Nat.prime_two, Nat.prime_three, p2, p5, trivial⟩ (by decide +kernel)
private lemma p113 : Nat.Prime 241 :=
  cert _ 7 8 [2, 2, 2, 2, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p114 : Nat.Prime 1447 :=
  cert _ 3 11 [2, 3, 241] ⟨Nat.prime_two, Nat.prime_three, p113, trivial⟩ (by decide +kernel)
private lemma p115 : Nat.Prime 9159511 :=
  cert _ 6 24 [2, 3, 5, 211, 1447] ⟨Nat.prime_two, Nat.prime_three, p2, p112, p114, trivial⟩ (by decide +kernel)
private lemma p116 : Nat.Prime 89 :=
  cert _ 3 7 [2, 2, 2, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p16, trivial⟩ (by decide +kernel)
private lemma p117 : Nat.Prime 179 :=
  cert _ 2 8 [2, 89] ⟨Nat.prime_two, p116, trivial⟩ (by decide +kernel)
private lemma p118 : Nat.Prime 4297 :=
  cert _ 5 13 [2, 2, 2, 3, 179] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p117, trivial⟩ (by decide +kernel)
private lemma p119 : Nat.Prime 171881 :=
  cert _ 3 18 [2, 2, 2, 5, 4297] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p118, trivial⟩ (by decide +kernel)
private lemma p120 : Nat.Prime 3148691820383 :=
  cert _ 5 42 [2, 9159511, 171881] ⟨Nat.prime_two, p115, p119, trivial⟩ (by decide +kernel)
private lemma p121 : Nat.Prime 36827099531199569 :=
  cert _ 3 56 [2, 2, 2, 2, 17, 43, 3148691820383] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p20, p59, p120, trivial⟩ (by decide +kernel)
private lemma p122 : Nat.Prime 225161 :=
  cert _ 3 18 [2, 2, 2, 5, 13, 433] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p3, p93, trivial⟩ (by decide +kernel)
private lemma p123 : Nat.Prime 3539 :=
  cert _ 2 12 [2, 29, 61] ⟨Nat.prime_two, p6, p56, trivial⟩ (by decide +kernel)
private lemma p124 : Nat.Prime 7079 :=
  cert _ 7 13 [2, 3539] ⟨Nat.prime_two, p123, trivial⟩ (by decide +kernel)
private lemma p125 : Nat.Prime 127423 :=
  cert _ 3 17 [2, 3, 3, 7079] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p124, trivial⟩ (by decide +kernel)
private lemma p126 : Nat.Prime 509693 :=
  cert _ 2 19 [2, 2, 127423] ⟨Nat.prime_two, Nat.prime_two, p125, trivial⟩ (by decide +kernel)
private lemma p127 : Nat.Prime 1923581383 :=
  cert _ 5 31 [2, 3, 17, 37, 509693] ⟨Nat.prime_two, Nat.prime_three, p20, p10, p126, trivial⟩ (by decide +kernel)
private lemma p128 : Nat.Prime 866231015555327 :=
  cert _ 5 50 [2, 225161, 1923581383] ⟨Nat.prime_two, p122, p127, trivial⟩ (by decide +kernel)
private lemma p129 : Nat.Prime 4242799514189991647 :=
  cert _ 5 62 [2, 31, 79, 866231015555327] ⟨Nat.prime_two, p28, p44, p128, trivial⟩ (by decide +kernel)
private lemma p130 : Nat.Prime 10000000000000000031000000000000009153 :=
  cert _ 3 123 [2, 2, 2, 2, 2, 2, 36827099531199569, 4242799514189991647] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p121, p129, trivial⟩ (by decide +kernel)
private lemma p131 : Nat.Prime 311 :=
  cert _ 17 9 [2, 5, 31] ⟨Nat.prime_two, p2, p28, trivial⟩ (by decide +kernel)
private lemma p132 : Nat.Prime 251 :=
  cert _ 6 8 [2, 5, 5, 5] ⟨Nat.prime_two, p2, p2, p2, trivial⟩ (by decide +kernel)
private lemma p133 : Nat.Prime 102911 :=
  cert _ 7 17 [2, 5, 41, 251] ⟨Nat.prime_two, p2, p29, p132, trivial⟩ (by decide +kernel)
private lemma p134 : Nat.Prime 51080492317 :=
  cert _ 2 36 [2, 2, 3, 7, 19, 311, 102911] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p19, p131, p133, trivial⟩ (by decide +kernel)
private lemma p135 : Nat.Prime 2671 :=
  cert _ 7 12 [2, 3, 5, 89] ⟨Nat.prime_two, Nat.prime_three, p2, p116, trivial⟩ (by decide +kernel)
private lemma p136 : Nat.Prime 457 :=
  cert _ 13 9 [2, 2, 2, 3, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p19, trivial⟩ (by decide +kernel)
private lemma p137 : Nat.Prime 593 :=
  cert _ 3 10 [2, 2, 2, 2, 37] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p10, trivial⟩ (by decide +kernel)
private lemma p138 : Nat.Prime 34146127 :=
  cert _ 7 26 [2, 3, 3, 7, 457, 593] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p136, p137, trivial⟩ (by decide +kernel)
private lemma p139 : Nat.Prime 139 :=
  cert _ 2 8 [2, 3, 23] ⟨Nat.prime_two, Nat.prime_three, p17, trivial⟩ (by decide +kernel)
private lemma p140 : Nat.Prime 79231 :=
  cert _ 3 17 [2, 3, 5, 19, 139] ⟨Nat.prime_two, Nat.prime_three, p2, p19, p139, trivial⟩ (by decide +kernel)
private lemma p141 : Nat.Prime 8556949 :=
  cert _ 2 24 [2, 2, 3, 3, 3, 79231] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p140, trivial⟩ (by decide +kernel)
private lemma p142 : Nat.Prime 10145597648189938129001 :=
  cert _ 3 74 [2, 2, 2, 5, 5, 5, 13, 2671, 34146127, 8556949] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, p2, p3, p135, p138, p141, trivial⟩ (by decide +kernel)
private lemma p143 : Nat.Prime 24471181527434130767150413 :=
  cert _ 5 85 [2, 2, 3, 3, 67, 10145597648189938129001] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p77, p142, trivial⟩ (by decide +kernel)
private lemma p144 : Nat.Prime 97884726109736523068601653 :=
  cert _ 2 87 [2, 2, 24471181527434130767150413] ⟨Nat.prime_two, Nat.prime_two, p143, trivial⟩ (by decide +kernel)
private lemma p145 : Nat.Prime 10000000000000091531000000000000000003 :=
  cert _ 2 123 [2, 51080492317, 97884726109736523068601653] ⟨Nat.prime_two, p134, p144, trivial⟩ (by decide +kernel)

private theorem d19 : step 19 :=
  atDegree 19 1000000000000000003 1000000000000009153 [2, 101, 2]
    (by decide +kernel) p105 p111 p130 p145

private lemma p146 : Nat.Prime 47 :=
  cert _ 5 6 [2, 23] ⟨Nat.prime_two, p17, trivial⟩ (by decide +kernel)
private lemma p147 : Nat.Prime 44087 :=
  cert _ 5 16 [2, 7, 47, 67] ⟨Nat.prime_two, p5, p146, p77, trivial⟩ (by decide +kernel)
private lemma p148 : Nat.Prime 167 :=
  cert _ 5 8 [2, 83] ⟨Nat.prime_two, p35, trivial⟩ (by decide +kernel)
private lemma p149 : Nat.Prime 691381 :=
  cert _ 2 20 [2, 2, 3, 3, 5, 23, 167] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p17, p148, trivial⟩ (by decide +kernel)
private lemma p150 : Nat.Prime 701 :=
  cert _ 2 10 [2, 2, 5, 5, 7] ⟨Nat.prime_two, Nat.prime_two, p2, p2, p5, trivial⟩ (by decide +kernel)
private lemma p151 : Nat.Prime 54679 :=
  cert _ 7 16 [2, 3, 13, 701] ⟨Nat.prime_two, Nat.prime_three, p3, p150, trivial⟩ (by decide +kernel)
private lemma p152 : Nat.Prime 2187161 :=
  cert _ 3 22 [2, 2, 2, 5, 54679] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p151, trivial⟩ (by decide +kernel)
private lemma p153 : Nat.Prime 10000000000000000051 :=
  cert _ 2 64 [2, 3, 5, 5, 44087, 691381, 2187161] ⟨Nat.prime_two, Nat.prime_three, p2, p2, p147, p149, p152, trivial⟩ (by decide +kernel)
private lemma p154 : Nat.Prime 359 :=
  cert _ 7 9 [2, 179] ⟨Nat.prime_two, p117, trivial⟩ (by decide +kernel)
private lemma p155 : Nat.Prime 461 :=
  cert _ 2 9 [2, 2, 5, 23] ⟨Nat.prime_two, Nat.prime_two, p2, p17, trivial⟩ (by decide +kernel)
private lemma p156 : Nat.Prime 499 :=
  cert _ 7 9 [2, 3, 83] ⟨Nat.prime_two, Nat.prime_three, p35, trivial⟩ (by decide +kernel)
private lemma p157 : Nat.Prime 677 :=
  cert _ 2 10 [2, 2, 13, 13] ⟨Nat.prime_two, Nat.prime_two, p3, p3, trivial⟩ (by decide +kernel)
private lemma p158 : Nat.Prime 5903 :=
  cert _ 5 13 [2, 13, 227] ⟨Nat.prime_two, p3, p67, trivial⟩ (by decide +kernel)
private lemma p159 : Nat.Prime 928505106778091 :=
  cert _ 6 50 [2, 5, 101, 461, 499, 677, 5903] ⟨Nat.prime_two, p2, p79, p155, p156, p157, p158, trivial⟩ (by decide +kernel)
private lemma p160 : Nat.Prime 10000000000000040071 :=
  cert _ 3 64 [2, 3, 5, 359, 928505106778091] ⟨Nat.prime_two, Nat.prime_three, p2, p154, p159, trivial⟩ (by decide +kernel)
private lemma p161 : Nat.Prime 431 :=
  cert _ 7 9 [2, 5, 43] ⟨Nat.prime_two, p2, p59, trivial⟩ (by decide +kernel)
private lemma p162 : Nat.Prime 491 :=
  cert _ 2 9 [2, 5, 7, 7] ⟨Nat.prime_two, p2, p5, p5, trivial⟩ (by decide +kernel)
private lemma p163 : Nat.Prime 29231 :=
  cert _ 13 15 [2, 5, 37, 79] ⟨Nat.prime_two, p2, p10, p44, trivial⟩ (by decide +kernel)
private lemma p164 : Nat.Prime 5787739 :=
  cert _ 14 23 [2, 3, 3, 11, 29231] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p16, p163, trivial⟩ (by decide +kernel)
private lemma p165 : Nat.Prime 71 :=
  cert _ 7 7 [2, 5, 7] ⟨Nat.prime_two, p2, p5, trivial⟩ (by decide +kernel)
private lemma p166 : Nat.Prime 33641 :=
  cert _ 3 16 [2, 2, 2, 5, 29, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p6, p6, trivial⟩ (by decide +kernel)
private lemma p167 : Nat.Prime 28662133 :=
  cert _ 2 25 [2, 2, 3, 71, 33641] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p165, p166, trivial⟩ (by decide +kernel)
private lemma p168 : Nat.Prime 3671 :=
  cert _ 13 12 [2, 5, 367] ⟨Nat.prime_two, p2, p94, trivial⟩ (by decide +kernel)
private lemma p169 : Nat.Prime 130411 :=
  cert _ 2 17 [2, 3, 3, 3, 3, 5, 7, 23] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p5, p17, trivial⟩ (by decide +kernel)
private lemma p170 : Nat.Prime 6563508687511 :=
  cert _ 3 43 [2, 3, 5, 457, 3671, 130411] ⟨Nat.prime_two, Nat.prime_three, p2, p136, p168, p169, trivial⟩ (by decide +kernel)
private lemma p171 : Nat.Prime 100000000000000000511000000000000004007 :=
  cert _ 3 127 [2, 3, 3, 3, 3, 3, 19, 47, 431, 491, 5787739, 28662133, 6563508687511] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p19, p146, p161, p162, p164, p167, p170, trivial⟩ (by decide +kernel)
private lemma p172 : Nat.Prime 1000000000000000005110000000000000040071 :=
  cert _ 7 130 [2, 5, 100000000000000000511000000000000004007] ⟨Nat.prime_two, p2, p171, trivial⟩ (by decide +kernel)
private lemma p173 : Nat.Prime 20359 :=
  cert _ 11 15 [2, 3, 3, 3, 13, 29] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p3, p6, trivial⟩ (by decide +kernel)
private lemma p174 : Nat.Prime 239 :=
  cert _ 7 8 [2, 7, 17] ⟨Nat.prime_two, p5, p20, trivial⟩ (by decide +kernel)
private lemma p175 : Nat.Prime 479 :=
  cert _ 13 9 [2, 239] ⟨Nat.prime_two, p174, trivial⟩ (by decide +kernel)
private lemma p176 : Nat.Prime 3833 :=
  cert _ 3 12 [2, 2, 2, 479] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p175, trivial⟩ (by decide +kernel)
private lemma p177 : Nat.Prime 1451 :=
  cert _ 2 11 [2, 5, 5, 29] ⟨Nat.prime_two, p2, p2, p6, trivial⟩ (by decide +kernel)
private lemma p178 : Nat.Prime 6097103 :=
  cert _ 5 23 [2, 11, 191, 1451] ⟨Nat.prime_two, p16, p101, p177, trivial⟩ (by decide +kernel)
private lemma p179 : Nat.Prime 11353 :=
  cert _ 7 14 [2, 2, 2, 3, 11, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p16, p59, trivial⟩ (by decide +kernel)
private lemma p180 : Nat.Prime 10141 :=
  cert _ 2 14 [2, 2, 3, 5, 13, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p3, p3, trivial⟩ (by decide +kernel)
private lemma p181 : Nat.Prime 659 :=
  cert _ 2 10 [2, 7, 47] ⟨Nat.prime_two, p5, p146, trivial⟩ (by decide +kernel)
private lemma p182 : Nat.Prime 1319 :=
  cert _ 13 11 [2, 659] ⟨Nat.prime_two, p181, trivial⟩ (by decide +kernel)
private lemma p183 : Nat.Prime 896921 :=
  cert _ 6 20 [2, 2, 2, 5, 17, 1319] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p20, p182, trivial⟩ (by decide +kernel)
private lemma p184 : Nat.Prime 5621127682099 :=
  cert _ 10 43 [2, 3, 103, 10141, 896921] ⟨Nat.prime_two, Nat.prime_three, p34, p180, p183, trivial⟩ (by decide +kernel)
private lemma p185 : Nat.Prime 3233462659343510474597 :=
  cert _ 2 72 [2, 2, 53, 239, 11353, 5621127682099] ⟨Nat.prime_two, Nat.prime_two, p4, p174, p179, p184, trivial⟩ (by decide +kernel)
private lemma p186 : Nat.Prime 1000000000000004007110000000000000000051 :=
  cert _ 2 130 [2, 5, 5, 13, 20359, 3833, 6097103, 3233462659343510474597] ⟨Nat.prime_two, p2, p2, p3, p173, p176, p178, p185, trivial⟩ (by decide +kernel)

private theorem d20 : step 20 :=
  atDegree 20 10000000000000000051 10000000000000040071 [2, 11, 2, 13, 2, 3, 2, 191, 2, 19, 2, 3, 2, 31, 2, 5, 2, 3, 2, 157, 2, 3163, 2, 3, 2, 5, 2, 37, 2, 3, 2, 433, 2, 44027, 2, 3, 2, 17, 2, 7, 2, 3, 2, 647, 2, 5, 2, 3, 2, 1172005397, 2]
    (by decide +kernel) p153 p160 p172 p186

private lemma p187 : Nat.Prime 421 :=
  cert _ 2 9 [2, 2, 3, 5, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p5, trivial⟩ (by decide +kernel)
private lemma p188 : Nat.Prime 32839 :=
  cert _ 6 16 [2, 3, 13, 421] ⟨Nat.prime_two, Nat.prime_three, p3, p187, trivial⟩ (by decide +kernel)
private lemma p189 : Nat.Prime 5741 :=
  cert _ 2 13 [2, 2, 5, 7, 41] ⟨Nat.prime_two, Nat.prime_two, p2, p5, p29, trivial⟩ (by decide +kernel)
private lemma p190 : Nat.Prime 419 :=
  cert _ 2 9 [2, 11, 19] ⟨Nat.prime_two, p16, p19, trivial⟩ (by decide +kernel)
private lemma p191 : Nat.Prime 19471 :=
  cert _ 11 15 [2, 3, 5, 11, 59] ⟨Nat.prime_two, Nat.prime_three, p2, p16, p21, trivial⟩ (by decide +kernel)
private lemma p192 : Nat.Prime 146850283 :=
  cert _ 2 28 [2, 3, 3, 419, 19471] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p190, p191, trivial⟩ (by decide +kernel)
private lemma p193 : Nat.Prime 507526619771207 :=
  cert _ 5 49 [2, 7, 43, 5741, 146850283] ⟨Nat.prime_two, p5, p59, p189, p192, trivial⟩ (by decide +kernel)
private lemma p194 : Nat.Prime 100000000000000000039 :=
  cert _ 3 67 [2, 3, 32839, 507526619771207] ⟨Nat.prime_two, Nat.prime_three, p188, p193, trivial⟩ (by decide +kernel)
private lemma p195 : Nat.Prime 223 :=
  cert _ 3 8 [2, 3, 37] ⟨Nat.prime_two, Nat.prime_three, p10, trivial⟩ (by decide +kernel)
private lemma p196 : Nat.Prime 11597 :=
  cert _ 3 14 [2, 2, 13, 223] ⟨Nat.prime_two, Nat.prime_two, p3, p195, trivial⟩ (by decide +kernel)
private lemma p197 : Nat.Prime 6883 :=
  cert _ 2 13 [2, 3, 31, 37] ⟨Nat.prime_two, Nat.prime_three, p28, p10, trivial⟩ (by decide +kernel)
private lemma p198 : Nat.Prime 151 :=
  cert _ 6 8 [2, 3, 5, 5] ⟨Nat.prime_two, Nat.prime_three, p2, p2, trivial⟩ (by decide +kernel)
private lemma p199 : Nat.Prime 1511 :=
  cert _ 11 11 [2, 5, 151] ⟨Nat.prime_two, p2, p198, trivial⟩ (by decide +kernel)
private lemma p200 : Nat.Prime 507697 :=
  cert _ 5 19 [2, 2, 2, 2, 3, 7, 1511] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p199, trivial⟩ (by decide +kernel)
private lemma p201 : Nat.Prime 14215517 :=
  cert _ 2 24 [2, 2, 7, 507697] ⟨Nat.prime_two, Nat.prime_two, p5, p200, trivial⟩ (by decide +kernel)
private lemma p202 : Nat.Prime 1388888888888890009 :=
  cert _ 19 61 [2, 2, 2, 3, 3, 17, 11597, 6883, 14215517] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, p196, p197, p201, trivial⟩ (by decide +kernel)
private lemma p203 : Nat.Prime 100000000000000080649 :=
  cert _ 17 67 [2, 2, 2, 3, 3, 1388888888888890009] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p202, trivial⟩ (by decide +kernel)
private lemma p204 : Nat.Prime 911 :=
  cert _ 17 10 [2, 5, 7, 13] ⟨Nat.prime_two, p2, p5, p3, trivial⟩ (by decide +kernel)
private lemma p205 : Nat.Prime 154871 :=
  cert _ 13 18 [2, 5, 17, 911] ⟨Nat.prime_two, p2, p20, p204, trivial⟩ (by decide +kernel)
private lemma p206 : Nat.Prime 257 :=
  cert _ 3 9 [2, 2, 2, 2, 2, 2, 2, 2] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, trivial⟩ (by decide +kernel)
private lemma p207 : Nat.Prime 3557 :=
  cert _ 2 12 [2, 2, 7, 127] ⟨Nat.prime_two, Nat.prime_two, p5, p36, trivial⟩ (by decide +kernel)
private lemma p208 : Nat.Prime 199193 :=
  cert _ 6 18 [2, 2, 2, 7, 3557] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, p207, trivial⟩ (by decide +kernel)
private lemma p209 : Nat.Prime 33713 :=
  cert _ 3 16 [2, 2, 2, 2, 7, 7, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, p5, p59, trivial⟩ (by decide +kernel)
private lemma p210 : Nat.Prime 809 :=
  cert _ 3 10 [2, 2, 2, 101] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p79, trivial⟩ (by decide +kernel)
private lemma p211 : Nat.Prime 1783 :=
  cert _ 10 11 [2, 3, 3, 3, 3, 11] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p16, trivial⟩ (by decide +kernel)
private lemma p212 : Nat.Prime 20194259 :=
  cert _ 6 25 [2, 7, 809, 1783] ⟨Nat.prime_two, p5, p210, p211, trivial⟩ (by decide +kernel)
private lemma p213 : Nat.Prime 88004680200906704951 :=
  cert _ 7 67 [2, 5, 5, 11, 13, 101, 179, 33713, 20194259] ⟨Nat.prime_two, p2, p2, p16, p3, p79, p117, p209, p212, trivial⟩ (by decide +kernel)
private lemma p214 : Nat.Prime 418198625812697935664105941689127 :=
  cert _ 23 109 [2, 3, 3, 3, 3, 3, 191, 257, 199193, 88004680200906704951] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p101, p206, p208, p213, trivial⟩ (by decide +kernel)
private lemma p215 : Nat.Prime 100000000000000000039100000000000000080649 :=
  cert _ 3 137 [2, 2, 2, 193, 154871, 418198625812697935664105941689127] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p66, p205, p214, trivial⟩ (by decide +kernel)
private lemma p216 : Nat.Prime 881 :=
  cert _ 3 10 [2, 2, 2, 2, 5, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p16, trivial⟩ (by decide +kernel)
private lemma p217 : Nat.Prime 54623 :=
  cert _ 5 16 [2, 31, 881] ⟨Nat.prime_two, p28, p216, trivial⟩ (by decide +kernel)
private lemma p218 : Nat.Prime 1966429 :=
  cert _ 2 21 [2, 2, 3, 3, 54623] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p217, trivial⟩ (by decide +kernel)
private lemma p219 : Nat.Prime 337 :=
  cert _ 10 9 [2, 2, 2, 2, 3, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p220 : Nat.Prime 379 :=
  cert _ 2 9 [2, 3, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p221 : Nat.Prime 787 :=
  cert _ 2 10 [2, 3, 131] ⟨Nat.prime_two, Nat.prime_three, p46, trivial⟩ (by decide +kernel)
private lemma p222 : Nat.Prime 7840404079 :=
  cert _ 7 33 [2, 3, 13, 337, 379, 787] ⟨Nat.prime_two, Nat.prime_three, p3, p219, p220, p221, trivial⟩ (by decide +kernel)
private lemma p223 : Nat.Prime 548828285531 :=
  cert _ 2 39 [2, 5, 7, 7840404079] ⟨Nat.prime_two, p2, p5, p222, trivial⟩ (by decide +kernel)
private lemma p224 : Nat.Prime 199 :=
  cert _ 3 8 [2, 3, 3, 11] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p16, trivial⟩ (by decide +kernel)
private lemma p225 : Nat.Prime 97 :=
  cert _ 5 7 [2, 2, 2, 2, 2, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p226 : Nat.Prime 3299 :=
  cert _ 2 12 [2, 17, 97] ⟨Nat.prime_two, p20, p225, trivial⟩ (by decide +kernel)
private lemma p227 : Nat.Prime 65981 :=
  cert _ 2 17 [2, 2, 5, 3299] ⟨Nat.prime_two, Nat.prime_two, p2, p226, trivial⟩ (by decide +kernel)
private lemma p228 : Nat.Prime 4523 :=
  cert _ 5 13 [2, 7, 17, 19] ⟨Nat.prime_two, p5, p20, p19, trivial⟩ (by decide +kernel)
private lemma p229 : Nat.Prime 1899661 :=
  cert _ 6 21 [2, 2, 3, 5, 7, 4523] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p5, p228, trivial⟩ (by decide +kernel)
private lemma p230 : Nat.Prime 1589389368871 :=
  cert _ 3 41 [2, 3, 5, 167, 167, 1899661] ⟨Nat.prime_two, Nat.prime_three, p2, p148, p148, p229, trivial⟩ (by decide +kernel)
private lemma p231 : Nat.Prime 46329247686796588302781 :=
  cert _ 7 76 [2, 2, 3, 5, 37, 199, 65981, 1589389368871] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p10, p224, p227, p230, trivial⟩ (by decide +kernel)
private lemma p232 : Nat.Prime 100000000000000080649100000000000000000039 :=
  cert _ 7 137 [2, 1966429, 548828285531, 46329247686796588302781] ⟨Nat.prime_two, p218, p223, p231, trivial⟩ (by decide +kernel)

private theorem d21 : step 21 :=
  atDegree 21 100000000000000000039 100000000000000080649 [2, 73, 2, 373, 2, 3, 2, 67, 2, 557, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 6547, 2, 3, 2, 109, 2, 7, 2, 3, 2, 31, 2]
    (by decide +kernel) p194 p203 p215 p232

private lemma p233 : Nat.Prime 409 :=
  cert _ 21 9 [2, 2, 2, 3, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p20, trivial⟩ (by decide +kernel)
private lemma p234 : Nat.Prime 180779 :=
  cert _ 6 18 [2, 13, 17, 409] ⟨Nat.prime_two, p3, p20, p233, trivial⟩ (by decide +kernel)
private lemma p235 : Nat.Prime 2530907 :=
  cert _ 2 22 [2, 7, 180779] ⟨Nat.prime_two, p5, p234, trivial⟩ (by decide +kernel)
private lemma p236 : Nat.Prime 3592649 :=
  cert _ 3 22 [2, 2, 2, 239, 1879] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p174, p9, trivial⟩ (by decide +kernel)
private lemma p237 : Nat.Prime 2243 :=
  cert _ 2 12 [2, 19, 59] ⟨Nat.prime_two, p19, p21, trivial⟩ (by decide +kernel)
private lemma p238 : Nat.Prime 3054967 :=
  cert _ 3 22 [2, 3, 227, 2243] ⟨Nat.prime_two, Nat.prime_three, p67, p237, trivial⟩ (by decide +kernel)
private lemma p239 : Nat.Prime 1000000000000000000117 :=
  cert _ 2 70 [2, 2, 3, 3, 2530907, 3592649, 3054967] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p235, p236, p238, trivial⟩ (by decide +kernel)
private lemma p240 : Nat.Prime 449 :=
  cert _ 3 9 [2, 2, 2, 2, 2, 2, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, trivial⟩ (by decide +kernel)
private lemma p241 : Nat.Prime 627709 :=
  cert _ 2 20 [2, 2, 3, 17, 17, 181] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p20, p20, p49, trivial⟩ (by decide +kernel)
private lemma p242 : Nat.Prime 619 :=
  cert _ 2 10 [2, 3, 103] ⟨Nat.prime_two, Nat.prime_three, p34, trivial⟩ (by decide +kernel)
private lemma p243 : Nat.Prime 69767491 :=
  cert _ 3 27 [2, 3, 5, 13, 17, 17, 619] ⟨Nat.prime_two, Nat.prime_three, p2, p3, p20, p20, p242, trivial⟩ (by decide +kernel)
private lemma p244 : Nat.Prime 1000000000000000038937 :=
  cert _ 10 70 [2, 2, 2, 3, 13, 163, 449, 627709, 69767491] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, p42, p240, p241, p243, trivial⟩ (by decide +kernel)
private lemma p245 : Nat.Prime 1049 :=
  cert _ 3 11 [2, 2, 2, 131] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p46, trivial⟩ (by decide +kernel)
private lemma p246 : Nat.Prime 22621 :=
  cert _ 2 15 [2, 2, 3, 5, 13, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p3, p6, trivial⟩ (by decide +kernel)
private lemma p247 : Nat.Prime 236202736267 :=
  cert _ 2 38 [2, 3, 3, 7, 79, 1049, 22621] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p44, p245, p246, trivial⟩ (by decide +kernel)
private lemma p248 : Nat.Prime 2069 :=
  cert _ 2 12 [2, 2, 11, 47] ⟨Nat.prime_two, Nat.prime_two, p16, p146, trivial⟩ (by decide +kernel)
private lemma p249 : Nat.Prime 4139 :=
  cert _ 2 13 [2, 2069] ⟨Nat.prime_two, p248, trivial⟩ (by decide +kernel)
private lemma p250 : Nat.Prime 33113 :=
  cert _ 3 16 [2, 2, 2, 4139] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p249, trivial⟩ (by decide +kernel)
private lemma p251 : Nat.Prime 35166007 :=
  cert _ 5 26 [2, 3, 3, 59, 33113] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p21, p250, trivial⟩ (by decide +kernel)
private lemma p252 : Nat.Prime 1103 :=
  cert _ 5 11 [2, 19, 29] ⟨Nat.prime_two, p19, p6, trivial⟩ (by decide +kernel)
private lemma p253 : Nat.Prime 16763 :=
  cert _ 2 15 [2, 17, 17, 29] ⟨Nat.prime_two, p20, p20, p6, trivial⟩ (by decide +kernel)
private lemma p254 : Nat.Prime 397 :=
  cert _ 5 9 [2, 2, 3, 3, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p16, trivial⟩ (by decide +kernel)
private lemma p255 : Nat.Prime 14293 :=
  cert _ 6 14 [2, 2, 3, 3, 397] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p254, trivial⟩ (by decide +kernel)
private lemma p256 : Nat.Prime 83099503 :=
  cert _ 6 27 [2, 3, 3, 17, 19, 14293] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, p19, p255, trivial⟩ (by decide +kernel)
private lemma p257 : Nat.Prime 11024178010996147 :=
  cert _ 2 54 [2, 3, 1319, 16763, 83099503] ⟨Nat.prime_two, Nat.prime_three, p182, p253, p256, trivial⟩ (by decide +kernel)
private lemma p258 : Nat.Prime 308676984307892117 :=
  cert _ 2 59 [2, 2, 7, 11024178010996147] ⟨Nat.prime_two, Nat.prime_two, p5, p257, trivial⟩ (by decide +kernel)
private lemma p259 : Nat.Prime 150488055451689412232543 :=
  cert _ 5 77 [2, 13, 17, 1103, 308676984307892117] ⟨Nat.prime_two, p3, p20, p252, p258, trivial⟩ (by decide +kernel)
private lemma p260 : Nat.Prime 10000000000000000001171000000000000000038937 :=
  cert _ 3 143 [2, 2, 2, 236202736267, 35166007, 150488055451689412232543] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p247, p251, p259, trivial⟩ (by decide +kernel)
private lemma p261 : Nat.Prime 727 :=
  cert _ 5 10 [2, 3, 11, 11] ⟨Nat.prime_two, Nat.prime_three, p16, p16, trivial⟩ (by decide +kernel)
private lemma p262 : Nat.Prime 263 :=
  cert _ 5 9 [2, 131] ⟨Nat.prime_two, p46, trivial⟩ (by decide +kernel)
private lemma p263 : Nat.Prime 13241 :=
  cert _ 3 14 [2, 2, 2, 5, 331] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p60, trivial⟩ (by decide +kernel)
private lemma p264 : Nat.Prime 4475459 :=
  cert _ 2 23 [2, 13, 13, 13241] ⟨Nat.prime_two, p3, p3, p263, trivial⟩ (by decide +kernel)
private lemma p265 : Nat.Prime 523 :=
  cert _ 2 10 [2, 3, 3, 29] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p6, trivial⟩ (by decide +kernel)
private lemma p266 : Nat.Prime 1231 :=
  cert _ 3 11 [2, 3, 5, 41] ⟨Nat.prime_two, Nat.prime_three, p2, p29, trivial⟩ (by decide +kernel)
private lemma p267 : Nat.Prime 104551 :=
  cert _ 3 17 [2, 3, 5, 5, 17, 41] ⟨Nat.prime_two, Nat.prime_three, p2, p2, p20, p29, trivial⟩ (by decide +kernel)
private lemma p268 : Nat.Prime 6900367 :=
  cert _ 3 23 [2, 3, 11, 104551] ⟨Nat.prime_two, Nat.prime_three, p16, p267, trivial⟩ (by decide +kernel)
private lemma p269 : Nat.Prime 3911 :=
  cert _ 13 12 [2, 5, 17, 23] ⟨Nat.prime_two, p2, p20, p17, trivial⟩ (by decide +kernel)
private lemma p270 : Nat.Prime 1955501 :=
  cert _ 10 21 [2, 2, 5, 5, 5, 3911] ⟨Nat.prime_two, Nat.prime_two, p2, p2, p2, p269, trivial⟩ (by decide +kernel)
private lemma p271 : Nat.Prime 35199019 :=
  cert _ 2 26 [2, 3, 3, 1955501] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p270, trivial⟩ (by decide +kernel)
private lemma p272 : Nat.Prime 4223882281 :=
  cert _ 7 32 [2, 2, 2, 3, 5, 35199019] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p271, trivial⟩ (by decide +kernel)
private lemma p273 : Nat.Prime 1351064969625093006618073 :=
  cert _ 7 81 [2, 2, 2, 3, 3, 523, 1231, 6900367, 4223882281] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p265, p266, p268, p272, trivial⟩ (by decide +kernel)
private lemma p274 : Nat.Prime 128188680611339001392885384654748401 :=
  cert _ 3 117 [2, 2, 2, 2, 5, 5, 53, 4475459, 1351064969625093006618073] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, p4, p264, p273, trivial⟩ (by decide +kernel)
private lemma p275 : Nat.Prime 3438789546079780051365543328748280605227 :=
  cert _ 2 132 [2, 3, 17, 263, 128188680611339001392885384654748401] ⟨Nat.prime_two, Nat.prime_three, p20, p262, p274, trivial⟩ (by decide +kernel)
private lemma p276 : Nat.Prime 10000000000000000389371000000000000000000117 :=
  cert _ 2 143 [2, 2, 727, 3438789546079780051365543328748280605227] ⟨Nat.prime_two, Nat.prime_two, p261, p275, trivial⟩ (by decide +kernel)

private theorem d22 : step 22 :=
  atDegree 22 1000000000000000000117 1000000000000000038937 [2, 7, 2, 67, 2, 3, 2, 19, 2, 89, 2, 3, 2, 977, 2, 5, 2, 3, 2, 1187, 2, 277, 2, 3, 2, 5, 2, 13, 2, 3, 2, 41, 2, 39761, 2, 3, 2, 4451, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 69189487, 2, 49991, 2, 3, 2, 5, 2, 7, 2, 3, 2, 16649, 2, 59, 2, 3, 2, 11, 2, 251, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2, 4099, 2, 3, 2, 5, 2, 149, 2, 3, 2, 31, 2, 257, 2, 3, 2, 1511, 2, 7, 2, 3, 2, 77489, 2, 5, 2, 3, 2, 107, 2, 11, 2, 3, 2, 5, 2]
    (by decide +kernel) p239 p244 p260 p276

private lemma p277 : Nat.Prime 11161 :=
  cert _ 7 14 [2, 2, 2, 3, 3, 5, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p28, trivial⟩ (by decide +kernel)
private lemma p278 : Nat.Prime 1093 :=
  cert _ 5 11 [2, 2, 3, 7, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p3, trivial⟩ (by decide +kernel)
private lemma p279 : Nat.Prime 4373 :=
  cert _ 2 13 [2, 2, 1093] ⟨Nat.prime_two, Nat.prime_two, p278, trivial⟩ (by decide +kernel)
private lemma p280 : Nat.Prime 8747 :=
  cert _ 2 14 [2, 4373] ⟨Nat.prime_two, p279, trivial⟩ (by decide +kernel)
private lemma p281 : Nat.Prime 647 :=
  cert _ 5 10 [2, 17, 19] ⟨Nat.prime_two, p20, p19, trivial⟩ (by decide +kernel)
private lemma p282 : Nat.Prime 58231 :=
  cert _ 6 16 [2, 3, 3, 5, 647] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p281, trivial⟩ (by decide +kernel)
private lemma p283 : Nat.Prime 83686681651 :=
  cert _ 3 37 [2, 3, 5, 5, 11, 13, 67, 58231] ⟨Nat.prime_two, Nat.prime_three, p2, p2, p16, p3, p77, p282, trivial⟩ (by decide +kernel)
private lemma p284 : Nat.Prime 10000000000000000000009 :=
  cert _ 7 74 [2, 2, 2, 3, 3, 17, 11161, 8747, 83686681651] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, p277, p280, p283, trivial⟩ (by decide +kernel)
private lemma p285 : Nat.Prime 1009 :=
  cert _ 11 10 [2, 2, 2, 2, 3, 3, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, trivial⟩ (by decide +kernel)
private lemma p286 : Nat.Prime 42379 :=
  cert _ 2 16 [2, 3, 7, 1009] ⟨Nat.prime_two, Nat.prime_three, p5, p285, trivial⟩ (by decide +kernel)
private lemma p287 : Nat.Prime 14893630583987 :=
  cert _ 2 44 [2, 7, 11, 11, 19, 61, 179, 42379] ⟨Nat.prime_two, p5, p16, p16, p19, p56, p117, p286, trivial⟩ (by decide +kernel)
private lemma p288 : Nat.Prime 157574611578582461 :=
  cert _ 3 58 [2, 2, 5, 23, 23, 14893630583987] ⟨Nat.prime_two, Nat.prime_two, p2, p17, p17, p287, trivial⟩ (by decide +kernel)
private lemma p289 : Nat.Prime 10000000000000000139983 :=
  cert _ 3 74 [2, 3, 7, 1511, 157574611578582461] ⟨Nat.prime_two, Nat.prime_three, p5, p199, p288, trivial⟩ (by decide +kernel)
private lemma p290 : Nat.Prime 137 :=
  cert _ 3 8 [2, 2, 2, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p20, trivial⟩ (by decide +kernel)
private lemma p291 : Nat.Prime 1453 :=
  cert _ 2 11 [2, 2, 3, 11, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p16, p16, trivial⟩ (by decide +kernel)
private lemma p292 : Nat.Prime 107492941 :=
  cert _ 6 27 [2, 2, 3, 3, 3, 5, 137, 1453] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p290, p291, trivial⟩ (by decide +kernel)
private lemma p293 : Nat.Prime 233 :=
  cert _ 3 8 [2, 2, 2, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p6, trivial⟩ (by decide +kernel)
private lemma p294 : Nat.Prime 129548467 :=
  cert _ 3 27 [2, 3, 3, 17, 23, 79, 233] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, p17, p44, p293, trivial⟩ (by decide +kernel)
private lemma p295 : Nat.Prime 8550198823 :=
  cert _ 5 33 [2, 3, 11, 129548467] ⟨Nat.prime_two, Nat.prime_three, p16, p294, trivial⟩ (by decide +kernel)
private lemma p296 : Nat.Prime 2273 :=
  cert _ 3 12 [2, 2, 2, 2, 2, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p165, trivial⟩ (by decide +kernel)
private lemma p297 : Nat.Prime 4547 :=
  cert _ 2 13 [2, 2273] ⟨Nat.prime_two, p296, trivial⟩ (by decide +kernel)
private lemma p298 : Nat.Prime 147457 :=
  cert _ 10 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p299 : Nat.Prime 161923711357 :=
  cert _ 2 38 [2, 2, 3, 3, 11, 47, 59, 147457] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p16, p146, p21, p298, trivial⟩ (by decide +kernel)
private lemma p300 : Nat.Prime 1085860408360043 :=
  cert _ 2 50 [2, 7, 479, 161923711357] ⟨Nat.prime_two, p5, p175, p299, trivial⟩ (by decide +kernel)
private lemma p301 : Nat.Prime 177746661965272158757 :=
  cert _ 2 68 [2, 2, 3, 3, 4547, 1085860408360043] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p297, p300, trivial⟩ (by decide +kernel)
private lemma p302 : Nat.Prime 1000000000000000000000910000000000000000139983 :=
  cert _ 5 150 [2, 97, 139, 227, 107492941, 8550198823, 177746661965272158757] ⟨Nat.prime_two, p225, p139, p67, p292, p295, p301, trivial⟩ (by decide +kernel)
private lemma p303 : Nat.Prime 23909 :=
  cert _ 2 15 [2, 2, 43, 139] ⟨Nat.prime_two, Nat.prime_two, p59, p139, trivial⟩ (by decide +kernel)
private lemma p304 : Nat.Prime 1201 :=
  cert _ 11 11 [2, 2, 2, 2, 3, 5, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p2, trivial⟩ (by decide +kernel)
private lemma p305 : Nat.Prime 7207 :=
  cert _ 3 13 [2, 3, 1201] ⟨Nat.prime_two, Nat.prime_three, p304, trivial⟩ (by decide +kernel)
private lemma p306 : Nat.Prime 648631 :=
  cert _ 6 20 [2, 3, 3, 5, 7207] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p305, trivial⟩ (by decide +kernel)
private lemma p307 : Nat.Prime 12497 :=
  cert _ 3 14 [2, 2, 2, 2, 11, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p16, p165, trivial⟩ (by decide +kernel)
private lemma p308 : Nat.Prime 271 :=
  cert _ 6 9 [2, 3, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p309 : Nat.Prime 5118107 :=
  cert _ 2 23 [2, 7, 19, 71, 271] ⟨Nat.prime_two, p5, p19, p165, p308, trivial⟩ (by decide +kernel)
private lemma p310 : Nat.Prime 4988956687963 :=
  cert _ 2 43 [2, 3, 13, 12497, 5118107] ⟨Nat.prime_two, Nat.prime_three, p3, p307, p309, trivial⟩ (by decide +kernel)
private lemma p311 : Nat.Prime 1669 :=
  cert _ 2 11 [2, 2, 3, 139] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p139, trivial⟩ (by decide +kernel)
private lemma p312 : Nat.Prime 813697 :=
  cert _ 5 20 [2, 2, 2, 2, 2, 2, 2, 3, 13, 163] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p3, p42, trivial⟩ (by decide +kernel)
private lemma p313 : Nat.Prime 562236961303 :=
  cert _ 5 40 [2, 3, 3, 23, 1669, 813697] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p17, p311, p312, trivial⟩ (by decide +kernel)
private lemma p314 : Nat.Prime 2387045307780504098011100579495009 :=
  cert _ 3 111 [2, 2, 2, 2, 2, 41, 648631, 4988956687963, 562236961303] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p29, p306, p310, p313, trivial⟩ (by decide +kernel)
private lemma p315 : Nat.Prime 1000000000000000013998310000000000000000000009 :=
  cert _ 3 150 [2, 2, 2, 11, 11, 23, 787, 23909, 2387045307780504098011100579495009] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p16, p16, p17, p221, p303, p314, trivial⟩ (by decide +kernel)

private theorem d23 : step 23 :=
  atDegree 23 10000000000000000000009 10000000000000000139983 [2, 89, 2, 7, 2, 3, 2, 947, 2]
    (by decide +kernel) p284 p289 p302 p315

private lemma p316 : Nat.Prime 173 :=
  cert _ 2 8 [2, 2, 43] ⟨Nat.prime_two, Nat.prime_two, p59, trivial⟩ (by decide +kernel)
private lemma p317 : Nat.Prime 2503 :=
  cert _ 3 12 [2, 3, 3, 139] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p139, trivial⟩ (by decide +kernel)
private lemma p318 : Nat.Prime 175211 :=
  cert _ 7 18 [2, 5, 7, 2503] ⟨Nat.prime_two, p2, p5, p317, trivial⟩ (by decide +kernel)
private lemma p319 : Nat.Prime 1171 :=
  cert _ 2 11 [2, 3, 3, 5, 13] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p3, trivial⟩ (by decide +kernel)
private lemma p320 : Nat.Prime 14741 :=
  cert _ 2 14 [2, 2, 5, 11, 67] ⟨Nat.prime_two, Nat.prime_two, p2, p16, p77, trivial⟩ (by decide +kernel)
private lemma p321 : Nat.Prime 29483 :=
  cert _ 2 15 [2, 14741] ⟨Nat.prime_two, p320, trivial⟩ (by decide +kernel)
private lemma p322 : Nat.Prime 90109187731 :=
  cert _ 22 37 [2, 3, 3, 5, 29, 1171, 29483] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p6, p319, p321, trivial⟩ (by decide +kernel)
private lemma p323 : Nat.Prime 100000000000000000000117 :=
  cert _ 2 77 [2, 2, 3, 3, 3, 3, 113, 173, 175211, 90109187731] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p32, p316, p318, p322, trivial⟩ (by decide +kernel)
private lemma p324 : Nat.Prime 761 :=
  cert _ 6 10 [2, 2, 2, 5, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p19, trivial⟩ (by decide +kernel)
private lemma p325 : Nat.Prime 4567 :=
  cert _ 3 13 [2, 3, 761] ⟨Nat.prime_two, Nat.prime_three, p324, trivial⟩ (by decide +kernel)
private lemma p326 : Nat.Prime 192833 :=
  cert _ 3 18 [2, 2, 2, 2, 2, 2, 23, 131] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p17, p46, trivial⟩ (by decide +kernel)
private lemma p327 : Nat.Prime 5784991 :=
  cert _ 3 23 [2, 3, 5, 192833] ⟨Nat.prime_two, Nat.prime_three, p2, p326, trivial⟩ (by decide +kernel)
private lemma p328 : Nat.Prime 293863 :=
  cert _ 3 19 [2, 3, 17, 43, 67] ⟨Nat.prime_two, Nat.prime_three, p20, p59, p77, trivial⟩ (by decide +kernel)
private lemma p329 : Nat.Prime 3049 :=
  cert _ 11 12 [2, 2, 2, 3, 127] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p36, trivial⟩ (by decide +kernel)
private lemma p330 : Nat.Prime 12197 :=
  cert _ 2 14 [2, 2, 3049] ⟨Nat.prime_two, Nat.prime_two, p329, trivial⟩ (by decide +kernel)
private lemma p331 : Nat.Prime 97577 :=
  cert _ 3 17 [2, 2, 2, 12197] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p330, trivial⟩ (by decide +kernel)
private lemma p332 : Nat.Prime 57348539903 :=
  cert _ 5 36 [2, 293863, 97577] ⟨Nat.prime_two, p328, p331, trivial⟩ (by decide +kernel)
private lemma p333 : Nat.Prime 100000000000000000031407 :=
  cert _ 6 77 [2, 3, 11, 4567, 5784991, 57348539903] ⟨Nat.prime_two, Nat.prime_three, p16, p325, p327, p332, trivial⟩ (by decide +kernel)
private lemma p334 : Nat.Prime 117583699 :=
  cert _ 10 27 [2, 3, 167, 239, 491] ⟨Nat.prime_two, Nat.prime_three, p148, p174, p162, trivial⟩ (by decide +kernel)
private lemma p335 : Nat.Prime 3997845767 :=
  cert _ 5 32 [2, 17, 117583699] ⟨Nat.prime_two, p20, p334, trivial⟩ (by decide +kernel)
private lemma p336 : Nat.Prime 655646705789 :=
  cert _ 2 40 [2, 2, 41, 3997845767] ⟨Nat.prime_two, Nat.prime_two, p29, p335, trivial⟩ (by decide +kernel)
private lemma p337 : Nat.Prime 51140443051543 :=
  cert _ 3 46 [2, 3, 13, 655646705789] ⟨Nat.prime_two, Nat.prime_three, p3, p336, trivial⟩ (by decide +kernel)
private lemma p338 : Nat.Prime 3581 :=
  cert _ 2 12 [2, 2, 5, 179] ⟨Nat.prime_two, Nat.prime_two, p2, p117, trivial⟩ (by decide +kernel)
private lemma p339 : Nat.Prime 1471 :=
  cert _ 6 11 [2, 3, 5, 7, 7] ⟨Nat.prime_two, Nat.prime_three, p2, p5, p5, trivial⟩ (by decide +kernel)
private lemma p340 : Nat.Prime 120623 :=
  cert _ 5 17 [2, 41, 1471] ⟨Nat.prime_two, p29, p339, trivial⟩ (by decide +kernel)
private lemma p341 : Nat.Prime 269 :=
  cert _ 2 9 [2, 2, 67] ⟨Nat.prime_two, Nat.prime_two, p77, trivial⟩ (by decide +kernel)
private lemma p342 : Nat.Prime 3559 :=
  cert _ 3 12 [2, 3, 593] ⟨Nat.prime_two, Nat.prime_three, p137, trivial⟩ (by decide +kernel)
private lemma p343 : Nat.Prime 2427239 :=
  cert _ 11 22 [2, 11, 31, 3559] ⟨Nat.prime_two, p16, p28, p342, trivial⟩ (by decide +kernel)
private lemma p344 : Nat.Prime 3613 :=
  cert _ 2 12 [2, 2, 3, 7, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p59, trivial⟩ (by decide +kernel)
private lemma p345 : Nat.Prime 2623039 :=
  cert _ 3 22 [2, 3, 11, 11, 3613] ⟨Nat.prime_two, Nat.prime_three, p16, p16, p344, trivial⟩ (by decide +kernel)
private lemma p346 : Nat.Prime 58230227447549867 :=
  cert _ 5 56 [2, 17, 269, 2427239, 2623039] ⟨Nat.prime_two, p20, p341, p343, p345, trivial⟩ (by decide +kernel)
private lemma p347 : Nat.Prime 977699781552663127292222213053121 :=
  cert _ 6 110 [2, 2, 2, 2, 2, 2, 5, 7, 7, 37, 67, 3581, 120623, 58230227447549867] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p5, p5, p10, p77, p338, p340, p346, trivial⟩ (by decide +kernel)
private lemma p348 : Nat.Prime 100000000000000000000117100000000000000000031407 :=
  cert _ 5 157 [2, 51140443051543, 977699781552663127292222213053121] ⟨Nat.prime_two, p337, p347, trivial⟩ (by decide +kernel)
private lemma p349 : Nat.Prime 1913 :=
  cert _ 3 11 [2, 2, 2, 239] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p174, trivial⟩ (by decide +kernel)
private lemma p350 : Nat.Prime 2333 :=
  cert _ 2 12 [2, 2, 11, 53] ⟨Nat.prime_two, Nat.prime_two, p16, p4, trivial⟩ (by decide +kernel)
private lemma p351 : Nat.Prime 1693 :=
  cert _ 2 11 [2, 2, 3, 3, 47] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p146, trivial⟩ (by decide +kernel)
private lemma p352 : Nat.Prime 2007899 :=
  cert _ 2 21 [2, 593, 1693] ⟨Nat.prime_two, p137, p351, trivial⟩ (by decide +kernel)
private lemma p353 : Nat.Prime 19531 :=
  cert _ 13 15 [2, 3, 3, 5, 7, 31] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p5, p28, trivial⟩ (by decide +kernel)
private lemma p354 : Nat.Prime 3710891 :=
  cert _ 2 22 [2, 5, 19, 19531] ⟨Nat.prime_two, p2, p19, p353, trivial⟩ (by decide +kernel)
private lemma p355 : Nat.Prime 185544551 :=
  cert _ 11 28 [2, 5, 5, 3710891] ⟨Nat.prime_two, p2, p2, p354, trivial⟩ (by decide +kernel)
private lemma p356 : Nat.Prime 44017 :=
  cert _ 11 16 [2, 2, 2, 2, 3, 7, 131] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p46, trivial⟩ (by decide +kernel)
private lemma p357 : Nat.Prime 26586269 :=
  cert _ 2 25 [2, 2, 151, 44017] ⟨Nat.prime_two, Nat.prime_two, p198, p356, trivial⟩ (by decide +kernel)
private lemma p358 : Nat.Prime 62213 :=
  cert _ 2 16 [2, 2, 103, 151] ⟨Nat.prime_two, Nat.prime_two, p34, p198, trivial⟩ (by decide +kernel)
private lemma p359 : Nat.Prime 3857207 :=
  cert _ 5 22 [2, 31, 62213] ⟨Nat.prime_two, p28, p358, trivial⟩ (by decide +kernel)
private lemma p360 : Nat.Prime 2719 :=
  cert _ 3 12 [2, 3, 3, 151] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p198, trivial⟩ (by decide +kernel)
private lemma p361 : Nat.Prime 19709 :=
  cert _ 2 15 [2, 2, 13, 379] ⟨Nat.prime_two, Nat.prime_two, p3, p220, trivial⟩ (by decide +kernel)
private lemma p362 : Nat.Prime 643065253 :=
  cert _ 2 30 [2, 2, 3, 2719, 19709] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p360, p361, trivial⟩ (by decide +kernel)
private lemma p363 : Nat.Prime 7716783037 :=
  cert _ 5 33 [2, 2, 3, 643065253] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p362, trivial⟩ (by decide +kernel)
private lemma p364 : Nat.Prime 100000000000000000031407100000000000000000000117 :=
  cert _ 2 157 [2, 2, 19, 1913, 2333, 2007899, 185544551, 26586269, 3857207, 7716783037] ⟨Nat.prime_two, Nat.prime_two, p19, p349, p350, p352, p355, p357, p359, p363, trivial⟩ (by decide +kernel)

private theorem d24 : step 24 :=
  atDegree 24 100000000000000000000117 100000000000000000031407 [2, 11, 2, 113, 2, 3, 2, 80683, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 163, 2, 313, 2, 3, 2, 5, 2, 11131605143, 2, 3, 2, 223, 2, 7057, 2, 3, 2, 7, 2, 317, 2, 3, 2, 950647, 2, 5, 2, 3, 2, 2131, 2, 7, 2, 3, 2, 5, 2, 2233305397, 2, 3, 2, 13, 2, 17, 2, 3, 2, 11, 2, 397849, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 983, 2, 3, 2, 5, 2, 13, 2, 3, 2, 53, 2, 7, 2, 3, 2, 17, 2, 67, 2, 3, 2, 83, 2, 5, 2, 3, 2, 337, 2, 11, 2, 3, 2, 5, 2]
    (by decide +kernel) p323 p333 p348 p364

private lemma p365 : Nat.Prime 1543 :=
  cert _ 5 11 [2, 3, 257] ⟨Nat.prime_two, Nat.prime_three, p206, trivial⟩ (by decide +kernel)
private lemma p366 : Nat.Prime 5801 :=
  cert _ 3 13 [2, 2, 2, 5, 5, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, p6, trivial⟩ (by decide +kernel)
private lemma p367 : Nat.Prime 1543067 :=
  cert _ 2 21 [2, 7, 19, 5801] ⟨Nat.prime_two, p5, p19, p366, trivial⟩ (by decide +kernel)
private lemma p368 : Nat.Prime 4219 :=
  cert _ 2 13 [2, 3, 19, 37] ⟨Nat.prime_two, Nat.prime_three, p19, p10, trivial⟩ (by decide +kernel)
private lemma p369 : Nat.Prime 1240387 :=
  cert _ 2 21 [2, 3, 7, 7, 4219] ⟨Nat.prime_two, Nat.prime_three, p5, p5, p368, trivial⟩ (by decide +kernel)
private lemma p370 : Nat.Prime 1724137931 :=
  cert _ 2 31 [2, 5, 139, 1240387] ⟨Nat.prime_two, p2, p139, p369, trivial⟩ (by decide +kernel)
private lemma p371 : Nat.Prime 2463054187192118226601 :=
  cert _ 17 72 [2, 2, 2, 3, 5, 5, 1543, 1543067, 1724137931] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p2, p365, p367, p370, trivial⟩ (by decide +kernel)
private lemma p372 : Nat.Prime 1000000000000000000000007 :=
  cert _ 5 80 [2, 7, 29, 2463054187192118226601] ⟨Nat.prime_two, p5, p6, p371, trivial⟩ (by decide +kernel)
private lemma p373 : Nat.Prime 1627 :=
  cert _ 3 11 [2, 3, 271] ⟨Nat.prime_two, Nat.prime_three, p308, trivial⟩ (by decide +kernel)
private lemma p374 : Nat.Prime 416513 :=
  cert _ 3 19 [2, 2, 2, 2, 2, 2, 2, 2, 1627] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p373, trivial⟩ (by decide +kernel)
private lemma p375 : Nat.Prime 443 :=
  cert _ 2 9 [2, 13, 17] ⟨Nat.prime_two, p3, p20, trivial⟩ (by decide +kernel)
private lemma p376 : Nat.Prime 307 :=
  cert _ 5 9 [2, 3, 3, 17] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, trivial⟩ (by decide +kernel)
private lemma p377 : Nat.Prime 1229 :=
  cert _ 2 11 [2, 2, 307] ⟨Nat.prime_two, Nat.prime_two, p376, trivial⟩ (by decide +kernel)
private lemma p378 : Nat.Prime 2459 :=
  cert _ 2 12 [2, 1229] ⟨Nat.prime_two, p377, trivial⟩ (by decide +kernel)
private lemma p379 : Nat.Prime 4919 :=
  cert _ 13 13 [2, 2459] ⟨Nat.prime_two, p378, trivial⟩ (by decide +kernel)
private lemma p380 : Nat.Prime 134609 :=
  cert _ 3 18 [2, 2, 2, 2, 47, 179] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p146, p117, trivial⟩ (by decide +kernel)
private lemma p381 : Nat.Prime 1884527 :=
  cert _ 5 21 [2, 7, 134609] ⟨Nat.prime_two, p5, p380, trivial⟩ (by decide +kernel)
private lemma p382 : Nat.Prime 791501341 :=
  cert _ 6 30 [2, 2, 3, 5, 7, 1884527] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p5, p381, trivial⟩ (by decide +kernel)
private lemma p383 : Nat.Prime 300110680819086079 :=
  cert _ 6 59 [2, 3, 29, 443, 4919, 791501341] ⟨Nat.prime_two, Nat.prime_three, p6, p375, p379, p382, trivial⟩ (by decide +kernel)
private lemma p384 : Nat.Prime 1000000000000000000180217 :=
  cert _ 3 80 [2, 2, 2, 416513, 300110680819086079] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p374, p383, trivial⟩ (by decide +kernel)
private lemma p385 : Nat.Prime 11467 :=
  cert _ 5 14 [2, 3, 3, 7, 7, 13] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p5, p3, trivial⟩ (by decide +kernel)
private lemma p386 : Nat.Prime 2207 :=
  cert _ 5 12 [2, 1103] ⟨Nat.prime_two, p252, trivial⟩ (by decide +kernel)
private lemma p387 : Nat.Prime 569 :=
  cert _ 3 10 [2, 2, 2, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p165, trivial⟩ (by decide +kernel)
private lemma p388 : Nat.Prime 460891 :=
  cert _ 22 19 [2, 3, 3, 3, 3, 5, 569] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, p387, trivial⟩ (by decide +kernel)
private lemma p389 : Nat.Prime 5689 :=
  cert _ 11 13 [2, 2, 2, 3, 3, 79] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p44, trivial⟩ (by decide +kernel)
private lemma p390 : Nat.Prime 56891 :=
  cert _ 2 16 [2, 5, 5689] ⟨Nat.prime_two, p2, p389, trivial⟩ (by decide +kernel)
private lemma p391 : Nat.Prime 113783 :=
  cert _ 5 17 [2, 56891] ⟨Nat.prime_two, p390, trivial⟩ (by decide +kernel)
private lemma p392 : Nat.Prime 682699 :=
  cert _ 2 20 [2, 3, 113783] ⟨Nat.prime_two, Nat.prime_three, p391, trivial⟩ (by decide +kernel)
private lemma p393 : Nat.Prime 6826991 :=
  cert _ 17 23 [2, 5, 682699] ⟨Nat.prime_two, p2, p392, trivial⟩ (by decide +kernel)
private lemma p394 : Nat.Prime 121931 :=
  cert _ 2 17 [2, 5, 89, 137] ⟨Nat.prime_two, p2, p116, p290, trivial⟩ (by decide +kernel)
private lemma p395 : Nat.Prime 243863 :=
  cert _ 5 18 [2, 121931] ⟨Nat.prime_two, p394, trivial⟩ (by decide +kernel)
private lemma p396 : Nat.Prime 541863587 :=
  cert _ 2 30 [2, 11, 101, 243863] ⟨Nat.prime_two, p16, p79, p395, trivial⟩ (by decide +kernel)
private lemma p397 : Nat.Prime 281 :=
  cert _ 3 9 [2, 2, 2, 5, 7] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p5, trivial⟩ (by decide +kernel)
private lemma p398 : Nat.Prime 107 :=
  cert _ 2 7 [2, 53] ⟨Nat.prime_two, p4, trivial⟩ (by decide +kernel)
private lemma p399 : Nat.Prime 6421 :=
  cert _ 6 13 [2, 2, 3, 5, 107] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p398, trivial⟩ (by decide +kernel)
private lemma p400 : Nat.Prime 3223343 :=
  cert _ 5 22 [2, 251, 6421] ⟨Nat.prime_two, p132, p399, trivial⟩ (by decide +kernel)
private lemma p401 : Nat.Prime 27172781491 :=
  cert _ 7 35 [2, 3, 5, 281, 3223343] ⟨Nat.prime_two, Nat.prime_three, p2, p397, p400, trivial⟩ (by decide +kernel)
private lemma p402 : Nat.Prime 1809363809705067525478410847 :=
  cert _ 6 91 [2, 3, 3, 6826991, 541863587, 27172781491] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p393, p396, p401, trivial⟩ (by decide +kernel)
private lemma p403 : Nat.Prime 40508531793542466892458269811904627879391 :=
  cert _ 7 135 [2, 5, 31, 71, 2207, 460891, 1809363809705067525478410847] ⟨Nat.prime_two, p2, p28, p165, p386, p388, p402, trivial⟩ (by decide +kernel)
private lemma p404 : Nat.Prime 10000000000000000000000071000000000000000000180217 :=
  cert _ 5 163 [2, 2, 2, 3, 3, 13, 23, 11467, 40508531793542466892458269811904627879391] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, p17, p385, p403, trivial⟩ (by decide +kernel)
private lemma p405 : Nat.Prime 229 :=
  cert _ 6 8 [2, 2, 3, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p19, trivial⟩ (by decide +kernel)
private lemma p406 : Nat.Prime 721351 :=
  cert _ 11 20 [2, 3, 3, 5, 5, 7, 229] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p5, p405, trivial⟩ (by decide +kernel)
private lemma p407 : Nat.Prime 197 :=
  cert _ 2 8 [2, 2, 7, 7] ⟨Nat.prime_two, Nat.prime_two, p5, p5, trivial⟩ (by decide +kernel)
private lemma p408 : Nat.Prime 613 :=
  cert _ 2 10 [2, 2, 3, 3, 17] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, trivial⟩ (by decide +kernel)
private lemma p409 : Nat.Prime 293 :=
  cert _ 2 9 [2, 2, 73] ⟨Nat.prime_two, Nat.prime_two, p57, trivial⟩ (by decide +kernel)
private lemma p410 : Nat.Prime 3517 :=
  cert _ 2 12 [2, 2, 3, 293] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p409, trivial⟩ (by decide +kernel)
private lemma p411 : Nat.Prime 5407 :=
  cert _ 3 13 [2, 3, 17, 53] ⟨Nat.prime_two, Nat.prime_three, p20, p4, trivial⟩ (by decide +kernel)
private lemma p412 : Nat.Prime 314569 :=
  cert _ 7 19 [2, 2, 2, 3, 3, 17, 257] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p20, p206, trivial⟩ (by decide +kernel)
private lemma p413 : Nat.Prime 6803498333 :=
  cert _ 2 33 [2, 2, 5407, 314569] ⟨Nat.prime_two, Nat.prime_two, p411, p412, trivial⟩ (by decide +kernel)
private lemma p414 : Nat.Prime 117577 :=
  cert _ 5 17 [2, 2, 2, 3, 3, 23, 71] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p17, p165, trivial⟩ (by decide +kernel)
private lemma p415 : Nat.Prime 3619607 :=
  cert _ 10 22 [2, 17, 29, 3671] ⟨Nat.prime_two, p20, p6, p168, trivial⟩ (by decide +kernel)
private lemma p416 : Nat.Prime 851165064479 :=
  cert _ 7 40 [2, 117577, 3619607] ⟨Nat.prime_two, p414, p415, trivial⟩ (by decide +kernel)
private lemma p417 : Nat.Prime 1667779228019725635890017 :=
  cert _ 5 81 [2, 2, 2, 2, 2, 3, 3, 6803498333, 851165064479] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p413, p416, trivial⟩ (by decide +kernel)
private lemma p418 : Nat.Prime 118705854333531991860107849993 :=
  cert _ 5 97 [2, 2, 2, 7, 31, 41, 1667779228019725635890017] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, p28, p29, p417, trivial⟩ (by decide +kernel)
private lemma p419 : Nat.Prime 770159818944668484074571417613154576158717 :=
  cert _ 5 140 [2, 2, 3, 19, 67, 197, 613, 3517, 118705854333531991860107849993] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p19, p77, p407, p408, p410, p418, trivial⟩ (by decide +kernel)
private lemma p420 : Nat.Prime 10000000000000000001802171000000000000000000000007 :=
  cert _ 3 163 [2, 3, 3, 721351, 770159818944668484074571417613154576158717] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p406, p419, trivial⟩ (by decide +kernel)

private theorem d25 : step 25 :=
  atDegree 25 1000000000000000000000007 1000000000000000000180217 [2, 17, 2, 3529, 2, 3, 2]
    (by decide +kernel) p372 p384 p404 p420

private lemma p421 : Nat.Prime 4093 :=
  cert _ 2 12 [2, 2, 3, 11, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p16, p28, trivial⟩ (by decide +kernel)
private lemma p422 : Nat.Prime 21649 :=
  cert _ 14 15 [2, 2, 2, 2, 3, 11, 41] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p16, p29, trivial⟩ (by decide +kernel)
private lemma p423 : Nat.Prime 8779 :=
  cert _ 11 14 [2, 3, 7, 11, 19] ⟨Nat.prime_two, Nat.prime_three, p5, p16, p19, trivial⟩ (by decide +kernel)
private lemma p424 : Nat.Prime 513239 :=
  cert _ 11 19 [2, 11, 41, 569] ⟨Nat.prime_two, p16, p29, p387, trivial⟩ (by decide +kernel)
private lemma p425 : Nat.Prime 9881422924901185770751 :=
  cert _ 3 74 [2, 3, 3, 5, 5, 5, 11, 4093, 21649, 8779, 513239] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p2, p2, p16, p421, p422, p423, p424, trivial⟩ (by decide +kernel)
private lemma p426 : Nat.Prime 10000000000000000000000013 :=
  cert _ 2 84 [2, 2, 11, 23, 9881422924901185770751] ⟨Nat.prime_two, Nat.prime_two, p16, p17, p425, trivial⟩ (by decide +kernel)
private lemma p427 : Nat.Prime 10789 :=
  cert _ 2 14 [2, 2, 3, 29, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p6, p28, trivial⟩ (by decide +kernel)
private lemma p428 : Nat.Prime 564609949 :=
  cert _ 2 30 [2, 2, 3, 7, 7, 89, 10789] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p5, p116, p427, trivial⟩ (by decide +kernel)
private lemma p429 : Nat.Prime 1013 :=
  cert _ 3 10 [2, 2, 11, 23] ⟨Nat.prime_two, Nat.prime_two, p16, p17, trivial⟩ (by decide +kernel)
private lemma p430 : Nat.Prime 25163 :=
  cert _ 2 15 [2, 23, 547] ⟨Nat.prime_two, p17, p72, trivial⟩ (by decide +kernel)
private lemma p431 : Nat.Prime 603913 :=
  cert _ 11 20 [2, 2, 2, 3, 25163] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p430, trivial⟩ (by decide +kernel)
private lemma p432 : Nat.Prime 4779099344629 :=
  cert _ 10 43 [2, 2, 3, 3, 7, 31, 1013, 603913] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p28, p429, p431, trivial⟩ (by decide +kernel)
private lemma p433 : Nat.Prime 10000000000000000000191227 :=
  cert _ 2 84 [2, 17, 109, 564609949, 4779099344629] ⟨Nat.prime_two, p20, p109, p428, p432, trivial⟩ (by decide +kernel)
private lemma p434 : Nat.Prime 21493 :=
  cert _ 2 15 [2, 2, 3, 3, 3, 199] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p224, trivial⟩ (by decide +kernel)
private lemma p435 : Nat.Prime 25819 :=
  cert _ 3 15 [2, 3, 13, 331] ⟨Nat.prime_two, Nat.prime_three, p3, p60, trivial⟩ (by decide +kernel)
private lemma p436 : Nat.Prime 1873 :=
  cert _ 10 11 [2, 2, 2, 2, 3, 3, 13] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p3, trivial⟩ (by decide +kernel)
private lemma p437 : Nat.Prime 16875731 :=
  cert _ 6 25 [2, 5, 17, 53, 1873] ⟨Nat.prime_two, p2, p20, p4, p436, trivial⟩ (by decide +kernel)
private lemma p438 : Nat.Prime 353 :=
  cert _ 3 9 [2, 2, 2, 2, 2, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p16, trivial⟩ (by decide +kernel)
private lemma p439 : Nat.Prime 637519 :=
  cert _ 7 20 [2, 3, 7, 43, 353] ⟨Nat.prime_two, Nat.prime_three, p5, p59, p438, trivial⟩ (by decide +kernel)
private lemma p440 : Nat.Prime 6375191 :=
  cert _ 7 23 [2, 5, 637519] ⟨Nat.prime_two, p2, p439, trivial⟩ (by decide +kernel)
private lemma p441 : Nat.Prime 12750383 :=
  cert _ 5 24 [2, 6375191] ⟨Nat.prime_two, p440, trivial⟩ (by decide +kernel)
private lemma p442 : Nat.Prime 4463 :=
  cert _ 5 13 [2, 23, 97] ⟨Nat.prime_two, p17, p225, trivial⟩ (by decide +kernel)
private lemma p443 : Nat.Prime 29021 :=
  cert _ 2 15 [2, 2, 5, 1451] ⟨Nat.prime_two, Nat.prime_two, p2, p177, trivial⟩ (by decide +kernel)
private lemma p444 : Nat.Prime 168331 :=
  cert _ 2 18 [2, 3, 5, 31, 181] ⟨Nat.prime_two, Nat.prime_three, p2, p28, p49, trivial⟩ (by decide +kernel)
private lemma p445 : Nat.Prime 8079889 :=
  cert _ 17 23 [2, 2, 2, 2, 3, 168331] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p444, trivial⟩ (by decide +kernel)
private lemma p446 : Nat.Prime 437074088587720255057 :=
  cert _ 15 69 [2, 2, 2, 2, 3, 7, 11, 113, 4463, 29021, 8079889] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p16, p32, p442, p443, p445, trivial⟩ (by decide +kernel)
private lemma p447 : Nat.Prime 1000000000000000000000001310000000000000000000191227 :=
  cert _ 3 170 [2, 3, 3, 3, 3, 7, 61, 277, 21493, 25819, 16875731, 12750383, 437074088587720255057] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p5, p56, p52, p434, p435, p437, p441, p446, trivial⟩ (by decide +kernel)
private lemma p448 : Nat.Prime 1153 :=
  cert _ 5 11 [2, 2, 2, 2, 2, 2, 2, 3, 3] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, trivial⟩ (by decide +kernel)
private lemma p449 : Nat.Prime 34591 :=
  cert _ 3 16 [2, 3, 5, 1153] ⟨Nat.prime_two, Nat.prime_three, p2, p448, trivial⟩ (by decide +kernel)
private lemma p450 : Nat.Prime 823 :=
  cert _ 3 10 [2, 3, 137] ⟨Nat.prime_two, Nat.prime_three, p290, trivial⟩ (by decide +kernel)
private lemma p451 : Nat.Prime 27983 :=
  cert _ 5 15 [2, 17, 823] ⟨Nat.prime_two, p20, p450, trivial⟩ (by decide +kernel)
private lemma p452 : Nat.Prime 55967 :=
  cert _ 5 16 [2, 27983] ⟨Nat.prime_two, p451, trivial⟩ (by decide +kernel)
private lemma p453 : Nat.Prime 1163 :=
  cert _ 5 11 [2, 7, 83] ⟨Nat.prime_two, p5, p35, trivial⟩ (by decide +kernel)
private lemma p454 : Nat.Prime 983 :=
  cert _ 5 10 [2, 491] ⟨Nat.prime_two, p162, trivial⟩ (by decide +kernel)
private lemma p455 : Nat.Prime 877 :=
  cert _ 2 10 [2, 2, 3, 73] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p57, trivial⟩ (by decide +kernel)
private lemma p456 : Nat.Prime 173647 :=
  cert _ 3 18 [2, 3, 3, 11, 877] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p16, p455, trivial⟩ (by decide +kernel)
private lemma p457 : Nat.Prime 279047 :=
  cert _ 5 19 [2, 41, 41, 83] ⟨Nat.prime_two, p29, p29, p35, trivial⟩ (by decide +kernel)
private lemma p458 : Nat.Prime 883 :=
  cert _ 2 10 [2, 3, 3, 7, 7] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p5, trivial⟩ (by decide +kernel)
private lemma p459 : Nat.Prime 144763 :=
  cert _ 2 18 [2, 3, 23, 1049] ⟨Nat.prime_two, Nat.prime_three, p17, p245, trivial⟩ (by decide +kernel)
private lemma p460 : Nat.Prime 18406904977 :=
  cert _ 5 35 [2, 2, 2, 2, 3, 3, 883, 144763] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p458, p459, trivial⟩ (by decide +kernel)
private lemma p461 : Nat.Prime 3423684325723 :=
  cert _ 2 42 [2, 3, 31, 18406904977] ⟨Nat.prime_two, Nat.prime_three, p28, p460, trivial⟩ (by decide +kernel)
private lemma p462 : Nat.Prime 1314694781077633 :=
  cert _ 5 51 [2, 2, 2, 2, 2, 2, 2, 3, 3423684325723] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p461, trivial⟩ (by decide +kernel)
private lemma p463 : Nat.Prime 168022628635519577133959 :=
  cert _ 17 78 [2, 229, 279047, 1314694781077633] ⟨Nat.prime_two, p405, p457, p462, trivial⟩ (by decide +kernel)
private lemma p464 : Nat.Prime 32638548704251487568308006431135343 :=
  cert _ 5 115 [2, 569, 983, 173647, 168022628635519577133959] ⟨Nat.prime_two, p387, p454, p456, p463, trivial⟩ (by decide +kernel)
private lemma p465 : Nat.Prime 1594262550007868161761572882135236964179 :=
  cert _ 2 131 [2, 3, 7, 1163, 32638548704251487568308006431135343] ⟨Nat.prime_two, Nat.prime_three, p5, p453, p464, trivial⟩ (by decide +kernel)
private lemma p466 : Nat.Prime 1000000000000000000019122710000000000000000000000013 :=
  cert _ 2 170 [2, 2, 3, 3, 3, 3, 34591, 55967, 1594262550007868161761572882135236964179] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p449, p452, p465, trivial⟩ (by decide +kernel)

private theorem d26 : step 26 :=
  atDegree 26 10000000000000000000000013 10000000000000000000191227 [2, 11, 2, 13, 2, 3, 2, 544667, 2, 173, 2, 3, 2]
    (by decide +kernel) p426 p433 p447 p466

private lemma p467 : Nat.Prime 863 :=
  cert _ 5 10 [2, 431] ⟨Nat.prime_two, p161, trivial⟩ (by decide +kernel)
private lemma p468 : Nat.Prime 1291 :=
  cert _ 2 11 [2, 3, 5, 43] ⟨Nat.prime_two, Nat.prime_three, p2, p59, trivial⟩ (by decide +kernel)
private lemma p469 : Nat.Prime 719 :=
  cert _ 11 10 [2, 359] ⟨Nat.prime_two, p154, trivial⟩ (by decide +kernel)
private lemma p470 : Nat.Prime 247337 :=
  cert _ 3 18 [2, 2, 2, 43, 719] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p59, p469, trivial⟩ (by decide +kernel)
private lemma p471 : Nat.Prime 5059 :=
  cert _ 2 13 [2, 3, 3, 281] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p397, trivial⟩ (by decide +kernel)
private lemma p472 : Nat.Prime 11471 :=
  cert _ 11 14 [2, 5, 31, 37] ⟨Nat.prime_two, p2, p28, p10, trivial⟩ (by decide +kernel)
private lemma p473 : Nat.Prime 22943 :=
  cert _ 5 15 [2, 11471] ⟨Nat.prime_two, p472, trivial⟩ (by decide +kernel)
private lemma p474 : Nat.Prime 110033067877 :=
  cert _ 2 37 [2, 2, 3, 79, 5059, 22943] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p44, p471, p473, trivial⟩ (by decide +kernel)
private lemma p475 : Nat.Prime 100000000000000000000000067 :=
  cert _ 2 87 [2, 17, 97, 863, 1291, 247337, 110033067877] ⟨Nat.prime_two, p20, p225, p467, p468, p470, p474, trivial⟩ (by decide +kernel)
private lemma p476 : Nat.Prime 2399 :=
  cert _ 11 12 [2, 11, 109] ⟨Nat.prime_two, p16, p109, trivial⟩ (by decide +kernel)
private lemma p477 : Nat.Prime 4799 :=
  cert _ 7 13 [2, 2399] ⟨Nat.prime_two, p476, trivial⟩ (by decide +kernel)
private lemma p478 : Nat.Prime 33427 :=
  cert _ 2 16 [2, 3, 3, 3, 619] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p242, trivial⟩ (by decide +kernel)
private lemma p479 : Nat.Prime 133709 :=
  cert _ 2 18 [2, 2, 33427] ⟨Nat.prime_two, Nat.prime_two, p478, trivial⟩ (by decide +kernel)
private lemma p480 : Nat.Prime 751 :=
  cert _ 3 10 [2, 3, 5, 5, 5] ⟨Nat.prime_two, Nat.prime_three, p2, p2, p2, trivial⟩ (by decide +kernel)
private lemma p481 : Nat.Prime 3559741 :=
  cert _ 6 22 [2, 2, 3, 5, 79, 751] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p44, p480, trivial⟩ (by decide +kernel)
private lemma p482 : Nat.Prime 2021932889 :=
  cert _ 3 31 [2, 2, 2, 71, 3559741] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p165, p481, trivial⟩ (by decide +kernel)
private lemma p483 : Nat.Prime 16175463113 :=
  cert _ 3 34 [2, 2, 2, 2021932889] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p482, trivial⟩ (by decide +kernel)
private lemma p484 : Nat.Prime 5176148196161 :=
  cert _ 3 43 [2, 2, 2, 2, 2, 2, 5, 16175463113] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p483, trivial⟩ (by decide +kernel)
private lemma p485 : Nat.Prime 801449019827848750543 :=
  cert _ 3 70 [2, 3, 193, 133709, 5176148196161] ⟨Nat.prime_two, Nat.prime_three, p66, p479, p484, trivial⟩ (by decide +kernel)
private lemma p486 : Nat.Prime 100000000000000000000252283 :=
  cert _ 2 87 [2, 13, 4799, 801449019827848750543] ⟨Nat.prime_two, p3, p477, p485, trivial⟩ (by decide +kernel)
private lemma p487 : Nat.Prime 1747 :=
  cert _ 2 11 [2, 3, 3, 97] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p225, trivial⟩ (by decide +kernel)
private lemma p488 : Nat.Prime 12484063 :=
  cert _ 3 24 [2, 3, 3, 397, 1747] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p254, p487, trivial⟩ (by decide +kernel)
private lemma p489 : Nat.Prime 2089 :=
  cert _ 7 12 [2, 2, 2, 3, 3, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p6, trivial⟩ (by decide +kernel)
private lemma p490 : Nat.Prime 12454619 :=
  cert _ 6 24 [2, 11, 271, 2089] ⟨Nat.prime_two, p16, p308, p489, trivial⟩ (by decide +kernel)
private lemma p491 : Nat.Prime 20799213731 :=
  cert _ 2 35 [2, 5, 167, 12454619] ⟨Nat.prime_two, p2, p148, p490, trivial⟩ (by decide +kernel)
private lemma p492 : Nat.Prime 110183 :=
  cert _ 5 17 [2, 89, 619] ⟨Nat.prime_two, p116, p242, trivial⟩ (by decide +kernel)
private lemma p493 : Nat.Prime 2068575643 :=
  cert _ 7 31 [2, 3, 3, 7, 149, 110183] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p61, p492, trivial⟩ (by decide +kernel)
private lemma p494 : Nat.Prime 24822907717 :=
  cert _ 2 35 [2, 2, 3, 2068575643] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p493, trivial⟩ (by decide +kernel)
private lemma p495 : Nat.Prime 3461 :=
  cert _ 2 12 [2, 2, 5, 173] ⟨Nat.prime_two, Nat.prime_two, p2, p316, trivial⟩ (by decide +kernel)
private lemma p496 : Nat.Prime 10711 :=
  cert _ 3 14 [2, 3, 3, 5, 7, 17] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p5, p20, trivial⟩ (by decide +kernel)
private lemma p497 : Nat.Prime 509 :=
  cert _ 2 9 [2, 2, 127] ⟨Nat.prime_two, Nat.prime_two, p36, trivial⟩ (by decide +kernel)
private lemma p498 : Nat.Prime 4073 :=
  cert _ 3 12 [2, 2, 2, 509] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p497, trivial⟩ (by decide +kernel)
private lemma p499 : Nat.Prime 8147 :=
  cert _ 2 13 [2, 4073] ⟨Nat.prime_two, p498, trivial⟩ (by decide +kernel)
private lemma p500 : Nat.Prime 768676651949 :=
  cert _ 2 40 [2, 2, 17, 19, 103, 709, 8147] ⟨Nat.prime_two, Nat.prime_two, p20, p19, p34, p22, p499, trivial⟩ (by decide +kernel)
private lemma p501 : Nat.Prime 312865233522978083 :=
  cert _ 2 59 [2, 19, 10711, 768676651949] ⟨Nat.prime_two, p19, p496, p500, trivial⟩ (by decide +kernel)
private lemma p502 : Nat.Prime 861929952285529607629349 :=
  cert _ 2 80 [2, 2, 199, 3461, 312865233522978083] ⟨Nat.prime_two, Nat.prime_two, p224, p495, p501, trivial⟩ (by decide +kernel)
private lemma p503 : Nat.Prime 100000000000000000000000067100000000000000000000252283 :=
  cert _ 2 177 [2, 3, 3, 12484063, 20799213731, 24822907717, 861929952285529607629349] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p488, p491, p494, p502, trivial⟩ (by decide +kernel)
private lemma p504 : Nat.Prime 907 :=
  cert _ 2 10 [2, 3, 151] ⟨Nat.prime_two, Nat.prime_three, p198, trivial⟩ (by decide +kernel)
private lemma p505 : Nat.Prime 6481 :=
  cert _ 7 13 [2, 2, 2, 2, 3, 3, 3, 3, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, Nat.prime_three, p2, trivial⟩ (by decide +kernel)
private lemma p506 : Nat.Prime 317 :=
  cert _ 2 9 [2, 2, 79] ⟨Nat.prime_two, Nat.prime_two, p44, trivial⟩ (by decide +kernel)
private lemma p507 : Nat.Prime 2973461 :=
  cert _ 2 22 [2, 2, 5, 7, 67, 317] ⟨Nat.prime_two, Nat.prime_two, p2, p5, p77, p506, trivial⟩ (by decide +kernel)
private lemma p508 : Nat.Prime 407509 :=
  cert _ 2 19 [2, 2, 3, 29, 1171] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p6, p319, trivial⟩ (by decide +kernel)
private lemma p509 : Nat.Prime 1825003 :=
  cert _ 13 21 [2, 3, 3, 53, 1913] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p4, p349, trivial⟩ (by decide +kernel)
private lemma p510 : Nat.Prime 116800193 :=
  cert _ 3 27 [2, 2, 2, 2, 2, 2, 1825003] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p509, trivial⟩ (by decide +kernel)
private lemma p511 : Nat.Prime 62383 :=
  cert _ 5 16 [2, 3, 37, 281] ⟨Nat.prime_two, Nat.prime_three, p10, p397, trivial⟩ (by decide +kernel)
private lemma p512 : Nat.Prime 5261 :=
  cert _ 2 13 [2, 2, 5, 263] ⟨Nat.prime_two, Nat.prime_two, p2, p262, trivial⟩ (by decide +kernel)
private lemma p513 : Nat.Prime 8179 :=
  cert _ 2 13 [2, 3, 29, 47] ⟨Nat.prime_two, Nat.prime_three, p6, p146, trivial⟩ (by decide +kernel)
private lemma p514 : Nat.Prime 32717 :=
  cert _ 2 15 [2, 2, 8179] ⟨Nat.prime_two, Nat.prime_two, p513, trivial⟩ (by decide +kernel)
private lemma p515 : Nat.Prime 196303 :=
  cert _ 5 18 [2, 3, 32717] ⟨Nat.prime_two, Nat.prime_three, p514, trivial⟩ (by decide +kernel)
private lemma p516 : Nat.Prime 14458501163 :=
  cert _ 2 34 [2, 7, 5261, 196303] ⟨Nat.prime_two, p5, p512, p515, trivial⟩ (by decide +kernel)
private lemma p517 : Nat.Prime 8443764679193 :=
  cert _ 3 43 [2, 2, 2, 73, 14458501163] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p57, p516, trivial⟩ (by decide +kernel)
private lemma p518 : Nat.Prime 1919467423502761172837 :=
  cert _ 2 71 [2, 2, 911, 62383, 8443764679193] ⟨Nat.prime_two, Nat.prime_two, p204, p511, p517, trivial⟩ (by decide +kernel)
private lemma p519 : Nat.Prime 100000000000000000000252283100000000000000000000000067 :=
  cert _ 2 177 [2, 3, 3, 7, 7, 71, 907, 6481, 2973461, 407509, 116800193, 1919467423502761172837] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p5, p5, p165, p504, p505, p507, p508, p510, p518, trivial⟩ (by decide +kernel)

private theorem d27 : step 27 :=
  atDegree 27 100000000000000000000000067 100000000000000000000252283 [2, 101, 2, 223, 2, 3, 2, 21267247, 2, 317, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 139, 2, 3, 2, 41, 2, 7, 2, 3, 2, 137, 2, 59, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2, 937, 2, 3, 2, 7, 2, 277, 2, 3, 2]
    (by decide +kernel) p475 p486 p503 p519

private lemma p520 : Nat.Prime 122761 :=
  cert _ 13 17 [2, 2, 2, 3, 3, 5, 11, 31] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p2, p16, p28, trivial⟩ (by decide +kernel)
private lemma p521 : Nat.Prime 683 :=
  cert _ 5 10 [2, 11, 31] ⟨Nat.prime_two, p16, p28, trivial⟩ (by decide +kernel)
private lemma p522 : Nat.Prime 1325021 :=
  cert _ 2 21 [2, 2, 5, 97, 683] ⟨Nat.prime_two, Nat.prime_two, p2, p225, p521, trivial⟩ (by decide +kernel)
private lemma p523 : Nat.Prime 25997 :=
  cert _ 2 15 [2, 2, 67, 97] ⟨Nat.prime_two, Nat.prime_two, p77, p225, trivial⟩ (by decide +kernel)
private lemma p524 : Nat.Prime 1455833 :=
  cert _ 3 21 [2, 2, 2, 7, 25997] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p5, p523, trivial⟩ (by decide +kernel)
private lemma p525 : Nat.Prime 2713 :=
  cert _ 5 12 [2, 2, 2, 3, 113] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p32, trivial⟩ (by decide +kernel)
private lemma p526 : Nat.Prime 569731 :=
  cert _ 2 20 [2, 3, 5, 7, 2713] ⟨Nat.prime_two, Nat.prime_three, p2, p5, p525, trivial⟩ (by decide +kernel)
private lemma p527 : Nat.Prime 2111423087 :=
  cert _ 5 31 [2, 17, 109, 569731] ⟨Nat.prime_two, p20, p109, p526, trivial⟩ (by decide +kernel)
private lemma p528 : Nat.Prime 1000000000000000000000000103 :=
  cert _ 5 90 [2, 122761, 1325021, 1455833, 2111423087] ⟨Nat.prime_two, p520, p522, p524, p527, trivial⟩ (by decide +kernel)
private lemma p529 : Nat.Prime 9461 :=
  cert _ 3 14 [2, 2, 5, 11, 43] ⟨Nat.prime_two, Nat.prime_two, p2, p16, p59, trivial⟩ (by decide +kernel)
private lemma p530 : Nat.Prime 17105489 :=
  cert _ 3 25 [2, 2, 2, 2, 113, 9461] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p32, p529, trivial⟩ (by decide +kernel)
private lemma p531 : Nat.Prime 513164671 :=
  cert _ 21 29 [2, 3, 5, 17105489] ⟨Nat.prime_two, Nat.prime_three, p2, p530, trivial⟩ (by decide +kernel)
private lemma p532 : Nat.Prime 1997 :=
  cert _ 2 11 [2, 2, 499] ⟨Nat.prime_two, Nat.prime_two, p156, trivial⟩ (by decide +kernel)
private lemma p533 : Nat.Prime 53629 :=
  cert _ 6 16 [2, 2, 3, 41, 109] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p29, p109, trivial⟩ (by decide +kernel)
private lemma p534 : Nat.Prime 70898288807 :=
  cert _ 5 37 [2, 331, 1997, 53629] ⟨Nat.prime_two, p60, p532, p533, trivial⟩ (by decide +kernel)
private lemma p535 : Nat.Prime 22144229729400767 :=
  cert _ 5 55 [2, 13, 41, 293, 70898288807] ⟨Nat.prime_two, p3, p29, p409, p534, trivial⟩ (by decide +kernel)
private lemma p536 : Nat.Prime 974346108093633749 :=
  cert _ 2 60 [2, 2, 11, 22144229729400767] ⟨Nat.prime_two, Nat.prime_two, p16, p535, trivial⟩ (by decide +kernel)
private lemma p537 : Nat.Prime 1000000000000000000000163159 :=
  cert _ 7 90 [2, 513164671, 974346108093633749] ⟨Nat.prime_two, p531, p536, trivial⟩ (by decide +kernel)
private lemma p538 : Nat.Prime 4595867 :=
  cert _ 5 23 [2, 11, 317, 659] ⟨Nat.prime_two, p16, p506, p181, trivial⟩ (by decide +kernel)
private lemma p539 : Nat.Prime 2437 :=
  cert _ 2 12 [2, 2, 3, 7, 29] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p5, p6, trivial⟩ (by decide +kernel)
private lemma p540 : Nat.Prime 1409 :=
  cert _ 3 11 [2, 2, 2, 2, 2, 2, 2, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p16, trivial⟩ (by decide +kernel)
private lemma p541 : Nat.Prime 1439 :=
  cert _ 7 11 [2, 719] ⟨Nat.prime_two, p469, trivial⟩ (by decide +kernel)
private lemma p542 : Nat.Prime 25903 :=
  cert _ 5 15 [2, 3, 3, 1439] ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, p541, trivial⟩ (by decide +kernel)
private lemma p543 : Nat.Prime 13170742993 :=
  cert _ 5 34 [2, 2, 2, 2, 3, 3, 3, 11, 107, 25903] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p16, p398, p542, trivial⟩ (by decide +kernel)
private lemma p544 : Nat.Prime 148460615017097 :=
  cert _ 3 48 [2, 2, 2, 1409, 13170742993] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p540, p543, trivial⟩ (by decide +kernel)
private lemma p545 : Nat.Prime 2894388150373323113 :=
  cert _ 3 62 [2, 2, 2, 2437, 148460615017097] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, p539, p544, trivial⟩ (by decide +kernel)
private lemma p546 : Nat.Prime 4561 :=
  cert _ 11 13 [2, 2, 2, 2, 3, 5, 19] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p19, trivial⟩ (by decide +kernel)
private lemma p547 : Nat.Prime 2753 :=
  cert _ 3 12 [2, 2, 2, 2, 2, 2, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p59, trivial⟩ (by decide +kernel)
private lemma p548 : Nat.Prime 5507 :=
  cert _ 2 13 [2, 2753] ⟨Nat.prime_two, p547, trivial⟩ (by decide +kernel)
private lemma p549 : Nat.Prime 1151 :=
  cert _ 17 11 [2, 5, 5, 23] ⟨Nat.prime_two, p2, p2, p17, trivial⟩ (by decide +kernel)
private lemma p550 : Nat.Prime 1499 :=
  cert _ 2 11 [2, 7, 107] ⟨Nat.prime_two, p5, p398, trivial⟩ (by decide +kernel)
private lemma p551 : Nat.Prime 6901397 :=
  cert _ 2 23 [2, 2, 1151, 1499] ⟨Nat.prime_two, Nat.prime_two, p549, p550, trivial⟩ (by decide +kernel)
private lemma p552 : Nat.Prime 4909 :=
  cert _ 6 13 [2, 2, 3, 409] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p233, trivial⟩ (by decide +kernel)
private lemma p553 : Nat.Prime 107999 :=
  cert _ 13 17 [2, 11, 4909] ⟨Nat.prime_two, p16, p552, trivial⟩ (by decide +kernel)
private lemma p554 : Nat.Prime 8423923 :=
  cert _ 2 24 [2, 3, 13, 107999] ⟨Nat.prime_two, Nat.prime_three, p3, p553, trivial⟩ (by decide +kernel)
private lemma p555 : Nat.Prime 1105064996183552449 :=
  cert _ 14 60 [2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 6901397, 8423923] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, Nat.prime_three, p16, p551, p554, trivial⟩ (by decide +kernel)
private lemma p556 : Nat.Prime 2053972813520278635643725503 :=
  cert _ 5 91 [2, 37, 4561, 5507, 1105064996183552449] ⟨Nat.prime_two, p10, p546, p548, p555, trivial⟩ (by decide +kernel)
private lemma p557 : Nat.Prime 10000000000000000000000001031000000000000000000000163159 :=
  cert _ 3 183 [2, 3, 61, 4595867, 2894388150373323113, 2053972813520278635643725503] ⟨Nat.prime_two, Nat.prime_three, p56, p538, p545, p556, trivial⟩ (by decide +kernel)
private lemma p558 : Nat.Prime 195781 :=
  cert _ 2 18 [2, 2, 3, 5, 13, 251] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p3, p132, trivial⟩ (by decide +kernel)
private lemma p559 : Nat.Prime 41114011 :=
  cert _ 2 26 [2, 3, 5, 7, 195781] ⟨Nat.prime_two, Nat.prime_three, p2, p5, p558, trivial⟩ (by decide +kernel)
private lemma p560 : Nat.Prime 467 :=
  cert _ 2 9 [2, 233] ⟨Nat.prime_two, p293, trivial⟩ (by decide +kernel)
private lemma p561 : Nat.Prime 2803 :=
  cert _ 2 12 [2, 3, 467] ⟨Nat.prime_two, Nat.prime_three, p560, trivial⟩ (by decide +kernel)
private lemma p562 : Nat.Prime 1463983 :=
  cert _ 3 21 [2, 3, 13, 137, 137] ⟨Nat.prime_two, Nat.prime_three, p3, p290, p290, trivial⟩ (by decide +kernel)
private lemma p563 : Nat.Prime 16414177397 :=
  cert _ 2 34 [2, 2, 2803, 1463983] ⟨Nat.prime_two, Nat.prime_two, p561, p562, trivial⟩ (by decide +kernel)
private lemma p564 : Nat.Prime 661 :=
  cert _ 2 10 [2, 2, 3, 5, 11] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, p2, p16, trivial⟩ (by decide +kernel)
private lemma p565 : Nat.Prime 1549 :=
  cert _ 2 11 [2, 2, 3, 3, 43] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_three, Nat.prime_three, p59, trivial⟩ (by decide +kernel)
private lemma p566 : Nat.Prime 1031 :=
  cert _ 14 11 [2, 5, 103] ⟨Nat.prime_two, p2, p34, trivial⟩ (by decide +kernel)
private lemma p567 : Nat.Prime 2063 :=
  cert _ 5 12 [2, 1031] ⟨Nat.prime_two, p566, trivial⟩ (by decide +kernel)
private lemma p568 : Nat.Prime 1951 :=
  cert _ 3 11 [2, 3, 5, 5, 13] ⟨Nat.prime_two, Nat.prime_three, p2, p2, p3, trivial⟩ (by decide +kernel)
private lemma p569 : Nat.Prime 19391 :=
  cert _ 11 15 [2, 5, 7, 277] ⟨Nat.prime_two, p2, p5, p52, trivial⟩ (by decide +kernel)
private lemma p570 : Nat.Prime 75663683 :=
  cert _ 2 27 [2, 1951, 19391] ⟨Nat.prime_two, p568, p569, trivial⟩ (by decide +kernel)
private lemma p571 : Nat.Prime 2339 :=
  cert _ 2 12 [2, 7, 167] ⟨Nat.prime_two, p5, p148, trivial⟩ (by decide +kernel)
private lemma p572 : Nat.Prime 4679 :=
  cert _ 11 13 [2, 2339] ⟨Nat.prime_two, p571, trivial⟩ (by decide +kernel)
private lemma p573 : Nat.Prime 149729 :=
  cert _ 3 18 [2, 2, 2, 2, 2, 4679] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p572, trivial⟩ (by decide +kernel)
private lemma p574 : Nat.Prime 1601 :=
  cert _ 3 11 [2, 2, 2, 2, 2, 2, 5, 5] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p2, p2, trivial⟩ (by decide +kernel)
private lemma p575 : Nat.Prime 1251983 :=
  cert _ 5 21 [2, 17, 23, 1601] ⟨Nat.prime_two, p20, p17, p574, trivial⟩ (by decide +kernel)
private lemma p576 : Nat.Prime 115182437 :=
  cert _ 2 27 [2, 2, 23, 1251983] ⟨Nat.prime_two, Nat.prime_two, p17, p575, trivial⟩ (by decide +kernel)
private lemma p577 : Nat.Prime 16125541181 :=
  cert _ 3 34 [2, 2, 5, 7, 115182437] ⟨Nat.prime_two, Nat.prime_two, p2, p5, p576, trivial⟩ (by decide +kernel)
private lemma p578 : Nat.Prime 9657844621959797 :=
  cert _ 2 54 [2, 2, 149729, 16125541181] ⟨Nat.prime_two, Nat.prime_two, p573, p577, trivial⟩ (by decide +kernel)
private lemma p579 : Nat.Prime 77177339061272801896098762999972851 :=
  cert _ 2 116 [2, 5, 5, 661, 1549, 2063, 75663683, 9657844621959797] ⟨Nat.prime_two, p2, p2, p564, p565, p567, p570, p578, trivial⟩ (by decide +kernel)
private lemma p580 : Nat.Prime 154354678122545603792197525999945703 :=
  cert _ 5 117 [2, 77177339061272801896098762999972851] ⟨Nat.prime_two, p579, trivial⟩ (by decide +kernel)
private lemma p581 : Nat.Prime 1666666666666666666666938598500000000000000000000000017 :=
  cert _ 3 181 [2, 2, 2, 2, 41114011, 16414177397, 154354678122545603792197525999945703] ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, p559, p563, p580, trivial⟩ (by decide +kernel)
private lemma p582 : Nat.Prime 10000000000000000000001631591000000000000000000000000103 :=
  cert _ 3 183 [2, 3, 1666666666666666666666938598500000000000000000000000017] ⟨Nat.prime_two, Nat.prime_three, p581, trivial⟩ (by decide +kernel)

private theorem d28 : step 28 :=
  atDegree 28 1000000000000000000000000103 1000000000000000000000163159 [2, 7, 2, 813219713, 2, 3, 2, 8325465851, 2, 115901179, 2, 3, 2, 28559, 2, 5, 2, 3, 2, 8252776265081, 2, 23633, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 523, 2, 3, 2, 10302989, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 28281971, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 569, 2, 107, 2, 3, 2, 11, 2, 79, 2, 3, 2, 23, 2, 5, 2, 3, 2, 13, 2, 967, 2, 3, 2, 5, 2, 241, 2, 3, 2, 503, 2, 431, 2, 3, 2, 100469, 2, 7, 2, 3, 2]
    (by decide +kernel) p528 p537 p557 p582

end BothWays

open BothWays

theorem OMA.solution : OMA.R_oeis_a340539_R1_H2_R1.H2 := by
  intro n P hl hu hP
  interval_cases n
  · exact d17 P hP
  · exact d18 P hP
  · exact d19 P hP
  · exact d20 P hP
  · exact d21 P hP
  · exact d22 P hP
  · exact d23 P hP
  · exact d24 P hP
  · exact d25 P hP
  · exact d26 P hP
  · exact d27 P hP
  · exact d28 P hP
