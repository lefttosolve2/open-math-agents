import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3

import Mathlib

/-!
# Exclusion of seven marked seed roots in the prime-exponent branch

A marked root is a prime divisor greater than three of the seed that is
nineteen modulo twenty-four. Seven such roots would exhaust the ternary
valuation. Each ternary-paying prime would then have its unique parent
among these large roots. Weighted terminal bounds in the prime-factor
forest make the resulting abundance too small for the exact balance.
The remaining hypotheses treat one, three, and five marked roots.

The root parity argument is from merged reduction PR 60493 by ryansolves.
The marked-root injection uses accepted PR 61874 by cristian-frunze. The weighted forest
argument specializes the ancestor's master_gen and mersenne_bound.
-/

namespace BoundSevenOddPrimeEight
theorem classes {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1) :
    r%8=1 ∨ r%8=3 := by
  letI : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩:=odd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have power : (2:ZMod r)^a = -1 := eq_neg_of_add_eq_zero_left zero
  apply (ZMod.exists_sq_eq_neg_two_iff (p:=r) (by omega)).mp
  refine ⟨(2:ZMod r)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ,power]
  ring

end BoundSevenOddPrimeEight

namespace BoundSevenElevenRootParity
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one)

theorem count {p : ℕ} (po : Odd p) (big : 3≤p) (p6 : p%6=1)
    (simple : ∀r : ℕ,r.Prime → 3<r → ¬r*r∣2^p+1)
    (good : ∀r : ℕ,r.Prime → 3<r → r∣2^p+1 → r%3=1) :
    Odd (((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card) := by
  classical
  obtain ⟨m,hm⟩ := three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have period : 2^p%9=2 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),p6]
    norm_num
  have rem : (2^p+1)%9=3 := by rw [Nat.add_mod,period]
  have dv8 : 8∣2^p := pow_dvd_pow 2 big
  have m8 : m%8=3 := by omega
  have mn : m≠0 := by omega
  have large (r : ℕ) (rp : r.Prime) (d : r∣m) : 3<r := by
    have := rp.two_le
    by_contra! h
    have e : r=2 ∨ r=3 := by omega
    rcases e with rfl|rfl <;> omega
  have mt : m∣2^p+1 := hm ▸ dvd_mul_left m 3
  have sf : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro r rp h
    have div : r∣m := (dvd_mul_right r r).trans h
    exact simple r rp (large r rp div) (h.trans mt))
  have roots : m.primeFactors=(2^p+1).primeFactors.filter (3<·) := by
    ext r
    constructor
    · intro hr
      obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd.trans mt,by positivity⟩,large r rp rd⟩
    · intro hr
      obtain ⟨rf,rl⟩:=Finset.mem_filter.mp hr
      obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp rf
      rw [hm] at rd
      rcases rp.dvd_mul.mp rd with d|d
      · have := Nat.le_of_dvd (by decide : 0<3) d; omega
      · exact Nat.mem_primeFactors.mpr ⟨rp,d,mn⟩
  have item (r : ℕ) (hr : r∈m.primeFactors) :
      (r : ZMod 8)=(if r%24=19 then 3 else 1) := by
    obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
    have rl:=large r rp rd
    have cls:=BoundSevenOddPrimeEight.classes po rp rl (rd.trans mt)
    have r3:=good r rp rl (rd.trans mt)
    by_cases h : r%24=19
    · rw [if_pos h]
      exact (ZMod.natCast_eq_natCast_iff r 3 8).mpr (by change r%8=3%8; omega)
    · rw [if_neg h]
      exact (ZMod.natCast_eq_natCast_iff r 1 8).mpr (by change r%8=1%8; omega)
  have prod := Finset.prod_congr rfl item
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf] at prod
  simp only [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const] at prod
  have element : (m : ZMod 8)=3 := (ZMod.natCast_eq_natCast_iff m 3 8).mpr m8
  rw [element,roots,Finset.filter_filter] at prod
  by_contra no
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp no
  rw [hk,pow_add,←sq] at prod
  have one : ((3:ZMod 8)^k)^2=1 := by rw [pow_right_comm,show (3:ZMod 8)^2=1 by decide,one_pow]
  exact (by decide : (3:ZMod 8)≠1) (prod.trans one)

end BoundSevenElevenRootParity

namespace OMA.BoundSevenErdos1052_R19count

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The ternary budget: `3 ^ v ∣ 2 ^ m + 1` leaves at most `8 - v` primes `s ∈ P` with `3 ∣ s + 1`. -/
theorem ternary_budget {m v : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q))
    (hv : 3 ^ v ∣ 2 ^ m + 1) : (P.filter (fun s => 3 ∣ s + 1)).card + v ≤ 8 := by
  set T := P.filter (fun s => 3 ∣ s + 1) with hT
  have h1 : 3 ^ T.card ∣ ∏ q ∈ P, (q + 1) := by
    calc 3 ^ T.card = ∏ _s ∈ T, 3 := (Finset.prod_const 3).symm
      _ ∣ ∏ s ∈ T, (s + 1) := Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => (Finset.mem_filter.1 hs).2)
      _ ∣ ∏ q ∈ P, (q + 1) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h2 : 3 ^ (T.card + v) ∣ 3 ^ 8 * (2 ^ (m + 1) * ∏ q ∈ P, q) := by
    have h3 : 3 ^ (T.card + v) ∣ (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) := by
      rw [pow_add, mul_comm (3 ^ T.card), mul_right_comm]
      exact (mul_dvd_mul hv h1).mul_right 8192
    rw [E] at h3
    have e : 2 ^ (m + 1) * 6561 * ∏ q ∈ P, q = 3 ^ 8 * (2 ^ (m + 1) * ∏ q ∈ P, q) := by ring
    rwa [e] at h3
  have hcop : Nat.Coprime (3 ^ (T.card + v)) (2 ^ (m + 1) * ∏ q ∈ P, q) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).1 h3q
      exact (hP q hq).2.2 this.symm
  have h4 : 3 ^ (T.card + v) ∣ 3 ^ 8 := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4

theorem count_le {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q)) :
    ((2 ^ m + 1).primeFactors.filter (fun r => 3 < r ∧ r % 24 = 19)).card ≤
      (P.filter (fun s => 3 ∣ s + 1)).card := by
  obtain ⟨closed, seed, uniq, -⟩ := facts (N := {3}) (fun q h => ⟨(hP q h).1, (hP q h).2.1⟩)
    (prime_dvd_prime_pow (e := 8) Nat.prime_three) E
  have key : ∀ r ∈ (2 ^ m + 1).primeFactors.filter (fun r => 3 < r ∧ r % 24 = 19),
      ∃ t, t ∈ P.filter (fun s => 3 ∣ s + 1) ∧ t ∣ r + 1 ∧ t.Prime ∧ t ≠ 2 ∧ t ∉ ({3} : Finset ℕ) ∧
        r ∈ P := by
    intro r hr
    obtain ⟨hrf, hr3, hr24⟩ := Finset.mem_filter.1 hr
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.1 hrf
    have hrP : r ∈ P := seed r hrp (by omega) (by simp; omega) hrd
    obtain ⟨t, htp, htd, ht3⟩ := exists_prime_mod3 ((r + 1) / 4) (by omega)
    have ht2 : t ≠ 2 := by
      rintro rfl
      omega
    have htd' : t ∣ r + 1 := htd.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ r + 1))
    have htn : t ∉ ({3} : Finset ℕ) := by simp; omega
    have htP : t ∈ P := closed t htp ht2 htn r hrP htd'
    exact ⟨t, Finset.mem_filter.2 ⟨htP, by omega⟩, htd', htp, ht2, htn, hrP⟩
  choose! f hf using key
  apply Finset.card_le_card_of_injOn f (fun r hr => (hf r hr).1)
  intro r1 hr1 r2 hr2 heq
  obtain ⟨-, hd1, hp1, h21, hn1, hP1⟩ := hf r1 hr1
  obtain ⟨-, hd2, -, -, -, hP2⟩ := hf r2 hr2
  have hd2' : f r1 ∣ r2 + 1 := by
    have : f r1 = f r2 := heq
    rw [this]; exact hd2
  exact uniq (f r1) hp1 h21 hn1 r1 hP1 r2 hP2 hd1 hd2'

end OMA.BoundSevenErdos1052_R19count

namespace OMA.BoundSevenSevenSaturation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The seed consumes at least one of the eight ternary factors on the right. -/
theorem sum_budget {m : ℕ} {P : Finset ℕ} (po : Odd m)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q)) :
    (∑ q ∈ P, (q+1).factorization 3) ≤ 7 := by
  have hseed := three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have hone := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity : 2^m+1 ≠ 0)).mp hseed
  have pn : (∏ q ∈ P, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hP q hq).1.ne_zero
  have hp0 : (∏ q ∈ P, q).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q,hq,d⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    exact (hP q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp d).symm
  have e := congrArg (fun t : ℕ => t.factorization 3) E
  change ((2^m+1)*8192*(∏ q ∈ P,(q+1))).factorization 3 = (2^(m+1)*6561*(∏ q ∈ P,q)).factorization 3 at e
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.add_apply, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) pn, Nat.factorization_mul (by positivity) (by decide)] at e
  simp only [Finsupp.add_apply, hp0] at e
  have f2 : (2^(m+1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have f8 : (6561:ℕ).factorization 3 = 8 := Nat.factorization_pow_self (n:=8) Nat.prime_three
  change (∑ i ∈ P, i.succ.factorization 3) ≤ 7
  omega

theorem paying {m : ℕ} {P : Finset ℕ} (po : Odd m)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q))
    (bigRoots : ∀ r ∈ (2^m+1).primeFactors.filter (3<·), 803 ≤ r)
    (seven : ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card = 7) :
    (P.filter (fun q => 3 ∣ q+1)).card = 7 ∧
    (∀ q ∈ P, 3 ∣ q+1 → (q+1).factorization 3 = 1) ∧
    (∀ q ∈ P, 3 ∣ q+1 → ∀ u ∈ P, q ∣ u+1 → 803 ≤ u) := by
  classical
  -- The marked-root choice and its uniqueness follow the accepted R19count proof.
  obtain ⟨closed, seed, uniq, -⟩ := facts (N := {3}) (fun q h => ⟨(hP q h).1, (hP q h).2.1⟩)
    (prime_dvd_prime_pow (e := 8) Nat.prime_three) E
  have key : ∀ r ∈ (2 ^ m + 1).primeFactors.filter (fun r => 3 < r ∧ r % 24 = 19),
      ∃ t, t ∈ P.filter (fun s => 3 ∣ s + 1) ∧ t ∣ r + 1 ∧ t.Prime ∧ t ≠ 2 ∧ t ∉ ({3} : Finset ℕ) ∧
        r ∈ P := by
    intro r hr
    obtain ⟨hrf, hr3, hr24⟩ := Finset.mem_filter.1 hr
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.1 hrf
    have hrP : r ∈ P := seed r hrp (by omega) (by simp; omega) hrd
    obtain ⟨t, htp, htd, ht3⟩ := exists_prime_mod3 ((r + 1) / 4) (by omega)
    have ht2 : t ≠ 2 := by
      rintro rfl
      omega
    have htd' : t ∣ r + 1 := htd.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ r + 1))
    have htn : t ∉ ({3} : Finset ℕ) := by simp; omega
    have htP : t ∈ P := closed t htp ht2 htn r hrP htd'
    exact ⟨t, Finset.mem_filter.2 ⟨htP, by omega⟩, htd', htp, ht2, htn, hrP⟩
  choose! f hf using key
  let M := (2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)
  let T := P.filter (fun s => 3 ∣ s+1)
  have inj : Set.InjOn f (M : Set ℕ) := by
    intro a ha b hb eq
    obtain ⟨_, da, pr, ne2, ne3, ma⟩ := hf a ha
    obtain ⟨_, db, _, _, _, mb⟩ := hf b hb
    exact uniq (f a) pr ne2 ne3 a ma b mb da (eq ▸ db)
  have sub : M.image f ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hf x hx).1
  have low : (M.image f).card = 7 := (card_image_of_injOn inj).trans seven
  have budget := sum_budget po hP E
  let v := fun q : ℕ => (q+1).factorization 3
  have pos : ∀ q ∈ T, 1 ≤ v q := fun q h =>
    (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp (mem_filter.mp h).2
  have sh : (∑ q ∈ T, v q) ≤ 7 :=
    (sum_le_sum_of_subset (filter_subset _ _) : (∑ q ∈ T, v q) ≤ ∑ q ∈ P, v q).trans budget
  have hcount : T.card ≤ ∑ q ∈ T, v q := by simpa using Finset.sum_le_sum pos
  have hc := card_le_card sub
  have eqT : M.image f = T := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨show T.card = 7 by omega, ?_, ?_⟩
  · intro q hq h3
    have qt : q ∈ T := mem_filter.mpr ⟨hq,h3⟩
    have s := Finset.sum_le_sum (s := T.erase q) (fun j hj => pos j (mem_of_mem_erase hj))
    simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem qt] at s
    rw [← add_sum_erase T v qt] at sh
    change v q = 1
    have := pos q qt
    omega
  · intro q hq h3 u hu d
    have qt : q ∈ T := mem_filter.mpr ⟨hq,h3⟩
    rw [← eqT] at qt
    obtain ⟨r,hr,rfl⟩ := mem_image.mp qt
    obtain ⟨_, dr, fp, f2, f3, rp⟩ := hf r hr
    have eq := uniq (f r) fp f2 f3 u hu r rp d dr
    rw [eq]
    exact bigRoots r (mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩)

end OMA.BoundSevenSevenSaturation

/-! Seven distinct directly supplied ternary payers force insufficient abundancy. -/
namespace OMA.BoundSevenSevenMark
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seven_payers_impossible {p : ℕ} {Q : Finset ℕ}
    (hp : 401 ≤ p) (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q ∧ q ≠ 7)
    (E : (2 ^ p + 1) * 8192 * (∏ q ∈ Q, (q+1)) = 2 ^ (p+1) * 6561 * (∏ q ∈ Q, q))
    (hcard : (Q.filter (fun c => 3 ∣ c+1)).card ≤ 7)
    (hval : ∀ c ∈ Q, 3 ∣ c+1 → (c+1).factorization 3 = 1)
    (hlarge : ∀ c ∈ Q, 3 ∣ c+1 → ∀ u ∈ Q, c ∣ u+1 → 803 ≤ u) : False := by
  let basic (c : ℕ) : ℚ := ((c : ℚ)+1)/(c-1)
  let bare (c : ℕ) : ℚ := 1+1/(c:ℚ)
  let w (c : ℕ) : ℚ :=
    if c=3 ∨ c=7 then 1 else if 3∣c+1 then min (basic c) (bare c * (804/802)) else basic c

  have bare_nonneg (x : ℕ) : 0 ≤ bare x := by
    change 0 ≤ (1 : ℚ) + 1 / (x : ℚ)
    positivity
  have bare_one (x : ℕ) : 1 ≤ bare x := by
    change 1 ≤ (1 : ℚ) + 1 / (x : ℚ)
    exact le_add_of_nonneg_right (by positivity)
  have bounds {c : ℕ} (hc : 3 < c) (h7 : c ≠ 7) : bare c ≤ w c ∧ w c ≤ basic c := by
    have pos : (3:ℚ) < c := by exact_mod_cast hc
    have base : bare c ≤ basic c := by
      unfold bare basic
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith
    have grow : bare c ≤ bare c * (804/802) := by
      have h : 0 ≤ bare c := by try unfold bare; positivity
      linarith
    simp only [w, if_neg (show ¬ (c=3 ∨ c=7) by omega)]
    split
    · exact ⟨le_min base grow, min_le_left _ _⟩
    · exact ⟨base, le_rfl⟩

  have step {c u : ℕ} (hc : 3 < c) (h7 : c ≠ 7)
      (hu : 3 < u) (hu7 : u ≠ 7) (large : 3 ∣ c+1 → 803 ≤ u)
      (changed : w c ≠ basic c) : bare c * w u ≤ w c := by
    have hc0 : ¬(c=3 ∨ c=7) := by omega
    have hp : 3 ∣ c+1 := by
      by_contra h
      exact changed (by simp [w,hc0,h])
    have hw : w c = min (basic c) (bare c*(804/802)) := by simp [w,hc0,hp]
    rw [hw] at changed ⊢
    rcases le_total (basic c) (bare c*(804/802)) with h | h
    · exact (changed (min_eq_left h)).elim
    · rw [min_eq_right h]
      have big : (803:ℚ) ≤ u := by exact_mod_cast large hp
      have hs : basic u ≤ 804/802 := by
          unfold basic
          rw [div_le_iff₀ (by linarith)]
          linarith
      exact mul_le_mul_of_nonneg_left ((bounds hu hu7).2.trans hs) (by try unfold bare; positivity)

  let small : Finset ℕ := {5,11,23,47,191,383}

  have small_test {q : ℕ} (hq : q ≤ 400) (hp : q.Prime) (hl : 3 < q)
      (hv : (q+1).factorization 3 = 1)
      (hf : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3) : q ∈ small := by
    have cert : ∀ x : Fin 401, x.val.Prime → 3 < x.val → (x.val+1).factorization 3 = 1 →
        (∀ r ∈ (x.val+1).primeFactors, r=2 ∨ r=3) → x.val ∈ small := by
      dsimp only [small]
      decide +kernel
    exact cert ⟨q,by omega⟩ hp hl hv hf

  have payer_bound {T : Finset ℕ} (hcard : T.card ≤ 7)
      (hp : ∀ q ∈ T, q.Prime ∧ 3 < q ∧ q ≠ 7 ∧ 3 ∣ q+1 ∧ (q+1).factorization 3 = 1)
      (hf : ∀ q ∈ T, ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) :
      T.prod w ≤ (small.prod bare) * ((401/400)*(804/802))^7 := by
    let a := T.filter (· ≤ 400)
    let b := T \ a
    have aT : a ⊆ T := filter_subset _ _
    have aS : a ⊆ small := by
      intro x h
      obtain ⟨hT,hl⟩ := mem_filter.mp h
      exact small_test hl (hp x hT).1 (hp x hT).2.1 (hp x hT).2.2.2.2 (hf x hT)
    have bT : b ⊆ T := sdiff_subset
    have hn {x} (hx : x∈T) : 0 ≤ w x := by
      have h := hp x hx
      exact (show 0≤bare x by try unfold bare; positivity).trans (bounds h.2.1 h.2.2.1).1
    have cap {x} (hx : x∈T) : w x ≤ bare x*(804/802) := by
      have h := hp x hx
      simp only [w, if_neg (show ¬ (x=3 ∨ x=7) by omega), if_pos h.2.2.2.1, min_le_right]
    have norm : T.prod w ≤ (T.prod bare) * (804/802)^T.card := by
      rw [← prod_const (s:=T), ← prod_mul_distrib]
      exact prod_le_prod (fun _ h => hn h) (fun _ h => cap h)
    have pa : a.prod bare ≤ small.prod bare := prod_le_prod_of_subset_of_one_le aS
      (fun x _ => bare_nonneg x) (fun x _ _ => bare_one x)
    have pb : b.prod bare ≤ (401/400)^b.card := by
      rw [← prod_const]
      apply prod_le_prod (fun x _ => bare_nonneg x)
      intro x hx
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
      have h : 400 < x := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨ht,h⟩)
      have hq : (400:ℚ) < x := by exact_mod_cast h
      try unfold bare
      have hr : (1:ℚ)/x ≤ 1/400 := by apply one_div_le_one_div_of_le (by norm_num); linarith
      linarith
    have b7 : b.card ≤ 7 := (card_le_card bT).trans hcard
    calc
      T.prod w ≤ _ := norm
      _ = (b.prod bare * a.prod bare) * (804/802)^T.card := by rw [prod_sdiff aT]
      _ ≤ ((401/400)^7 * small.prod bare) * (804/802)^7 := by
        have hs0 : 0 ≤ small.prod bare := prod_nonneg fun x _ => bare_nonneg x
        have ha0 : 0 ≤ a.prod bare := prod_nonneg fun x _ => bare_nonneg x
        exact mul_le_mul (mul_le_mul (pb.trans (pow_le_pow_right₀ (by norm_num) b7)) pa ha0 (by positivity))
          (pow_le_pow_right₀ (by norm_num) hcard) (by positivity) (by positivity)
      _ = _ := by ring

  have hK := prime_dvd_prime_pow (e:=8) Nat.prime_three
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at hK
  obtain ⟨L, hL, leaf, bound⟩ := master_gen (fun q h => ⟨(hQ q h).1, by have := (hQ q h).2.1; omega⟩)
    hK (by decide) E w
    (fun q h => bounds (hQ q h).2.1 (hQ q h).2.2)
    (fun u hu c hc hd _ hn => step (hQ c hc).2.1 (hQ c hc).2.2 (hQ u hu).2.1 (hQ u hu).2.2
      (fun hp => hlarge c hc hp u hu hd) hn)
  let T := L.filter (fun c => 3 ∣ c+1)
  let M := L.filter (fun c => ¬3 ∣ c+1)
  have tQ : T ⊆ Q.filter (fun c => 3 ∣ c+1) := fun c hc =>
    mem_filter.mpr ⟨hL (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
  have tB := payer_bound ((card_le_card tQ).trans hcard)
    (fun c hc => by
      obtain ⟨h, d⟩ := mem_filter.mp (tQ hc)
      exact ⟨(hQ c h).1,(hQ c h).2.1,(hQ c h).2.2,d,hval c h d⟩)
    (fun c hc r hr => by
      by_cases h : r = 2
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp (leaf c (mem_filter.mp hc).1 r (Nat.prime_of_mem_primeFactors hr)
          h (Nat.dvd_of_mem_primeFactors hr))))
  have mQ : M ⊆ Q := (filter_subset _ _).trans hL
  have mB := mersenne_bound w M (fun q h => (hQ q (mQ h)).1)
    (fun q h => by
      obtain ⟨hLq,h3⟩ := mem_filter.mp h
      apply two_pow_of_no_odd_prime
      intro c hc h2 hd
      exact h3 ((mem_singleton.mp (leaf q hLq c hc h2 hd)) ▸ hd))
    (fun q h => by
      have hb := bounds (hQ q (mQ h)).2.1 (hQ q (mQ h)).2.2
      exact ⟨lt_of_lt_of_le (by try unfold bare; positivity) hb.1,hb.2⟩)
    (by dsimp only [w, basic, bare]; decide +kernel)
  have eq : T.prod w * M.prod w = L.prod w := prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at bound
  have p12 : (2:ℚ)^12 ≤ (2:ℚ)^p := pow_le_pow_right₀ (by norm_num) (by omega)
  have frac : 1 + 1/(2:ℚ)^p ≤ 4097/4096 := by
    rw [le_div_iff₀ (by norm_num)]
    norm_num at p12
    field_simp
    linarith
  have mpos : 0 ≤ M.prod w := prod_nonneg fun q h =>
    (show 0 ≤ bare q by try unfold bare; positivity).trans (bounds (hQ q (mQ h)).2.1 (hQ q (mQ h)).2.2).1
  have tpos : 0 ≤ T.prod w := prod_nonneg fun q h => by
    have hq := hQ q (mem_filter.mp (tQ h)).1
    exact (show 0 ≤ bare q by try unfold bare; positivity).trans (bounds hq.2.1 hq.2.2).1
  have tcap : 0 ≤ small.prod bare * ((401/400)*(804/802))^7 := tpos.trans tB
  have upper := calc
    (1+1/(2:ℚ)^p)*(8192/6561) * (T.prod w*M.prod w) ≤
      (4097/4096)*(8192/6561) *
        ((small.prod bare * ((401/400)*(804/802))^7) * ((w 3*w 7*w 31*w 127)*(2048/2047))) := by gcongr
    _ < 2 := by dsimp only [small, bare, w, basic]; decide +kernel
  exact (not_lt_of_ge bound) upper

end OMA.BoundSevenSevenMark

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R2

def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime → p%6=1 →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots, 2*p∣r-1 ∧ r%3=1) →
    ((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card = 1 → p≤B

def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime → p%6=1 →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots, 2*p∣r-1 ∧ r%3=1) →
    ((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card = 3 → p≤B

def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime → p%6=1 →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots, 2*p∣r-1 ∧ r%3=1) →
    ((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card = 5 → p≤B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3.H2 := by
  rintro ⟨B1,h1⟩ ⟨B3,h3⟩ ⟨B5,h5⟩
  refine ⟨max B1 (max B3 B5), ?_⟩
  intro p big pp p6 roots Q dis eleven E nr good
  have qs (q : ℕ) (hq : q ∈ Q) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support p q hq
  have pr (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 :=
    ⟨(qs q hq).1,by have := (qs q hq).2; omega,by have := (qs q hq).2; omega⟩
  have po := pp.odd_of_ne_two (by omega)
  have budget := OMA.BoundSevenErdos1052_R19count.ternary_budget (v:=1) pr E
    (by simpa using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one (Nat.odd_iff.mp po))
  have upper := OMA.BoundSevenErdos1052_R19count.count_le pr E
  obtain ⟨_,_,_,_,square,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have odd := BoundSevenElevenRootParity.count po (by omega) p6
    (fun r rp rl => square r rp (by omega) (by simp; omega))
    (fun r rp rl rd => (good r (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd,by positivity⟩,rl⟩)).2)
  let k := ((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card
  have no7 : k ≠ 7 := by
    intro hk
    have bigRoots : ∀ r ∈ roots, 803 ≤ r := by
      intro r hr
      have h := (good r hr).1
      have hrpos : 3 < r := (Finset.mem_filter.mp hr).2
      have lo := Nat.le_of_dvd (by omega : 0 < r-1) h
      omega
    obtain ⟨hc,hv,hu⟩ := OMA.BoundSevenSevenSaturation.paying po pr E bigRoots hk
    exact OMA.BoundSevenSevenMark.seven_payers_impossible big (fun q h => ⟨(qs q h).1,(qs q h).2,
      fun eq => by subst q; exact Finset.disjoint_left.mp dis h (by simp)⟩) E hc.le hv hu
  change Odd k at odd
  change k ≤ _ at upper
  obtain ⟨j,hj⟩ := odd
  rcases (show k=1 ∨ k=3 ∨ k=5 by omega) with h | h | h
  · exact (h1 p big pp p6 dis eleven E nr good h).trans (le_max_left _ _)
  · exact (h3 p big pp p6 dis eleven E nr good h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h5 p big pp p6 dis eleven E nr good h).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R2
