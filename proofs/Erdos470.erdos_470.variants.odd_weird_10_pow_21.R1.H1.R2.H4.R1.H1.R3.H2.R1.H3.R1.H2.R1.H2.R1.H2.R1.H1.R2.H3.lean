import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
For n = 9 · 5^b · X with b ≥ 2 we show that, apart from 2 and 22,
all possible excesses are attained by subsets of divisors of 225 X.
First, at least two primes in X have odd exponent, so the excess
is 2 modulo 4. The smallest prime q in X is at most 61 by abundance.
For each such q we check the sums available for 225 q. They contain
the whole interval [196,140q], all but the specified exceptions below
196 in the required residue class, and have no consecutive omissions
from zero to 140q. These properties propagate up the prime powers.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470TwoThreesInterval
open Finset ArithmeticFunction

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- Add one more p-adic layer. A divisor from the new layer is
-- divisible by p^(a+1), which no divisor from a previous layer is.
private lemma join {M p a x y : ℕ} (hp : 0 < p) (hf : ¬ p ∣ M)
    (hx : Rep (M*p^a) x) (hy : Rep M y) :
    Rep (M*p^(a+1)) (x + p^(a+1)*y) := by
  obtain ⟨t,ht,st⟩ := hx
  obtain ⟨u,hu,su⟩ := hy
  have hdis : Disjoint t (u.image (p^(a+1)*·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
    have hh := (dvd_mul_right (p^(a+1)) v).trans (ht _ hd)
    rw [pow_succ,mul_comm M] at hh
    exact hf (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) hh)
  refine ⟨t ∪ u.image (p^(a+1)*·),?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · rw [pow_succ,← mul_assoc]
      exact (ht d hd).trans (dvd_mul_right _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm M]
    exact Nat.mul_dvd_mul_left _ (hu _ hv)
  · rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
        (pow_pos hp (a+1)) h), ← mul_sum, st, su]

private def Near (X : ℕ) := ∀ i ≤ 140*X, ∃ j ≤ i, i ≤ j+1 ∧ Rep (225*X) j

private structure Dense (X : ℕ) : Prop where
  near : Near X
  low : ∀ i < 196, i%4 = 2 → i ≠ 2 → i ≠ 22 → Rep (225*X) i
  high : ∀ i ≤ 140*X, 196 ≤ i → Rep (225*X) i

private def seed : List ℕ := [1,3,5,9,15,25,45,75,225]
private def block (q : ℕ) := seed ++ seed.map (q*·)

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private lemma near_one : Near 1 := by
  intro i hi
  have hh : ∀ j : Fin 141, (subsetMask seed ||| (subsetMask seed <<< 1)).testBit j.val =
      true := by decide +kernel
  have ht := hh ⟨i,by omega⟩
  change (subsetMask seed ||| (subsetMask seed <<< 1)).testBit i = true at ht
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact ⟨i,le_rfl,by omega,from_bits (by decide) (by decide) ht⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ⟨i-1,by omega,by omega,from_bits (by decide) (by decide) ht.2⟩

-- Test the required bits of the mask at once.
private def valid (q : ℕ) : Prop :=
  (block q).Nodup ∧ (∀ d ∈ block q, d ∣ 225*q) ∧
  (∀ i : Fin 196, i.val%4 = 2 → i.val ≠ 2 → i.val ≠ 22 →
    (subsetMask (block q)).testBit i.val = true) ∧
  ((subsetMask (block q) ||| (subsetMask (block q) <<< 1)) &&&
      ((1 <<< 196)-1) = (1 <<< 196)-1) ∧
  ((subsetMask (block q) ||| ((1 <<< 196)-1)) &&&
      ((1 <<< (140*q+1))-1) = (1 <<< (140*q+1))-1)

private instance (q : ℕ) : Decidable (valid q) := by unfold valid; infer_instance

private lemma mask_transfer {x i k : ℕ} (h : x &&& ((1 <<< k)-1) = (1 <<< k)-1)
    (hi : i < k) : x.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi] using ht

set_option maxHeartbeats 1500000 in
private lemma prime_dense {q : ℕ} (hp : q.Prime) (hl : 11 ≤ q) (hu : q ≤ 61) : Dense q := by
  have hh : ∀ p : Fin 62, p.val.Prime → 11 ≤ p.val → valid p.val := by decide +kernel
  have hv : valid q := hh ⟨q,by omega⟩ hp hl
  obtain ⟨hnd,hd,hs,hn,hh⟩ := hv
  have high (i : ℕ) (hi : i ≤ 140*q) (hb : 196 ≤ i) : Rep (225*q) i := by
    have ht := mask_transfer hh (Nat.lt_succ_of_le hi)
    apply from_bits hnd hd
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hb),Bool.or_false] at ht
    exact ht
  refine ⟨?_,fun i hi h h2 h22 => from_bits hnd hd (hs ⟨i,hi⟩ h h2 h22),high⟩
  intro i hi
  by_cases h : i < 196
  · have ht := mask_transfer hn h
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact ⟨i,le_rfl,by omega,from_bits hnd hd ht⟩
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨i-1,by omega,by omega,from_bits hnd hd ht.2⟩
  exact ⟨i,le_rfl,by omega,high i hi (by omega)⟩

private lemma extend {X p a : ℕ} (hn : Near X) (hp : 0 < p) (hcop : ¬ p ∣ 225*X)
    (hbound : p ≤ 61*X) (hsize : 11 ≤ X*p^a)
    (hd : Dense (X*p^a)) : Dense (X*p^(a+1)) := by
  let w := p^(a+1)
  have hw : 0 < w := pow_pos hp _
  have hmon {i : ℕ} (h : Rep (225*(X*p^a)) i) : Rep (225*(X*w)) i := by
    obtain ⟨t,ht,hs⟩ := h
    have hu : 225*(X*p^a) ∣ 225*(X*w) := Nat.mul_dvd_mul_left _
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (Nat.le_succ a)))
    exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
  have high (i : ℕ) (hi : i ≤ 140*(X*w)) (hl : 196 ≤ i) : Rep (225*(X*w)) i := by
    have hq : (i-196)/w ≤ 140*X := by
      rw [← mul_assoc] at hi
      exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hw])
    obtain ⟨j,hj,hj',hr⟩ := hn _ hq
    have hjw : j*w ≤ i-196 := (Nat.le_div_iff_mul_le hw).mp hj
    have hu : i - j*w ≤ 140*(X*p^a) := by
      have ht : i-196 < ((i-196)/w+1)*w := by
        have he := Nat.mod_add_div (i-196) w
        have hm := Nat.mod_lt (i-196) hw
        rw [add_mul,one_mul,mul_comm ((i-196)/w)]
        omega
      have hh := ht.trans_le (Nat.mul_le_mul_right w (by omega : (i-196)/w+1 ≤ j+2))
      rw [add_mul] at hh
      have he : w ≤ 61*(X*p^a) := by
        unfold w
        rw [pow_succ',← mul_assoc]
        exact Nat.mul_le_mul_right _ hbound
      omega
    have hx := hd.high _ hu (by omega)
    rw [← mul_assoc 225] at hx ⊢
    have hh := join hp hcop hx hr
    rw [show i-j*w + p^(a+1)*j = i by change i-j*w+w*j=i; rw [mul_comm w]; omega] at hh
    exact hh
  refine ⟨?_,fun i hi hm h2 h22 => hmon (hd.low i hi hm h2 h22),high⟩
  intro i hi
  by_cases h : 196 ≤ i
  · exact ⟨i,le_rfl,by omega,high i hi h⟩
  obtain ⟨j,hj,hl,ht⟩ := hd.near i (by omega)
  exact ⟨j,hj,hl,hmon ht⟩

private lemma grow {X p : ℕ} (hd : Dense X) (hl : 11 ≤ X) (hp : 0 < p)
    (hcop : ¬ p ∣ 225*X) (hbound : p ≤ 61*X) (a : ℕ) : Dense (X*p^a) := by
  induction a with
  | zero => simpa using hd
  | succ a ih =>
    apply extend hd.near hp hcop hbound _ ih
    exact hl.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _))

private lemma start {p a : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hu : p ≤ 61) (ha : 0 < a) :
    Dense (p^a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hcop : ¬ p ∣ 225*1 := by
    intro h
    have hh : ∀ i : Fin 62, i.val.Prime → 11 ≤ i.val → ¬ i.val ∣ 225 := by decide
    exact hh ⟨p,by omega⟩ hp hl h
  induction k with
  | zero => simpa using prime_dense hp hl hu
  | succ k ih =>
    have hh := extend (a:=k+1) near_one hp.pos hcop hu
      (by rw [one_mul]; exact hl.trans (Nat.le_self_pow (by omega) p))
      (by simpa using ih)
    simpa using hh

-- Compare the product of seven primes to the seven smallest possible.
private def low : Finset ℕ := {11,13,17,19,23,29,31}
private def minprod (i : ℕ) := if i = 7 then 955049953 else 11^i

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  apply le_trans _ (prod_le_prod (s:=T) (f:=fun p => p) (fun _ _ => Nat.zero_le _)
      (fun p hm => Nat.le_self_pow (hf p hm).ne' p))
  unfold minprod
  split
  next hc =>
    let U := T ∩ low
    have hu : U ⊆ T := inter_subset_left
    have hv : U ⊆ low := inter_subset_right
    have he : (T \ U).card = (low \ U).card := by
      rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv,hc,show low.card = 7 by decide]
    apply le_trans (by decide : 955049953 ≤ ∏ p ∈ low, p)
    rw [← prod_sdiff hv,← prod_sdiff hu]
    apply Nat.mul_le_mul_right
    apply le_trans (b := 31^(low \ U).card)
    · rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
        (by decide : ∀ x ∈ low, x ≤ 31) p (mem_sdiff.mp hm).1)
    rw [← he,← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    obtain ⟨h,hn⟩ := mem_sdiff.mp hm
    obtain ⟨hpr,hl⟩ := hp p h
    by_contra! hh
    have ht : ∀ i : Fin 31, i.val.Prime → 11 ≤ i.val → i.val ∈ low := by decide
    exact hn (mem_inter.mpr ⟨h,ht ⟨p,hh⟩ hpr hl⟩)
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => (hp p hm).2)

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (e : ℕ) :
    Nat.Coprime (3^2*5^e) p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 2)
    (((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)).pow_left e)

-- The size cap gives p ≤ 50 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (P : Finset ℕ) (hne : P.Nonempty) (hP : P ⊆ S) (hseed : Dense (∏ p ∈ P, p^f p))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 4500000000000000000) :
    Dense (∏ r ∈ S, r^f r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : (S \ P).Nonempty
    · let p := (S \ P).max' hs
      have hm' : p ∈ S \ P := (S \ P).max'_mem hs
      have hm : p ∈ S := (mem_sdiff.mp hm').1
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hm
      let X := ∏ r ∈ T, r^f r
      have he : p^f p * X = ∏ r ∈ S, r^f r := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpf : p ≤ p^f p := Nat.le_self_pow (hf p hm).ne' p
      have hpT : P ⊆ T := by
        intro x hx
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hm').2 (h ▸ hx),hP hx⟩
      have hh : Dense X := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) hpT ?_
        intro r hr
        have hr' : r ∈ S \ P :=
          mem_sdiff.mpr ⟨hT (mem_sdiff.mp hr).1,(mem_sdiff.mp hr).2⟩
        rw [show 8-T.card = 8-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (((S \ P).le_max' r hr').trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r hr')
      have hl : minprod T.card ≤ X := product_floor T f (fun r hr => hp r (hT hr))
        (fun r hr => hf r (hT hr))
      have hstep : p ≤ 50*X := by
        have ht0 : 0 < T.card := card_pos.mpr (hne.mono hpT)
        by_contra! h
        have hn : minprod T.card * (50*minprod T.card)^(8-T.card) ≤ 4500000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(8-S.card) ≤ 4500000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 0 < i.val → 4500000000000000000 < minprod i.val * (50*minprod i.val)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 0 < T.card; omega))
      have hcop : p.Coprime (225*X) := by
        apply Nat.Coprime.mul_right (coprime_base hpr (hp p hm).2 2).symm
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hsize : 11 ≤ X := by
        have ht : 0 < T.card := card_pos.mpr (hne.mono hpT)
        apply le_trans _ hl
        unfold minprod
        split
        · decide
        exact Nat.le_self_pow ht.ne' _
      exact grow hh hsize hpr.pos (hpr.coprime_iff_not_dvd.mp hcop) (by omega) (f p)
    · have he : S = P := Subset.antisymm (by
        intro x hx
        by_contra hn
        exact hs ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩) hP
      rwa [he]

private lemma excess_bound {n p m a : ℕ} (hn : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (ha : 0 < a) (hc : p.Coprime m) (he : n = p^a*m) :
    sigma 1 n - 2*n < 2*m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have heq : n = p*(p^k*m) := by rw [he,pow_succ',mul_assoc]
  have hd : p^k*m ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hx := Nat.pos_of_dvd_of_pos hd hn
  have hlt : p^k*m < n := heq.symm ▸ lt_mul_of_one_lt_left hx hp.one_lt
  have hm : m ∣ p^k*m := dvd_mul_left _ _
  have hs (d : ℕ) (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2*d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right (hdef d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _
  have hs1 := hs m (hm.trans hd) ((Nat.le_of_dvd hx hm).trans_lt hlt)
  have hs2 := Nat.mul_lt_mul_of_pos_left (hs _ hd hlt) hp.pos
  rw [show p*(2*(p^k*m)) = 2*n by rw [heq]; ring] at hs2
  have hw : sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ']
    simp only [pow_succ',pow_zero, mul_sum]
  have hh : sigma 1 n = p*sigma 1 (p^k*m) + sigma 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1)),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k),hw]
    ring
  clear * - hs1 hs2 hh
  omega

private lemma abundant_cover {n e : ℕ} (ha : n.Abundant) (he : e = sigma 1 n - 2*n)
    (hl : e < n) (hr : Rep n e) : n.Pseudoperfect := by
  obtain ⟨t,ht,hst⟩ := hr
  apply pseudoperfect_of_excess_subset ha _ (hst.trans he)
  intro d htd
  have hle : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  exact Nat.mem_properDivisors.mpr ⟨ht d htd,hle.trans_lt hl⟩

-- A common lower bound R+1 for the primes bounds each divisor-sum ratio by (R+1)/R.
private lemma sp_power {p R : ℕ} (hp : p.Prime) (h : R + 1 ≤ p) (k : ℕ) :
    R * sigma 1 (p^k) ≤ (R+1) * p^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have hl := Nat.mul_le_mul_right (p^k) h
    nlinarith only [hl, ih]

private lemma sp_prod (T : Finset ℕ) (f : ℕ → ℕ) (R : ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ R+1 ≤ p) :
    R^T.card * (∏ p ∈ T, sigma 1 (p^f p)) ≤ (R+1)^T.card * (∏ p ∈ T, p^f p) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => sp_power (h p hp).1 (h p hp).2 (f p))

private def first : Finset ℕ := {67,71,73,79,83,89,97,101}

-- The product of p/(p-1) is largest on the first eight eligible
-- primes. Compare the two set differences using 101/100.
private lemma minimum {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ)
    (ha : 72*(∏ p ∈ S, p^f p) < 65*(∏ p ∈ S, sigma 1 (p^f p))) :
    ∃ p ∈ S, p ≤ 61 := by
  by_contra! h
  let C := S ∩ first
  let U := first \ C
  let V := S \ C
  have hs : C ⊆ S := inter_subset_left
  have ht : C ⊆ first := inter_subset_right
  have he : V.card = U.card := by
    unfold V U
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,hc,show first.card = 8 by decide]
  have hV := sp_prod V f 100 (fun p hm => by
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hm
    refine ⟨(hp p hp').1,?_⟩
    by_contra! hh
    have hh' : ∀ i : Fin 101, i.val.Prime → 61 < i.val → i.val ∈ first := by decide
    exact hn (mem_inter.mpr ⟨hp',hh' ⟨p,hh⟩ (hp p hp').1 (h p hp')⟩))
  rw [he] at hV
  have hU : (∏ p ∈ U, (p-1)) * 101^U.card ≤ (∏ p ∈ U, p) * 100^U.card := by
    rw [← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    have hl := (by decide : ∀ i ∈ first, i ≤ 101) p (mem_sdiff.mp hm).1
    omega
  have hUV : (∏ p ∈ U, (p-1))*(∏ p ∈ V, sigma 1 (p^f p)) ≤
      (∏ p ∈ U, p)*(∏ p ∈ V, p^f p) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^U.card)
    calc
      _ = (∏ p ∈ U, (p-1))*(100^U.card * ∏ p ∈ V, sigma 1 (p^f p)) := by ring
      _ ≤ (∏ p ∈ U, (p-1))*(101^U.card * ∏ p ∈ V, p^f p) := Nat.mul_le_mul_left _ hV
      _ = ((∏ p ∈ U, (p-1))*101^U.card) * ∏ p ∈ V, p^f p := by rw [mul_assoc]
      _ ≤ ((∏ p ∈ U, p)*100^U.card) * ∏ p ∈ V, p^f p := Nat.mul_le_mul_right _ hU
      _ = _ := by ring
  have hC : (∏ p ∈ C, (p-1))*(∏ p ∈ C, sigma 1 (p^f p)) ≤
      (∏ p ∈ C, p)*(∏ p ∈ C, p^f p) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    obtain ⟨hpr,hl⟩ := hp p (hs hm)
    have hh := sp_power (R:=p-1) hpr (by omega) (f p)
    rwa [show p-1+1 = p by omega] at hh
  have hh := Nat.mul_le_mul hUV hC
  unfold U V at hh
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (∏ p ∈ first \ C, p),
    prod_sdiff ht,prod_sdiff ht,prod_sdiff hs,prod_sdiff hs,
    show (∏ p ∈ first, (p-1)) = 1797367283712000 by decide,
    show (∏ p ∈ first, p) = 1985383050388741 by decide] at hh
  clear * - ha hh
  omega

private lemma even_sigma {p k : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (ho : Odd k) :
    2 ∣ sigma 1 (p^k) := by
  have h (a : ℕ) : (∑ i ∈ range a, p^i)%2 = a%2 := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hu : Odd (p^a) := (hp.odd_of_ne_two (by omega)).pow
      obtain ⟨j,hj⟩ := hu
      rw [sum_range_succ,Nat.add_mod,ih]
      omega
  rw [sigma_one_apply_prime_pow hp]
  apply Nat.dvd_of_mod_eq_zero
  rw [h]
  obtain ⟨j,hj⟩ := ho
  omega

-- Seven squared primes already exceed the cap. Thus at least
-- two of the eight primes have odd exponent.
private lemma four {S : Finset ℕ} (hc : S.card = 8) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hn : 225 * (∏ p ∈ S, p^f p) < 10^21) : 4 ∣ sigma 1 (∏ p ∈ S, p^f p) := by
  have other (q : ℕ) (hq : q ∈ S) : ∃ p ∈ S.erase q, Odd (f p) := by
    by_contra! h
    let T := S.erase q
    have ht : T ⊆ S := erase_subset _ _
    have ht7 : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
    have hl := product_floor T (fun _ => 1) (fun p hm => hp p (ht hm)) (fun _ _ => by decide)
    simp only [minprod,ht7,if_true,pow_one] at hl
    have hh : (∏ p ∈ T, p)^2 ≤ ∏ p ∈ T, p^f p := by
      rw [← prod_pow]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hm
      have h1 : f p ≠ 1 := fun he => h p hm (he.symm ▸ odd_one)
      have h0 := hf p (ht hm)
      exact Nat.pow_le_pow_right (hp p (ht hm)).1.pos (by omega)
    have hq' : 11 ≤ q^f q := (hp q hq).2.trans (Nat.le_self_pow (hf q hq).ne' _)
    have hu := Nat.mul_le_mul hq' ((Nat.pow_le_pow_left hl 2).trans hh)
    unfold T at hu
    rw [mul_prod_erase S (fun p => p^f p) hq] at hu
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨p,hp',hop⟩ := other x hx
  have hm : p ∈ S := mem_of_mem_erase hp'
  obtain ⟨q,hq,hoq⟩ := other p hm
  rw [isMultiplicative_sigma.map_prod (fun p => p^f p) S
    (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]
  rw [← mul_prod_erase S (fun p => sigma 1 (p^f p)) hm]
  exact Nat.mul_dvd_mul (even_sigma (hp p hm).1 (hp p hm).2 hop)
    ((even_sigma (hp q (mem_of_mem_erase hq)).1 (hp q (mem_of_mem_erase hq)).2 hoq).trans
      (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hq))

private lemma arithmetic_gap {m n : ℕ} (ho : Odd n) (ha : 2*n < m)
    (h4 : 4 ∣ m) (h2 : m ≠ 2*n+2) (h22 : m ≠ 2*n+22) :
    (m-2*n)%4 = 2 ∧ m-2*n ≠ 2 ∧ m-2*n ≠ 22 := by
  obtain ⟨k,hk⟩ := ho
  have he : (m-2*n) + 2 + 4*k = m := by omega
  have hz : (m-2*n+2)%4 = 0 := by
    rw [← Nat.add_mul_mod_self_left (m-2*n+2) 4 k,he]
    exact Nat.mod_eq_zero_of_dvd h4
  omega

set_option maxHeartbeats 1100000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro n hn ho ha hdef h3 hcard _ _ h5 h7 _ _ hv3 h25 hgap2 hgap22
  have hn0 := ho.pos
  let A : Finset ℕ := {3,5}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 2 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hm,hex⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 11, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 7 := by
      unfold A; decide
    rcases hs ⟨p,hlt⟩ hpr hex with h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  change f 3 = 2 at hv3
  let b := f 5
  have hb2 : 2 ≤ b := (Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mp h25
  have heq : n = 9 * 5^b * X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 9*5^b := by simp [A,hv3,b]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime (9*5^b) X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 b).pow_right _)
  have hs : sigma 1 n = 13 * sigma 1 (5^b) * sigma 1 X := by
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b)]
    rw [show 9 = 3^2 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    rfl
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hmin : ∃ p ∈ S, p ≤ 61 := by
    apply minimum hc hp f
    have hprod : sigma 1 X = ∏ p ∈ S, sigma 1 (p^f p) :=
      isMultiplicative_sigma.map_prod (fun p => p^f p) S
        (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
    rw [← hprod]
    have hh := sp_power (R:=4) Nat.prime_five (by decide) b
    apply Nat.lt_of_mul_lt_mul_left (a:=5^b)
    calc
      5^b * (72*X) = 4*(2*n) := by rw [heq]; ring
      _ < 4*sigma 1 n := Nat.mul_lt_mul_of_pos_left hsa (by decide)
      _ = 13 * (4 * sigma 1 (5^b)) * sigma 1 X := by rw [hs]; ring
      _ ≤ 13 * (5 * 5^b) * sigma 1 X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by unfold X; ring
  have hdvd : 225*X ∣ n := by
    rw [heq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hb2)) (dvd_refl X)
  have hcap : 225*X < 10^21 := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
  have hd : Dense X := by
    obtain ⟨p,hm,hl⟩ := hmin
    apply dense_all S hc.le f hp hf {p} (singleton_nonempty _) (singleton_subset_iff.mpr hm)
    · rw [prod_singleton]
      exact start (hp p hm).1 (hp p hm).2 hl (hf p hm)
    intro q _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    change X ≤ _
    omega
  let e := sigma 1 n - 2*n
  have he : e < 18*X := by
    have hcop' : Nat.Coprime 5 (9*X) := Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right (fun p hm =>
        ((Nat.coprime_primes Nat.prime_five (hp p hm).1).mpr
          (by have := (hp p hm).2; omega)).pow_right _))
    exact (excess_bound hn0 hdef Nat.prime_five (by omega : 0 < b) hcop'
      (by rw [heq]; ring)).trans_eq (by ring)
  have h4 : 4 ∣ sigma 1 n := by
    rw [hs]
    exact dvd_mul_of_dvd_right (four hc hp f hf hcap) _
  obtain ⟨hm,he2,he22⟩ := arithmetic_gap ho hsa h4 hgap2 hgap22
  have hre : Rep (225*X) e := by
    by_cases hl : e < 196
    · exact hd.low e hl hm he2 he22
    exact hd.high e (by clear * - he; omega) (by omega)
  obtain ⟨t,ht,hsum⟩ := hre
  apply abundant_cover ha (show e = _ from rfl)
  · have := Nat.le_of_dvd hn0 hdvd
    omega
  exact ⟨t,fun d hm => (ht d hm).trans hdvd,hsum⟩

end OMA.E470TwoThreesInterval

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H3 := OMA.E470TwoThreesInterval.solve_all
