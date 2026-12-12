import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
Write n = 135 X, with X supported on eight primes. When some prime is at most 35, the multiples of
three up to 105 attained by subset sums of the divisors of 135
propagate through all the prime powers of X.

Otherwise abundance supplies two suitable small primes q and r.
We check the complete interval for qr by a bit mask, and use the
fact that the one-prime intervals miss no two consecutive values
to handle higher powers. A size estimate then lets us add the
remaining primes in increasing order.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470ThreeThreesOneFive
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


-- A direct bit-mask certificate for consecutive multiples of three.
private def three (l : List ℕ) (C : ℕ) : Bool :=
  let m := subsetMask l
  (List.range (C+1)).all fun i => m.testBit (3*i)

private lemma bits {l : List ℕ} {B C : ℕ} (hn : l.Nodup)
    (hd : ∀ d ∈ l, d ∣ B) (hh : three l C = true) {i : ℕ}
    (hi : i ≤ C) : Rep B (3*i) := by
  have ht := List.all_eq_true.mp hh i (List.mem_range.mpr (by omega))
  obtain ⟨t,ht',hs⟩ := subsetSum_of_testBit hn ht
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht' h)),hs⟩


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

private def Dense (B C X : ℕ) := ∀ i ≤ C*X, Rep (B*X) (3*i)

private lemma grow {B C X p : ℕ} (d : Dense B C X) (hp : 0 < p)
    (hf : ¬ p ∣ B*X) (hs : p ≤ C*X) (a : ℕ) : Dense B C (X*p^a) := by
  induction a with
  | zero => simpa using d
  | succ a ih =>
    intro i hi
    let w := p^(a+1)
    have hw : 0 < w := pow_pos hp _
    have hq : i / w ≤ C*X := (Nat.div_le_div_right (by rw [mul_assoc]; exact hi :
        i ≤ C*X*w)).trans (by rw [Nat.mul_div_cancel _ hw])
    have hr : i % w ≤ C*(X*p^a) := by
      rw [← mul_assoc]
      exact (Nat.mod_lt _ hw).le.trans (by unfold w; rw [pow_succ']; exact Nat.mul_le_mul_right _ hs)
    have hr' := ih _ hr
    rw [← mul_assoc B] at hr' ⊢
    have z := join hp hf hr' (d _ hq)
    rw [show 3 * (i % w) + p^(a+1) * (3*(i/w)) = 3*i by
      calc
        _ = 3 * (i % w + w*(i/w)) := by unfold w; ring
        _ = _ := by rw [Nat.mod_add_div]] at z
    exact z


private def seed : List ℕ := [1,3,5,9,15,27,45,135]

private lemma seed_dense : Dense 135 35 1 := by
  intro i hi
  rw [mul_one] at hi ⊢
  exact bits (l:=seed) (by decide) (by decide) (by decide +kernel) hi

-- A compressed certificate with a one at every third bit.
private def mask (k : ℕ) := ((1 : ℕ) <<< (3*k)) / 7

private lemma mask_eq (k : ℕ) : 8^k = 7 * mask k + 1 := by
  have hv : mask k = 8^k / 7 := by
    rw [mask,Nat.shiftLeft_eq,one_mul,pow_mul,show (2 : ℕ)^3 = 8 by decide]
  rw [hv]
  clear hv
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma mask_bit {i k : ℕ} (h : i < k) : (mask k).testBit (3*i) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have he : mask (k+1) = 8 * mask k + 1 := by
      have hh := mask_eq (k+1)
      rw [pow_succ] at hh
      have := mask_eq k
      omega
    rw [he]
    cases i with
    | zero => rw [mul_zero,Nat.testBit_zero,decide_eq_true_eq]; omega
    | succ i =>
      rw [Nat.mul_succ,← Nat.testBit_div_two_pow,show (8 * mask k + 1) / 2^3 = mask k by omega]
      exact ih (by omega)

private lemma mask_transfer {x k : ℕ} (h : mask k &&& x = mask k)
    {i : ℕ} (hi : i < k) : x.testBit (3*i) = true := by
  have ht := congrArg (fun y : ℕ => y.testBit (3*i)) h
  simpa [Nat.testBit_and,mask_bit hi] using ht

private def primes : List ℕ := [37,41,43,47,59,61,67,71,73,79,83,89]

private def one (q : ℕ) : List ℕ := seed ++ seed.map (q*·)
private def both (q r : ℕ) : List ℕ := one q ++ (one q).map (r*·)

private def Near (q : ℕ) : Prop :=
  ∀ i ≤ 35*q, ∃ j ≤ i, i ≤ j+1 ∧ Rep (135*q) (3*j)

private lemma near (q : ℕ) (hq : q ∈ primes) : Near q := by
  have hc : ∀ p ∈ primes, (one p).Nodup ∧ (∀ d ∈ one p, d ∣ 135*p) ∧
      mask (35*p+1) &&& (subsetMask (one p) ||| (subsetMask (one p) <<< 3)) = mask (35*p+1) :=
    by decide +kernel
  obtain ⟨hnd,hd,hm⟩ := hc q hq
  have hrep (j : ℕ) (hj : (subsetMask (one q)).testBit (3*j) = true) : Rep (135*q) (3*j) := by
    obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hnd hj
    exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩
  intro i hi
  have ht := mask_transfer hm (Nat.lt_succ_of_le hi)
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact ⟨i,le_rfl,by omega,hrep _ ht⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hl,hs⟩ := ht
  rw [show 3*i-3 = 3*(i-1) by omega] at hs
  exact ⟨i-1,by omega,by omega,hrep _ hs⟩

set_option maxHeartbeats 4000000 in
private lemma dense_pair {q r : ℕ} (hq : q ∈ primes) (hr : r ∈ primes) (hl : q ≤ 71)
    (hlt : q < r) : Dense 135 35 (q*r) := by
  have hc : ∀ p ∈ primes, ∀ t ∈ primes, p ≤ 71 → p < t →
      (both p t).Nodup ∧ (∀ d ∈ both p t, d ∣ 135*(p*t)) ∧
      mask (35*(p*t)+1) &&& subsetMask (both p t) = mask (35*(p*t)+1) := by decide +kernel
  obtain ⟨hnd,hd,hm⟩ := hc q hq r hr hl hlt
  intro i hi
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hnd (mask_transfer hm (Nat.lt_succ_of_le hi))
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private lemma scale {B y A : ℕ} (h : Rep B y) (ha : 0 < A) : Rep (B*A) (A*y) := by
  obtain ⟨t,ht,hs⟩ := h
  refine ⟨t.image (A*·),?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm B]
    exact Nat.mul_dvd_mul_left _ (ht _ hv)
  · rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h),← mul_sum,hs]

-- The previous layer covers two consecutive choices for the leading
-- digit, so a single missing term in the one-prime list causes no gap.
private lemma lift_pair {p q A : ℕ} (hp : 0 < p) (ha : 0 < A) (hnear : Near q)
    (hcop : ¬ p ∣ 135*(q*A)) (hstep : 2*p ≤ 35*q)
    (hd : Dense 135 35 (q*A*p)) (k : ℕ) : Dense 135 35 (q*A*p^(k+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using hd
  | succ k ih =>
    intro i hi
    let w := p^(k+1+1)
    let v := A*w
    have hv : 0 < v := Nat.mul_pos ha (pow_pos hp _)
    have hi' : i ≤ 35*q*v := by
      unfold v w
      simpa only [mul_assoc] using hi
    have hq : i / v ≤ 35*q :=
      (Nat.div_le_div_right hi').trans (by rw [Nat.mul_div_cancel _ hv])
    obtain ⟨j,hj,hj',hr⟩ := hnear _ hq
    have hl : j*v ≤ i := (Nat.le_div_iff_mul_le hv).mp hj
    have hu : i - j*v ≤ 35 * (q*A*p^(k+1)) := by
      have ht : i < (i/v+1)*v := by
        have he := Nat.mod_add_div i v
        have hm := Nat.mod_lt i hv
        rw [add_mul,one_mul,mul_comm (i/v)]
        omega
      have hh : i < (j+2)*v := ht.trans_le (Nat.mul_le_mul_right _ (by omega))
      rw [add_mul] at hh
      apply le_trans (by omega : i - j*v ≤ 2*v)
      calc
        2*v = (2*p)*(A*p^(k+1)) := by unfold v w; ring
        _ ≤ (35*q)*(A*p^(k+1)) := Nat.mul_le_mul_right _ hstep
        _ = _ := by ring
    have hx := ih _ hu
    have hy := scale hr ha
    rw [← mul_assoc 135] at hx ⊢
    rw [mul_assoc 135] at hy
    have hh := join hp hcop hx hy
    rw [show 3*(i-j*v) + p^(k+1+1)*(A*(3*j)) = 3*i by
      calc
        _ = 3*(i-j*v+j*v) := by unfold v w; ring
        _ = _ := by rw [Nat.sub_add_cancel hl]] at hh
    exact hh

private lemma pair_powers {q r a b : ℕ} (hq : q ∈ primes) (hr : r ∈ primes)
    (hl : q ≤ 71) (hlt : q < r) (hpr : q.Prime) (hpr' : r.Prime)
    (ha : 0 < a) (hb : 0 < b) : Dense 135 35 (q^a*r^b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hbnd : ∀ x ∈ primes, 37 ≤ x ∧ x ≤ 89 := by decide
  obtain ⟨hql,hqu⟩ := hbnd q hq
  obtain ⟨hrl,hru⟩ := hbnd r hr
  have hc : Nat.Coprime q r := (Nat.coprime_primes hpr hpr').mpr hlt.ne
  have hc135 : ∀ x ∈ primes, Nat.Coprime x 135 := by decide
  have hcq : ¬ q ∣ 135*(r*1) := hpr.coprime_iff_not_dvd.mp
    ((hc135 q hq).mul_right (by simpa using hc))
  have hd : Dense 135 35 (r*1*q) := by
    rw [mul_one,mul_comm]
    exact dense_pair hq hr hl hlt
  have hdq := lift_pair hpr.pos (by decide : 0 < 1) (near r hr) hcq (by omega) hd i
  rw [mul_one,mul_comm r,pow_succ' q] at hdq
  have hcr : ¬ r ∣ 135*(q*q^i) := hpr'.coprime_iff_not_dvd.mp
    ((hc135 r hr).mul_right (hc.symm.mul_right (hc.symm.pow_right i)))
  rw [pow_succ' q]
  exact lift_pair hpr'.pos (pow_pos hpr.pos i) (near q hq) hcr (by omega) hdq j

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
    Nat.Coprime (3^3*5^e) p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 3)
    (((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)).pow_left e)

-- The size cap gives p ≤ 35 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (P : Finset ℕ) (hne : P.Nonempty) (hP : P ⊆ S) (hseed : Dense 135 35 (∏ p ∈ P, p^f p))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 7500000000000000000) :
    Dense 135 35 (∏ r ∈ S, r^f r) := by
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
      have hh : Dense 135 35 X := by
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
      have hstep : p ≤ 35*X := by
        have ht0 : 0 < T.card := card_pos.mpr (hne.mono hpT)
        by_contra! h
        have hn : minprod T.card * (35*minprod T.card)^(8-T.card) ≤ 7500000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(8-S.card) ≤ 7500000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 0 < i.val → 7500000000000000000 < minprod i.val * (35*minprod i.val)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 0 < T.card; omega))
      have hcop : p.Coprime (135*X) := by
        apply Nat.Coprime.mul_right (coprime_base hpr (hp p hm).2 1).symm
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      exact grow hh hpr.pos (hpr.coprime_iff_not_dvd.mp hcop) hstep (f p)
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

-- Removing 53 still leaves two small primes, one of them at most
-- 71. This avoids the gaps in the seed lists for (41,53) and some
-- pairs where both primes exceed 71.
private lemma choose_small {T : Finset ℕ} (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 37 ≤ p) (R : ℕ)
    (ha : (T.card = 8 ∧ R = 72 ∧
            9*(∏ p ∈ T, p^f p) < 8*(∏ p ∈ T, sigma 1 (p^f p))) ∨
          (T.card = 7 ∧ R = 89 ∧
            324*(∏ p ∈ T, p^f p) < 296*(∏ p ∈ T, sigma 1 (p^f p)))) :
    ∃ p ∈ T, p ≤ R ∧ p ≠ 53 := by
  by_contra! h
  let U := T.filter (· = 53)
  have hu : U ⊆ T := filter_subset _ _
  have hs : U ⊆ ({53} : Finset ℕ) :=
    fun _ hm => mem_singleton.mpr (mem_filter.mp hm).2
  have hc : U.card ≤ 1 := card_le_card hs
  have hU := sp_prod U f 52 (fun p hm => by
    rw [(mem_filter.mp hm).2]
    decide)
  have hV := sp_prod (T \ U) f R (fun p hm => by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hm
    exact ⟨(hp p ht).1,le_of_not_gt (fun hh =>
      hn (mem_filter.mpr ⟨ht,h p ht (by omega)⟩))⟩)
  have he := Nat.mul_le_mul hV hU
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm _ _ (53^U.card),prod_sdiff hu,
    prod_sdiff hu,card_sdiff_of_subset hu] at he
  have hcard : U.card = 0 ∨ U.card = 1 := by omega
  clear * - ha he hcard
  rcases ha with ⟨ht,rfl,ht'⟩ | ⟨ht,rfl,ht'⟩ <;> rcases hcard with h | h <;>
    rw [ht,h] at he <;> omega

private lemma two_primes {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 37 ≤ p) (f : ℕ → ℕ)
    (ha : 9*(∏ p ∈ S, p^f p) < 8*(∏ p ∈ S, sigma 1 (p^f p))) :
    ∃ q ∈ S, ∃ r ∈ S, q ∈ primes ∧ r ∈ primes ∧ q ≤ 71 ∧ q < r := by
  obtain ⟨q,hq,hq72,hq53⟩ := choose_small f hp 72 (Or.inl ⟨hc,rfl,ha⟩)
  have hq71 : q ≤ 71 := by
    obtain ⟨hpr,hl⟩ := hp q hq
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    omega
  let T := S.erase q
  have ht : T ⊆ S := erase_subset _ _
  have ht7 : T.card = 7 := by have h : T.card+1 = S.card := card_erase_add_one hq; omega
  have hb : 324*(∏ p ∈ T, p^f p) < 296*(∏ p ∈ T, sigma 1 (p^f p)) := by
    have hq' := sp_power (R:=36) (hp q hq).1 (hp q hq).2 (f q)
    let X := ∏ p ∈ T, p^f p
    let Y := ∏ p ∈ T, sigma 1 (p^f p)
    rw [← mul_prod_erase S (fun p => p^f p) hq,
      ← mul_prod_erase S (fun p => sigma 1 (p^f p)) hq] at ha
    apply Nat.lt_of_mul_lt_mul_left (a:=q^f q)
    calc
      q^f q * (324*X) = 36 * (9 * (q^f q * X)) := by ring
      _ < 36 * (8 * (sigma 1 (q^f q) * Y)) := Nat.mul_lt_mul_of_pos_left ha (by decide)
      _ = 8 * (36 * sigma 1 (q^f q)) * Y := by ring
      _ ≤ 8 * (37 * q^f q) * Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq')
      _ = _ := by unfold Y; ring
  obtain ⟨r,hr,hr89,hr53⟩ := choose_small f (T:=T) (fun p hm => hp p (ht hm))
    89 (Or.inr ⟨ht7,rfl,hb⟩)
  have hm : ∀ i : Fin 90, i.val.Prime → 37 ≤ i.val → i.val ≠ 53 → i.val ∈ primes :=
    by decide
  have hqp : q ∈ primes := hm ⟨q,by omega⟩ (hp q hq).1 (hp q hq).2 hq53
  have hrp : r ∈ primes := hm ⟨r,by omega⟩ (hp r (ht hr)).1 (hp r (ht hr)).2 hr53
  have hne : r ≠ q := (mem_erase.mp hr).1
  by_cases hlt : q < r
  · exact ⟨q,hq,r,ht hr,hqp,hrp,hq71,hlt⟩
  exact ⟨r,ht hr,q,hq,hrp,hqp,by omega,by omega⟩

set_option maxHeartbeats 1100000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn ho ha hdef h3 hcard _ _ h5 h7 _ _ hv3 h25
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
  change f 3 = 3 at hv3
  have hv5 : f 5 = 1 := by
    have hlo : 0 < f 5 := Nat.prime_five.factorization_pos_of_dvd hn0.ne' h5
    have hhi : ¬ 2 ≤ f 5 :=
      fun h => h25 ((Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mpr h)
    omega
  have heq : n = 135*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 135 := by
      simp [A,hv3,hv5]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime 135 X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 1).pow_right _)
  have hs : sigma 1 n = 240 * sigma 1 X := by
    have hs135 : sigma 1 135 = 240 := by
      rw [show 135 = 3^3*5^1 by decide,isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (5^1)),sigma_one_apply_prime_pow Nat.prime_three,
        sigma_one_apply_prime_pow Nat.prime_five]
      decide
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,hs135]
  have hd : Dense 135 35 X := by
    have hlim (P : Finset ℕ) (p : ℕ) (_hm : p ∈ S \ P) :
        (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 7500000000000000000 := by
      rw [hc,Nat.sub_self,pow_zero,mul_one]
      change X ≤ _
      omega
    by_cases hsm : ∃ p ∈ S, p ≤ 35
    · obtain ⟨p,hm,hl⟩ := hsm
      apply dense_all S hc.le f hp hf {p} (singleton_nonempty _) (singleton_subset_iff.mpr hm)
        _ (hlim _)
      rw [prod_singleton]
      have hpr := (hp p hm).1
      simpa only [one_mul] using grow seed_dense hpr.pos
        (hpr.coprime_iff_not_dvd.mp (coprime_base hpr (hp p hm).2 1).symm)
        hl (f p)
    have h37 (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 37 ≤ p := by
      obtain ⟨hpr,hl⟩ := hp p hm
      have hlo : ¬ p ≤ 35 := fun h => hsm ⟨p,hm,h⟩
      obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨hpr,by omega⟩
    have hratio : 9*X < 8*(∏ p ∈ S, sigma 1 (p^f p)) := by
      have hprod : sigma 1 X = ∏ p ∈ S, sigma 1 (p^f p) :=
        isMultiplicative_sigma.map_prod (fun p => p^f p) S
          (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
      have hsa : 2*n < sigma 1 n := by
        rw [sigma_one_apply]
        exact Nat.abundant_iff_sum_divisors.mp ha
      rw [← hprod]
      omega
    obtain ⟨q,hq,r,hr,hqp,hrp,hl,hlt⟩ := two_primes hc h37 f hratio
    let P : Finset ℕ := {q,r}
    have hP : P ⊆ S := insert_subset hq (singleton_subset_iff.mpr hr)
    apply dense_all S hc.le f hp hf P ⟨q,mem_insert_self _ _⟩ hP _ (hlim P)
    unfold P
    rw [prod_insert (by simp [hlt.ne] : q ∉ ({r} : Finset ℕ)),prod_singleton]
    exact pair_powers hqp hrp hl hlt (hp q hq).1 (hp r hr).1 (hf q hq) (hf r hr)
  let e := sigma 1 n - 2*n
  have he : e < 10*X := by
    have hcop' : Nat.Coprime 3 (5*X) := Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right (fun p hm =>
        ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
          (by have := (hp p hm).2; omega)).pow_right _))
    exact (excess_bound hn0 hdef Nat.prime_three (by decide : 0 < 3) hcop'
      (by rw [heq]; ring)).trans_eq (by ring)
  have hm : e%3 = 0 := by unfold e; omega
  have ht := hd (e/3) (by omega)
  rw [show 3*(e/3) = e by omega,← heq] at ht
  exact abundant_cover ha (show e = _ from rfl) (by omega) ht

end OMA.E470ThreeThreesOneFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.E470ThreeThreesOneFive.solve_all
