import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
For n = 3^a 7^b 11^c X, X a product of seven distinct prime powers
with primes ≥ 17, start with 9 · 7^i · 11^j for i,j ∈ {1,2}.
The divisors realize all sums in [60, max(495, 2·7^i·11^j)]
and the only missing even sums below 60 are 2, 6 and 26.
No three successive sums are missing. This allows the interval
to be propagated up all prime powers of X. Any remaining factor
7^(b-i) 11^(c-j) can then be added as one block.
The resulting interval reaches 2·7^b·11^c X, an upper bound on
the excess by deficiency of n/3 and of n/3^a.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
/-
For the gaps 2, 6, 26 of the divisor sums of 693, keep track of
the equation a · σ(X) = b · X + e. Here a is the product of
the known divisor sums and b twice the product of the corresponding
prime powers. The inequality b X < 2 · 10^21 is preserved at each step.

A geometric-mean bound on any subset of the remaining primes bounds
the possible powers of a repeated prime. These are tried first, then
the squarefree case is treated by a scan in increasing order. In that
case 2^r divides σ(X), where r is the number of remaining primes,
and if 3 divides a, then all these primes are 1 modulo 3, giving
a further congruence modulo 9. Euclidean division excludes solutions
of the linear equation inside the resulting size bounds.
-/
namespace OMA.E470NoFive693
open Finset ArithmeticFunction

private def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → 11 ∣ n → ¬ 13 ∣ n →
    ArithmeticFunction.sigma 1 n ≠ 2*n+2 → ArithmeticFunction.sigma 1 n ≠ 2*n+6 →
    ArithmeticFunction.sigma 1 n ≠ 2*n+26 → n.Pseudoperfect

private def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → 11 ∣ n → ¬ 13 ∣ n →
    ArithmeticFunction.sigma 1 n ≠ 2*n+2 ∧ ArithmeticFunction.sigma 1 n ≠ 2*n+6 ∧
    ArithmeticFunction.sigma 1 n ≠ 2*n+26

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

private def Near (B C X : ℕ) := ∀ i ≤ C*X, ∃ j ≤ i, i ≤ j+2 ∧ Rep (B*X) j

private structure Dense (B C X : ℕ) : Prop where
  near : Near B C X
  low : ∀ i < 60, i%2 = 0 → i ≠ 2 → i ≠ 6 → i ≠ 26 → Rep (B*X) i
  high : ∀ i ≤ C*X, 60 ≤ i → Rep (B*X) i

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

-- Test the required bits of the mask at once.
private def valid (B C : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ B) ∧
  (∀ i : Fin 60, i.val%2 = 0 → i.val ≠ 2 → i.val ≠ 6 → i.val ≠ 26 →
    (subsetMask l).testBit i.val = true) ∧
  ((subsetMask l ||| (subsetMask l <<< 1) ||| (subsetMask l <<< 2)) &&&
      ((1 <<< 60)-1) = (1 <<< 60)-1) ∧
  ((subsetMask l ||| ((1 <<< 60)-1)) &&&
      ((1 <<< (C+1))-1) = (1 <<< (C+1))-1)

private instance (B C : ℕ) (l : List ℕ) : Decidable (valid B C l) := by unfold valid; infer_instance

private lemma mask_transfer {x i k : ℕ} (h : x &&& ((1 <<< k)-1) = (1 <<< k)-1)
    (hi : i < k) : x.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi] using ht

private lemma from_valid {B C : ℕ} (l : List ℕ) (hv : valid B C l) : Dense B C 1 := by
  obtain ⟨hnd,hd,hs,hn,hh⟩ := hv
  have high (i : ℕ) (hi : i ≤ C) (hb : 60 ≤ i) : Rep B i := by
    have ht := mask_transfer hh (Nat.lt_succ_of_le hi)
    apply from_bits hnd hd
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hb),Bool.or_false] at ht
    exact ht
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [mul_one] at hi
    rw [mul_one]
    by_cases h : i < 60
    · have ht := mask_transfer hn h
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq] at ht
      rcases ht with (ht | ht) | ht
      · exact ⟨i,le_rfl,by omega,from_bits hnd hd ht⟩
      · exact ⟨i-1,by omega,by omega,from_bits hnd hd ht.2⟩
      exact ⟨i-2,by omega,by omega,from_bits hnd hd ht.2⟩
    exact ⟨i,le_rfl,by omega,high i hi (by omega)⟩
  · rw [mul_one]
    exact fun i hi h h2 h6 h26 => from_bits hnd hd (hs ⟨i,hi⟩ h h2 h6 h26)
  · simpa using high

set_option maxHeartbeats 1300000 in
private lemma seed {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    Dense (9*7^i*11^j) (max 495 (2*7^i*11^j)) 1 := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact from_valid [1,3,7,9,11,21,33,63,77,99,231] (by decide +kernel)
  · exact from_valid [1,3,7,9,11,21,33,63,77,99,121,231,363,693,847,1089] (by decide +kernel)
  · exact from_valid [1,3,7,9,11,21,33,49,63,77,99,147,231,441,539,693] (by decide +kernel)
  · exact from_valid [1,3,7,9,11,21,33,49,63,77,99,121,147,231,363,441,539,693,847,1089,1617,2541,4851,5929,7623] (by decide +kernel)

private lemma extend {B C X p a : ℕ} (hc : 495 ≤ C) (hn : Near B C X) (hp : 0 < p) (hcop : ¬ p ∣ B*X)
    (hbound : p ≤ 145*X) (hsize : 1 ≤ X*p^a)
    (hd : Dense B C (X*p^a)) : Dense B C (X*p^(a+1)) := by
  let w := p^(a+1)
  have hw : 0 < w := pow_pos hp _
  have hmon {i : ℕ} (h : Rep (B*(X*p^a)) i) : Rep (B*(X*w)) i := by
    obtain ⟨t,ht,hs⟩ := h
    have hu : B*(X*p^a) ∣ B*(X*w) := Nat.mul_dvd_mul_left _
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (Nat.le_succ a)))
    exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
  have high (i : ℕ) (hi : i ≤ C*(X*w)) (hl : 60 ≤ i) : Rep (B*(X*w)) i := by
    have hq : (i-60)/w ≤ C*X := by
      rw [← mul_assoc] at hi
      exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hw])
    obtain ⟨j,hj,hj',hr⟩ := hn _ hq
    have hjw : j*w ≤ i-60 := (Nat.le_div_iff_mul_le hw).mp hj
    have hu : i - j*w ≤ C*(X*p^a) := by
      have ht : i-60 < ((i-60)/w+1)*w := by
        have he := Nat.mod_add_div (i-60) w
        have hm := Nat.mod_lt (i-60) hw
        rw [add_mul,one_mul,mul_comm ((i-60)/w)]
        omega
      have hh := ht.trans_le (Nat.mul_le_mul_right w (by omega : (i-60)/w+1 ≤ j+3))
      rw [add_mul] at hh
      have he : w ≤ 145*(X*p^a) := by
        unfold w
        rw [pow_succ',← mul_assoc]
        exact Nat.mul_le_mul_right _ hbound
      have := Nat.mul_le_mul_right (X*p^a) hc
      omega
    have hx := hd.high _ hu (by omega)
    rw [← mul_assoc B] at hx ⊢
    have hh := join hp hcop hx hr
    rw [show i-j*w + p^(a+1)*j = i by change i-j*w+w*j=i; rw [mul_comm w]; omega] at hh
    exact hh
  refine ⟨?_,fun i hi hm h2 h6 h26 => hmon (hd.low i hi hm h2 h6 h26),high⟩
  intro i hi
  by_cases h : 60 ≤ i
  · exact ⟨i,le_rfl,by omega,high i hi h⟩
  have := Nat.mul_le_mul_right (X*p^a) hc
  obtain ⟨j,hj,hl,ht⟩ := hd.near i (by omega)
  exact ⟨j,hj,hl,hmon ht⟩

private lemma grow {B C X p : ℕ} (hc : 495 ≤ C) (hd : Dense B C X) (hl : 1 ≤ X) (hp : 0 < p)
    (hcop : ¬ p ∣ B*X) (hbound : p ≤ 145*X) (a : ℕ) : Dense B C (X*p^a) := by
  induction a with
  | zero => simpa using hd
  | succ a ih =>
    apply extend hc hd.near hp hcop hbound _ ih
    exact hl.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _))

-- At most three of the remaining primes can be below 29.
private def minprod (i : ℕ) := if i = 6 ∨ i = 7 then 17^3*29^(i-3) else 17^i

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 17 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  have hz (U : Finset ℕ) (hu : U ⊆ T) (m : ℕ) (h : ∀ p ∈ U, m ≤ p) :
      m^U.card ≤ ∏ p ∈ U, p^f p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (h p hm).trans (Nat.le_self_pow (hf p (hu hm)).ne' p))
  unfold minprod
  split
  next hc =>
    let U := T.filter (· < 29)
    have hu : U ⊆ T := filter_subset _ _
    have hsmall : U ⊆ ({17,19,23} : Finset ℕ) := by
      intro p hm
      obtain ⟨hpr,hl⟩ := hp p (hu hm)
      have ht : ∀ i : Fin 29, i.val.Prime → 17 ≤ i.val → i.val ∈ ({17,19,23} : Finset ℕ) := by decide
      exact ht ⟨p,(mem_filter.mp hm).2⟩ hpr hl
    have hcard : U.card ≤ 3 := card_le_card hsmall
    rw [← prod_sdiff hu]
    apply le_trans _ (Nat.mul_le_mul (hz _ sdiff_subset 29 (fun p hm => by
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hm
      exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ht,h⟩))))
      (hz U hu 17 (fun p hm => (hp p (hu hm)).2)))
    rw [card_sdiff_of_subset hu]
    have hcal : ∀ i : Fin 4, ∀ j : Fin 8, j.val = 6 ∨ j.val = 7 →
        17^3*29^(j.val-3) ≤ 29^(j.val-i.val)*17^i.val := by decide
    exact hcal ⟨U.card,by omega⟩ ⟨T.card,by omega⟩ hc
  · exact hz T (Subset.refl T) 17 (fun p h => (hp p h).2)

-- The size cap gives p ≤ 145 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all {B C : ℕ} (hc0 : 495 ≤ C)
    (hB : ∀ p : ℕ, p.Prime → 17 ≤ p → p.Coprime B)
    (S : Finset ℕ) (hc : S.card ≤ 7) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (P : Finset ℕ) (hne : P.Nonempty) (hP : P ⊆ S) (hseed : Dense B C (∏ p ∈ P, p^f p))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(7-S.card) ≤ 1450000000000000000) :
    Dense B C (∏ r ∈ S, r^f r) := by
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
      have hh : Dense B C X := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) hpT ?_
        intro r hr
        have hr' : r ∈ S \ P :=
          mem_sdiff.mpr ⟨hT (mem_sdiff.mp hr).1,(mem_sdiff.mp hr).2⟩
        rw [show 7-T.card = 7-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (((S \ P).le_max' r hr').trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r hr')
      have hl : minprod T.card ≤ X := product_floor T f (fun r hr => hp r (hT hr))
        (fun r hr => hf r (hT hr))
      have hstep : p ≤ 145*X := by
        have ht0 : 0 < T.card := card_pos.mpr (hne.mono hpT)
        by_contra! h
        have hn : minprod T.card * (145*minprod T.card)^(7-T.card) ≤ 1450000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(7-S.card) ≤ 1450000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 7, 0 < i.val → 1450000000000000000 < minprod i.val * (145*minprod i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 0 < T.card; omega))
      have hcop : p.Coprime (B*X) := by
        apply Nat.Coprime.mul_right (hB p hpr (hp p hm).2)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hpos : 0 < X := prod_pos fun r hr => pow_pos (hp r (hT hr)).1.pos _
      exact grow hc0 hh hpos hpr.pos (hpr.coprime_iff_not_dvd.mp hcop) hstep (f p)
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

private lemma ratio {x y z u v w a b c d e f : ℕ} (h : a*u ≤ b*x)
    (k : c*v ≤ d*y) (l : e*w ≤ f*z)
    (hp : 0 < a*c*e) (hk : 11*(b*d*f) ≤ 21*(a*c*e)) :
    11*(u*v*w) ≤ 21*(x*y*z) := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 11*(a*u*(c*v)*(e*w)) := by ring
    _ ≤ 11*(b*x*(d*y)*(f*z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h k) l)
    _ = 11*(b*d*f)*(x*y*z) := by ring
    _ ≤ 21*(a*c*e)*(x*y*z) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

private lemma base_ratio {a b c : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcap : 3^a*7^b*11^c < 480249) :
    11*(sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)) ≤ 21*(3^a*7^b*11^c) := by
  have h3 := sp_power (p:=3) (R:=2) (by decide) (by decide) a
  have h7 := sp_power (p:=7) (R:=6) (by decide) (by decide) b
  have h11 := sp_power (p:=11) (R:=10) (by decide) (by decide) c
  by_cases hh : a ≤ 3
  · have h : 27*sigma 1 (3^a) ≤ 40*3^a := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;> decide
    exact ratio h h7 h11 (by decide) (by decide)
  by_cases hh' : b = 1
  · have h : 7*sigma 1 (7^b) ≤ 8*7^b := by
      rw [hh',sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
      decide
    exact ratio h3 h h11 (by decide) (by decide)
  by_cases hh'' : c = 1
  · have h : 11*sigma 1 (11^c) ≤ 12*11^c := by
      rw [hh'',sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
      decide
    exact ratio h3 h7 h (by decide) (by decide)
  exact False.elim ((not_le_of_gt hcap) (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ a))
    (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 2 ≤ b)))
    (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 2 ≤ c))))

-- If all seven primes were above 145, at most three would be below 163.
-- Their product forces the base below 480249, at which point the
-- divisor-sum ratios of the base and of the seven factors preclude abundance.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private lemma minimum {S : Finset ℕ} (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    {B A : ℕ} (hcap : B*(∏ p ∈ S, p^f p) < 10^21)
    (hr : B < 480249 → 11*A ≤ 21*B)
    (ha : 2*(B*(∏ p ∈ S, p^f p)) < A*(∏ p ∈ S, sigma 1 (p^f p))) :
    ∃ p ∈ S, p ≤ 145 := by
  by_contra! h
  let U := S.filter (· < 163)
  have hu : U ⊆ S := filter_subset _ _
  have hsmall : U ⊆ ({149,151,157} : Finset ℕ) := by
    intro p hm
    have ht : ∀ i : Fin 163, 145 < i.val → i.val.Prime →
        i.val ∈ ({149,151,157} : Finset ℕ) := by decide +kernel
    exact ht ⟨p,(mem_filter.mp hm).2⟩ (h p (hu hm)) (hp p (hu hm)).1
  have hcard : U.card ≤ 3 := card_le_card hsmall
  have hV (p : ℕ) (hm : p ∈ S \ U) : 163 ≤ p := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hm
    exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
  have hz (T : Finset ℕ) (ht : T ⊆ S) (m : ℕ) (hh : ∀ p ∈ T, m ≤ p) :
      m^T.card ≤ ∏ p ∈ T, p^f p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (hh p hm).trans (Nat.le_self_pow (hf p (ht hm)).ne' p))
  have hB : B < 480249 := by
    by_contra! hbig
    rw [← prod_sdiff hu] at hcap
    have hh := (Nat.mul_le_mul hbig (Nat.mul_le_mul (hz _ sdiff_subset 163 hV)
      (hz U hu 146 (fun p hm => h p (hu hm))))).trans_lt hcap
    rw [card_sdiff_of_subset hu,hc] at hh
    exact (not_le_of_gt hh) ((by decide : ∀ i : Fin 4,
      10^21 ≤ 480249*(163^(7-i.val)*146^i.val)) ⟨U.card,by omega⟩)
  have hs := Nat.mul_le_mul (sp_prod _ f 162 (fun p hm => ⟨(hp p (mem_sdiff.mp hm).1).1,hV p hm⟩))
    (sp_prod U f 145 (fun p hm => ⟨(hp p (hu hm)).1,h p (hu hm)⟩))
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (163^_),prod_sdiff hu,prod_sdiff hu,
    card_sdiff_of_subset hu,hc] at hs
  have hcal : 21*(163^(7-U.card)*146^U.card) ≤ 22*(162^(7-U.card)*145^U.card) :=
    (by decide : ∀ i : Fin 4, 21*(163^(7-i.val)*146^i.val) ≤
      22*(162^(7-i.val)*145^i.val)) ⟨U.card,by omega⟩
  let X := ∏ p ∈ S, p^f p
  let Y := ∏ p ∈ S, sigma 1 (p^f p)
  have hY : 21*Y ≤ 22*X := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 162^(7-U.card)*145^U.card)
    calc
      _ = 21*(162^(7-U.card)*145^U.card*Y) := by ring
      _ ≤ 21*(163^(7-U.card)*146^U.card*X) := Nat.mul_le_mul_left _ hs
      _ = 21*(163^(7-U.card)*146^U.card)*X := by ring
      _ ≤ 22*(162^(7-U.card)*145^U.card)*X := Nat.mul_le_mul_right _ hcal
      _ = _ := by ring
  have hA := Nat.mul_le_mul (hr hB) hY
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 21] at hA
  change 2*(B*X) < A*Y at ha
  clear * - ha hA
  omega

private lemma even_sigma {p k : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (ho : Odd k) :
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

-- Seven squared primes already exceed the cap.
private lemma even_tail {S : Finset ℕ} (hc : S.card = 7) (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hn : 693 * (∏ p ∈ S, p^f p) < 10^21) : 2 ∣ ∏ p ∈ S, sigma 1 (p^f p) := by
  have other : ∃ p ∈ S, Odd (f p) := by
    by_contra! h
    have hl := product_floor S (fun _ => 1) hp (fun _ _ => by decide)
    simp only [minprod,hc,or_true,if_true,pow_one] at hl
    have hh : (∏ p ∈ S, p)^2 ≤ ∏ p ∈ S, p^f p := by
      rw [← prod_pow]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hm
      have h1 : f p ≠ 1 := fun he => h p hm (he.symm ▸ odd_one)
      have h0 := hf p hm
      exact Nat.pow_le_pow_right (hp p hm).1.pos (by omega)
    have hu := (Nat.pow_le_pow_left hl 2).trans hh
    omega
  obtain ⟨p,hm,ho⟩ := other
  exact (even_sigma (hp p hm).1 (hp p hm).2 ho).trans
    (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hm)

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (a b c : ℕ) :
    p.Coprime (3^a*7^b*11^c) := by
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right _)
    (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right _))
    (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right _)

private lemma sigma_split {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (f : ℕ → ℕ) (a b c : ℕ) :
    sigma 1 (3^a*7^b*11^c*(∏ p ∈ S, p^f p)) =
      sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*(∏ p ∈ S, sigma 1 (p^f p)) := by
  have hcop : Nat.Coprime (3^a*7^b*11^c) (∏ p ∈ S, p^f p) := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 a b c).symm.pow_right _)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left
      ((by decide : Nat.Coprime 3 11).pow a c) ((by decide : Nat.Coprime 7 11).pow b c)),
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 7).pow a b),
    isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]

-- Keep either one or two copies of each prime. The leftover multiplier
-- is 1 or contains a square not dividing the current product.
private lemma split_base {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ i j D : ℕ, (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) ∧ 0 < D ∧
      7^b*11^c = 7^i*11^j*D ∧ (D = 1 ∨ ¬ D ∣ 9*7^i*11^j) ∧ D ∣ 7^b*11^c := by
  let i := if b = 2 then 2 else 1
  let j := if c = 2 then 2 else 1
  let D := 7^(b-i)*11^(c-j)
  have hi : i = 1 ∨ i = 2 := by unfold i; split <;> omega
  have hj : j = 1 ∨ j = 2 := by unfold j; split <;> omega
  have hib : i ≤ b := by unfold i; split <;> omega
  have hjc : j ≤ c := by unfold j; split <;> omega
  have he : 7^b*11^c = 7^i*11^j*D := by
    unfold D
    rw [Nat.mul_mul_mul_comm (7^i),← pow_add,← pow_add,Nat.add_sub_of_le hib,Nat.add_sub_of_le hjc]
  refine ⟨i,j,D,hi,hj,by unfold D; positivity,he,?_,by rw [he]; exact dvd_mul_left _ _⟩
  by_cases h : 3 ≤ b
  · right
    have hi' : i = 1 := by unfold i; split <;> omega
    have hd : 49 ∣ D := dvd_mul_of_dvd_left (pow_dvd_pow 7 (by omega : 2 ≤ b-i)) _
    intro h'
    have hh := hd.trans h'
    rcases hj with hj | hj <;> rw [hi',hj] at hh <;> norm_num at hh
  by_cases k : 3 ≤ c
  · right
    have hj' : j = 1 := by unfold j; split <;> omega
    have hd : 121 ∣ D := dvd_mul_of_dvd_right (pow_dvd_pow 11 (by omega : 2 ≤ c-j)) _
    intro h'
    have hh := hd.trans h'
    rcases hi with hi | hi <;> rw [hi,hj'] at hh <;> norm_num at hh
  left
  have hi' : b = i := by unfold i; split <;> omega
  have hj' : c = j := by unfold j; split <;> omega
  unfold D
  rw [hi',hj',Nat.sub_self,Nat.sub_self,pow_zero,pow_zero,mul_one]

set_option maxHeartbeats 1000000 in
private lemma interval {S : Finset ℕ} (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hmin : ∃ p ∈ S, p ≤ 145)
    {b c : ℕ} (hb : 1 ≤ b) (hc' : 1 ≤ c)
    (hcap : 9*7^b*11^c*(∏ p ∈ S, p^f p) < 10^21)
    (e : ℕ) (hl : e < 2*(7^b*11^c*(∏ p ∈ S, p^f p)))
    (he : e%2 = 0) (h2 : e ≠ 2) (h6 : e ≠ 6) (h26 : e ≠ 26) :
    Rep (9*7^b*11^c*(∏ p ∈ S, p^f p)) e := by
  let X := ∏ p ∈ S, p^f p
  obtain ⟨i,j,D,hi,hj,hd,heq,hcase,hdiv⟩ := split_base hb hc'
  let B := 9*7^i*11^j
  let C := max 495 (2*7^i*11^j)
  have hC : 495 ≤ C := le_max_left _ _
  have hB : 693 ≤ B := by
    unfold B
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi,hj] <;> decide
  have hX : 3474871553 ≤ X := by
    have hh := product_floor S f hp hf
    rw [hc] at hh
    exact hh
  have heq' : 9*7^b*11^c*X = B*(X*D) := by
    unfold B
    rw [mul_assoc 9,heq]
    ring
  change 9*7^b*11^c*X < 10^21 at hcap
  rw [heq'] at hcap
  have hx := (Nat.mul_le_mul_right (X*D) hB).trans_lt hcap
  have hupper := (Nat.mul_le_mul_right D hX)
  have hlow := Nat.le_mul_of_pos_right X hd
  have hh : Dense B C X := by
    obtain ⟨p,hm,hp'⟩ := hmin
    have hcop (p : ℕ) (h : p.Prime) (h' : 17 ≤ p) : p.Coprime B := coprime_base h h' 2 i j
    apply dense_all hC hcop S hc.le f hp hf {p} (singleton_nonempty _) (singleton_subset_iff.mpr hm)
    · rw [prod_singleton]
      have hpr := (hp p hm).1
      have hnd : ¬ p ∣ B*1 := by
        rw [mul_one]
        exact hpr.coprime_iff_not_dvd.mp (hcop p hpr (hp p hm).2)
      simpa using grow hC (seed hi hj) le_rfl hpr.pos hnd hp' (f p)
    intro q _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    change X ≤ _
    omega
  have hlast : Dense B C (X*D) := by
    rcases hcase with hcase | hcase
    · rw [hcase,mul_one]; exact hh
    have hcX : Nat.Coprime (7^b*11^c) X := by
      apply Nat.Coprime.prod_right
      intro p hm
      have hh' := coprime_base (hp p hm).1 (hp p hm).2 0 b c
      rw [pow_zero,one_mul] at hh'
      exact hh'.symm.pow_right _
    have hcop : ¬ D ∣ B*X :=
      fun h => hcase ((hcX.coprime_dvd_left hdiv).dvd_of_dvd_mul_right h)
    simpa using grow hC hh (by omega) hd hcop (by omega) 1
  rw [heq']
  by_cases h : e < 60
  · exact hlast.low e h he h2 h6 h26
  apply hlast.high _ _ (by omega)
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  change e < 2*(7^b*11^c*X) at hl
  rw [heq] at hl
  exact hl.le.trans_eq (by ring)

set_option maxHeartbeats 1300000 in
private lemma dense_case : H1 := by
  intro n hn ho ha hdef h3 hcard h9 _ h5 h7 h11 h13 hgap2 hgap6 hgap26
  have hn0 := ho.pos
  let A : Finset ℕ := {3,7,11}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 3 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 17 ≤ p := by
    obtain ⟨hm,hex⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 17, i.val.Prime → i.val ∉ A →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 13 := by unfold A; decide
    rcases hs ⟨p,hlt⟩ hpr hex with h | h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
    · change p = 13 at h
      exact h13 (h ▸ hd)
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  let a := f 3
  let b := f 7
  let c := f 11
  have ha2 : 2 ≤ a := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h9
  have hb : 1 ≤ b := (by decide : Nat.Prime 7).factorization_pos_of_dvd hn0.ne' h7
  have hcc : 1 ≤ c := (by decide : Nat.Prime 11).factorization_pos_of_dvd hn0.ne' h11
  have heq : n = 3^a*7^b*11^c*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 3^a*7^b*11^c := by simp [A,a,b,c,mul_assoc]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hs : sigma 1 n = sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*
      (∏ p ∈ S, sigma 1 (p^f p)) := by rw [heq]; exact sigma_split hp f a b c
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hmin : ∃ p ∈ S, p ≤ 145 := by
    apply minimum hc hp f hf (A:=sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c))
      (B:=3^a*7^b*11^c) (by change 3^a*7^b*11^c*X < _; rw [← heq]; exact hn) (base_ratio ha2 hb hcc)
    rw [hs] at hsa
    rw [heq] at hsa
    exact hsa
  have hdvd : 9*7^b*11^c*X ∣ n := by
    rw [heq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (dvd_refl (7^b))) (dvd_refl (11^c))) (dvd_refl X)
  have hcap := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
  have hlo : 693*X < 10^21 := by
    apply lt_of_le_of_lt _ hcap
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 7) hb))
      (Nat.pow_le_pow_right (by decide : 0 < 11) hcc))
  let e := sigma 1 n - 2*n
  have he : e < 2*(7^b*11^c*X) := by
    have hcop : Nat.Coprime 3 (7^b*11^c*X) := Nat.Coprime.mul_right
      (Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 7).pow_right b)
        ((by decide : Nat.Coprime 3 11).pow_right c))
      (Nat.Coprime.prod_right (fun p hm =>
        ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
          (by have := (hp p hm).2; omega)).pow_right _))
    exact excess_bound hn0 hdef Nat.prime_three (by omega : 0 < a) hcop (by rw [heq]; ring)
  have h2 : 2 ∣ sigma 1 n := by
    rw [hs]
    exact dvd_mul_of_dvd_right (even_tail hc hp f hf hlo) _
  have hre := interval hc hp f hf hmin hb hcc hcap e he
    (by unfold e; omega) (by unfold e; omega) (by unfold e; omega) (by unfold e; omega)
  obtain ⟨t,ht,hsum⟩ := hre
  apply abundant_cover ha (show e = _ from rfl)
  · have hh := Nat.le_of_dvd hn0 hdvd
    rw [mul_assoc 9,mul_assoc 9] at hh
    clear * - hh he
    omega
  exact ⟨t,fun d hm => (ht d hm).trans hdvd,hsum⟩

namespace Gaps

private lemma pointwise_bound (R p : ℕ) (hR : 0 < R) (hp : 0 < p) :
    (R+1)^(R+1) * p^R ≤ R^R * (p+1)^(R+1) := by
  let x : ℚ := R * ((p:ℚ) + 1) / (((R:ℚ)+1) * p)
  have hx : 0 < x := by unfold x; positivity
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ x - 1 by linarith) (R+1)
  have he : 1 + ((R+1 : ℕ) : ℚ) * (x-1) = (R:ℚ) / p := by
    unfold x
    push_cast
    field_simp
    ring
  rw [he, add_sub_cancel] at h
  unfold x at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hc : R * ((R+1) * p)^(R+1) ≤ (R * (p+1))^(R+1) * p := by
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hR hp)
  rw [mul_pow, mul_pow, pow_succ p, pow_succ R] at hc
  nlinarith only [hc]

-- Multiplication of the pointwise estimates compares Y / X to (1 + 1/R)^r.
private lemma lower_bound (T : Finset ℕ) (r : ℕ) (hc : T.card = r)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^r) :
    (R+1)^r * (∏ p ∈ T, p) ≤ R^r * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^r * X^R ≤ (R^R)^r * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^r * X)^(R+1) ≤ (R^r * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^r * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
      _ ≤ ((R^R)^r * Y^(R+1)) * R^r := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^r), ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))


def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 26 then false
    else if v == 0 then true
    else if b ≤ 26 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+26)/a) v

def test (a b : Nat) : Bool :=
  cut 70 a b ((2000000000000000000000+26)/a) (2000000000000000000000/b)

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 26) (fuel a b u v x y : Nat)
    (hx : 0 < x) (hu : x ≤ u) (hv : y ≤ v) (h : a*x = b*y+e) :
    cut fuel a b u v = false := by
  induction fuel generalizing a b u v x y with
  | zero => rfl
  | succ fuel ih =>
    have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; omega
    rw [cut]
    simp only [beq_eq_false_iff_ne.mpr (show u ≠ 0 by omega),
      beq_eq_false_iff_ne.mpr ha, Bool.false_or, Bool.false_eq_true, if_false]
    split
    · rfl
    next ha7 =>
      have hy : 0 < y := by
        by_contra! h0
        rw [show y = 0 by omega, mul_zero] at h
        have := Nat.mul_le_mul_left a (show 1 ≤ x from hx)
        rw [mul_one] at this
        omega
      rw [if_neg (show ¬ (v == 0) = true by simp; omega)]
      split
      · rfl
      next hb7 =>
        split
        · have hd : a*x = a%b*x + b*(a/b*x) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have hq : a/b*x ≤ y := by
            have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add, mul_one]; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
          have heq : a%b*x = b*(y-a/b*x)+e := by
            have := Nat.mul_le_mul_left b hq
            rw [Nat.mul_sub]
            omega
          exact ih _ _ _ _ x (y-a/b*x) hx hu
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm]; exact le_trans (by omega : b*(y-a/b*x) ≤ a%b*x)
                (Nat.mul_le_mul_left _ hu))) heq
        · have hd : b*y = b%a*y + a*(b/a*y) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have heq : a*(x-b/a*y) = b%a*y+e := by rw [Nat.mul_sub]; omega
          have hp : 0 < x-b/a*y := by
            by_contra! h0
            rw [show x-b/a*y = 0 by omega, mul_zero] at heq
            omega
          exact ih _ _ _ _ (x-b/a*y) y hp
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm,heq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he7)) hv heq

private def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, t+1 => geom q t + q^(t+1)

private lemma geom_eq {q : ℕ} (hq : q.Prime) (t : ℕ) : geom q t = sigma 1 (q^t) := by
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [geom,sum_range_succ,ih]

private def limit : ℕ := 2000000000000000000000
private def X (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p^f p
private def Y (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, sigma 1 (p^f p)

private structure Valid (S : Finset ℕ) (f : ℕ → ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  he : e = 2 ∨ e = 6 ∨ e = 26
  hd : 9 ∣ b ∧ 7 ∣ b ∧ 11 ∣ b
  hcap : b*X S f < limit
  heq : a*Y S f = b*X S f + e

variable {S : Finset ℕ} {f : ℕ → ℕ} {r a b e : ℕ}

private def sieve (a : ℕ) : Bool := a%9 != 0 && a%7 != 0 && a%11 != 0

private lemma Valid.sift (h : Valid S f r a b e) : sieve a = true := by
  obtain ⟨h9,h7,h11⟩ := h.hd
  have he := h.he
  have hh := h.heq
  have hl (d : ℕ) (hd : d ∣ b) (hn : ¬ d ∣ e) : a%d ≠ 0 := fun he =>
    hn ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)).mp
      (by rw [← hh]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero he) _))
  simp [sieve,hl 9 h9 (by omega),hl 7 h7 (by omega),hl 11 h11 (by omega)]

private lemma Valid.erase (h : Valid S f r a b e) {p : ℕ} (hp : p ∈ S) :
    Valid (S.erase p) f (r-1) (a*sigma 1 (p^f p)) (b*p^f p) e := by
  refine ⟨?_,fun q hq => h.hp q (mem_of_mem_erase hq),fun q hq => h.hf q (mem_of_mem_erase hq),
    Nat.mul_pos h.hb (pow_pos (h.hp p hp).1.pos _),h.he,
    ⟨dvd_mul_of_dvd_left h.hd.1 _,dvd_mul_of_dvd_left h.hd.2.1 _,dvd_mul_of_dvd_left h.hd.2.2 _⟩,
    ?_,?_⟩
  · have := card_erase_add_one hp
    have := h.hc
    omega
  · unfold X
    rw [mul_assoc,mul_prod_erase S (fun q => q^f q) hp]
    exact h.hcap
  · unfold X Y
    rw [mul_assoc,mul_assoc b,mul_prod_erase S (fun q => q^f q) hp,
      mul_prod_erase S (fun q => sigma 1 (q^f q)) hp]
    exact h.heq

private lemma X_floor (h : Valid S f r a b e) {T : Finset ℕ} (ht : T ⊆ S) :
    17^T.card ≤ X T f := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
    (h.hp p (ht hm)).2.trans (Nat.le_self_pow (h.hf p (ht hm)).ne' p))

private lemma sig_lower {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p+1)*p^(k-1) ≤ sigma 1 (p^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sigma_one_apply_prime_pow hp,sum_range_succ,Nat.succ_sub_one,add_mul,one_mul,
    ← pow_succ',add_comm]
  exact Nat.add_le_add_right (single_le_sum (f:=fun i => p^i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self j))) _

private lemma ratio_lower (h : Valid S f r a b e) {T : Finset ℕ} (ht : T ⊆ S) :
    (∏ p ∈ T, (p+1))*X S f ≤ (∏ p ∈ T, p)*Y S f := by
  have hX : X S f = X (S \ T) f * X T f := by unfold X; rw [prod_sdiff ht]
  have hY : Y S f = Y (S \ T) f * Y T f := by unfold Y; rw [prod_sdiff ht]
  rw [hX,hY,mul_left_comm,mul_left_comm (∏ p ∈ T, p)]
  apply Nat.mul_le_mul
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    have hh := mem_sdiff.mp hm
    rw [sigma_one_apply_prime_pow (h.hp p hh.1).1,sum_range_succ]
    exact Nat.le_add_left _ _
  unfold X Y
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hm
  have hl := Nat.mul_le_mul_left p (sig_lower (h.hp p (ht hm)).1 (h.hf p (ht hm)))
  rwa [mul_left_comm,← pow_succ',Nat.sub_add_cancel (h.hf p (ht hm))] at hl

-- Choose a nearby integer R and test the inequality exactly.
private def candidate (r a b : ℕ) : ℕ :=
  let k := r*a/(b-a+1)+(r-1)/2
  if (b+1)*k^r ≤ a*(k+1)^r then k
  else if (b+1)*(k-1)^r ≤ a*(k-1+1)^r then k-1 else 0

private def floorProd (r a b : ℕ) : ℕ := (max 17 (candidate r a b))^r

private lemma product_bound (h : Valid S f r a b e) (hr : 2 ≤ r)
    {T : Finset ℕ} (ht : T ⊆ S) : floorProd T.card a b ≤ X T f := by
  let R := candidate T.card a b
  by_cases hs : R ≤ 17
  · rw [floorProd,max_eq_left hs]
    exact X_floor h ht
  have hp : 0 < R := by omega
  have hR : (b+1)*R^T.card ≤ a*(R+1)^T.card := by
    unfold R candidate
    dsimp only
    split
    · assumption
    split
    · assumption
    next h1 h2 =>
      unfold R candidate at hs
      dsimp only at hs
      rw [if_neg h1,if_neg h2] at hs
      omega
  rw [floorProd,max_eq_right (le_of_not_ge hs)]
  by_contra! hu
  have hz : (∏ p ∈ T, p) < R^T.card := lt_of_le_of_lt
    (prod_le_prod (s:=T) (f:=fun p => p) (fun _ _ => Nat.zero_le _)
      (fun p hm => Nat.le_self_pow (h.hf p (ht hm)).ne' p)) hu
  have hl := lower_bound T _ rfl (fun p hm => (h.hp p (ht hm)).1.pos) R hp hz.le
  let Z := ∏ p ∈ T, p
  let W := ∏ p ∈ T, (p+1)
  have hZ : 0 < Z := prod_pos (fun p hm => (h.hp p (ht hm)).1.pos)
  have hh : (b+1)*Z ≤ a*W := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp T.card)
    calc
      _ = ((b+1)*R^T.card)*Z := by ring
      _ ≤ a*(R+1)^T.card*Z := Nat.mul_le_mul_right _ hR
      _ = a*((R+1)^T.card*Z) := by ring
      _ ≤ a*(R^T.card*W) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have hA : (b+1)*X S f ≤ a*Y S f := by
    apply Nat.le_of_mul_le_mul_left _ hZ
    calc
      _ = ((b+1)*Z)*X S f := by ring
      _ ≤ (a*W)*X S f := Nat.mul_le_mul_right _ hh
      _ = a*(W*X S f) := by ring
      _ ≤ a*(Z*Y S f) := Nat.mul_le_mul_left _ (ratio_lower h ht)
      _ = _ := by ring
  have hX : 17^2 ≤ X S f :=
    (Nat.pow_le_pow_right (by decide : 0 < 17) (h.hc.symm ▸ hr : 2 ≤ S.card)).trans
      (X_floor h (Subset.refl S))
  have he := h.he
  rw [h.heq,add_mul,one_mul] at hA
  omega

private def block (r a b : ℕ) : Bool := decide (limit ≤ b*floorProd r a b)

private lemma Valid.unblocked (h : Valid S f r a b e) (hr : 2 ≤ r) :
    block r a b = false := by
  have hh := product_bound h hr (Subset.refl S)
  rw [h.hc] at hh
  exact decide_eq_false (not_le_of_gt ((Nat.mul_le_mul_left b hh).trans_lt h.hcap))

private def rough (q : ℕ) : Bool :=
  q%3 != 0 && q%5 != 0 && q%7 != 0 && q%11 != 0 && q%13 != 0

private def scan (stop next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    if stop q then true
    else if !rough q || next q then scan stop next fuel (q+2)
    else false

private lemma scan_false (stop next : ℕ → Bool) (p : ℕ) (hp : p.Prime) (hl : 17 ≤ p)
    (hs : ∀ q, 0 < q → q ≤ p → stop q = false) (hn : next p = false)
    (fuel q : ℕ) (hq : q ≤ p) (ho : Odd q) : scan stop next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [scan,hs q ho.pos hq,if_neg (by decide : ¬ false = true)]
    by_cases he : q = p
    · have h (d : ℕ) (h1 : 1 < d) (h2 : d < 17) : p%d ≠ 0 := by
        intro hr
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
      simp [he,hn,rough,h 3 (by decide) (by decide),h 5 (by decide) (by decide),
        h 7 (by decide) (by decide),h 11 (by decide) (by decide),h 13 (by decide) (by decide)]
    obtain ⟨k,hk⟩ := ho
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) ⟨k+1,by omega⟩
    · rfl

private def stopAt (r a b q : ℕ) : Bool :=
  decide (limit ≤ b*q^r) || decide (a*(q+1)^r ≤ b*q^r)

private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, _ => block 2 a b || test (4*a) b
  | j+1, a, b, q =>
    let r := j+3
    if block r a b then true
    else if test (2^r*a) b then true
    else scan (stopAt r a b) (fun x =>
      !sieve (a*(x+1)) || check j (a*(x+1)) (b*x) (x+2)) 900 q

private lemma sig_one (h : Valid S f r a b e) (hs : ∀ p ∈ S, f p = 1)
    (p : ℕ) (hm : p ∈ S) : sigma 1 (p^f p) = p+1 := by
  rw [hs p hm]
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (h.hp p hm).1

private lemma simple_eq (h : Valid S f r a b e) (hs : ∀ p ∈ S, f p = 1) :
    b*(∏ p ∈ S, p) < limit ∧ a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e := by
  have hx : X S f = ∏ p ∈ S, p :=
    prod_congr rfl (fun p hm => by rw [hs p hm,pow_one])
  have hy : Y S f = ∏ p ∈ S, (p+1) := prod_congr rfl (sig_one h hs)
  exact ⟨by rw [← hx]; exact h.hcap,by rw [← hx,← hy]; exact h.heq⟩

private lemma parity (h : Valid S f r a b e) (hs : ∀ p ∈ S, f p = 1) (ha : a%3 = 0) :
    a*2^r%9 = 6 := by
  have h3 : 3 ∣ a := Nat.dvd_of_mod_eq_zero ha
  have hh : (∏ p ∈ S, (p+1)) ≡ (∏ _p ∈ S, (2:ℕ)) [MOD 3] := by
    apply Nat.ModEq.prod
    intro p hm
    obtain ⟨hpr,hl⟩ := h.hp p hm
    have hp : ¬ 3 ∣ p := fun hd => (by omega : 3 ≠ p)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd)
    have hk := (h.erase hm).sift
    rw [sig_one h hs p hm] at hk
    have hn : ¬ 9 ∣ a*(p+1) := by
      intro hd
      simp [sieve,Nat.mod_eq_zero_of_dvd hd] at hk
    have hz : ¬ 3 ∣ p+1 := fun hd => hn (Nat.mul_dvd_mul h3 hd)
    change (p+1)%3 = 2%3
    omega
  rw [prod_const,h.hc] at hh
  have hmod := (hh.mul_left' a).of_dvd (by
    exact Nat.mul_dvd_mul h3 (dvd_refl 3) : 9 ∣ a*3)
  unfold Nat.ModEq at hmod
  rw [← hmod,(simple_eq h hs).2]
  have h9 := dvd_mul_of_dvd_left h.hd.1 (∏ p ∈ S, p)
  have he := h.he
  have h3' := dvd_mul_of_dvd_left h3 (∏ p ∈ S, (p+1))
  rw [(simple_eq h hs).2] at h3'
  omega

private lemma test_false (h : Valid S f r a b e) (hs : ∀ p ∈ S, f p = 1) : test (2^r*a) b = false := by
  have hd : 2^r ∣ ∏ q ∈ S, (q+1) := by
    rw [← h.hc, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := (h.hp q hq).1.odd_of_ne_two (by have := (h.hp q hq).2; omega)
    obtain ⟨i,hi⟩ := hq'
    exact ⟨i+1, by omega⟩
  obtain ⟨x,hx⟩ := hd
  let y := ∏ q ∈ S, q
  have heq : 2^r*a*x = b*y + e := by
    rw [mul_comm (2^r) a, mul_assoc, ← hx]
    exact (simple_eq h hs).2
  have ha : 0 < 2^r*a := by
    by_contra! h0
    rw [show 2^r*a = 0 by omega, zero_mul] at heq
    have := h.he
    omega
  have hx' : 0 < x := by
    by_contra! h0
    rw [show x = 0 by omega, mul_zero] at heq
    have := h.he
    omega
  have hcap : b*y < 2000000000000000000000 := (simple_eq h hs).1
  exact cut_false (by have := h.he; omega : 0 < e) (by have := h.he; omega) _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S f r a b e) (hs : ∀ p ∈ S, f p = 1) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 2000000000000000000000 ∧ b*q^r < a*(q+1)^r := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  have hl : q^r ≤ X := by
    rw [← h.hc, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hlo
  have hu : q^r * Y ≤ (q+1)^r * X := by
    rw [← h.hc, ← prod_const, ← prod_const]
    unfold X Y
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by
      rw [mul_add, add_mul, one_mul, mul_one]
      exact Nat.add_le_add_left (hlo i hi) _)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) (simple_eq h hs).1, ?_⟩
  have ht : b*X < a*Y := (simple_eq h hs).2 ▸ Nat.lt_add_of_pos_right (by have := h.he; omega : 0 < e)
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*q^r*X = q^r*(b*X) := by ring
    _ < q^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hq)
    _ = a*(q^r*Y) := by ring
    _ ≤ a*((q+1)^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma check_false (j a b q : ℕ) (S : Finset ℕ) (h : Valid S f (j+2) a b e)
    (hs : ∀ p ∈ S, f p = 1) (hq : Odd q) (hl : ∀ p ∈ S, q ≤ p) :
    check j a b q = false := by
  induction j generalizing S a b q with
  | zero =>
    have ht : test (4*a) b = false := test_false h hs
    simp only [check,h.unblocked (by decide),ht,Bool.false_or]
  | succ j ih =>
    have ht : test (2^(j+3)*a) b = false := test_false h hs
    have hne : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hne
    have hp : p ∈ S := S.min'_mem hne
    have hmin (x : ℕ) (hx : x ∈ S) : p ≤ x := S.min'_le x hx
    obtain ⟨hpr,hp17⟩ := h.hp p hp
    have he : Valid (S.erase p) f (j+2) (a*(p+1)) (b*p) e := by
      have he := h.erase hp
      rw [sig_one h hs p hp,hs p hp,pow_one] at he
      exact he
    have ho := hpr.odd_of_ne_two (by omega)
    have hlo : ∀ x ∈ S.erase p, p+2 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx17⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      obtain ⟨u,hu⟩ := ho
      have := hmin x hm'
      omega
    have hn := ih _ _ _ _ he (fun x hm => hs x (mem_of_mem_erase hm))
      (by obtain ⟨k,hk⟩ := ho; exact ⟨k+1,by omega⟩) hlo
    rw [check,if_neg (by rw [h.unblocked (by omega)]; decide),if_neg (by rw [ht]; decide)]
    apply scan_false _ _ p hpr hp17 _ _ _ _ (hl p hp) hq
    · intro x hx hxp
      obtain ⟨u,v⟩ := cutoff h hs (fun i hi => hxp.trans (hmin i hi)) hx
      exact Bool.or_eq_false_iff.mpr ⟨decide_eq_false (not_le_of_gt u),decide_eq_false (not_le_of_gt v)⟩
    · simp [he.sift,hn]

private def powers (m a b q : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    if limit ≤ m*q^t then true
    else if !sieve (a*geom q t) || next (a*geom q t) (b*q^t) then
      powers m a b q next fuel (t+1)
    else false

private def extra : ℕ → ℕ → ℕ → Bool
  | 0, a, b => block 2 a b
  | j+1, a, b =>
    let r := j+3
    let m := b*floorProd (j+2) a b
    if block r a b then true
    else ((a%3 == 0 && a*2^r%9 != 6) || check (j+1) a b 17) &&
      scan (fun q => decide (limit ≤ m*q^2))
        (fun q => powers m a b q (extra j) 20 2) 3800 17

private lemma powers_false (m a b q t : ℕ) (next : ℕ → ℕ → Bool) (hq : 0 < q)
    (hs : sieve (a*geom q t) = true) (hn : next (a*geom q t) (b*q^t) = false)
    (hu : m*q^t < limit) (fuel i : ℕ) (hi : i ≤ t) :
    powers m a b q next fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have hh := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq hi)).trans_lt hu
    rw [powers,if_neg (not_le_of_gt hh)]
    by_cases he : i = t
    · simp [he,hs,hn]
    split
    · exact ih _ (by omega)
    · rfl

private lemma extra_false (j a b : ℕ) (S : Finset ℕ) (h : Valid S f (j+2) a b e) :
    extra j a b = false := by
  induction j generalizing a b S with
  | zero => exact h.unblocked (by decide)
  | succ j ih =>
    have hh : block (j+3) a b = false := h.unblocked (by omega)
    rw [extra,if_neg (by rw [hh]; decide)]
    apply Bool.and_eq_false_iff.mpr
    by_cases hs : ∀ p ∈ S, f p = 1
    · left
      have ht := check_false (j+1) a b 17 S h hs (by decide) (fun p hm => (h.hp p hm).2)
      by_cases ha : a%3 = 0
      · simp [ha,parity h hs ha,ht]
      · simp [ha,ht]
    right
    push Not at hs
    obtain ⟨p,hm,hf⟩ := hs
    obtain ⟨hp,hl⟩ := h.hp p hm
    let m := b*floorProd (j+2) a b
    have he : Valid (S.erase p) f (j+2) (a*sigma 1 (p^f p)) (b*p^f p) e := h.erase hm
    have hu : m*p^f p < limit := by
      have hb := product_bound h (by omega) (erase_subset p S)
      rw [he.hc] at hb
      unfold m
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_left _ hb).trans_lt he.hcap
    have ht2 : 2 ≤ f p := by have := h.hf p hm; omega
    have hv := ih _ _ _ he
    have hs := he.sift
    rw [← geom_eq hp] at hv hs
    apply scan_false _ _ p hp hl _ _ _ _ hl (by decide)
    · intro q _ hq
      apply decide_eq_false
      apply not_le_of_gt
      exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hq 2).trans
        (Nat.pow_le_pow_right hp.pos ht2))).trans_lt hu
    · exact powers_false m a b p (f p) _ hp.pos hs hv hu _ _ ht2

private def baseA (a b c : ℕ) := geom 3 a * geom 7 b * geom 11 c
private def baseB (a b c : ℕ) := 2*(3^a*7^b*11^c)

private def allowed (a b c : ℕ) : Bool :=
  let u := baseA a b c
  let v := baseB a b c
  !sieve u || extra 5 u v

private def remaining (a b c : ℕ) : Bool :=
  if a < 2 ∨ b < 1 ∨ c < 1 then true
  else if a ≤ 3 ∧ b = 1 ∧ c = 1 then true
  else if limit ≤ baseB a b c * 17^7 then true
  else allowed a b c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma case_211 : allowed 2 1 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma case_311 : allowed 3 1 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma other_cases : ∀ a : Fin 14, ∀ b : Fin 13, ∀ c : Fin 11,
    remaining a.val b.val c.val = true := by decide +kernel

private lemma exclude {u v w : ℕ} (hu : 2 ≤ u) (hu' : u < 14) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (h : Valid S f 7 (baseA u v w) (baseB u v w) e) : False := by
  have hlow := X_floor h (Subset.refl S)
  rw [h.hc] at hlow
  have hcap := (Nat.mul_le_mul_left _ hlow).trans_lt h.hcap
  have hv' : v < 13 := by
    by_contra! hv'
    have hh : limit ≤ baseB u v w * 17^7 := by
      apply le_trans (by decide : limit ≤ 2*(3^2*7^13*11^1)*17^7)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
        (Nat.pow_le_pow_right (by decide : 0 < 7) hv'))
        (Nat.pow_le_pow_right (by decide : 0 < 11) hw)))
    exact (not_le_of_gt hcap) hh
  have hw' : w < 11 := by
    by_contra! hw'
    have hh : limit ≤ baseB u v w * 17^7 := by
      apply le_trans (by decide : limit ≤ 2*(3^2*7^1*11^11)*17^7)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
        (Nat.pow_le_pow_right (by decide : 0 < 7) hv))
        (Nat.pow_le_pow_right (by decide : 0 < 11) hw')))
    exact (not_le_of_gt hcap) hh
  have hall : allowed u v w = true := by
    by_cases h' : u ≤ 3 ∧ v = 1 ∧ w = 1
    · obtain ⟨hl,rfl,rfl⟩ := h'
      rcases (by omega : u = 2 ∨ u = 3) with rfl | rfl
      · exact case_211
      · exact case_311
    have hh : remaining u v w = true := other_cases ⟨u,hu'⟩ ⟨v,hv'⟩ ⟨w,hw'⟩
    rwa [remaining,if_neg (by omega),if_neg h',if_neg (not_le_of_gt hcap)] at hh
  have he : extra 5 (baseA u v w) (baseB u v w) = false := extra_false 5 _ _ S h
  simp [allowed,h.sift,he] at hall

set_option maxHeartbeats 1300000 in
lemma small_case : H2 := by
  intro n hn ho _ _ h3 hcard h9 hlim h5 h7 h11 h13
  have hn0 := ho.pos
  let A : Finset ℕ := {3,7,11}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 3 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 17 ≤ p := by
    obtain ⟨hm,hex⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 17, i.val.Prime → i.val ∉ A →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 13 := by unfold A; decide
    rcases hs ⟨p,hlt⟩ hpr hex with h | h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
    · change p = 13 at h
      exact h13 (h ▸ hd)
  let f := fun p => n.factorization p
  let Z := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  let a := f 3
  let b := f 7
  let c := f 11
  have ha2 : 2 ≤ a := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h9
  have hb : 1 ≤ b := (by decide : Nat.Prime 7).factorization_pos_of_dvd hn0.ne' h7
  have hcc : 1 ≤ c := (by decide : Nat.Prime 11).factorization_pos_of_dvd hn0.ne' h11
  have heq : n = 3^a*7^b*11^c*Z := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 3^a*7^b*11^c := by simp [A,a,b,c,mul_assoc]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hs : sigma 1 n = sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*
      (∏ p ∈ S, sigma 1 (p^f p)) := by rw [heq]; exact sigma_split hp f a b c
  have ha' : a < 14 := by
    by_contra! hh
    exact hlim ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr hh)
  have hbase : baseB a b c * X S f = 2*n := by rw [heq]; unfold baseB; rw [mul_assoc]; rfl
  have h9' : 9 ∣ baseB a b c := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 ha2) _) _) _
  have h7' : 7 ∣ baseB a b c := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega : b ≠ 0)) _) _) _
  have h11' : 11 ∣ baseB a b c := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega : c ≠ 0)) _) _
  have htest (e : ℕ) (he : e = 2 ∨ e = 6 ∨ e = 26) (hgap : sigma 1 n = 2*n+e) : False := by
    apply exclude (S:=S) (f:=f) (e:=e) ha2 ha' hb hcc
    refine ⟨hc,hp,hf,by unfold baseB; positivity,he,⟨h9',h7',h11'⟩,?_,?_⟩
    · rw [hbase]
      unfold limit
      omega
    · rw [hbase,← hgap,hs,baseA,geom_eq Nat.prime_three,geom_eq (by decide : Nat.Prime 7),
        geom_eq (by decide : Nat.Prime 11)]
      rfl
  exact ⟨htest 2 (by decide),htest 6 (by decide),htest 26 (by decide)⟩

end Gaps

theorem both : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hd ht hc h9 hcap h5 h7 h11 h13
  obtain ⟨h,k,l⟩ := Gaps.small_case n hn ho ha hd ht hc h9 hcap h5 h7 h11 h13
  exact dense_case n hn ho ha hd ht hc h9 hcap h5 h7 h11 h13 h k l

end OMA.E470NoFive693

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := OMA.E470NoFive693.both
