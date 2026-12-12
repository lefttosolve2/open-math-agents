import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1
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
Consider the ten-prime case with 9009 = 9·7·11·13 dividing n.
If 27 divides n, deficiency of the product of 27027 and five
additional distinct primes contradicts the size cap. Hence the
valuation at 3 is exactly two. Since σ(9) = 13, the excess is a
positive multiple of 13 and is smaller than 2 n / 9.

A divisor subset-sum interval for 9009 can be extended across
additional powers of 7, 11 and 13 using small residue representatives,
then across all six other prime powers by adjoining disjoint layers.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470NineCore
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

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x

private def seed : List ℕ :=
  [1,3,7,9,11,13,21,33,39,63,77,91,99,117,143,231,273,429,693,819,1001,1287,3003]

private lemma seed_rep (x : ℕ) (h : 7 ≤ x) (hx : x ≤ 8000) : Rep 9009 x := by
  have hh : checkBitsRange (subsetMask seed) 7 8000 = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show seed.Nodup by decide) (testBit_of_checkBitsRange hh h hx)
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ seed, d ∣ 9009) d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (X : ℕ) := ∀ x : ℕ, 7 ≤ x → x ≤ 8000*X → Rep (9009*X) x

-- A 9009 divisor seed can be reused even when a prime of the seed
-- is repeated. First choose a representative avoiding that prime.
private def digit (p i : ℕ) := if i = 2 ∨ i = 5 ∨ i = 6 then i+p else i

private def digits (p : ℕ) := [1,3,7,9,11,13].filter (fun d => decide (d ≠ p))

private lemma top_up {p : ℕ} (h : p = 7 ∨ p = 11 ∨ p = 13) (i : ℕ) (hi : i < p) :
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ 9009 ∧ ¬ p ∣ d) ∧ ∑ d ∈ t, d = digit p i := by
  have hh : ∀ j : Fin p, (subsetMask (digits p)).testBit (digit p j.val) = true := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  have hn : (digits p).Nodup := by rcases h with rfl | rfl | rfl <;> decide
  have hd : ∀ d ∈ digits p, d ∣ 9009 ∧ ¬ p ∣ d := by
    rcases h with rfl | rfl | rfl <;> decide
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn (hh ⟨i,hi⟩)
  exact ⟨t,fun d hm => hd d (List.mem_toFinset.mp (ht hm)),hs⟩

private lemma grow_base {p X : ℕ} (hp : p = 7 ∨ p = 11 ∨ p = 13) (hx : 0 < X)
    (d : Dense X) : Dense (X*p) := by
  intro x h7 hmax
  by_cases h : x ≤ 8000*X
  · obtain ⟨t,ht,hs⟩ := d x h7 h
    rw [← mul_assoc]
    exact ⟨t, fun r hr => (ht r hr).trans (dvd_mul_right _ _), hs⟩
  have hp0 : 0 < p := by omega
  let z := digit p (x%p)
  have hz : z ≤ 19 := by
    have := Nat.mod_lt x hp0
    unfold z digit
    split <;> omega
  have hdiv : p ∣ x-z := by
    have hh := Nat.mod_add_div x p
    unfold z digit
    split
    · refine ⟨x/p-1,?_⟩
      rw [Nat.mul_sub,mul_one]
      omega
    · exact ⟨x/p,by omega⟩
  obtain ⟨y,hy⟩ := hdiv
  have he : z+p*y=x := by omega
  have hlo : 7 ≤ y := by
    by_contra! hlt
    have hh := Nat.mul_le_mul (show p ≤ 13 by omega) (show y ≤ 6 by omega)
    omega
  have hhi : y ≤ 8000*X := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    rw [show p*(8000*X) = 8000*(X*p) by ring]
    omega
  obtain ⟨a,ha,hsa⟩ := top_up hp (x%p) (Nat.mod_lt x hp0)
  obtain ⟨b,hb,hsb⟩ := d y hlo hhi
  have hd : Disjoint a (b.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨v,_,rfl⟩ := mem_image.mp hv
    exact (ha _ hu).2 (dvd_mul_right _ _)
  refine ⟨a ∪ b.image (p*·), ?_, ?_⟩
  · intro r hr
    rcases mem_union.mp hr with h1 | h2
    · exact (ha r h1).1.trans (dvd_mul_right _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    rw [show 9009*(X*p) = p*(9009*X) by ring]
    exact Nat.mul_dvd_mul_left p (hb v hv)
  · rw [sum_union hd, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp0 hh),
        ← mul_sum, hsa, hsb]
    exact he

private lemma grow_base_pow {p X : ℕ} (hp : p = 7 ∨ p = 11 ∨ p = 13) (hx : 0 < X)
    (d : Dense X) (a : ℕ) : Dense (X*p^a) := by
  have hp0 : 0 < p := by omega
  induction a with
  | zero => simpa using d
  | succ a ih =>
    rw [pow_succ,← mul_assoc]
    exact grow_base hp (by positivity) ih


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

private lemma grow {p X : ℕ} (hp : 0 < p) (h : Dense X)
    (hfree : ¬ p ∣ 9009*X) (hstep : p ≤ 1000*X) (a : ℕ) : Dense (X*p^a) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    intro x hmin hmax
    by_cases hsmall : x ≤ 8000*(X*p^a)
    · obtain ⟨t,ht,hs⟩ := ih x hmin hsmall
      rw [pow_succ,← mul_assoc X,← mul_assoc]
      exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_right _ _), hs⟩
    let w := p^(a+1)
    have hw : 0 < w := pow_pos hp _
    have hsize : w ≤ 1000*(X*p^a) := by
      unfold w
      rw [pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ hstep
    let y := (x-7)/w
    let z := (x-7)%w+7
    have he : z + w*y = x := by
      unfold z y
      have := Nat.mod_add_div (x-7) w
      omega
    have hy : 7 ≤ y := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    have hy' : y ≤ 8000*X := by
      apply Nat.le_of_mul_le_mul_left _ hw
      rw [show w * (8000*X) = 8000*(X*w) by ring]
      change x ≤ 8000*(X*w) at hmax
      omega
    have hz := ih z (by unfold z; omega) (by unfold z; have := Nat.mod_lt (x-7) hw; omega)
    rw [← mul_assoc] at hz ⊢
    rw [← he]
    exact join hp hfree hz (h y hy hy')

-- The size cap gives p ≤ 1000 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all (K : ℕ) (hK : 0 < K) (hseed : Dense K)
    (S : Finset ℕ) (hc : S.card ≤ 6) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 33 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (hfree : ∀ p ∈ S, p.Coprime (9009*K))
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r^f r) * p^(6-S.card) ≤ 112000000000000000) :
    Dense (K * ∏ r ∈ S, r^f r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let p := S.max' hs
      have hm : p ∈ S := S.max'_mem hs
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hm
      let X := ∏ r ∈ T, r^f r
      have he : p^f p * X = ∏ r ∈ S, r^f r := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpf : p ≤ p^f p := Nat.le_self_pow (hf p hm).ne' p
      have hh : Dense (K*X) := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) (fun r hr => hfree r (hT hr)) ?_
        intro r hr
        rw [show 6-T.card = 6-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ ((S.le_max' r (hT hr)).trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : 33^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr =>
          (hp r (hT hr)).2.trans (Nat.le_self_pow (hf r (hT hr)).ne' r))
      have hstep : p ≤ 1000*X := by
        by_contra! h
        have hn : 33^T.card * (1000*33^T.card)^(6-T.card) ≤ 112000000000000000 := by
          have hhi := hlim p hm
          have hle : p*X * p^(6-S.card) ≤ 112000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 6-S.card+1 = 6-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 6, 112000000000000000 < 33^i.val * (1000*33^i.val)^(6-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hcop : p.Coprime (9009*(K*X)) := by
        rw [← mul_assoc]
        apply Nat.Coprime.mul_right (hfree p hm)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p), ← mul_assoc]
      exact grow hpr.pos hh (hpr.coprime_iff_not_dvd.mp hcop)
        (hstep.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left X hK))) (f p)
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty,mul_one]
      exact hseed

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

private lemma lower_bound (T : Finset ℕ) (hc : T.card = 5)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^5) :
    (R+1)^5 * (∏ p ∈ T, p) ≤ R^5 * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^5 * X^R ≤ (R^R)^5 * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^5 * X)^(R+1) ≤ (R^5 * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^5 * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm 5]
        ring
      _ ≤ ((R^R)^5 * Y^(R+1)) * R^5 := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^5), ← pow_mul, ← pow_mul, Nat.mul_comm 5]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))


-- The proper divisors obtained by removing one copy and all copies of p
-- give a uniform bound on the excess, even when a prime occurs repeatedly.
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


private lemma ratio {n B : ℕ} {S T : Finset ℕ} (hn0 : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : S.card = 6) (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (ht : T ⊆ S) (ht6 : T.card < 6)
    (hB : B ∣ n) (hr : (∏ r ∈ S, r) ∣ n)
    (hcop : B.Coprime (∏ r ∈ S, r)) :
    sigma 1 B * (∏ r ∈ T, (r+1)) < (2*B) * (∏ r ∈ T, r) := by
  let X := ∏ r ∈ S, r
  have hx : 0 < X := prod_pos (fun p h => (hp p h).1.pos)
  have hbig := hcop.mul_dvd_of_dvd_of_dvd hB hr
  have hn' := Nat.le_of_dvd hn0 hbig
  have hb := Nat.pos_of_dvd_of_pos hB hn0
  have hss : T ⊂ S := ⟨ht, fun h => by have := card_le_card h; omega⟩
  obtain ⟨r,hr,hr'⟩ := exists_of_ssubset hss
  let Z := ∏ q ∈ T, q
  have hz : 0 < Z := prod_pos (fun q hq => (hp q (ht hq)).1.pos)
  have hd : Z ∣ ∏ q ∈ S.erase r, q :=
    prod_dvd_prod_of_subset _ _ _ (fun q hq => mem_erase.mpr
      ⟨fun h => hr' (h ▸ hq), ht hq⟩)
  have hdX : r * Z ∣ X := by
    unfold X
    rw [← mul_prod_erase S (fun r => r) hr]
    exact Nat.mul_dvd_mul_left _ hd
  have hzX : Z < X := (lt_mul_of_one_lt_left hz (hp r hr).1.one_lt).trans_le
    (Nat.le_of_dvd hx hdX)
  have hd' := (dvd_mul_left Z r).trans hdX
  have hsm := hdef _ (Nat.mem_properDivisors.mpr
    ⟨(Nat.mul_dvd_mul_left B hd').trans hbig,
     (Nat.mul_lt_mul_of_pos_left hzX hb).trans_le hn'⟩)
  have hs : sigma 1 (B*Z) < 2 * (B*Z) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsm _
  have hsZ : sigma 1 Z = ∏ q ∈ T, (q+1) := by
    unfold Z
    rw [isMultiplicative_sigma.map_prod_of_prime T (fun q hq => (hp q (ht hq)).1)]
    apply prod_congr rfl
    intro q hq
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp q (ht hq)).1
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_right hd' hcop),
    hsZ, ← mul_assoc] at hs
  exact hs

private lemma factor_ratio (i : ℕ) :
    sigma 1 (3^i * 1001) = (∑ j ∈ range (i+1), 3^j) * 1344 := by
  have h : sigma 1 1001 = 1344 := by
    rw [show 1001 = 7^1*11^1*13^1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^1*11^1) (13^1)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^1) (11^1)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 1001).pow_left i),
    sigma_one_apply_prime_pow Nat.prime_three,h]

private lemma coprime_large {p : ℕ} (hp : p.Prime) (hlo : 17 ≤ p) (a b c d : ℕ) :
    Nat.Coprime (3^a*7^b*11^c*13^d) p := by
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left a)
    (((Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr (by omega)).pow_left b))
    (((Nat.coprime_primes (by decide : Nat.Prime 11) hp).mpr (by omega)).pow_left c))
    (((Nat.coprime_primes (by decide : Nat.Prime 13) hp).mpr (by omega)).pow_left d)

-- If 27 divides n, remove the largest of the other six primes.
-- The remaining five must have geometric mean exceeding 900.
private lemma no_cube {n : ℕ} {S : Finset ℕ} (hn0 : 0 < n) (hn : n < 10^21)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : S.card = 6) (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (hb : 1001 ∣ n) (hr : (∏ r ∈ S, r) ∣ n) : ¬ 27 ∣ n := by
  intro h27
  have hd : 27027 ∣ n := (by decide : Nat.Coprime 27 1001).mul_dvd_of_dvd_of_dvd h27 hb
  have hcop : Nat.Coprime 27027 (∏ r ∈ S, r) := Nat.Coprime.prod_right
    (fun r hm => coprime_large (hp r hm).1 (hp r hm).2 3 1 1 1)
  have hs : S.Nonempty := card_pos.mp (by omega)
  let p := S.max' hs
  have hpm : p ∈ S := S.max'_mem hs
  let T := S.erase p
  have ht : T ⊆ S := erase_subset _ _
  have h5 : T.card = 5 := by have hlen : T.card+1 = S.card := card_erase_add_one hpm; omega
  have hrat := ratio hn0 hdef hc hp ht (by omega) hd hr hcop
  have hsig : sigma 1 27027 = 53760 := by
    rw [show 27027 = 3^3*1001 by decide,factor_ratio]; decide
  rw [hsig] at hrat
  have hbound : 900^5 < ∏ q ∈ T, q := by
    by_contra! hle
    have h := lower_bound T h5 (fun q hq => (hp q (ht hq)).1.pos) 900 (by decide) hle
    clear * - h hrat
    omega
  have hmax : 900 < p := by
    by_contra! h
    apply (not_le_of_gt hbound)
    rw [← h5,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (S.le_max' q (ht hq)).trans h)
  have hle := Nat.le_of_dvd hn0 (hcop.mul_dvd_of_dvd_of_dvd hd hr)
  rw [← mul_prod_erase S (fun q => q) hpm] at hle
  have hge : 27027 * (900 * 900^5) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hmax.le hbound.le)).trans hle
  exact (not_lt_of_ge ((show 10^21 ≤ 27027 * (900*900^5) by decide).trans hge)) hn

private lemma initial (u v w : ℕ) : Dense (7^u * 11^v * 13^w) := by
  have h : Dense 1 := by simpa [Dense] using seed_rep
  have h7 : Dense (7^u) := by
    simpa using grow_base_pow (p:=7) (by decide) (by decide) h u
  have h11 := grow_base_pow (p:=11) (by decide) (by positivity) h7 v
  exact grow_base_pow (by decide) (by positivity) h11 w

private lemma finish {n K X : ℕ} (hn0 : 0 < n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (h27 : ¬ 27 ∣ n)
    (hfac : n = 9009*K*X) (hd : Dense (K*X)) : n.Pseudoperfect := by
  let m := 1001*(K*X)
  have heq : n = 3^2*m := by rw [hfac]; unfold m; ring
  have hcop : Nat.Coprime 3 m := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    apply h27
    rw [heq]
    exact Nat.mul_dvd_mul (dvd_refl (3^2)) h
  let e := sigma 1 n - 2*n
  have hlo : 7 ≤ e := by
    have hsig : sigma 1 (3^2) = 13 := by rw [sigma_one_apply_prime_pow Nat.prime_three]; decide
    have hab : 2*n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    unfold e
    unfold m at heq hcop
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left 2),hsig] at hab ⊢
    clear * - hab
    omega
  have hhi : e < 2002*(K*X) :=
    (excess_bound hn0 hdef Nat.prime_three (by decide : 0 < 2) hcop heq).trans_eq
      (by unfold m; ring)
  obtain ⟨t,ht,hst⟩ := hd e hlo (by omega)
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d htd
  have hle : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  rw [mul_assoc] at hfac
  exact Nat.mem_properDivisors.mpr ⟨by rw [hfac]; exact ht d htd,
    by clear * - hle hhi hfac; omega⟩

set_option maxHeartbeats 900000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n hn ho ha hdef h3 hcard h9 _ h5 hsmall
  obtain ⟨h7,h11,h13⟩ := hsmall
  have hn0 := ho.pos
  let A : Finset ℕ := {3,7,11,13}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 6 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 4 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 17 ≤ p := by
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hsmall : ∀ i : Fin 17, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 5 := by
      unfold A
      decide
    rcases hsmall ⟨p,hlt⟩ hpr he with h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
  have hr : (∏ p ∈ S, p) ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hb : 1001 ∣ n := (by decide : Nat.Coprime (7*11) 13).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd h7 h11) h13
  have h27 := no_cube hn0 hn hdef hc hp hb hr
  have hd : 9009 ∣ n := (by decide : Nat.Coprime 9 1001).mul_dvd_of_dvd_of_dvd h9 hb
  have hcop : Nat.Coprime 9009 (∏ r ∈ S, r) := Nat.Coprime.prod_right
    (fun r hm => coprime_large (hp r hm).1 (hp r hm).2 2 1 1 1)
  have hlarge (p : ℕ) (h : p ∈ S) : p.Prime ∧ 33 ≤ p := by
    have hh := ratio hn0 hdef hc hp (singleton_subset_iff.mpr h) (by simp) hd hr hcop
    have hsig : sigma 1 9009 = 17472 := by
      rw [show 9009 = 3^2*1001 by decide,factor_ratio]; decide
    rw [prod_singleton,prod_singleton,hsig] at hh
    refine ⟨(hp p h).1,?_⟩
    clear * - hh
    omega
  let f := fun p => n.factorization p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  have hv3 : f 3 = 2 := by
    have hlo : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h9
    have hhi : ¬ 3 ≤ n.factorization 3 :=
      fun h => h27 ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr h)
    unfold f
    omega
  have hf' (p : ℕ) (hpr : p.Prime) (h : p ∣ n) : ∃ i : ℕ, f p = i+1 :=
    Nat.exists_eq_succ_of_ne_zero (hpr.factorization_pos_of_dvd hn0.ne' h).ne'
  obtain ⟨u,hu⟩ := hf' 7 (by decide) h7
  obtain ⟨v,hv⟩ := hf' 11 (by decide) h11
  obtain ⟨w,hw⟩ := hf' 13 (by decide) h13
  let K := 7^u*11^v*13^w
  let X := ∏ p ∈ S, p^f p
  have hK : 0 < K := by unfold K; positivity
  have hbase : 9009*K = 3^2*7^(u+1)*11^(v+1)*13^(w+1) := by
    unfold K
    rw [pow_succ 7,pow_succ 11,pow_succ 13]
    ring
  have hfac : n = 9009*K*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 9009*K := by
      rw [hbase]
      simp [A,hv3,hu,hv,hw]
      ring
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hupp : X ≤ 112000000000000000 := by
    have hle : 9009*X ≤ n := by
      rw [hfac]
      exact Nat.mul_le_mul_right X (Nat.le_mul_of_pos_right 9009 hK)
    clear * - hle hn
    omega
  apply finish hn0 ha hdef h27 hfac
  apply dense_all K hK (initial u v w) S hc.le f hlarge hf
  · intro p h
    rw [hbase]
    exact (coprime_large (hp p h).1 (hp p h).2 _ _ _ _).symm
  · intro p _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    exact hupp

end OMA.E470NineCore

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1.H1 := OMA.E470NineCore.solve_all
