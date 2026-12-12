import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Ten primes, with a single factor of 5

Write n = 15 · 7^b · X. Remove the exact power of any prime r:
the excess σ(n) − 2n is smaller than twice what remains, by deficiency
of n/r and the geometric sum for σ(r^a). In particular the excess is
a multiple of six below 30 X. We construct it as a sum of distinct
divisors, then take the complement among the proper divisors.

The useful invariant is coverage of *multiples of six*. This permits
successive powers of a prime, each in its own disjoint layer. If b ≥ 2
we can start at 735. If b = 1 we start at 105 times a small prime q,
omitting any additional copies of q when convenient. The excess bound
obtained by removing q^a compensates for these missing copies.
The case q = 13 needs an extra argument if the next prime is far away.

The subset-mask certificate and complement argument adapt the ones in
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
The Bernoulli estimate also appears in the higher-valuation proofs in
PR #273155.
-/

namespace OMA.E470OneFive
open Finset ArithmeticFunction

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

private lemma sp_join {d n y x c m z w : ℕ} (h : d*y ≤ n*x) (k : c*z ≤ m*w) :
    d*c*(y*z) ≤ n*m*(x*w) := by
  rw [Nat.mul_mul_mul_comm d, Nat.mul_mul_mul_comm n]
  exact Nat.mul_le_mul h k

private lemma sp_contra {b X Y j k d n : ℕ}
    (h : 2*(15*7^b*X) < 24*sigma 1 (7^b)*Y)
    (hs : j*sigma 1 (7^b) ≤ k*7^b) (hr : d*Y ≤ n*X)
    (hj : 0 < j) (hd : 0 < d) (hc : 24*(k*n) ≤ 30*(j*d)) : False := by
  apply (not_lt_of_ge _ (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hj hd)))
  calc
    j*d*(24*sigma 1 (7^b)*Y) = 24*(j*d*(sigma 1 (7^b)*Y)) := by ring
    _ ≤ 24*(k*n*(7^b*X)) := Nat.mul_le_mul_left _ (sp_join hs hr)
    _ = 24*(k*n)*(7^b*X) := by ring
    _ ≤ 30*(j*d)*(7^b*X) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

set_option maxHeartbeats 700000 in
lemma small_primes (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p) (f : ℕ → ℕ) (_hf : ∀ p ∈ S, 0 < f p)
    (b : ℕ) (_hb : 1 ≤ b) (ha : (15 * 7^b * (∏ p ∈ S, p ^ f p)).Abundant) :
    (b = 1 → ∃ p ∈ S, p ≤ 71) ∧ (∃ p ∈ S, p ≤ 105) ∧
    (b = 1 → ∀ r ∈ S, (r = 13 → f r = 1) → ∃ p ∈ S.erase r, p ≤ (if r = 13 then 429 else 230)) := by
  -- The ratio bounds hold even for zero exponents.
  have p7 : Nat.Prime 7 := by decide
  have h15 : sigma 1 15 = 24 := by
    rw [show 15 = 3^1*5^1 by decide, isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime (3^1) (5^1)), sigma_one_apply_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow Nat.prime_five]
    decide
  have hc1 : Nat.Coprime (15*7^b) (∏ p ∈ S, p^f p) := by
    apply Nat.Coprime.prod_right
    intro p hm
    obtain ⟨hpr,hlo⟩ := hp p hm
    change Nat.Coprime (3*5*7^b) (p^f p)
    exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((Nat.coprime_primes Nat.prime_three hpr).mpr (by omega))
      ((Nat.coprime_primes Nat.prime_five hpr).mpr (by omega)))
      (((Nat.coprime_primes p7 hpr).mpr (by omega)).pow_left b)).pow_right _
  have hsig : sigma 1 (∏ p ∈ S, p^f p) = ∏ p ∈ S, sigma 1 (p^f p) :=
    isMultiplicative_sigma.map_prod (fun p => p^f p) S (fun p hm q hn hne =>
      ((Nat.coprime_primes (hp p hm).1 (hp q hn).1).mpr hne).pow _ _)
  have h : 2*(15*7^b*(∏ p ∈ S, p^f p)) <
      24*sigma 1 (7^b)*(∏ p ∈ S, sigma 1 (p^f p)) := by
    rw [← h15, ← hsig, ← isMultiplicative_sigma.map_mul_of_coprime
      ((by decide : Nat.Coprime 15 7).pow_right b),
      ← isMultiplicative_sigma.map_mul_of_coprime hc1, sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hs (h1 : b = 1) : 7*sigma 1 (7^b) ≤ 8*7^b := by
    rw [h1,sigma_one_apply_prime_pow p7]; decide
  refine ⟨?_,?_,?_⟩
  · intro h1
    by_contra! hn
    let U := S.filter (· < 83)
    have hu : U ⊆ S := filter_subset _ _
    have hU (p : ℕ) (hm : p ∈ U) : p = 73 ∨ p = 79 := by
      have h83 := (mem_filter.mp hm).2
      have ht : ∀ i : Fin 83, 71 < i.val → i.val.Prime → i.val = 73 ∨ i.val = 79 := by decide
      exact ht ⟨p,h83⟩ (hn p (hu hm)) (hp p (hu hm)).1
    have hu2 : U.card ≤ 2 := by
      have ht : U ⊆ ({73,79} : Finset ℕ) := by intro p hm; simpa using hU p hm
      exact (card_le_card ht).trans (by decide)
    have hu' := sp_prod U f 72 (fun p hm => ⟨(hp p (hu hm)).1, by have := hU p hm; omega⟩)
    have hv := sp_prod (S \ U) f 82 (by
      intro p hm
      obtain ⟨hm',hne⟩ := mem_sdiff.mp hm
      exact ⟨(hp p hm').1,le_of_not_gt (fun hlt => hne (mem_filter.mpr ⟨hm',hlt⟩))⟩)
    have ht := sp_join hv hu'
    rw [prod_sdiff hu,prod_sdiff hu,card_sdiff_of_subset hu,hc] at ht
    have hcheck : ∀ i : Fin 3, 24*(8*((82+1)^(7-i.val)*(72+1)^i.val)) ≤
        30*(7*(82^(7-i.val)*72^i.val)) := by decide
    exact sp_contra h (hs h1) ht (by decide) (by positivity) (hcheck ⟨U.card,by omega⟩)
  · by_contra! hn
    have ht := sp_prod S f 105 (fun p hm => ⟨(hp p hm).1, hn p hm⟩)
    rw [hc] at ht
    exact sp_contra h (sp_power p7 (show 6+1 ≤ 7 by decide) b) ht
      (by decide) (by decide) (by decide)
  · intro h1 r hm hr
    by_contra! hn
    obtain ⟨hpr,hlo⟩ := hp r hm
    have he : (S.erase r).card = 6 := by have := card_erase_add_one hm; omega
    by_cases h13 : r = 13
    · have hu : 13 * sigma 1 (r^f r) ≤ 14 * (r^f r) := by
        rw [hr h13,h13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]; decide
      have hv := sp_prod (S.erase r) f 428 (fun p hq =>
        ⟨(hp p (mem_of_mem_erase hq)).1,by have := hn p hq; rw [if_pos h13] at this; omega⟩)
      have ht := sp_join hu hv
      rw [he, mul_prod_erase S (fun p => sigma 1 (p^f p)) hm,
        mul_prod_erase S (fun p => p^f p) hm] at ht
      exact sp_contra h (hs h1) ht (by decide) (by decide) (by decide)
    · have h17 : 17 ≤ r := by
        by_contra! hlt
        have ht : ∀ i : Fin 17, 13 ≤ i.val → i.val.Prime → i.val = 13 := by decide
        exact h13 (ht ⟨r,hlt⟩ hlo hpr)
      have hv := sp_prod (S.erase r) f 229 (fun p hq =>
        ⟨(hp p (mem_of_mem_erase hq)).1,by have := hn p hq; rw [if_neg h13] at this; omega⟩)
      have ht := sp_join (sp_power hpr (show 16+1 ≤ r from h17) (f r)) hv
      rw [he, mul_prod_erase S (fun p => sigma 1 (p^f p)) hm,
        mul_prod_erase S (fun p => p^f p) hm] at ht
      exact sp_contra h (hs h1) ht (by decide) (by decide) (by decide)

end OMA.E470OneFive

namespace OMA.E470OneFive
open Finset ArithmeticFunction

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


-- A direct bit-mask certificate for consecutive multiples of six.
private def six (l : List ℕ) (C : ℕ) : Bool :=
  let m := subsetMask l
  (List.range (C+1)).all fun i => m.testBit (6*i)

private lemma bits {l : List ℕ} {B C : ℕ} (hn : l.Nodup)
    (hd : ∀ d ∈ l, d ∣ B) (hh : six l C = true) {i : ℕ}
    (hi : i ≤ C) : Rep B (6*i) := by
  have ht := List.all_eq_true.mp hh i (List.mem_range.mpr (by omega))
  obtain ⟨t,ht',hs⟩ := subsetSum_of_testBit hn ht
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht' h)),hs⟩

private def seed : List ℕ := [1,3,5,7,15,21,35,105]
private def layer (p : ℕ) : List ℕ := seed ++ seed.map (p * ·)

private lemma first {p : ℕ} (hp : p.Prime) (h : 13 ≤ p) (hu : p ≤ 71)
    {i : ℕ} (hi : i ≤ 14*p) : Rep (105*p) (6*i) := by
  have cases : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨
      p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 := by
    have hlist : ∀ r : Fin 72, r.val.Prime → 13 ≤ r.val → r.val = 13 ∨ r.val = 17 ∨
        r.val = 19 ∨ r.val = 23 ∨ r.val = 29 ∨ r.val = 31 ∨ r.val = 37 ∨ r.val = 41 ∨
        r.val = 43 ∨ r.val = 47 ∨ r.val = 53 ∨ r.val = 59 ∨ r.val = 61 ∨ r.val = 67 ∨
        r.val = 71 := by decide +kernel
    exact hlist ⟨p,by omega⟩ hp h
  apply bits (l:=layer p) _ _ _ hi
  all_goals rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma second {i : ℕ} (hi : i ≤ 105) : Rep 735 (6*i) := by
  let L := [1,3,5,7,15,21,35,49,105,147,245]
  apply bits (l:=L) _ _ _ hi
  all_goals unfold L; decide +kernel

private lemma thirteen {x : ℕ} (h : x ≠ 2) (hi : x ≤ 1320) : Rep (105*13) x := by
  have hbit : (subsetMask (layer 13)).testBit x = true := by
    by_cases hx : 3 ≤ x
    · exact testBit_of_checkBitsRange (C:=3) (B:=1320) (by decide +kernel) hx hi
    have hl : x = 0 ∨ x = 1 := by omega
    rcases hl with rfl|rfl <;> decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show (layer 13).Nodup by decide) hbit
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ layer 13, d ∣ 105*13) d (List.mem_toFinset.mp (ht hd)),hs⟩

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

private def Dense (B C X : ℕ) := ∀ i ≤ C*X, Rep (B*X) (6*i)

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
    rw [show 6 * (i % w) + p^(a+1) * (6*(i/w)) = 6*i by
      calc
        _ = 6 * (i % w + w*(i/w)) := by unfold w; ring
        _ = _ := by rw [Nat.mod_add_div]] at z
    exact z

-- The first two primes may be far apart when the first one is 13.
-- Work in units of one instead of six for just this step.
private lemma grow13 {p : ℕ} (hp : 0 < p) (hf : ¬ p ∣ 105*13) (hs : p ≤ 429)
    (a : ℕ) (x : ℕ) (h2 : x ≠ 2) (hx : x ≤ 1320*p^a) :
    Rep (105*13*p^a) x := by
  induction a generalizing x with
  | zero => simpa using thirteen h2 (by simpa using hx)
  | succ a ih =>
    let w := p^(a+1)
    have hw : 0 < w := pow_pos hp _
    by_cases h : x ≤ 1320*p^a
    · obtain ⟨t,ht,he⟩ := ih x h2 h
      rw [pow_succ,← mul_assoc]
      exact ⟨t,fun d hd => (ht d hd).trans (dvd_mul_right _ _),he⟩
    have h3 : 3*w ≤ 1320*p^a := by
      unfold w
      rw [pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    let q := (x-3)/w
    let r := (x-3)%w+3
    have he : r + w*q = x := by
      have hh := Nat.mod_add_div (x-3) w
      unfold q r
      omega
    have hr : 3 ≤ r ∧ r < w+3 := by unfold r; have := Nat.mod_lt (x-3) hw; omega
    have hq : q ≤ 1320 := by
      apply Nat.le_of_mul_le_mul_left _ hw
      change x ≤ 1320*w at hx
      rw [mul_comm w 1320]; omega
    have hh : ∃ y z : ℕ, y ≠ 2 ∧ y ≤ 1320 ∧ z ≠ 2 ∧ z ≤ 1320*p^a ∧ z+w*y=x := by
      have hlen : 2*w+2 ≤ 1320*p^a := by
        have : 0 < p^a := pow_pos hp _
        omega
      by_cases hq' : q = 2
      · refine ⟨1,r+w,by decide,by decide,by omega,by omega,?_⟩
        rw [hq',mul_two] at he
        rw [mul_one]; omega
      exact ⟨q,r,hq',hq,by omega,by omega,he⟩
    obtain ⟨y,z,hy,hy',hz,hz',heq⟩ := hh
    rw [← heq]
    exact join hp hf (ih z hz hz') (thirteen hy hy')

-- Once the smallest prime is accounted for, the size cap and the
-- six-prime lower bound control all but the first extension.
private lemma rest (B C Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (init : Dense B C Y) (hy : 13 ≤ Y) (hc : 14 ≤ C)
    (hs : S.card ≤ 6) (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p)
    (hpos : ∀ p ∈ S, 0 < f p)
    (hfree : ∀ p ∈ S, Nat.Coprime p (B*Y))
    (hstart : S.Nonempty → 1365 ≤ C*Y ∨ ∃ p ∈ S, p ≤ C*Y ∨
      (B = 105 ∧ C = 14 ∧ Y = 13 ∧ p ≤ 429))
    (hsix : ∀ U ⊆ S, U.card = 5 → 35^6 < Y*(∏ r ∈ U, r^f r))
    (hlim : ∀ p ∈ S, Y * (∏ r ∈ S, r^f r) * p^(6-S.card) ≤ 9600000000000000000) :
    Dense B C (Y * ∏ r ∈ S, r^f r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · let p := S.max' hne
      have hm : p ∈ S := S.max'_mem hne
      have hpr := (hp p hm).1
      let T := S.erase p
      have ht : T ⊆ S := erase_subset _ _
      have hn : T.card + 1 = S.card := card_erase_add_one hm
      let X := Y * ∏ r ∈ T, r^f r
      have he : X * p^f p = Y * ∏ r ∈ S, r^f r := by
        unfold X
        rw [mul_assoc,mul_comm (∏ r ∈ T, r^f r),mul_prod_erase S (fun r => r^f r) hm]
      have pp : p ≤ p^f p := Nat.le_of_dvd (pow_pos hpr.pos _)
        (dvd_pow_self _ (hpos p hm).ne')
      have hminT : T.Nonempty → 1365 ≤ C*Y ∨ ∃ p ∈ T, p ≤ C*Y ∨
          (B = 105 ∧ C = 14 ∧ Y = 13 ∧ p ≤ 429) := by
        rintro ⟨r,hr⟩
        rcases hstart hne with h|⟨q,hq,hq'⟩
        · exact .inl h
        right
        by_cases hqp : q = p
        · have hrp : r ≤ p := S.le_max' r (ht hr)
          exact ⟨r,hr,by omega⟩
        exact ⟨q,mem_erase.mpr ⟨hqp,hq⟩,hq'⟩
      have d : Dense B C X := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (ht hr))
          (fun r hr => hpos r (ht hr)) (fun r hr => hfree r (ht hr)) hminT
          (fun U hU => hsix U (hU.trans ht)) ?_
        intro r hr
        rw [show 6-T.card = 6-S.card+1 by omega,pow_succ',← mul_assoc]
        have hg : X*r ≤ Y * ∏ s ∈ S, s^f s := by
          rw [← he]
          exact Nat.mul_le_mul_left _ ((S.le_max' r (ht hr)).trans pp)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (ht hr))
      have hcop : Nat.Coprime p (B*X) := by
        unfold X
        rw [← mul_assoc]
        apply Nat.Coprime.mul_right (hfree p hm)
        apply Nat.Coprime.prod_right
        exact fun r hr => ((Nat.coprime_primes hpr (hp r (ht hr)).1).mpr
          (Ne.symm (mem_erase.mp hr).1)).pow_right _
      have hf : ¬ p ∣ B*X := hpr.coprime_iff_not_dvd.mp hcop
      rw [← he]
      by_cases step : p ≤ C*X
      · exact grow d hpr.pos hf step _
      have hx : 13^(T.card+1) ≤ X := by
        rw [pow_succ',← prod_const]
        apply Nat.mul_le_mul hy
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr =>
          (hp r (ht hr)).2.trans (Nat.le_of_dvd (pow_pos (hp r (ht hr)).1.pos _)
            (dvd_pow_self _ (hpos r (ht hr)).ne')))
      have hhi : X * p^(6-T.card) ≤ 9600000000000000000 := by
        rw [show 6-T.card = 6-S.card+1 by omega,pow_succ',← mul_assoc]
        have ho := hlim p hm
        rw [← he] at ho
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left X pp)).trans ho
      by_cases ht0 : T.card = 0
      · have hxy : X = Y := by unfold X; rw [card_eq_zero.mp ht0, prod_empty,mul_one]
        rw [hxy] at hf step hhi ⊢
        rw [ht0] at hhi
        rcases hstart hne with h|⟨q,hq,hq'⟩
        · have hh := Nat.mul_le_mul hy (Nat.pow_le_pow_left (show 1365 ≤ p by omega) (6-0))
          omega
        have hqp : q = p := by
          by_contra hg
          have : q ∈ T := mem_erase.mpr ⟨hg,hq⟩
          have := card_pos.mpr ⟨q,this⟩
          omega
        obtain ⟨rfl,rfl,rfl,hp'⟩ := hq'.resolve_left (by omega)
        intro i hi
        rw [← mul_assoc]
        exact grow13 hpr.pos hf (by omega) _ _ (by omega) (by omega)
      have hl : 14*X ≤ p := (Nat.mul_le_mul_right X hc).trans (by omega)
      by_cases ht5 : T.card = 5
      · have hh : 35^6 < X := hsix T ht ht5
        rw [ht5,show 6-5=1 by decide,pow_one] at hhi
        have ht' := Nat.mul_le_mul hh.le (show 14*35^6 ≤ p by omega)
        omega
      have hh := Nat.mul_le_mul hx (Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left 14 hx).trans hl) (6-T.card))
      have check : ∀ i : Fin 5, 0 < i.val →
          9600000000000000000 < 13^(i.val+1)*(14*13^(i.val+1))^(6-i.val) := by decide
      exact False.elim ((not_lt_of_ge (hh.trans hhi)) (check ⟨T.card,by omega⟩ (Nat.pos_of_ne_zero ht0)))
    · rw [not_nonempty_iff_eq_empty.mp hne,prod_empty,mul_one]
      exact init

-- Keep only Y of the smallest prime power q^f(q).  For b=1, the
-- sharper excess estimate after removing q^f(q) lets us take Y=q.
private lemma extend (S : Finset ℕ) (f : ℕ → ℕ) (q B C Y : ℕ)
    (hs : S.card = 7) (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p)
    (hpos : ∀ p ∈ S, 0 < f p)
    (hcap : 105 * (∏ p ∈ S, p^f p) < 10^21)
    (hsix : ∀ U ⊆ S, U.card = 6 → 35^6 < ∏ r ∈ U, r)
    (hq : q ∈ S) (hy : q ≤ Y) (hd : Y ∣ q^f q) (hc : 14 ≤ C)
    (hb : B ∣ 735) (init : Dense B C Y)
    (hstart : 1365 ≤ C*Y ∨ ∃ p ∈ S.erase q, p ≤ C*Y ∨
      (B = 105 ∧ C = 14 ∧ Y = 13 ∧ p ≤ 429)) :
    Dense B C (Y * ∏ r ∈ S.erase q, r^f r) := by
  let T := S.erase q
  have ht : T ⊆ S := erase_subset _ _
  have hn : T.card + 1 = S.card := card_erase_add_one hq
  have hq' := hp q hq
  refine rest B C Y T f init (hq'.2.trans hy) hc (by omega)
    (fun p h => hp p (ht h)) (fun p h => hpos p (ht h)) ?_ (fun _ => hstart) ?_ ?_
  · intro p hm
    have hh := hp p (ht hm)
    have h735 : p.Coprime 735 := by
      have h3 := (Nat.coprime_primes hh.1 Nat.prime_three).mpr (by omega)
      have h5 := (Nat.coprime_primes hh.1 Nat.prime_five).mpr (by omega)
      have h7 := (Nat.coprime_primes hh.1 (by decide : Nat.Prime 7)).mpr (by omega)
      exact (h3.mul_right h5).mul_right (h7.pow_right 2)
    apply Nat.Coprime.mul_right (Nat.Coprime.of_dvd_right hb h735)
    exact Nat.Coprime.of_dvd_right hd
      (((Nat.coprime_primes hh.1 hq'.1).mpr (mem_erase.mp hm).1).pow_right _)
  · intro U hu hu5
    have notin : q ∉ U := fun h => notMem_erase _ _ (hu h)
    have hh := hsix (insert q U) (insert_subset hq (hu.trans ht)) (by rw [card_insert_of_notMem notin,hu5])
    rw [prod_insert notin] at hh
    exact hh.trans_le (Nat.mul_le_mul hy (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun r hr => Nat.le_of_dvd (pow_pos (hp r (ht (hu hr))).1.pos _)
        (dvd_pow_self _ (hpos r (ht (hu hr))).ne'))))
  · intro p _
    rw [show T.card = 6 by omega,Nat.sub_self,pow_zero,mul_one]
    have hd' := Nat.mul_le_mul_right (∏ r ∈ T, r^f r)
      (Nat.le_of_dvd (pow_pos hq'.1.pos _) hd)
    rw [mul_prod_erase S (fun r => r^f r) hq] at hd'
    omega

private lemma lift_rep {x y B C X M : ℕ} (d : Dense B C X) (hy : x = 6*y)
    (h : x ≤ 6*(C*X)) (hd : B*X ∣ M) : Rep M x := by
  obtain ⟨t,ht,he⟩ := d y (by omega)
  exact ⟨t,fun r hr => (ht r hr).trans hd,he.trans hy.symm⟩

set_option maxHeartbeats 600000 in
lemma rich : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (b : ℕ), S.card = 7 → (∀ p ∈ S, p.Prime ∧ 13 ≤ p) → (∀ p ∈ S, 0 < f p) → 1 ≤ b → (15 * 7^b * (∏ p ∈ S, p ^ f p)).Abundant → 15 * 7^b * (∏ p ∈ S, p ^ f p) < 10^21 → (∀ T ⊆ S, T.card = 6 → 35^6 < ∏ p ∈ T, p) → ∀ x : ℕ, 6 ∣ x → x ≤ 30 * (∏ p ∈ S, p ^ f p) → (∀ r ∈ S, x ≤ 210 * (∏ p ∈ S.erase r, p ^ f p) ∨ b ≠ 1) → ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ (15 * 7^b * (∏ p ∈ S, p ^ f p))) ∧ ∑ d ∈ t, d = x := by
  intro S f b hs hp hf hb ha hn hsix x hx h30 h210
  obtain ⟨y,hy⟩ := hx
  obtain ⟨h71,h105,hnext⟩ := small_primes S hs hp f hf b hb ha
  have hB : 105 ≤ 15*7^b := Nat.mul_le_mul_left 15
    (Nat.le_of_dvd (by positivity) (dvd_pow_self 7 (by omega : b ≠ 0)))
  have hcap := (Nat.mul_le_mul_right (∏ p ∈ S, p^f p) hB).trans_lt hn
  by_cases hb1 : b = 1
  · subst b
    obtain ⟨q,hq,hu⟩ := h71 rfl
    have hq' := hp q hq
    have hd : q ∣ q^f q := dvd_pow_self _ (hf q hq).ne'
    have he : q^f q * (∏ r ∈ S.erase q, r^f r) = ∏ r ∈ S, r^f r := mul_prod_erase S (fun r => r^f r) hq
    have init : Dense 105 14 q := fun _ hi => first hq'.1 hq'.2 hu hi
    by_cases h13 : q = 13 ∧ f q ≠ 1
    · obtain ⟨rfl,hne⟩ := h13
      have h13cop : ¬ 13 ∣ 105*1 := by decide
      have small : Dense 105 14 1 := by
        intro i hi
        rw [mul_one]
        apply bits (l:=seed) (C:=14) (by decide) (by decide) (by decide +kernel) (by omega)
      have add := grow small (by decide : 0 < 13) h13cop (by decide) (f 13)
      rw [one_mul] at add
      have hlo : 13^2 ≤ 13^f 13 := Nat.pow_le_pow_right (by decide) (by have := hf _ hq; omega)
      have d := extend S f 13 105 14 (13^f 13) hs hp hf hcap hsix hq (by omega)
        (dvd_refl _) (by decide) (by decide) add (.inl (by omega))
      rw [he] at d
      exact lift_rep d hy (by omega) (dvd_refl _)
    have hmin : 1365 ≤ 14*q ∨ ∃ p ∈ S.erase q, p ≤ 14*q ∨
        (105 = 105 ∧ 14 = 14 ∧ q = 13 ∧ p ≤ 429) := by
      right
      obtain ⟨p,hm,hb⟩ := hnext rfl q hq (by omega)
      refine ⟨p,hm,?_⟩
      by_cases h : q = 13
      · rw [if_pos h] at hb
        exact .inr ⟨rfl,rfl,h,hb⟩
      rw [if_neg h] at hb
      have h17 : 17 ≤ q := by
        by_contra! hlt
        have hmm : q = 14 ∨ q = 15 ∨ q = 16 := by omega
        rcases hmm with rfl | rfl | rfl
        · exact (by decide : ¬ Nat.Prime 14) hq'.1
        · exact (by decide : ¬ Nat.Prime 15) hq'.1
        · exact (by decide : ¬ Nat.Prime 16) hq'.1
      exact .inl (by omega)
    have d := extend S f q 105 14 q hs hp hf hcap hsix hq le_rfl hd
      (by decide) (by decide) init hmin
    apply lift_rep d hy
    · have hu' := (h210 q hq).resolve_right (by simp)
      have hh := Nat.mul_le_mul_right (∏ r ∈ S.erase q, r^f r) hq'.2
      omega
    · rw [← he]
      exact Nat.mul_dvd_mul_left 105 (Nat.mul_dvd_mul hd (dvd_refl _))
  · obtain ⟨q,hq,hu⟩ := h105
    have hq' := hp q hq
    have hq7 : q.Coprime 735 := by
      have h3 := (Nat.coprime_primes hq'.1 Nat.prime_three).mpr (by omega)
      have h5 := (Nat.coprime_primes hq'.1 Nat.prime_five).mpr (by omega)
      have h7 := (Nat.coprime_primes hq'.1 (by decide : Nat.Prime 7)).mpr (by omega)
      exact (h3.mul_right h5).mul_right (h7.pow_right 2)
    have start : Dense 735 105 1 := by
      intro i hi
      rw [mul_one]
      exact second (by omega)
    have hv : ¬ q ∣ 735*1 := by rw [mul_one]; exact hq'.1.coprime_iff_not_dvd.mp hq7
    have init := grow start hq'.1.pos hv (by omega) (f q)
    rw [one_mul] at init
    have hh : q ≤ q^f q := Nat.le_of_dvd (pow_pos hq'.1.pos _) (dvd_pow_self _ (hf q hq).ne')
    have d := extend S f q 735 105 (q^f q) hs hp hf hcap hsix hq hh (dvd_refl _)
      (by decide) (dvd_refl _) init (.inl (by omega))
    rw [mul_prod_erase S (fun r => r^f r) hq] at d
    have hbig : 735 ∣ 15*7^b := Nat.mul_dvd_mul_left 15
      (pow_dvd_pow 7 (by omega : 2 ≤ b))
    exact lift_rep d hy (by omega) (Nat.mul_dvd_mul hbig (dvd_refl _))

end OMA.E470OneFive

namespace OMA.E470OneFive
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

private lemma lower_bound (T : Finset ℕ) (hc : T.card = 6)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^6) :
    (R+1)^6 * (∏ p ∈ T, p) ≤ R^6 * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^6 * X^R ≤ (R^R)^6 * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^6 * X)^(R+1) ≤ (R^6 * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^6 * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm 6]
        ring
      _ ≤ ((R^R)^6 * Y^(R+1)) * R^6 := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^6), ← pow_mul, ← pow_mul, Nat.mul_comm 6]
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

private lemma cm105 {p : ℕ} (hp : p.Prime) (hlo : 13 ≤ p) : Nat.Coprime 105 p :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    ((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)))
    ((Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr (by omega))

private lemma sig15 : sigma 1 15 = 24 := by
  rw [show 15 = 3^1*5^1 by decide, isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^1) (5^1)), sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma sig105 : sigma 1 105 = 192 := by
  rw [show 105 = 15*7^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 15 (7^1)), sig15,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  decide

private lemma six_large (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p) (n : ℕ) (hn0 : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hbig : 105 * (∏ p ∈ S, p) ∣ n) :
    ∀ T ⊆ S, T.card = 6 → 35^6 < ∏ p ∈ T, p := by
  intro T ht ht6
  let X := ∏ p ∈ S, p
  have hx : 0 < X := prod_pos (fun p h => (hp p h).1.pos)
  have hcop : Nat.Coprime 105 X := Nat.Coprime.prod_right
    (fun p h => cm105 (hp p h).1 (hp p h).2)
  have hn' := Nat.le_of_dvd hn0 hbig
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
    ⟨(Nat.mul_dvd_mul_left 105 hd').trans hbig,
     (Nat.mul_lt_mul_of_pos_left hzX (by decide : 0 < 105)).trans_le hn'⟩)
  have hs : sigma 1 (105*Z) < 2 * (105*Z) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsm _
  have hsZ : sigma 1 Z = ∏ q ∈ T, (q+1) := by
    unfold Z
    rw [isMultiplicative_sigma.map_prod_of_prime T (fun q hq => (hp q (ht hq)).1)]
    apply prod_congr rfl
    intro q hq
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp q (ht hq)).1
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_right hd' hcop),
    sig105, hsZ, ← mul_assoc] at hs
  by_contra! hle
  have hb := lower_bound T ht6 (fun q h => (hp q (ht h)).1.pos) 35 (by decide) hle
  clear * - hb hs
  unfold Z at hs
  omega

set_option maxHeartbeats 900000 in
lemma solve_all (rich : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (b : ℕ), S.card = 7 → (∀ p ∈ S, p.Prime ∧ 13 ≤ p) → (∀ p ∈ S, 0 < f p) → 1 ≤ b → (15 * 7^b * (∏ p ∈ S, p ^ f p)).Abundant → 15 * 7^b * (∏ p ∈ S, p ^ f p) < 10^21 → (∀ T ⊆ S, T.card = 6 → 35^6 < ∏ p ∈ T, p) → ∀ x : ℕ, 6 ∣ x → x ≤ 30 * (∏ p ∈ S, p ^ f p) → (∀ r ∈ S, x ≤ 210 * (∏ p ∈ S.erase r, p ^ f p) ∨ b ≠ 1) → ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ (15 * 7^b * (∏ p ∈ S, p ^ f p))) ∧ ∑ d ∈ t, d = x) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn ho ha hdef h3 hcard h9 h5 h7 h11 hv5 _
  have hn0 := ho.pos
  have p7 : Nat.Prime 7 := by decide
  let A : Finset ℕ := {3,5,7}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 3 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 13 ≤ p := by
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hsmall : ∀ i : Fin 13, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 11 := by
      unfold A
      decide
    rcases hsmall ⟨p,hlt⟩ hpr he with h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 11 at h
      exact h11 (h ▸ hd)
  let f := fun p => n.factorization p
  let b := f 7
  let X := ∏ p ∈ S, p ^ f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  have hb : 1 ≤ b := p7.factorization_pos_of_dvd hn0.ne' h7
  have hv3 : f 3 = 1 := by
    have hlo := Nat.prime_three.factorization_pos_of_dvd hn0.ne' h3
    have hhi : ¬ 2 ≤ n.factorization 3 :=
      fun h => h9 ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr h)
    unfold f
    omega
  have hfac : n = 15 * 7^b * X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsmall : (∏ p ∈ A, p^f p) = 15 * 7^b := by
      change f 5 = 1 at hv5
      simp [A,hv3,hv5,b]
      ring
    rw [← prod_sdiff hA,hsmall,mul_comm] at hprod
    exact hprod.symm
  have hcop7 : Nat.Coprime 7 X := Nat.Coprime.prod_right (fun p h =>
    ((Nat.coprime_primes p7 (hp p h).1).mpr (by have := (hp p h).2; omega)).pow_right _)
  have hcop15 : Nat.Coprime 15 X := Nat.Coprime.prod_right (fun p h =>
    (Nat.Coprime.of_dvd_left (by decide : 15 ∣ 105) (cm105 (hp p h).1 (hp p h).2)).pow_right _)
  have hbase : 105 * (∏ p ∈ S, p) ∣ n := by
    rw [hfac]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 15 (dvd_pow_self 7 (by omega : b ≠ 0)))
      (prod_dvd_prod_of_dvd _ _ (fun p h => dvd_pow_self p (hf p h).ne'))
  have hsix := six_large S hc hp n hn0 hdef hbase
  let e := sigma 1 n - 2*n
  have he6 : 6 ∣ e := by
    have hcop : Nat.Coprime 15 (7^b*X) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 15 7).pow_right _) hcop15
    unfold e
    rw [hfac, mul_assoc (15:ℕ), isMultiplicative_sigma.map_mul_of_coprime hcop, sig15]
    omega
  have he : e < 30 * X := by
    have hh := excess_bound hn0 hdef p7 hb
      (Nat.Coprime.mul_right (by decide : Nat.Coprime 7 15) hcop7)
      (show n = 7^b*(15*X) by rw [hfac]; ring)
    exact hh.trans_eq (by ring)
  have hr (r : ℕ) (h : r ∈ S) : e ≤ 210 * (∏ p ∈ S.erase r, p^f p) ∨ b ≠ 1 := by
    by_cases hb' : b = 1
    · left
      have hp' := (hp r h).1
      let Z := ∏ p ∈ S.erase r, p^f p
      have hcop : r.Coprime (105*Z) := by
        apply Nat.Coprime.mul_right (cm105 hp' (hp r h).2).symm
        apply Nat.Coprime.prod_right
        intro p hm
        obtain ⟨hne,hm'⟩ := mem_erase.mp hm
        exact ((Nat.coprime_primes hp' (hp p hm').1).mpr hne.symm).pow_right _
      have heq : n = r^f r * (105*Z) := by
        rw [hfac,hb']
        unfold X Z
        rw [← mul_prod_erase S (fun p => p^f p) h]
        ring
      have hh := excess_bound hn0 hdef hp' (hf r h) hcop heq
      exact hh.le.trans_eq (by change 2*(105*Z) = 210*Z; ring)
    · exact Or.inr hb'
  have hrep : ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ ∑ d ∈ t, d = e := by
    rw [hfac]
    exact rich S f b hc hp hf hb (hfac ▸ ha) (hfac ▸ hn) hsix e he6 he.le hr
  obtain ⟨t,ht,heq⟩ := hrep
  apply pseudoperfect_of_excess_subset ha _ heq
  intro d htd
  have hle : d ≤ e := by
    rw [← heq]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  have hlow : 30*X ≤ n := by
    rw [hfac]
    have hh := Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) hb
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.mem_properDivisors.mpr ⟨ht d htd, hle.trans_lt (he.trans_le hlow)⟩

end OMA.E470OneFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.E470OneFive.solve_all OMA.E470OneFive.rich
