import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt

/-
Factor n as 3^a · X. Deficiency of n/3 bounds σ(n) − 2n by 2X,
and the size bound forces at least two odd exponents in X. Thus
the excess is 2 modulo 4. Separate a subset-sum interval lemma
from the arithmetic exclusion of its exceptional gaps.
-/
namespace OMA.E470NoSevenAssembly
open Finset ArithmeticFunction

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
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

-- Eight squared primes already exceed the cap. Thus at least
-- two of the nine primes have odd exponent.
private lemma four {S : Finset ℕ} (hc : S.card = 9) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hn : 9 * (∏ p ∈ S, p^f p) < 10^21) : 4 ∣ ∏ p ∈ S, sigma 1 (p^f p) := by
  have other (q : ℕ) (hq : q ∈ S) : ∃ p ∈ S.erase q, Odd (f p) := by
    by_contra! h
    let T := S.erase q
    have ht : T ⊆ S := erase_subset _ _
    have ht8 : T.card = 8 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
    have hl : 11^3 * 19^5 ≤ ∏ p ∈ T, p := by
      let U := T.filter (· < 19)
      have hU : U ⊆ T := filter_subset _ _
      have hu : U.card ≤ 3 := by
        have hs : U ⊆ {11,13,17} := by
          intro p hm
          obtain ⟨hp',hl⟩ := hp p (ht (hU hm))
          have hh : ∀ i : Fin 19, i.val.Prime → 11 ≤ i.val → i.val ∈ ({11,13,17} : Finset ℕ) := by decide
          exact hh ⟨p,(mem_filter.mp hm).2⟩ hp' hl
        exact (card_le_card hs).trans (by decide)
      have hx : 11^U.card ≤ ∏ p ∈ U, p := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => (hp p (ht (hU hm))).2)
      have hy : 19^(T \ U).card ≤ ∏ p ∈ T \ U, p := by
        rw [← prod_const]
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hm
        obtain ⟨hp',hu'⟩ := mem_sdiff.mp hm
        exact le_of_not_gt (fun h => hu' (mem_filter.mpr ⟨hp',h⟩))
      rw [card_sdiff_of_subset hU,ht8] at hy
      rw [← prod_sdiff hU]
      have hz : ∀ i : Fin 4, 11^3*19^5 ≤ 19^(8-i.val)*11^i.val := by decide
      exact (hz ⟨U.card,by omega⟩).trans (Nat.mul_le_mul hy hx)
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
  rw [← mul_prod_erase S (fun p => sigma 1 (p^f p)) hm]
  exact Nat.mul_dvd_mul (even_sigma (hp p hm).1 (hp p hm).2 hop)
    ((even_sigma (hp q (mem_of_mem_erase hq)).1 (hp q (mem_of_mem_erase hq)).2 hoq).trans
      (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hq))

-- Three small primes suffice to initiate the interval of divisor sums.
private def Interval : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ), S.card = 9 →
    (∀ p ∈ S, p.Prime ∧ 11 ≤ p) → (∀ p ∈ S, 0 < f p) → 2 ≤ a →
    let X := ∏ p ∈ S, p^f p
    let n := 3^a*X
    9*X < 10^21 → 2*n < sigma 1 (3^a)*(∏ p ∈ S, sigma 1 (p^f p)) →
    ∀ e : ℕ, e < 2*X → e%4 = 2 →
    (∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ ∑ d ∈ t, d = e) ∨
    ((e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74) ∧
      Nat.Coprime (if e = 14 then 143 else
        if e = 18 then 17 else
        if e = 22 then 247 else
        if e = 26 then 5083 else
        if e = 30 then 493 else
        if e = 34 then 341 else
        if e = 38 then 1073 else
        if e = 46 then 17501 else
        if e = 50 then 71299 else
        if e = 58 then 19 else
        if e = 62 then 2479711 else
        if e = 74 then 316163 else 1) (2*n) ∧
      ∃ p ∈ S, (p = 11 ∨ p = 13 ∨ p = 17) ∧ (a = 2 → p ≠ 17) ∧ ∀ q ∈ S.erase p, p+2 ≤ q)

-- The divisor sum equation cannot have such a small exceptional excess.
private def Exclusion : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ), S.card = 9 →
    (∀ p ∈ S, p.Prime ∧ 11 ≤ p) → (∀ p ∈ S, 0 < f p) → 2 ≤ a → a < 14 →
    let n := 3^a*(∏ p ∈ S, p^f p)
    n < 10^21 → ∀ e : ℕ, (e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74) →
      Nat.Coprime (if e = 14 then 143 else
        if e = 18 then 17 else
        if e = 22 then 247 else
        if e = 26 then 5083 else
        if e = 30 then 493 else
        if e = 34 then 341 else
        if e = 38 then 1073 else
        if e = 46 then 17501 else
        if e = 50 then 71299 else
        if e = 58 then 19 else
        if e = 62 then 2479711 else
        if e = 74 then 316163 else 1) (2*n) →
      ∀ p ∈ S, (p = 11 ∨ p = 13 ∨ p = 17) → (a = 2 → p ≠ 17) →
      (∀ q ∈ S.erase p, p+2 ≤ q) →
      sigma 1 (3^a)*(∏ p ∈ S, sigma 1 (p^f p)) ≠ 2*n+e

private lemma assemble : Interval → Exclusion → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro Hone Htwo n hn ho ha hdef h3 hcard h9 hlim h5 h7
  have hn0 := ho.pos
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0.ne'⟩
  let S := n.primeFactors.erase 3
  have hc : S.card = 9 := by have he : S.card + 1 = n.primeFactors.card := card_erase_add_one hm; omega
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hne,hm'⟩ := mem_erase.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm'
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 11, i.val.Prime → i.val ≠ 3 →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 7 := by decide
    rcases hs ⟨p,hlt⟩ hpr hne with h | h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase h))
  let a := f 3
  have ha2 : 2 ≤ a := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h9
  have ha' : a < 14 := by
    by_contra! hu
    exact hlim ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr hu)
  have heq : n = 3^a*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [← mul_prod_erase _ _ hm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime 3 X := Nat.Coprime.prod_right (fun p h =>
    ((Nat.coprime_primes Nat.prime_three (hp p h).1).mpr (mem_erase.mp h).1.symm).pow_right _)
  have hs : sigma 1 n = sigma 1 (3^a)*(∏ p ∈ S, sigma 1 (p^f p)) := by
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a)]
    unfold X
    rw [isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hd : 9*X ∣ n := by rw [heq]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (dvd_refl X)
  have hcap := (Nat.le_of_dvd hn0 hd).trans_lt hn
  let e := sigma 1 n - 2*n
  have he : e < 2*X := excess_bound hn0 hdef Nat.prime_three (by omega : 0 < a) hcop heq
  have he' : e < n := by have := Nat.le_of_dvd hn0 hd; omega
  have h4 : 4 ∣ sigma 1 n := by
    rw [hs]
    exact dvd_mul_of_dvd_right (four hc hp f hf hcap) _
  have hmod : e%4 = 2 := by
    obtain ⟨k,hk⟩ := ho
    unfold e
    omega
  have hsa' := hsa
  rw [hs,heq] at hsa'
  rcases Hone S f a hc hp hf ha2 hcap hsa' e he hmod with ⟨t,ht,hsum⟩ | ⟨hg,hM,p,hp',hb,hn17,hq⟩
  · apply pseudoperfect_of_excess_subset ha _ hsum
    intro d htd
    have hle : d ≤ e := by
      rw [← hsum]
      exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
    exact Nat.mem_properDivisors.mpr ⟨heq.symm ▸ ht d htd,hle.trans_lt he'⟩
  · have hh : sigma 1 n = 2*n+e := by unfold e; omega
    rw [hs,heq] at hh
    rw [heq] at hn
    exact False.elim (Htwo S f a hc hp hf ha2 ha' hn e hg hM p hp' hb hn17 hq hh)

end OMA.E470NoSevenAssembly

/-
Three small tail primes p < q < r are forced by the sharp abundance
bound obtained from the first seven primes at least r. Their divisors
together with those of 9 or 27 supply a dense interval and every
residue modulo each seed prime. The residues allow repeated factors
to be added one at a time. Subsequent primes are small enough compared
to the interval already covered, by the size bound on n.

The subset-mask certificate is adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470NoFiveSeven
open Finset ArithmeticFunction

private def Gap (e : ℕ) : Prop :=
  e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74

set_option synthInstance.maxSize 16384 in
private instance (e : ℕ) : Decidable (Gap e) := by unfold Gap; infer_instance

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

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private def forbidden (e : ℕ) : ℕ :=
  if e = 14 then 143 else
        if e = 18 then 17 else
        if e = 22 then 247 else
        if e = 26 then 5083 else
        if e = 30 then 493 else
        if e = 34 then 341 else
        if e = 38 then 1073 else
        if e = 46 then 17501 else
        if e = 50 then 71299 else
        if e = 58 then 19 else
        if e = 62 then 2479711 else
        if e = 74 then 316163 else 1

private def disallowed (e : ℕ) : Finset ℕ :=
  if e = 14 then {11, 13}
  else if e = 18 then {17}
  else if e = 22 then {19, 13}
  else if e = 26 then {17, 13, 23}
  else if e = 30 then {17, 29}
  else if e = 34 then {11, 31}
  else if e = 38 then {37, 29}
  else if e = 46 then {43, 11, 37}
  else if e = 50 then {41, 37, 47}
  else if e = 58 then {19}
  else if e = 62 then {61, 59, 53, 13}
  else if e = 74 then {73, 61, 71} else ∅

private lemma forbid {n e : ℕ} (hd : 9 ∣ n) (hn : ¬ Rep n e) :
    Nat.Coprime (forbidden e) (2*n) := by
  let l (q : ℕ) := [1,3,9,q,3*q]
  have he : forbidden e = ∏ p ∈ disallowed e, p := by
    by_cases h : e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    push Not at h
    simp [forbidden,disallowed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2]
  rw [he]
  apply Nat.Coprime.prod_left
  intro p hm
  have hh : ∀ q ∈ disallowed e, q.Prime ∧ q.Coprime 2 ∧ q.Coprime 9 ∧ (l q).Nodup ∧
      (∀ d ∈ l q, d ∣ 9*q) ∧ (subsetMask (l q)).testBit e = true := by
    by_cases h : e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold l <;> decide +kernel
    push Not at h
    simp [disallowed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2]
  obtain ⟨hp,h2,hc,hnd,hdiv,ht⟩ := hh p hm
  apply Nat.Coprime.mul_right h2
  apply hp.coprime_iff_not_dvd.mpr
  intro hpd
  have hu : 9*p ∣ n := hc.symm.mul_dvd_of_dvd_of_dvd hd hpd
  obtain ⟨u,hu',hs⟩ := from_bits hnd hdiv ht
  exact hn ⟨u,fun d hm => (hu' d hm).trans hu,hs⟩

-- A short backward search always hits a subset sum.
private def Near (m c δ : ℕ) : Prop := ∀ i ≤ c, ∃ j ≤ i, i < j+δ ∧ Rep m j

private structure Dense (m c : ℕ) : Prop where
  near : Near m c 5
  low : ∀ i < 87, i%4 = 2 → ¬ Gap i → Rep m i
  high : ∀ i ≤ c, 87 ≤ i → Rep m i

private def spread (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread m k ||| (m <<< k)

private lemma spread_hit {m i δ : ℕ} (h : (spread m δ).testBit i = true) :
    ∃ j ≤ i, i < j+δ ∧ m.testBit j = true := by
  induction δ with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,hj,hk,ht⟩ := ih h
      exact ⟨j,hj,by omega,ht⟩
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨i-k,by omega,by omega,h.2⟩

private def fullMask (m c : ℕ) : Prop :=
  m &&& ((1 <<< (c+1))-1) = (1 <<< (c+1))-1

private instance (m c : ℕ) : Decidable (fullMask m c) := by unfold fullMask; infer_instance

private lemma mask_hit {m i c : ℕ} (h : fullMask m c) (hi : i ≤ c) : m.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,
    Nat.lt_succ_of_le hi] using ht

private def nearOK (m c δ : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ fullMask (spread (subsetMask l) δ) c

private instance (m c δ : ℕ) (l : List ℕ) : Decidable (nearOK m c δ l) := by
  unfold nearOK
  infer_instance

private def denseOK (m c : ℕ) (l : List ℕ) : Prop :=
  nearOK m c 5 l ∧
  (∀ i : Fin 87, i.val%4 = 2 → ¬ Gap i.val → (subsetMask l).testBit i.val = true) ∧
  fullMask (subsetMask l ||| ((1 <<< 87)-1)) c

set_option synthInstance.maxSize 16384 in
private instance (m c : ℕ) (l : List ℕ) : Decidable (denseOK m c l) := by
  unfold denseOK
  infer_instance

private lemma of_near {m c δ : ℕ} {l : List ℕ} (h : nearOK m c δ l) : Near m c δ := by
  intro i hi
  obtain ⟨j,hj,hδ,ht⟩ := spread_hit (mask_hit h.2.2 hi)
  exact ⟨j,hj,hδ,from_bits h.1 h.2.1 ht⟩

private lemma of_dense {m c : ℕ} {l : List ℕ} (h : denseOK m c l) : Dense m c := by
  obtain ⟨hn,hl,hh⟩ := h
  refine ⟨of_near hn,?_,?_⟩
  · intro i hi hi' hg
    exact from_bits hn.1 hn.2.1 (hl ⟨i,hi⟩ hi' hg)
  · intro i hi hi'
    have ht := mask_hit hh hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hi'),Bool.or_false] at ht
    exact from_bits hn.1 hn.2.1 ht

private lemma scale {m j X : ℕ} (hx : 0 < X) (hr : Rep m j) : Rep (m*X) (X*j) := by
  obtain ⟨t,ht,hs⟩ := hr
  refine ⟨t.image (X*·),?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm m]
    exact Nat.mul_dvd_mul_left X (ht v hv)
  · rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hx h),← mul_sum,hs]

-- Add one p-adic layer at a time. The new layer represents X*p^(a+1)
-- times a near sum, leaving a remainder in the old dense interval.
private lemma raise_to {m c X p a b δ : ℕ}
    (hn : Near m c δ) (hx : 0 < X) (hp : 0 < p) (hcop : ¬ p ∣ m*X)
    (hb : δ*p+87 ≤ c) (hd : Dense (m*X*p^a) (c*X*p^a)) (hab : a ≤ b) :
    Dense (m*X*p^b) (c*X*p^b) := by
  induction b, hab using Nat.le_induction with
  | base => exact hd
  | succ k _ ih =>
    let w := X*p^(k+1)
    have hw : 0 < w := Nat.mul_pos hx (pow_pos hp _)
    have hcap : δ*w+87 ≤ c*X*p^k := by
      have hl : 1 ≤ X*p^k := Nat.mul_pos hx (pow_pos hp _)
      calc
        _ ≤ δ*w+87*(X*p^k) := by omega
        _ = (δ*p+87)*(X*p^k) := by unfold w; ring
        _ ≤ c*(X*p^k) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    have hmon {i : ℕ} (h : Rep (m*X*p^k) i) : Rep (m*X*p^(k+1)) i := by
      obtain ⟨t,ht,hs⟩ := h
      have hu := Nat.mul_dvd_mul_left (m*X) (pow_dvd_pow p (Nat.le_succ k))
      exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
    have high (i : ℕ) (hi : i ≤ c*X*p^(k+1)) (hl : 87 ≤ i) :
        Rep (m*X*p^(k+1)) i := by
      have hq : (i-87)/w ≤ c := by
        rw [mul_assoc] at hi
        exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hw])
      obtain ⟨j,hj,hj',hr⟩ := hn _ hq
      have hjw : j*w ≤ i-87 := (Nat.le_div_iff_mul_le hw).mp hj
      have hu : i - j*w ≤ c*X*p^k := by
        have ht : i-87 < ((i-87)/w+1)*w := by
          have he := Nat.mod_add_div (i-87) w
          have hm := Nat.mod_lt (i-87) hw
          rw [add_mul,one_mul,mul_comm ((i-87)/w)]
          omega
        have hh := ht.trans_le (Nat.mul_le_mul_right w hj')
        rw [add_mul] at hh
        omega
      have hh := join hp hcop (ih.high _ hu (by omega)) (scale hx hr)
      rw [show i-j*w + p^(k+1)*(X*j) = i by
        rw [show p^(k+1)*(X*j) = j*w by unfold w; ring]; omega] at hh
      exact hh
    refine ⟨?_,fun i hi hm hg => hmon (ih.low i hi hm hg),high⟩
    intro i hi
    by_cases h : 87 ≤ i
    · exact ⟨i,le_rfl,by omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

-- Once the two other seed primes supply every residue modulo p, a
-- higher p-power needs just one small correction. All the other
-- terms are multiplied by p, so they cannot overlap the correction.
private def Residues (m p : ℕ) := ∀ x < p, ∃ j ≤ 120, j%p = x ∧ Rep m j

private lemma repeat_prime {m p n c : ℕ} (hd : Dense n c) (hm : m ∣ n) (hp : 0 < p)
    (hc : 120 + p*87 ≤ c) (hc' : ¬ p ∣ m) (hr : Residues m p) (k : ℕ) :
    Dense (n*p^k) (c*p^k) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    have hmon {i : ℕ} (h : Rep (n*p^k) i) : Rep (n*p^k*p) i := by
      obtain ⟨t,ht,hs⟩ := h
      exact ⟨t,fun d h => (ht d h).trans (dvd_mul_right _ _),hs⟩
    have hcap : c ≤ c*p^k := Nat.le_mul_of_pos_right c (pow_pos hp k)
    have high (i : ℕ) (hi : i ≤ c*p^k*p) (hl : 87 ≤ i) : Rep (n*p^k*p) i := by
      by_cases hu : i ≤ c*p^k
      · exact hmon (ih.high i hu hl)
      obtain ⟨j,hj,hmod,hj'⟩ := hr _ (Nat.mod_lt i hp)
      have hdiv : p ∣ i-j := (Nat.modEq_iff_dvd' (by omega : j ≤ i)).mp hmod
      obtain ⟨x,hx⟩ := hdiv
      have hlow : 87 ≤ x := Nat.le_of_mul_le_mul_left (by omega) hp
      have hup : x ≤ c*p^k := by
        rw [mul_comm] at hi
        exact Nat.le_of_mul_le_mul_left (by omega) hp
      obtain ⟨s,hs,hsum⟩ := hj'
      obtain ⟨t,ht,htsum⟩ := ih.high x hup hlow
      have hdis : Disjoint s (t.image (p*·)) := by
        refine disjoint_left.mpr ?_
        intro d hd hd'
        obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
        exact hc' ((dvd_mul_right p v).trans (hs _ hd))
      refine ⟨s ∪ t.image (p*·),?_,?_⟩
      · intro d hd
        rcases mem_union.mp hd with hd | hd
        · exact ((hs _ hd).trans hm).trans ((dvd_mul_right n _).trans (dvd_mul_right _ _))
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
        rw [mul_comm (n*p^k)]
        exact Nat.mul_dvd_mul_left _ (ht _ hv)
      rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
        ← mul_sum,hsum,htsum]
      omega
    refine ⟨?_,fun i hi hm hg => hmon (ih.low i hi hm hg),high⟩
    intro i hi
    by_cases h : 87 ≤ i
    · exact ⟨i,le_rfl,by omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

private def ps : List ℕ := [11,13,17,19,23,29,31,37,41,43,47]

private def layers (B c : ℕ) (L : List ℕ) : List ℕ :=
  (L.flatMap (fun t => (if B = 9 then [1,3,9] else [1,3,9,27]).map (t*·))).filter (· ≤ c)

private def resOK (p m : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ ∀ x : Fin p, ∃ k : Fin 12,
    x.val+p*k.val ≤ 120 ∧ (subsetMask l).testBit (x.val+p*k.val) = true

set_option synthInstance.maxSize 16384 in
private instance (p m : ℕ) (l : List ℕ) : Decidable (resOK p m l) := by
  unfold resOK
  infer_instance

private lemma of_resOK {p m : ℕ} {l : List ℕ} (h : resOK p m l) : Residues m p := by
  intro x hx
  obtain ⟨k,hk,ht⟩ := h.2.2 ⟨x,hx⟩
  exact ⟨x+p*k.val,hk,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx],from_bits h.1 h.2.1 ht⟩

private def ready (B p q r : ℕ) : Prop :=
  denseOK (B*(p*q*r)) (3*(p*q*r)) (layers B (3*(p*q*r)) [1,p,q,r,p*q,p*r,q*r,p*q*r]) ∧
  resOK p (B*(q*r)) (layers B 120 [1,q,r,q*r]) ∧
  resOK q (B*(p*r)) (layers B 120 [1,p,r,p*r]) ∧
  resOK r (B*(p*q)) (layers B 120 [1,p,q,p*q]) ∧
  120+r*87 ≤ 3*(p*q*r)

set_option synthInstance.maxSize 16384 in
private instance (B p q r : ℕ) : Decidable (ready B p q r) := by unfold ready; infer_instance

private lemma seed {B p q r u v w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpB : p.Coprime B) (hqB : q.Coprime B) (hrB : r.Coprime B) (hpq : p < q) (hqr : q < r)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : ready B p q r) :
    Dense (B*(p^u*q^v*r^w)) (3*(p^u*q^v*r^w)) := by
  obtain ⟨hd,hp',hq',hr',hc⟩ := he
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have h1 := repeat_prime (of_dense hd) (show B*(q*r) ∣ B*(p*q*r) from ⟨p,by ring⟩)
    hp.pos (by omega) (hp.coprime_iff_not_dvd.mp (hpB.mul_right (cpq.mul_right cpr))) (of_resOK hp') i
  have hc1 : 3*(p*q*r) ≤ 3*(p*q*r)*p^i := Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)
  have h2 := repeat_prime h1 (show B*(p*r) ∣ B*(p*q*r)*p^i from ⟨q*p^i,by ring⟩)
    hq.pos (by omega) (hq.coprime_iff_not_dvd.mp (hqB.mul_right (cpq.symm.mul_right cqr)))
      (of_resOK hq') j
  have hc2 := Nat.le_mul_of_pos_right (3*(p*q*r)*p^i) (pow_pos hq.pos j)
  have h3 := repeat_prime h2
    (show B*(p*q) ∣ B*(p*q*r)*p^i*q^j from ⟨r*p^i*q^j,by ring⟩)
    hr.pos (by omega) (hr.coprime_iff_not_dvd.mp (hrB.mul_right (cpr.symm.mul_right cqr.symm)))
      (of_resOK hr') k
  simp only [Nat.succ_eq_add_one,pow_succ]
  convert h3 using 1 <;> ring

private def minprod (i : ℕ) := if i = 8 then 35336848261 else 11^i

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  have hT : (∏ p ∈ T, p) ≤ ∏ p ∈ T, p^f p := prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hm => Nat.le_self_pow (hf p hm).ne' p)
  apply le_trans _ hT
  unfold minprod
  split
  next h =>
    let F : Finset ℕ := {11,13,17,19,23,29,31,37}
    let C := T ∩ F
    have hs : C ⊆ T := inter_subset_left
    have ht : C ⊆ F := inter_subset_right
    have he : (F \ C).card = (T \ C).card := by
      rw [card_sdiff_of_subset ht,card_sdiff_of_subset hs,h,show F.card = 8 by decide]
    have hU : (∏ p ∈ F \ C, p) ≤ 37^(F \ C).card := by
      rw [← prod_const]
      have hu : ∀ p ∈ F, p ≤ 37 := by unfold F; decide
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hu p (mem_sdiff.mp hm).1)
    have hV : 37^(T \ C).card ≤ ∏ p ∈ T \ C, p := by
      rw [← prod_const]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hm
      obtain ⟨hm',hn⟩ := mem_sdiff.mp hm
      by_contra! hu
      have hh : ∀ i : Fin 37, i.val.Prime → 11 ≤ i.val → i.val ∈ F := by unfold F; decide
      exact hn (mem_inter.mpr ⟨hm',hh ⟨p,hu⟩ (hp p hm').1 (hp p hm').2⟩)
    rw [he] at hU
    have hh := Nat.mul_le_mul_right (∏ p ∈ C, p) (hU.trans hV)
    rw [prod_sdiff ht,prod_sdiff hs,show (∏ p ∈ F, p) = 35336848261 by unfold F; decide] at hh
    exact hh
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => (hp p hm).2)

-- The size cap gives 2 p ≤ X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all {B : ℕ}
    (hB : ∀ p : ℕ, p.Prime → 11 ≤ p → p.Coprime B)
    (S : Finset ℕ) (hc : S.card ≤ 9) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (P : Finset ℕ) (hne : 3 ≤ P.card) (hP : P ⊆ S) (hseed : Dense (B*(∏ p ∈ P, p^f p)) (3*(∏ p ∈ P, p^f p)))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(9-S.card) ≤ 112000000000000000000) :
    Dense (B*(∏ r ∈ S, r^f r)) (3*(∏ r ∈ S, r^f r)) := by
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
      have hh : Dense (B*X) (3*X) := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) hpT ?_
        intro r hr
        have hr' : r ∈ S \ P :=
          mem_sdiff.mpr ⟨hT (mem_sdiff.mp hr).1,(mem_sdiff.mp hr).2⟩
        rw [show 9-T.card = 9-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (((S \ P).le_max' r hr').trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r hr')
      have hl : minprod T.card ≤ X := product_floor T f (fun r hr => hp r (hT hr))
        (fun r hr => hf r (hT hr))
      have ht0 : 3 ≤ T.card := hne.trans (card_le_card hpT)
      have hstep : 2*p ≤ X := by
        by_contra! h
        have hn : minprod T.card * (minprod T.card/2)^(9-T.card) ≤ 112000000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(9-S.card) ≤ 112000000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 9-S.card+1 = 9-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 9, 3 ≤ i.val → 112000000000000000000 < minprod i.val * (minprod i.val/2)^(9-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ ht0)
      have hcop : p.Coprime (B*X) := by
        apply Nat.Coprime.mul_right (hB p hpr (hp p hm).2)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hx : 289 ≤ X := by
        have ht : ∀ i : Fin 9, 3 ≤ i.val → 289 ≤ minprod i.val := by decide
        exact (ht ⟨T.card,by omega⟩ ht0).trans hl
      have hcop' : ¬ p ∣ B*X*1 := by rw [mul_one]; exact hpr.coprime_iff_not_dvd.mp hcop
      have hs' : Dense (B*X*1*p^0) (3*X*1*p^0) := by simpa using hh
      have he' := raise_to hh.near (by decide : 0 < 1) hpr.pos hcop' (by omega) hs' (Nat.zero_le (f p))
      simpa only [mul_one,mul_assoc] using he'
    · have he : S = P := Subset.antisymm (by
        intro x hx
        by_contra hn
        exact hs ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩) hP
      rwa [he]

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

private def trial (k w : ℕ) (F : Finset ℕ) : Prop :=
  F.card = 7 ∧ 0 < w ∧ (∀ t ∈ F, 2 ≤ t ∧ t ≤ w+1) ∧
  (∀ i : Fin (w+1), i.val.Prime → k ≤ i.val → i.val ∈ F)

set_option synthInstance.maxSize 16384 in
private instance (k w : ℕ) (F : Finset ℕ) : Decidable (trial k w F) := by
  unfold trial
  infer_instance

private def score (D L x y : ℕ) (F : Finset ℕ) :=
  D*x*y*(∏ p ∈ F, (p-1)) < L*(x+1)*(y+1)*(∏ p ∈ F, p)

private instance (D L x y : ℕ) (F : Finset ℕ) : Decidable (score D L x y F) := by
  unfold score
  infer_instance

private lemma test_bound {S : Finset ℕ} (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ)
    {p q L D x y k : ℕ} (hm : p ∈ S) (hq : q ∈ S.erase p)
    (hk : ∀ r ∈ (S.erase p).erase q, k ≤ r)
    (ha : D*(∏ i ∈ S, i^f i) < L*(∏ i ∈ S, sigma 1 (i^f i)))
    (hx : 0 < x) (hy : 0 < y) (hl : x+1 ≤ p) (hl' : y+1 ≤ q)
    (w : ℕ) (F : Finset ℕ) (ht : trial k w F) : score D L x y F := by
  by_contra! h
  have hnum := le_of_not_gt h
  obtain ⟨hF,hw,hU',hV'⟩ := ht
  let T := (S.erase p).erase q
  let C := T ∩ F
  let U := F \ C
  let V := T \ C
  have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hs : C ⊆ T := inter_subset_left
  have ht : C ⊆ F := inter_subset_right
  have he : V.card = U.card := by
    have hc' : T.card = 7 := by
      have hh : T.card+1 = (S.erase p).card := card_erase_add_one hq
      have := card_erase_add_one hm
      omega
    unfold V U
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,hc',hF]
  have hV := sp_prod V f w (fun r hr => by
    obtain ⟨hr',hn⟩ := mem_sdiff.mp hr
    refine ⟨(hp r (hT hr')).1,?_⟩
    by_contra! hh
    exact hn (mem_inter.mpr ⟨hr',hV' ⟨r,hh⟩ (hp r (hT hr')).1 (hk r hr')⟩))
  rw [he] at hV
  have hU : (∏ p ∈ U, (p-1)) * (w+1)^U.card ≤ (∏ p ∈ U, p) * w^U.card := by
    rw [← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro r hr
    have hl := (hU' r (mem_sdiff.mp hr).1).2
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have hUV : (∏ p ∈ U, (p-1))*(∏ p ∈ V, sigma 1 (p^f p)) ≤
      (∏ p ∈ U, p)*(∏ p ∈ V, p^f p) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hw U.card)
    calc
      _ = (∏ p ∈ U, (p-1))*(w^U.card * ∏ p ∈ V, sigma 1 (p^f p)) := by ring
      _ ≤ (∏ p ∈ U, (p-1))*((w+1)^U.card * ∏ p ∈ V, p^f p) := Nat.mul_le_mul_left _ hV
      _ = ((∏ p ∈ U, (p-1))*(w+1)^U.card) * ∏ p ∈ V, p^f p := by rw [mul_assoc]
      _ ≤ ((∏ p ∈ U, p)*w^U.card) * ∏ p ∈ V, p^f p := Nat.mul_le_mul_right _ hU
      _ = _ := by ring
  have hC : (∏ p ∈ C, (p-1))*(∏ p ∈ C, sigma 1 (p^f p)) ≤
      (∏ p ∈ C, p)*(∏ p ∈ C, p^f p) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro r hr
    obtain ⟨hpr,hl⟩ := hp r (hT (hs hr))
    have hh := sp_power (R:=r-1) hpr (by omega) (f r)
    rwa [show r-1+1 = r by omega] at hh
  have hh := Nat.mul_le_mul hUV hC
  unfold U V at hh
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (∏ p ∈ F \ C, p),
    prod_sdiff ht,prod_sdiff ht,prod_sdiff hs,prod_sdiff hs] at hh
  have hv := Nat.mul_le_mul (sp_power (hp q (mem_of_mem_erase hq)).1 hl' (f q)) hh
  unfold T at hv
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (y+1),
    mul_prod_erase (S.erase p) (fun p => sigma 1 (p^f p)) hq,
    mul_prod_erase (S.erase p) (fun p => p^f p) hq] at hv
  have hu := Nat.mul_le_mul (sp_power (hp p hm).1 hl (f p)) hv
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (x+1),mul_prod_erase S (fun p => sigma 1 (p^f p)) hm,
    mul_prod_erase S (fun p => p^f p) hm] at hu
  have hpF : 0 < ∏ p ∈ F, (p-1) := prod_pos (fun p hp => by have := (hU' p hp).1; omega)
  have hh' := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos hx (Nat.mul_pos hy hpF))
  apply (not_le_of_gt hh')
  calc
    _ = L*((x*(y*(∏ p ∈ F, (p-1))))*(∏ p ∈ S, sigma 1 (p^f p))) := by ring
    _ ≤ L*(((x+1)*((y+1)*(∏ p ∈ F, p)))*(∏ p ∈ S, p^f p)) := Nat.mul_le_mul_left _ hu
    _ = (L*(x+1)*(y+1)*(∏ p ∈ F, p))*(∏ p ∈ S, p^f p) := by ring
    _ ≤ (D*x*y*(∏ p ∈ F, (p-1)))*(∏ p ∈ S, p^f p) := Nat.mul_le_mul_right _ hnum
    _ = _ := by ring

private def first (r : ℕ) : Finset ℕ :=
  if r = 17 then {17,19,23,29,31,37,41}
  else if r = 19 then {19,23,29,31,37,41,43}
  else if r = 23 then {23,29,31,37,41,43,47}
  else if r = 29 then {29,31,37,41,43,47,53}
  else if r = 31 then {31,37,41,43,47,53,59}
  else if r = 37 then {37,41,43,47,53,59,61}
  else if r = 41 then {41,43,47,53,59,61,67}
  else if r = 43 then {43,47,53,59,61,67,71}
  else {47,53,59,61,67,71,73}

private def last (r : ℕ) : ℕ :=
  if r = 17 then 40 else if r = 19 then 42 else if r = 23 then 46 else if r = 29 then 52
  else if r = 31 then 58 else if r = 37 then 60 else if r = 41 then 66 else if r = 43 then 70 else 72

private lemma first_ok : ∀ r ∈ ps, 17 ≤ r → trial r (last r) (first r) := by decide +kernel

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private lemma small9 : ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps, p < q → q < r →
    score 18 13 (p-1) (q-1) (first r) → (p = 11 ∨ p = 13) ∧ ready 9 p q r := by
  decide +kernel

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8192 in
private lemma small27 : ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps, p < q → q < r →
    score 4 3 (p-1) (q-1) (first r) → (p = 11 ∨ p = 13 ∨ p = 17) ∧ ready 27 p q r := by
  decide +kernel

private lemma bounds {S : Finset ℕ} (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ)
    {p q r a : ℕ} (hm : p ∈ S) (hq : q ∈ S.erase p) (hr : r ∈ (S.erase p).erase q)
    (hl : ∀ t ∈ (S.erase p).erase q, r ≤ t) (hpq : p < q) (hqr : q < r)
    (ha : 2*(3^a*(∏ i ∈ S, i^f i)) < sigma 1 (3^a)*(∏ i ∈ S, sigma 1 (i^f i))) :
    (p = 11 ∨ p = 13 ∨ p = 17) ∧ (a = 2 → p ≠ 17) ∧
    ready (if a = 2 then 9 else 27) p q r := by
  have hh : 4*(∏ i ∈ S, i^f i) < 3*(∏ i ∈ S, sigma 1 (i^f i)) := by
    have hs := sp_power (p:=3) (R:=2) (by decide) (by decide) a
    apply Nat.lt_of_mul_lt_mul_left (a:=3^a)
    calc
      _ = 2*(2*(3^a*(∏ i ∈ S, i^f i))) := by ring
      _ < 2*(sigma 1 (3^a)*(∏ i ∈ S, sigma 1 (i^f i))) := Nat.mul_lt_mul_of_pos_left ha (by decide)
      _ ≤ (3*3^a)*(∏ i ∈ S, sigma 1 (i^f i)) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  obtain ⟨hpr,hp11⟩ := hp p hm
  obtain ⟨hqr',hq11⟩ := hp q (mem_of_mem_erase hq)
  obtain ⟨hrr,hr11⟩ := hp r (mem_of_mem_erase (mem_of_mem_erase hr))
  have h13 (x : ℕ) (hx : x.Prime) (hu : 11 < x) : 13 ≤ x := by
    by_contra! hv
    have hg : ∀ i : Fin 13, i.val.Prime → i.val ≤ 11 := by decide
    exact (not_le_of_gt hu) (hg ⟨x,hv⟩ hx)
  have hq13 := h13 q hqr' (by omega)
  have hr17 : 17 ≤ r := by
    by_contra! hv
    have hg : ∀ i : Fin 17, i.val.Prime → i.val ≤ 13 := by decide
    have : r ≤ 13 := hg ⟨r,hv⟩ hrr
    omega
  have hu : r ≤ 47 := by
    by_contra! hu
    have ht := test_bound hc hp f hm hq (fun t ht => (show 48 ≤ r by omega).trans (hl t ht))
      hh (by decide : 0 < 10) (by decide : 0 < 12) hp11 hq13
      78 {53,59,61,67,71,73,79} (by decide +kernel)
    exact (by decide +kernel : ¬ score 4 3 10 12 {53,59,61,67,71,73,79}) ht
  have hg : ∀ i : Fin 48, i.val.Prime → 11 ≤ i.val → i.val ∈ ps := by decide
  have hpm : p ∈ ps := hg ⟨p,by omega⟩ hpr hp11
  have hqm : q ∈ ps := hg ⟨q,by omega⟩ hqr' hq11
  have hrm : r ∈ ps := hg ⟨r,by omega⟩ hrr hr11
  have ht := first_ok r hrm hr17
  by_cases ha' : a = 2
  · have h3 : sigma 1 (3^2) = 13 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [sum_range_succ]
    rw [ha',h3,← mul_assoc 2] at ha
    have h := test_bound hc hp f hm hq hl ha (by omega : 0 < p-1) (by omega : 0 < q-1)
      (by omega) (by omega) _ _ ht
    obtain ⟨h1,h2⟩ := small9 p hpm q hqm r hrm hpq hqr h
    rw [if_pos ha']
    exact ⟨by omega,by omega,h2⟩
  have h := test_bound hc hp f hm hq hl hh (by omega : 0 < p-1) (by omega : 0 < q-1)
    (by omega) (by omega) _ _ ht
  rw [if_neg ha']
  have h' := small27 p hpm q hqm r hrm hpq hqr h
  exact ⟨h'.1,by omega,h'.2⟩

set_option maxHeartbeats 1000000 in
private lemma solve : OMA.E470NoSevenAssembly.Interval := by
  intro S f a hc hp hf ha2
  dsimp only
  intro hcap ha e he hmod
  let X := ∏ p ∈ S, p^f p
  let n := 3^a*X
  by_cases hrep : Rep n e
  · exact Or.inl hrep
  have hs : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hs
  have hm : p ∈ S := S.min'_mem hs
  have ht : (S.erase p).Nonempty := card_pos.mp (by have := card_erase_add_one hm; omega)
  let q := (S.erase p).min' ht
  have hq : q ∈ S.erase p := (S.erase p).min'_mem ht
  have hqm : q ∈ S := mem_of_mem_erase hq
  have hu : ((S.erase p).erase q).Nonempty := card_pos.mp (by
    have h1 := card_erase_add_one hm
    have h2 := card_erase_add_one hq
    omega)
  let r := ((S.erase p).erase q).min' hu
  have hr : r ∈ (S.erase p).erase q := ((S.erase p).erase q).min'_mem hu
  have hrm : r ∈ S := mem_of_mem_erase (mem_of_mem_erase hr)
  have hpq : p < q := lt_of_le_of_ne (S.min'_le q hqm) (mem_erase.mp hq).1.symm
  have hqr : q < r := lt_of_le_of_ne ((S.erase p).min'_le r (mem_of_mem_erase hr)) (mem_erase.mp hr).1.symm
  obtain ⟨h1,h2,h3⟩ := bounds hc hp f hm hq hr (fun t ht => ((S.erase p).erase q).min'_le t ht)
    hpq hqr ha
  by_cases hg : Gap e
  · have hd : 9 ∣ n := (pow_dvd_pow 3 ha2).trans (dvd_mul_right _ X)
    refine Or.inr ⟨hg,forbid hd hrep,p,hm,h1,h2,?_⟩
    intro t ht
    obtain ⟨hne,hm'⟩ := mem_erase.mp ht
    have hl : p ≤ t := S.min'_le t hm'
    obtain ⟨i,hi⟩ := (hp p hm).1.odd_of_ne_two (by have := (hp p hm).2; omega)
    obtain ⟨j,hj⟩ := (hp t hm').1.odd_of_ne_two (by have := (hp t hm').2; omega)
    omega
  let B := if a = 2 then 9 else 27
  have hb (t : ℕ) (ht : t.Prime) (hl : 11 ≤ t) : t.Coprime B := by
    have h := (Nat.coprime_primes ht Nat.prime_three).mpr (by omega)
    unfold B
    split
    · exact h.pow_right 2
    exact h.pow_right 3
  have hd : Dense (B*X) (3*X) := by
    have hsub : ({p,q,r} : Finset ℕ) ⊆ S := insert_subset hm
      (insert_subset hqm (singleton_subset_iff.mpr hrm))
    have hs' : 3 ≤ ({p,q,r} : Finset ℕ).card := by simp [hpq.ne,hqr.ne,(hpq.trans hqr).ne]
    apply dense_all hb S hc.le f hp hf {p,q,r} hs' hsub
    · rw [prod_insert (by simp [hpq.ne,(hpq.trans hqr).ne]),prod_insert (by simp [hqr.ne]),
        prod_singleton,← mul_assoc (p^f p)]
      exact seed (hp p hm).1 (hp q hqm).1 (hp r hrm).1
        (hb p (hp p hm).1 (hp p hm).2) (hb q (hp q hqm).1 (hp q hqm).2)
        (hb r (hp r hrm).1 (hp r hrm).2) hpq hqr (hf p hm) (hf q hqm) (hf r hrm) h3
    intro r _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    omega
  have hr : Rep (B*X) e := by
    by_cases hl : e < 87
    · exact hd.low e hl hmod hg
    exact hd.high e (by change 3*X ≥ e; change e < 2*X at he; omega) (by omega)
  obtain ⟨t,ht,hsum⟩ := hr
  have hdiv : B ∣ 3^a := by
    unfold B
    split
    · exact pow_dvd_pow 3 ha2
    exact pow_dvd_pow 3 (by omega : 3 ≤ a)
  exact Or.inl ⟨t,fun d hm => (ht d hm).trans (Nat.mul_dvd_mul hdiv (dvd_refl X)),hsum⟩

end OMA.E470NoFiveSeven

/-
After extracting the least tail prime and its power, eliminate
A σ(X) = B X + e with eight primes left. A product lower bound
from the geometric mean limits repeated primes, which are taken
in increasing order. Euclidean division prunes the squarefree tail,
and a congruence and a discriminant handle the last two primes.
All finite tests are checked by kernel reduction.
-/
namespace OMA.E470SevenPair

-- An inverse candidate suffices, as its congruence is checked independently.
def inv (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b == 0 then u else inv m fuel b (a%b) v ((m+u-(a/b*v)%m)%m)

def impossible (A B e L y : ℕ) : Bool :=
  let s := (B*y+e)/A-y-1
  let d := s^2-4*y
  y%2 != 1 || decide (s < 2*L) || decide (y+L^2 < L*s) ||
    decide (s^2 < 4*y) || (Nat.sqrt d)^2 != d

-- Try successive values of y = p*q in its required residue class.
def walk (A B e C L m : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (C ≤ B*z)
  | fuel+1, z =>
    if C ≤ B*z then true
    else if impossible A B e L z then walk A B e C L m fuel (z+m)
    else false

def test (fuel A B e C L : ℕ) : Bool :=
  let g := Nat.gcd (4*A) B
  let m := 4*A/g
  let b := B/g
  let v := inv m 100 b m 1 0
  if e%g != 0 then true
  else if b*v%m == 1%m then
    walk A B e C L m fuel ((m-(v*(e/g))%m)%m)
  else false

private lemma discr {p q : ℕ} : Nat.sqrt ((p+q)^2-4*(p*q)) ^ 2 = (p+q)^2-4*(p*q) := by
  have aux (u v : ℕ) (hu : u ≤ v) : Nat.sqrt ((u+v)^2-4*(u*v)) ^ 2 = (u+v)^2-4*(u*v) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [show (u+(u+w))^2 = w^2 + 4*(u*(u+w)) by ring,Nat.add_sub_cancel,Nat.sqrt_eq']
  rcases le_total p q with h | h
  · exact aux p q h
  rw [add_comm p q,mul_comm p q]
  exact aux q p h

variable {A B e C L p q : ℕ}

private lemma impossible_false (ha : 0 < A) (hp : Odd p) (hq : Odd q)
    (hl : L ≤ p) (hk : L ≤ q) (he : A*((p+1)*(q+1)) = B*(p*q)+e) :
    impossible A B e L (p*q) = false := by
  have hs : (B*(p*q)+e)/A-p*q-1 = p+q := by
    rw [← he,Nat.mul_div_cancel_left _ ha]
    rw [show (p+1)*(q+1) = p*q+(p+q+1) by ring,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
  have ho : p*q%2 = 1 := by
    obtain ⟨i,hi⟩ := hp.mul hq
    omega
  have hb : L*(p+q) ≤ p*q+L^2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith only [Nat.zero_le (i*j)]
  have hc : 4*(p*q) ≤ (p+q)^2 := by
    have h (x y : ℕ) (hy : x ≤ y) : 4*(x*y) ≤ (x+y)^2 := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hy
      exact (Nat.le_add_right _ (z^2)).trans_eq (by ring)
    rcases le_total p q with ht | ht
    · exact h p q ht
    rw [mul_comm p q,add_comm p q]
    exact h q p ht
  simp [impossible,hs,ho,not_lt_of_ge hb,not_lt_of_ge hc,discr,
    show ¬ p+q < 2*L by omega]

private lemma residue {m b k v y : ℕ} (hm : 0 < m) (hi : b*v%m = 1%m)
    (hd : m ∣ b*y+k) : y%m = (m-(v*k)%m)%m := by
  have hi' : b*v ≡ 1 [MOD m] := hi
  have hh := (Nat.modEq_zero_iff_dvd.mpr hd).mul_left v
  rw [mul_add,show v*(b*y) = b*v*y by ring,mul_zero] at hh
  have h0 := ((hi'.mul_right y).add_right (v*k)).symm.trans hh
  rw [one_mul] at h0
  have hz : (m-(v*k)%m)+v*k ≡ 0 [MOD m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hh' := Nat.mod_add_div (v*k) m
    have hu := Nat.mod_lt (v*k) hm
    exact ⟨v*k/m+1,by rw [mul_add,mul_one]; omega⟩
  exact Nat.ModEq.add_right_cancel' (v*k) (h0.trans hz.symm)

private lemma walk_false {m : ℕ} (hi : impossible A B e L (p*q) = false)
    (hc : B*(p*q) < C) (fuel z r : ℕ) (hy : p*q = z+m*r) :
    walk A B e C L m fuel z = false := by
  induction fuel generalizing z r with
  | zero =>
    have ht := Nat.mul_le_mul_left B (show z ≤ p*q by omega)
    exact decide_eq_false (not_le_of_gt (ht.trans_lt hc))
  | succ fuel ih =>
    have ht := Nat.mul_le_mul_left B (show z ≤ p*q by omega)
    rw [walk,if_neg (not_le_of_gt (ht.trans_lt hc))]
    cases r with
    | zero =>
      rw [mul_zero,add_zero] at hy
      rw [← hy,hi]
      rfl
    | succ r =>
      split
      · exact ih _ r (by rw [hy,mul_add,mul_one]; ring)
      · rfl

theorem test_false (fuel : ℕ) (ha : 0 < A) (hp : Odd p) (hq : Odd q)
    (hl : L ≤ p) (hk : L ≤ q) (hc : B*(p*q) < C)
    (he : A*((p+1)*(q+1)) = B*(p*q)+e) : test fuel A B e C L = false := by
  let g := Nat.gcd (4*A) B
  let m := 4*A/g
  let b := B/g
  let v := inv m 100 b m 1 0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (by omega : 0 < 4*A)
  have hgm : g*m = 4*A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g*b = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm : 0 < m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hgm; omega
  have hd : 4*A ∣ B*(p*q)+e := by
    rw [← he,mul_comm 4]
    apply Nat.mul_dvd_mul_left
    have evenPlus (t : ℕ) (ht : Odd t) : 2 ∣ t+1 := by
      obtain ⟨k,hk⟩ := ht
      exact ⟨k+1,by omega⟩
    exact Nat.mul_dvd_mul (evenPlus p hp) (evenPlus q hq)
  have hge : g ∣ e := (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp
    ((Nat.gcd_dvd_left _ _).trans hd)
  have hmod : m ∣ b*(p*q)+e/g := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hgm,mul_add,← mul_assoc,hgb,Nat.mul_div_cancel' hge]
    exact hd
  unfold test
  dsimp only
  rw [if_neg (by simp [show e%(Nat.gcd (4*A) B) = 0 from Nat.mod_eq_zero_of_dvd hge])]
  split
  next h =>
    have hi : b*v%m = 1%m := beq_iff_eq.mp h
    have hz := residue hm hi hmod
    have hy := Nat.mod_add_div (p*q) m
    rw [hz] at hy
    exact walk_false (impossible_false ha hp hq hl hk he) hc _ _ _ hy.symm
  · rfl

end OMA.E470SevenPair

namespace OMA.E470NoFiveSevenArith
open Finset ArithmeticFunction

private def forbidden (e : ℕ) : ℕ :=
  if e = 14 then 143 else
        if e = 18 then 17 else
        if e = 22 then 247 else
        if e = 26 then 5083 else
        if e = 30 then 493 else
        if e = 34 then 341 else
        if e = 38 then 1073 else
        if e = 46 then 17501 else
        if e = 50 then 71299 else
        if e = 58 then 19 else
        if e = 62 then 2479711 else
        if e = 74 then 316163 else 1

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


-- Two Euclidean divisions preserve a*x = b*y+e and return to
-- a positive left variable with a smaller upper bound.
def cut (E : ℕ) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, b, u =>
    let c := a%b
    if c ≤ E then decide (c = 0 ∧ E < b)
    else
      let d := b%c
      let w := (d*(c*u/b)+E)/c
      if w == 0 then true else cut E fuel c d w

def test (a b : Nat) : Bool :=
  let E := 74
  let u := (2000000000000000000000+E)/a
  u == 0 || cut E 40 a b u

private lemma cut_false {e E : Nat} (he : 0 < e) (he7 : e ≤ E) (fuel a b u x y : Nat)
    (hx : 0 < x) (hu : x ≤ u) (h : a*x = b*y+e) :
    cut E fuel a b u = false := by
  induction fuel generalizing a b u x y with
  | zero => rfl
  | succ fuel ih =>
    let c := a%b
    have hd : a*x = c*x + b*(a/b*x) := by
      unfold c
      rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
    rw [cut]
    split
    · apply decide_eq_false
      rintro ⟨hc,hb⟩
      change c = 0 at hc
      rw [hc,zero_mul] at hd
      have hq : a/b*x ≤ y := by
        have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add,mul_one]; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
      have := Nat.mul_le_mul_left b hq
      omega
    next hc =>
      change ¬ c ≤ E at hc
      have hb : 0 < b := by
        by_contra! hb
        have h0 : b = 0 := by omega
        rw [h0,zero_mul] at h hd
        have hh := Nat.mul_le_mul_left c (show 1 ≤ x from hx)
        rw [mul_one] at hh
        omega
      have hc' : c < b := Nat.mod_lt _ hb
      have hq : a/b*x ≤ y := by
        have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add,mul_one]; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
      let v := y-a/b*x
      have heq : c*x = b*v+e := by
        have := Nat.mul_le_mul_left b hq
        unfold v
        rw [Nat.mul_sub]
        omega
      have hv : v ≤ c*u/b := (Nat.le_div_iff_mul_le hb).mpr (by
        rw [mul_comm]; exact le_trans (by omega : b*v ≤ c*x) (Nat.mul_le_mul_left _ hu))
      have hd' : b*v = b%c*v + c*(b/c*v) := by
        rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
      have heq' : c*(x-b/c*v) = b%c*v+e := by rw [Nat.mul_sub]; omega
      have hp : 0 < x-b/c*v := by
        by_contra! h0
        rw [show x-b/c*v = 0 by omega, mul_zero] at heq'
        omega
      have hw : x-b/c*v ≤ (b%c*(c*u/b)+E)/c :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm,heq']; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he7)
      have ht := (hp.trans_le hw).ne'
      change (if ((b%c*(c*u/b)+E)/c == 0) then true else cut E fuel c (b%c) ((b%c*(c*u/b)+E)/c)) = false
      rw [if_neg (show ¬ ((b%c*(c*u/b)+E)/c == 0) = true from fun h => ht (beq_iff_eq.mp h))]
      exact ih _ _ _ (x-b/c*v) v hp hw heq'

def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, t+1 => geom q t + q^(t+1)

lemma geom_eq {q : ℕ} (hq : q.Prime) (t : ℕ) : geom q t = sigma 1 (q^t) := by
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [geom,sum_range_succ,ih]

def limit : ℕ := 2000000000000000000000
def X (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p^f p
def Y (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, sigma 1 (p^f p)

structure Valid (P : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p
  low : 13 ≤ P
  odd : Odd P
  hP : ∀ p ∈ S, P ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  he : e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 46 ∨ e = 50 ∨ e = 58 ∨ e = 62 ∨ e = 74
  hM : Nat.Coprime (forbidden e) (b*X S f)
  hcap : b*X S f < limit
  heq : a*Y S f = b*X S f + e

variable {P : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {r a b e : ℕ}

private lemma Valid.bounds (h : Valid P S f r a b e) : 0 < e ∧ e ≤ 74 := by
  have := h.he
  omega

def sieve (a b : ℕ) : Bool :=
  let g := Nat.gcd a b
  6%g == 0 ||
  (14%g == 0 && Nat.gcd 143 b == 1) ||
  (18%g == 0 && Nat.gcd 17 b == 1) ||
  (22%g == 0 && Nat.gcd 247 b == 1) ||
  (26%g == 0 && Nat.gcd 5083 b == 1) ||
  (30%g == 0 && Nat.gcd 493 b == 1) ||
  (34%g == 0 && Nat.gcd 341 b == 1) ||
  (38%g == 0 && Nat.gcd 1073 b == 1) ||
  (46%g == 0 && Nat.gcd 17501 b == 1) ||
  (50%g == 0 && Nat.gcd 71299 b == 1) ||
  (58%g == 0 && Nat.gcd 19 b == 1) ||
  (62%g == 0 && Nat.gcd 2479711 b == 1) ||
  (74%g == 0 && Nat.gcd 316163 b == 1)

set_option maxHeartbeats 1800000 in
private lemma Valid.sift (h : Valid P S f r a b e) : sieve a b = true := by
  have hg : Nat.gcd a b ∣ e := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) (X S f))).mp
    rw [← h.heq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _
  have hm : Nat.gcd (forbidden e) b = 1 := h.hM.of_dvd_right (dvd_mul_right _ _)
  have hz := Nat.mod_eq_zero_of_dvd hg
  have he := h.he
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rcases he with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;> subst e
  · have ht := Nat.mod_eq_zero_of_dvd (hg.trans (by decide : 2 ∣ 6))
    simp [ht]
  all_goals
    first
    | solve | simp [hz]
    | norm_num [forbidden] at hm
      simp [hz,hm]

private lemma Valid.erase (h : Valid P S f r a b e) {p : ℕ} (hp : p ∈ S) :
    Valid P (S.erase p) f (r-1) (a*sigma 1 (p^f p)) (b*p^f p) e := by
  refine ⟨?_,fun q hq => h.hp q (mem_of_mem_erase hq),h.low,h.odd,
    fun q hq => h.hP q (mem_of_mem_erase hq),fun q hq => h.hf q (mem_of_mem_erase hq),
    Nat.mul_pos h.hb (pow_pos (h.hp p hp).1.pos _),h.he,
    ?_,?_,?_⟩
  · have := card_erase_add_one hp
    have := h.hc
    omega
  · unfold X
    rw [mul_assoc,mul_prod_erase S (fun q => q^f q) hp]
    exact h.hM
  · unfold X
    rw [mul_assoc,mul_prod_erase S (fun q => q^f q) hp]
    exact h.hcap
  · unfold X Y
    rw [mul_assoc,mul_assoc b,mul_prod_erase S (fun q => q^f q) hp,
      mul_prod_erase S (fun q => sigma 1 (q^f q)) hp]
    exact h.heq

private lemma X_floor (h : Valid P S f r a b e) {T : Finset ℕ} (ht : T ⊆ S) :
    P^T.card ≤ X T f := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
    (h.hP p (ht hm)).trans (Nat.le_self_pow (h.hf p (ht hm)).ne' p))

private lemma sig_lower {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p+1)*p^(k-1) ≤ sigma 1 (p^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sigma_one_apply_prime_pow hp,sum_range_succ,Nat.succ_sub_one,add_mul,one_mul,
    ← pow_succ',add_comm]
  exact Nat.add_le_add_right (single_le_sum (f:=fun i => p^i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self j))) _

private lemma ratio_lower (h : Valid P S f r a b e) {T : Finset ℕ} (ht : T ⊆ S) :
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
def candidate (r a b : ℕ) : ℕ :=
  let k := r*a/(b-a+1)+(r-1)/2
  if (b+1)*k^r ≤ a*(k+1)^r then k
  else if (b+1)*(k-1)^r ≤ a*(k-1+1)^r then k-1 else 0

def floorProd (P r a b : ℕ) : ℕ := (max P (candidate r a b))^r

private lemma product_bound (h : Valid P S f r a b e) (hr : 2 ≤ r)
    {T : Finset ℕ} (ht : T ⊆ S) : floorProd P T.card a b ≤ X T f := by
  let R := candidate T.card a b
  by_cases hs : R ≤ P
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
  have hX : 13^2 ≤ X S f :=
    (Nat.pow_le_pow_left h.low 2).trans
      ((Nat.pow_le_pow_right (by have := h.low; omega : 0 < P) (h.hc.symm ▸ hr : 2 ≤ S.card)).trans
        (X_floor h (Subset.refl S)))
  have he := h.he
  rw [h.heq,add_mul,one_mul] at hA
  omega

def block (P r a b : ℕ) : Bool := decide (limit ≤ b*floorProd P r a b)

private lemma Valid.unblocked (h : Valid P S f r a b e) (hr : 2 ≤ r) :
    block P r a b = false := by
  have hh := product_bound h hr (Subset.refl S)
  rw [h.hc] at hh
  exact decide_eq_false (not_le_of_gt ((Nat.mul_le_mul_left b hh).trans_lt h.hcap))

-- The odd-prime wheel also excludes composite candidates early in the scans.
private def rough (q : ℕ) : Bool :=
  if q ≤ 167 then Nat.gcd q 1155 == 1
  else Nat.gcd q 481473710367991963528473107950567214598209565303106537707981745635 == 1

set_option maxHeartbeats 900000 in
private lemma rough_prime (p : ℕ) (hp : p.Prime) (hl : 13 ≤ p) : rough p = true := by
  have good (N : ℕ) (F : Finset ℕ) (he : N = ∏ r ∈ F, r)
      (hF : ∀ r ∈ F, r.Prime ∧ r < p) : Nat.gcd p N = 1 := by
    rw [he]
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes hp (hF r hr).1).mpr (hF r hr).2.ne'
  unfold rough
  split
  · let F : Finset ℕ := {3,5,7,11}
    have hs : ∀ r ∈ F, r.Prime ∧ r < 13 := by unfold F; decide
    exact beq_iff_eq.mpr (good _ F (by unfold F; decide) (fun r hr => ⟨(hs r hr).1,(hs r hr).2.trans_le hl⟩))
  next hu =>
    let F : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167}
    have hs : ∀ r ∈ F, r.Prime ∧ r ≤ 167 := by unfold F; decide +kernel
    exact beq_iff_eq.mpr (good _ F (by unfold F; decide +kernel)
      (fun r hr => ⟨(hs r hr).1,(hs r hr).2.trans_lt (lt_of_not_ge hu)⟩))

def scan (stop next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    if stop q then true
    else if !rough q || next q then scan stop next fuel (q+2)
    else false

private lemma scan_false (stop next : ℕ → Bool) (p : ℕ) (hp : p.Prime) (hl : 13 ≤ p)
    (hs : ∀ q, 0 < q → q ≤ p → stop q = false) (hn : next p = false)
    (fuel q : ℕ) (hq : q ≤ p) (ho : Odd q) : scan stop next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [scan,hs q ho.pos hq,if_neg (by decide : ¬ false = true)]
    by_cases he : q = p
    · simp [he,hn,rough_prime p hp hl]
    obtain ⟨k,hk⟩ := ho
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) ⟨k+1,by omega⟩
    · rfl

def stopAt (r a b q : ℕ) : Bool :=
  decide (limit ≤ b*q^r) || decide (a*(q+1)^r ≤ b*q^r)

-- If two squarefree prime factors remain, p*q is fixed modulo
-- 4*a/gcd(4*a,b). Check the possible products and discriminants.
def pairs (a b q : ℕ) : Bool :=
  [2, 6, 14, 18, 22, 26, 30, 34, 38, 46, 50, 58, 62, 74].all (fun e => E470SevenPair.test 1 a b e limit q)

def check (P : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, q => block P 2 a b || test (4*a) b || pairs a b q
  | j+1, a, b, q =>
    let r := j+3
    if block P r a b then true
    else if test (2^r*a) b then true
    else scan (stopAt r a b) (fun x =>
      !sieve (a*(x+1)) (b*x) || check P j (a*(x+1)) (b*x) (x+2)) 2100 q

private lemma sig_one (h : Valid P S f r a b e) (hs : ∀ p ∈ S, f p = 1)
    (p : ℕ) (hm : p ∈ S) : sigma 1 (p^f p) = p+1 := by
  rw [hs p hm]
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (h.hp p hm).1

private lemma simple_eq (h : Valid P S f r a b e) (hs : ∀ p ∈ S, f p = 1) :
    b*(∏ p ∈ S, p) < limit ∧ a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e := by
  have hx : X S f = ∏ p ∈ S, p :=
    prod_congr rfl (fun p hm => by rw [hs p hm,pow_one])
  have hy : Y S f = ∏ p ∈ S, (p+1) := prod_congr rfl (sig_one h hs)
  exact ⟨by rw [← hx]; exact h.hcap,by rw [← hx,← hy]; exact h.heq⟩

private lemma test_false (h : Valid P S f r a b e) (hs : ∀ p ∈ S, f p = 1) : test (2^r*a) b = false := by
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
    have := h.bounds
    omega
  have hx' : 0 < x := by
    by_contra! h0
    rw [show x = 0 by omega, mul_zero] at heq
    have := h.bounds
    omega
  have hcap : b*y < 2000000000000000000000 := (simple_eq h hs).1
  have hu : x ≤ (2000000000000000000000+(74))/(2^r*a) :=
    (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.bounds; omega)
  exact Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr (hx'.trans_le hu).ne',
    cut_false (by have := h.bounds; omega : 0 < e) (by have := h.bounds; omega) _ _ _ _ x y hx' hu heq⟩

private lemma cutoff (h : Valid P S f r a b e) (hs : ∀ p ∈ S, f p = 1) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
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
  have ht : b*X < a*Y := (simple_eq h hs).2 ▸ Nat.lt_add_of_pos_right (by have := h.bounds; omega : 0 < e)
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*q^r*X = q^r*(b*X) := by ring
    _ < q^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hq)
    _ = a*(q^r*Y) := by ring
    _ ≤ a*((q+1)^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma pairs_false (h : Valid P S f 2 a b e) (hs : ∀ p ∈ S, f p = 1) {q : ℕ}
    (hl : ∀ p ∈ S, q ≤ p) : pairs a b q = false := by
  have hmem : e ∈ [2, 6, 14, 18, 22, 26, 30, 34, 38, 46, 50, 58, 62, 74] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h.he
  have ha : 0 < a := by
    by_contra! hz
    have he := h.heq
    rw [show a = 0 by omega,zero_mul] at he
    have := h.bounds
    omega
  obtain ⟨hc,he⟩ := simple_eq h hs
  obtain ⟨p,r,hne,hS⟩ := card_eq_two.mp h.hc
  have hp : p ∈ S := by simp [hS]
  have hr : r ∈ S := by simp [hS]
  have op := (h.hp p hp).1.odd_of_ne_two (by have := (h.hp p hp).2; omega)
  have or' := (h.hp r hr).1.odd_of_ne_two (by have := (h.hp r hr).2; omega)
  rw [hS,prod_insert (by simpa using hne),prod_singleton] at hc
  rw [hS,prod_insert (by simpa using hne),prod_singleton,
    prod_insert (by simpa using hne),prod_singleton] at he
  have hf := E470SevenPair.test_false 1 ha op or' (hl p hp) (hl r hr) hc he
  apply Bool.eq_false_of_not_eq_true
  intro hh
  unfold pairs at hh
  have := List.all_eq_true.mp hh e hmem
  simp [hf] at this

private lemma check_false (j a b q : ℕ) (S : Finset ℕ) (h : Valid P S f (j+2) a b e)
    (hs : ∀ p ∈ S, f p = 1) (hq : Odd q) (hl : ∀ p ∈ S, q ≤ p) :
    check P j a b q = false := by
  induction j generalizing S a b q with
  | zero =>
    have ht : test (4*a) b = false := test_false h hs
    simp only [check,h.unblocked (by decide),ht,Bool.false_or,pairs_false h hs hl]
  | succ j ih =>
    have ht : test (2^(j+3)*a) b = false := test_false h hs
    have hne : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hne
    have hp : p ∈ S := S.min'_mem hne
    have hmin (x : ℕ) (hx : x ∈ S) : p ≤ x := S.min'_le x hx
    obtain ⟨hpr,hp17⟩ := h.hp p hp
    have he : Valid P (S.erase p) f (j+2) (a*(p+1)) (b*p) e := by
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

def powers (m a b q : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    if limit ≤ m*q^t then true
    else if !sieve (a*geom q t) (b*q^t) || next (a*geom q t) (b*q^t) then
      powers m a b q next fuel (t+1)
    else false

def extra (P : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b => block P 2 a b
  | j+1, lo, a, b =>
    let r := j+3
    let m := b*floorProd P (j+2) a b
    if block P r a b then true
    else check P (j+1) a b P &&
      scan (fun q => decide (limit ≤ m*q^2))
        (fun q => powers m a b q (extra P j (q+2)) 20 2) 13800 lo

private lemma powers_false (m a b q t : ℕ) (next : ℕ → ℕ → Bool) (hq : 0 < q)
    (hs : sieve (a*geom q t) (b*q^t) = true) (hn : next (a*geom q t) (b*q^t) = false)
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

-- Process repeated prime factors in increasing order before the squarefree tail.
private lemma extra_false (j a b lo : ℕ) (S : Finset ℕ) (h : Valid P S f (j+2) a b e)
    (ho : Odd lo) (hlo : ∀ p ∈ S, f p ≠ 1 → lo ≤ p) :
    extra P j lo a b = false := by
  induction j generalizing lo a b S with
  | zero => exact h.unblocked (by decide)
  | succ j ih =>
    have hh : block P (j+3) a b = false := h.unblocked (by omega)
    rw [extra,if_neg (by rw [hh]; decide)]
    apply Bool.and_eq_false_iff.mpr
    by_cases hs : ∀ p ∈ S, f p = 1
    · left
      exact check_false (j+1) a b P S h hs h.odd h.hP
    right
    push Not at hs
    let T := S.filter (fun x => f x ≠ 1)
    have hne : T.Nonempty := by
      obtain ⟨p,hm,hf⟩ := hs
      exact ⟨p,mem_filter.mpr ⟨hm,hf⟩⟩
    let p := T.min' hne
    obtain ⟨hm,hf⟩ := mem_filter.mp (T.min'_mem hne)
    change p ∈ S at hm
    change f p ≠ 1 at hf
    obtain ⟨hp,hl⟩ := h.hp p hm
    let m := b*floorProd P (j+2) a b
    have he : Valid P (S.erase p) f (j+2) (a*sigma 1 (p^f p)) (b*p^f p) e := h.erase hm
    have hu : m*p^f p < limit := by
      have hb := product_bound h (by omega) (erase_subset p S)
      rw [he.hc] at hb
      unfold m
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_left _ hb).trans_lt he.hcap
    have ht2 : 2 ≤ f p := by have := h.hf p hm; omega
    have hop := hp.odd_of_ne_two (by omega)
    have hlo' (x : ℕ) (hx : x ∈ S.erase p) (hf : f x ≠ 1) : p+2 ≤ x := by
      obtain ⟨hne',hm⟩ := mem_erase.mp hx
      have hl' : p ≤ x := T.min'_le x (mem_filter.mpr ⟨hm,hf⟩)
      obtain ⟨i,hi⟩ := (h.hp x hm).1.odd_of_ne_two (by have := (h.hp x hm).2; omega)
      obtain ⟨k,hk⟩ := hop
      omega
    have hv := ih (lo:=p+2) _ _ _ he (by obtain ⟨k,hk⟩ := hop; exact ⟨k+1,by omega⟩) hlo'
    have hs := he.sift
    rw [← geom_eq hp] at hv hs
    apply scan_false _ _ p hp hl _ _ _ _ (hlo p hm hf) ho
    · intro q _ hq
      apply decide_eq_false
      apply not_le_of_gt
      exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hq 2).trans
        (Nat.pow_le_pow_right hp.pos ht2))).trans_lt hu
    · exact powers_false m a b p (f p) _ hp.pos hs hv hu _ _ ht2

-- To keep the largest closed kernel computations separate, certify
-- a scan on consecutive segments, then join them.
def segment (stop next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, q =>
    if stop q then true
    else if !rough q || next q then segment stop next fuel (q+2)
    else false

lemma splice (stop next : ℕ → Bool) (f g q : ℕ)
    (h : segment stop next f q = true) (k : scan stop next g (q+2*f) = true) :
    scan stop next (f+g) q = true := by
  induction f generalizing q with
  | zero => simpa using k
  | succ f ih =>
    rw [Nat.succ_add,scan]
    rw [segment] at h
    by_cases hs : stop q = true
    · simp [hs]
    rw [if_neg hs] at h ⊢
    split
    next ht =>
      rw [if_pos ht] at h
      apply ih _ h
      rwa [show q+2+2*f = q+2*(f+1) by omega]
    next ht =>
      rw [if_neg ht] at h
      exact h

private def certified (a p b : ℕ) : Bool :=
  let A := geom 3 a * geom p b
  let B := 2*(3^a*p^b)
  !sieve A B || extra (p+2) 6 (p+2) A B

private def m2p11b1 := 198*floorProd 13 7 156 198
private def stop2p11b1 (q : ℕ) := decide (limit ≤ m2p11b1*q^2)
private def next2p11b1 (q : ℕ) := powers m2p11b1 156 198 q (extra 13 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain2p11b1 : check 13 6 156 198 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q13 : segment stop2p11b1 next2p11b1 3 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q19 : segment stop2p11b1 next2p11b1 2 19 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q23 : segment stop2p11b1 next2p11b1 3 23 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q29 : segment stop2p11b1 next2p11b1 1 29 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q31 : segment stop2p11b1 next2p11b1 3 31 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q37 : segment stop2p11b1 next2p11b1 3 37 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q43 : segment stop2p11b1 next2p11b1 5 43 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q53 : segment stop2p11b1 next2p11b1 9 53 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q71 : segment stop2p11b1 next2p11b1 18 71 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q107 : segment stop2p11b1 next2p11b1 46 107 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q199 : segment stop2p11b1 next2p11b1 320 199 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q839 : segment stop2p11b1 next2p11b1 1856 839 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q4551 : segment stop2p11b1 next2p11b1 1519 4551 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q7589 : segment stop2p11b1 next2p11b1 2656 7589 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q12901 : segment stop2p11b1 next2p11b1 3050 12901 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b1q19001 : segment stop2p11b1 next2p11b1 2600 19001 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last2p11b1 : scan stop2p11b1 next2p11b1 1706 24201 = true := by decide +kernel

private lemma case2p11b1 : certified 2 11 1 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 13 6 13 156 198 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain2p11b1,?_⟩
  change scan stop2p11b1 next2p11b1 13800 13 = true
  apply splice stop2p11b1 next2p11b1 3 13797 13 run2p11b1q13
  apply splice stop2p11b1 next2p11b1 2 13795 19 run2p11b1q19
  apply splice stop2p11b1 next2p11b1 3 13792 23 run2p11b1q23
  apply splice stop2p11b1 next2p11b1 1 13791 29 run2p11b1q29
  apply splice stop2p11b1 next2p11b1 3 13788 31 run2p11b1q31
  apply splice stop2p11b1 next2p11b1 3 13785 37 run2p11b1q37
  apply splice stop2p11b1 next2p11b1 5 13780 43 run2p11b1q43
  apply splice stop2p11b1 next2p11b1 9 13771 53 run2p11b1q53
  apply splice stop2p11b1 next2p11b1 18 13753 71 run2p11b1q71
  apply splice stop2p11b1 next2p11b1 46 13707 107 run2p11b1q107
  apply splice stop2p11b1 next2p11b1 320 13387 199 run2p11b1q199
  apply splice stop2p11b1 next2p11b1 1856 11531 839 run2p11b1q839
  apply splice stop2p11b1 next2p11b1 1519 10012 4551 run2p11b1q4551
  apply splice stop2p11b1 next2p11b1 2656 7356 7589 run2p11b1q7589
  apply splice stop2p11b1 next2p11b1 3050 4306 12901 run2p11b1q12901
  apply splice stop2p11b1 next2p11b1 2600 1706 19001 run2p11b1q19001
  exact last2p11b1

private def m2p11b2 := 2178*floorProd 13 7 1729 2178
private def stop2p11b2 (q : ℕ) := decide (limit ≤ m2p11b2*q^2)
private def next2p11b2 (q : ℕ) := powers m2p11b2 1729 2178 q (extra 13 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain2p11b2 : check 13 6 1729 2178 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b2q13 : segment stop2p11b2 next2p11b2 17 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run2p11b2q47 : segment stop2p11b2 next2p11b2 976 47 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last2p11b2 : scan stop2p11b2 next2p11b2 12807 1999 = true := by decide +kernel

private lemma case2p11b2 : certified 2 11 2 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 13 6 13 1729 2178 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain2p11b2,?_⟩
  change scan stop2p11b2 next2p11b2 13800 13 = true
  apply splice stop2p11b2 next2p11b2 17 13783 13 run2p11b2q13
  apply splice stop2p11b2 next2p11b2 976 12807 47 run2p11b2q47
  exact last2p11b2

private def m3p11b1 := 594*floorProd 13 7 480 594
private def stop3p11b1 (q : ℕ) := decide (limit ≤ m3p11b1*q^2)
private def next3p11b1 (q : ℕ) := powers m3p11b1 480 594 q (extra 13 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain3p11b1 : check 13 6 480 594 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b1q13 : segment stop3p11b1 next3p11b1 3 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b1q19 : segment stop3p11b1 next3p11b1 5 19 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b1q29 : segment stop3p11b1 next3p11b1 15 29 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b1q59 : segment stop3p11b1 next3p11b1 106 59 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b1q271 : segment stop3p11b1 next3p11b1 1241 271 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last3p11b1 : scan stop3p11b1 next3p11b1 12430 2753 = true := by decide +kernel

private lemma case3p11b1 : certified 3 11 1 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 13 6 13 480 594 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain3p11b1,?_⟩
  change scan stop3p11b1 next3p11b1 13800 13 = true
  apply splice stop3p11b1 next3p11b1 3 13797 13 run3p11b1q13
  apply splice stop3p11b1 next3p11b1 5 13792 19 run3p11b1q19
  apply splice stop3p11b1 next3p11b1 15 13777 29 run3p11b1q29
  apply splice stop3p11b1 next3p11b1 106 13671 59 run3p11b1q59
  apply splice stop3p11b1 next3p11b1 1241 12430 271 run3p11b1q271
  exact last3p11b1

private def m3p11b2 := 6534*floorProd 13 7 5320 6534
private def stop3p11b2 (q : ℕ) := decide (limit ≤ m3p11b2*q^2)
private def next3p11b2 (q : ℕ) := powers m3p11b2 5320 6534 q (extra 13 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain3p11b2 : check 13 6 5320 6534 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b2q13 : segment stop3p11b2 next3p11b2 15 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p11b2q43 : segment stop3p11b2 next3p11b2 1085 43 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last3p11b2 : scan stop3p11b2 next3p11b2 12700 2213 = true := by decide +kernel

private lemma case3p11b2 : certified 3 11 2 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 13 6 13 5320 6534 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain3p11b2,?_⟩
  change scan stop3p11b2 next3p11b2 13800 13 = true
  apply splice stop3p11b2 next3p11b2 15 13785 13 run3p11b2q13
  apply splice stop3p11b2 next3p11b2 1085 12700 43 run3p11b2q43
  exact last3p11b2

private def m3p13b1 := 702*floorProd 15 7 560 702
private def stop3p13b1 (q : ℕ) := decide (limit ≤ m3p13b1*q^2)
private def next3p13b1 (q : ℕ) := powers m3p13b1 560 702 q (extra 15 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain3p13b1 : check 15 6 560 702 15 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p13b1q15 : segment stop3p13b1 next3p13b1 4 15 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p13b1q23 : segment stop3p13b1 next3p13b1 12 23 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p13b1q47 : segment stop3p13b1 next3p13b1 93 47 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p13b1q233 : segment stop3p13b1 next3p13b1 1394 233 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3p13b1q3021 : segment stop3p13b1 next3p13b1 2009 3021 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last3p13b1 : scan stop3p13b1 next3p13b1 10288 7039 = true := by decide +kernel

private lemma case3p13b1 : certified 3 13 1 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 15 6 15 560 702 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain3p13b1,?_⟩
  change scan stop3p13b1 next3p13b1 13800 15 = true
  apply splice stop3p13b1 next3p13b1 4 13796 15 run3p13b1q15
  apply splice stop3p13b1 next3p13b1 12 13784 23 run3p13b1q23
  apply splice stop3p13b1 next3p13b1 93 13691 47 run3p13b1q47
  apply splice stop3p13b1 next3p13b1 1394 12297 233 run3p13b1q233
  apply splice stop3p13b1 next3p13b1 2009 10288 3021 run3p13b1q3021
  exact last3p13b1

private def m4p13b1 := 2106*floorProd 15 7 1694 2106
private def stop4p13b1 (q : ℕ) := decide (limit ≤ m4p13b1*q^2)
private def next4p13b1 (q : ℕ) := powers m4p13b1 1694 2106 q (extra 15 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain4p13b1 : check 15 6 1694 2106 15 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run4p13b1q15 : segment stop4p13b1 next4p13b1 22 15 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run4p13b1q59 : segment stop4p13b1 next4p13b1 1729 59 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last4p13b1 : scan stop4p13b1 next4p13b1 12049 3517 = true := by decide +kernel

private lemma case4p13b1 : certified 4 13 1 = true := by
  unfold certified
  dsimp only
  apply Bool.or_eq_true_iff.mpr
  right
  change extra 15 6 15 1694 2106 = true
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain4p13b1,?_⟩
  change scan stop4p13b1 next4p13b1 13800 15 = true
  apply splice stop4p13b1 next4p13b1 22 13778 15 run4p13b1q15
  apply splice stop4p13b1 next4p13b1 1729 12049 59 run4p13b1q59
  exact last4p13b1

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest2 : ∀ p ∈ [11,13], ∀ b : Fin 12, 0 < b.val → (p = 11 → 3 ≤ b.val) → certified 2 p b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest3p11 : ∀ b : Fin 12, 3 ≤ b.val → certified 3 11 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest3p13 : ∀ b : Fin 12, 2 ≤ b.val → certified 3 13 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest3p17 : ∀ b : Fin 12, 0 < b.val → certified 3 17 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest4 : ∀ p ∈ [11,13,17], ∀ b : Fin 12, 0 < b.val → (p = 13 → 2 ≤ b.val) → certified 4 p b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest5p11 : ∀ b : Fin 12, 0 < b.val → certified 5 11 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest5tail : ∀ p ∈ [13,17], ∀ b : Fin 12, 0 < b.val → certified 5 p b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest6p11 : ∀ b : Fin 12, 0 < b.val → certified 6 11 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest6tail : ∀ p ∈ [13,17], ∀ b : Fin 12, 0 < b.val → certified 6 p b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest7p11 : ∀ b : Fin 12, 0 < b.val → certified 7 11 b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest7tail : ∀ p ∈ [13,17], ∀ b : Fin 12, 0 < b.val → certified 7 p b.val = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma rest8 : ∀ a : Fin 14, 8 ≤ a.val → ∀ p ∈ [11,13,17], ∀ b : Fin 12, 0 < b.val → certified a.val p b.val = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma all_cases (a p b : ℕ) (ha : 2 ≤ a) (ha' : a < 14)
    (hp : p = 11 ∨ p = 13 ∨ p = 17) (hn : a = 2 → p ≠ 17)
    (hb : 0 < b) (hb' : b < 12) : certified a p b = true := by
  have hm : p ∈ [11,13,17] := by simp; omega
  by_cases c2p11b1 : a = 2 ∧ p = 11 ∧ b = 1
  · obtain ⟨rfl,rfl,rfl⟩ := c2p11b1
    exact case2p11b1
  by_cases c2p11b2 : a = 2 ∧ p = 11 ∧ b = 2
  · obtain ⟨rfl,rfl,rfl⟩ := c2p11b2
    exact case2p11b2
  by_cases c3p11b1 : a = 3 ∧ p = 11 ∧ b = 1
  · obtain ⟨rfl,rfl,rfl⟩ := c3p11b1
    exact case3p11b1
  by_cases c3p11b2 : a = 3 ∧ p = 11 ∧ b = 2
  · obtain ⟨rfl,rfl,rfl⟩ := c3p11b2
    exact case3p11b2
  by_cases c3p13b1 : a = 3 ∧ p = 13 ∧ b = 1
  · obtain ⟨rfl,rfl,rfl⟩ := c3p13b1
    exact case3p13b1
  by_cases c4p13b1 : a = 4 ∧ p = 13 ∧ b = 1
  · obtain ⟨rfl,rfl,rfl⟩ := c4p13b1
    exact case4p13b1
  by_cases h2 : a = 2
  · subst a
    exact rest2 p (by simp; omega) ⟨b,hb'⟩ hb (by change p = 11 → 3 ≤ b; omega)
  by_cases h3 : a = 3
  · subst a
    rcases hp with rfl | rfl | rfl
    · exact rest3p11 ⟨b,hb'⟩ (by change 3 ≤ b; omega)
    · exact rest3p13 ⟨b,hb'⟩ (by change 2 ≤ b; omega)
    exact rest3p17 ⟨b,hb'⟩ hb
  by_cases h4 : a = 4
  · subst a
    exact rest4 p hm ⟨b,hb'⟩ hb (by change p = 13 → 2 ≤ b; omega)
  by_cases h5 : a = 5
  · subst a
    by_cases he : p = 11
    · subst p
      exact rest5p11 ⟨b,hb'⟩ hb
    exact rest5tail p (by simp; omega) ⟨b,hb'⟩ hb
  by_cases h6 : a = 6
  · subst a
    by_cases he : p = 11
    · subst p
      exact rest6p11 ⟨b,hb'⟩ hb
    exact rest6tail p (by simp; omega) ⟨b,hb'⟩ hb
  by_cases h7 : a = 7
  · subst a
    by_cases he : p = 11
    · subst p
      exact rest7p11 ⟨b,hb'⟩ hb
    exact rest7tail p (by simp; omega) ⟨b,hb'⟩ hb
  exact rest8 ⟨a,ha'⟩ (by change 8 ≤ a; omega) p hm ⟨b,hb'⟩ hb

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma solve : OMA.E470NoSevenAssembly.Exclusion := by
  intro S f a hc hp hf ha ha'
  dsimp only
  intro hn e hg hM p hm hps hnp hq heq
  let T := S.erase p
  have ht : T.card = 8 := by have h : T.card+1 = S.card := card_erase_add_one hm; omega
  let P := p+2
  have hl : 13 ≤ P := by unfold P; omega
  have ho : Odd P := by unfold P; rcases hps with rfl | rfl | rfl <;> decide
  have hpr (q : ℕ) (hq' : q ∈ T) : q.Prime ∧ 13 ≤ q :=
    ⟨(hp q (mem_of_mem_erase hq')).1,hl.trans (hq q hq')⟩
  have hf' (q : ℕ) (hq' : q ∈ T) : 0 < f q := hf q (mem_of_mem_erase hq')
  have hX : p^f p * X T f = ∏ q ∈ S, q^f q := mul_prod_erase S (fun q => q^f q) hm
  have hY : sigma 1 (p^f p)*Y T f = ∏ q ∈ S, sigma 1 (q^f q) :=
    mul_prod_erase S (fun q => sigma 1 (q^f q)) hm
  have hB : 2*(3^a*p^f p)*X T f = 2*(3^a*(∏ q ∈ S, q^f q)) := by
    rw [mul_assoc 2,mul_assoc (3^a),hX]
  have hv : Valid P T f 8 (geom 3 a*geom p (f p)) (2*(3^a*p^f p)) e := by
    refine ⟨ht,hpr,hl,ho,hq,hf',?_,hg,?_,?_,?_⟩
    · have := (hp p hm).1.pos
      positivity
    · rw [hB]
      exact hM
    · rw [hB]
      unfold limit
      omega
    · rw [geom_eq Nat.prime_three,geom_eq (hp p hm).1,hB,mul_assoc,hY]
      exact heq
  have hb : f p < 12 := by
    by_contra! h
    have hu : 13^8 ≤ X T f := (Nat.pow_le_pow_left hl 8).trans
      (by rw [← ht]; exact X_floor hv (Subset.refl T))
    have hw : 9*(11^12*13^8) ≤ 3^a*(p^f p*X T f) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) ha) (Nat.mul_le_mul
        ((Nat.pow_le_pow_left (hp p hm).2 12).trans (Nat.pow_le_pow_right (hp p hm).1.pos h)) hu)
    rw [hX] at hw
    exact (not_le_of_gt hn) ((by decide : 10^21 ≤ 9*(11^12*13^8)).trans hw)
  have hs := all_cases a p (f p) ha ha' hps hnp (hf p hm) hb
  unfold certified at hs
  dsimp only at hs
  have hh := extra_false 6 (geom 3 a*geom p (f p)) (2*(3^a*p^f p)) P T hv ho
    (fun q hm _ => hq q hm)
  have hx := hv.sift
  unfold P at hh hx
  rw [hx,hh] at hs
  exact Bool.false_ne_true hs

end Gaps
end OMA.E470NoFiveSevenArith

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.E470NoSevenAssembly.assemble OMA.E470NoFiveSeven.solve OMA.E470NoFiveSevenArith.Gaps.solve
