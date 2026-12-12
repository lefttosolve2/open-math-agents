import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2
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
Write n = 3^a · 7^b · X, where X has eight distinct prime factors at
least 17. The assumptions imply that (a,b) = (3,1) or a = 2. Deficiency
of proper divisors bounds the excess by 18X and the size bound yields
σ(n) ≡ 0 mod 4. The interval lemma covers the congruent excesses by subset sums except
for nine possible values. The arithmetic lemma excludes these exceptions arithmetically.
-/
namespace OMA.E470SmallAssembly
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

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 17 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    17^T.card ≤ ∏ p ∈ T, p^f p := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
    (hp p hm).2.trans (Nat.le_self_pow (hf p hm).ne' p))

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

-- Seven squared primes already exceed the cap. Thus at least
-- two of the eight primes have odd exponent.
private lemma four {S : Finset ℕ} (hc : S.card = 8) (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hn : 441 * (∏ p ∈ S, p^f p) < 10^21) : 4 ∣ ∏ p ∈ S, sigma 1 (p^f p) := by
  have other (q : ℕ) (hq : q ∈ S) : ∃ p ∈ S.erase q, Odd (f p) := by
    by_contra! h
    let T := S.erase q
    have ht : T ⊆ S := erase_subset _ _
    have ht7 : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
    have hl := product_floor T (fun _ => 1) (fun p hm => hp p (ht hm)) (fun _ _ => by decide)
    simp only [ht7,pow_one] at hl
    have hh : (∏ p ∈ T, p)^2 ≤ ∏ p ∈ T, p^f p := by
      rw [← prod_pow]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hm
      have h1 : f p ≠ 1 := fun he => h p hm (he.symm ▸ odd_one)
      have h0 := hf p (ht hm)
      exact Nat.pow_le_pow_right (hp p (ht hm)).1.pos (by omega)
    have hq' : 17 ≤ q^f q := (hp q hq).2.trans (Nat.le_self_pow (hf q hq).ne' _)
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

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (a b : ℕ) :
    p.Coprime (3^a*7^b) := by
  exact Nat.Coprime.mul_right
    (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right _)
    (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right _)

private lemma sigma_split {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (f : ℕ → ℕ) (a b : ℕ) :
    sigma 1 (3^a*7^b*(∏ p ∈ S, p^f p)) =
      sigma 1 (3^a)*sigma 1 (7^b)*(∏ p ∈ S, sigma 1 (p^f p)) := by
  have hcop : Nat.Coprime (3^a*7^b) (∏ p ∈ S, p^f p) := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 a b).symm.pow_right _)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 7).pow a b),
    isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]

-- The excess is a subset sum, or falls in one of nine possible gaps.
private def Interval : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ), S.card = 8 →
    (∀ p ∈ S, p.Prime ∧ 17 ≤ p) → (∀ p ∈ S, 0 < f p) →
    ((a = 2 ∧ 1 ≤ b) ∨ (a = 3 ∧ b = 1)) →
    let X := ∏ p ∈ S, p^f p
    let n := 3^a*7^b*X
    63*X < 10^21 → 2*n < sigma 1 (3^a)*sigma 1 (7^b)*(∏ p ∈ S, sigma 1 (p^f p)) →
    ∀ e : ℕ, e < 18*X → e%4 = 2 →
    (∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ ∑ d ∈ t, d = e) ∨
    (e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86) ∧
      Nat.Coprime (if e = 18 then 17 else
        if e = 26 then 7429 else
        if e = 42 then 14411869 else
        if e = 46 then 784363 else
        if e = 78 then 480623127057642809 else
        if e = 86 then 45309574949627 else 1) (2*n)

-- The divisor sum equation cannot have such a small exceptional excess.
private def Exclusion : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ), S.card = 8 →
    (∀ p ∈ S, p.Prime ∧ 17 ≤ p) → (∀ p ∈ S, 0 < f p) →
    ((a = 2 ∧ 1 ≤ b) ∨ (a = 3 ∧ b = 1)) → b < 16 →
    let n := 3^a*7^b*(∏ p ∈ S, p^f p)
    n < 10^21 → ∀ e : ℕ, (e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86) →
      Nat.Coprime (if e = 18 then 17 else
        if e = 26 then 7429 else
        if e = 42 then 14411869 else
        if e = 46 then 784363 else
        if e = 78 then 480623127057642809 else
        if e = 86 then 45309574949627 else 1) (2*n) →
      sigma 1 (3^a)*sigma 1 (7^b)*(∏ p ∈ S, sigma 1 (p^f p)) ≠ 2*n+e

set_option maxHeartbeats 900000 in
private lemma assemble : Interval → Exclusion → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2.H4 := by
  intro Hone Htwo n hn ho ha hdef h3 hcard h9 _ h5 h7 h11 h13 h1323 h567
  have hn0 := ho.pos
  let A : Finset ℕ := {3,7}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 2 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 17 ≤ p := by
    obtain ⟨hm,hex⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 17, i.val.Prime → i.val ∉ A →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 11 ∨ i.val = 13 := by unfold A; decide
    rcases hs ⟨p,hlt⟩ hpr hex with h | h | h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
    · change p = 11 at h
      exact h11 (h ▸ hd)
    · change p = 13 at h
      exact h13 (h ▸ hd)
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  let a := f 3
  let b := f 7
  have ha2 : 2 ≤ a := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h9
  have h7p : Nat.Prime 7 := by decide
  have hb : 1 ≤ b := h7p.factorization_pos_of_dvd hn0.ne' h7
  have ha4 : a < 4 := by
    by_contra! h
    exact h567 ((by decide : Nat.Coprime 81 7).mul_dvd_of_dvd_of_dvd
      ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr h) h7)
  have hcase : (a = 2 ∧ 1 ≤ b) ∨ (a = 3 ∧ b = 1) := by
    by_cases hu : a = 2
    · exact .inl ⟨hu,hb⟩
    refine .inr ⟨by omega,?_⟩
    by_contra hne
    have hd : 7^2 ∣ n := (h7p.pow_dvd_iff_le_factorization hn0.ne').mpr (show 2 ≤ b by omega)
    exact h1323 ((by decide : Nat.Coprime 27 49).mul_dvd_of_dvd_of_dvd
      ((Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr (show 3 ≤ a by omega)) hd)
  have heq : n = 3^a*7^b*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 3^a*7^b := by simp [A,a,b]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hs : sigma 1 n = sigma 1 (3^a)*sigma 1 (7^b)*(∏ p ∈ S, sigma 1 (p^f p)) := by
    rw [heq]; exact sigma_split hp f a b
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hdvd : 63*X ∣ n := by
    rw [heq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (pow_dvd_pow 7 hb)) (dvd_refl X)
  have hcap := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
  let e := sigma 1 n - 2*n
  have he : e < 18*X := by
    rcases hcase with ⟨ha',_⟩ | ⟨ha',hb'⟩
    · have hcop : Nat.Coprime 7 (3^a*X) := Nat.Coprime.mul_right
        ((by decide : Nat.Coprime 7 3).pow_right a)
        (Nat.Coprime.prod_right (fun p hm =>
          ((Nat.coprime_primes h7p (hp p hm).1).mpr
            (by have := (hp p hm).2; omega)).pow_right _))
      have hh : e < 2*(3^a*X) := excess_bound hn0 hdef h7p hb hcop (by rw [heq]; ring)
      rw [ha'] at hh
      omega
    · have hcop : Nat.Coprime 3 (7^b*X) := Nat.Coprime.mul_right
        ((by decide : Nat.Coprime 3 7).pow_right b)
        (Nat.Coprime.prod_right (fun p hm =>
          ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
            (by have := (hp p hm).2; omega)).pow_right _))
      have hh : e < 2*(7^b*X) :=
        excess_bound hn0 hdef Nat.prime_three (by omega : 0 < a) hcop (by rw [heq]; ring)
      rw [hb',pow_one] at hh
      omega
  have he' : e < n := by
    have hh := Nat.le_of_dvd hn0 hdvd
    clear * - hh he
    omega
  have h4 : 4 ∣ sigma 1 n := by
    rw [hs]
    by_cases h : b = 1
    · rw [h,pow_one]
      have h7' : sigma 1 7 = 8 := by
        simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) h7p
      rw [h7']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 4 ∣ 8) _) _
    have hd : 441*X ∣ n := by
      rw [heq]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 ha2)
        (pow_dvd_pow 7 (show 2 ≤ b by omega))) (dvd_refl X)
    exact dvd_mul_of_dvd_right (four hc hp f hf ((Nat.le_of_dvd hn0 hd).trans_lt hn)) _
  have hmod : e%4 = 2 := by
    obtain ⟨k,hk⟩ := ho
    unfold e
    clear * - hk h4 hsa
    omega
  have hb16 : b < 16 := by
    by_contra! hu
    have hd : 7^16*X ∣ n := by
      rw [heq]
      exact Nat.mul_dvd_mul ((pow_dvd_pow 7 hu).trans (dvd_mul_left _ _)) (dvd_refl _)
    have hh := (Nat.le_of_dvd hn0 hd).trans_lt hn
    have hl := product_floor S f hp hf
    rw [hc] at hl
    change 17^8 ≤ X at hl
    clear * - hh hl
    omega
  have hsa' := hsa
  rw [hs,heq] at hsa'
  rcases Hone S f a b hc hp hf hcase hcap hsa' e he hmod with ⟨t,ht,hsum⟩ | ⟨hgap,hcop⟩
  · apply pseudoperfect_of_excess_subset ha _ hsum
    intro d htd
    have hle : d ≤ e := by
      rw [← hsum]
      exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
    exact Nat.mem_properDivisors.mpr ⟨heq.symm ▸ ht d htd,hle.trans_lt he'⟩
  · have hh : sigma 1 n = 2*n+e := by unfold e; omega
    rw [hs,heq] at hh
    rw [heq] at hn
    exact False.elim (Htwo S f a b hc hp hf hcase hb16 hn e hgap hcop hh)

end OMA.E470SmallAssembly

/-
Subset sums outside the nine gaps. The two least tail primes
are restricted by comparing abundance with the maximal ratios
on seven other primes. Start from 63, 189 or 441 times these
two primes, and certify the initial intervals by bit masks.
The short near-sum bounds suffice to extend the interval through
all further prime powers.

The subset-mask certificate is adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470NoFiveDenseSmall
open Finset ArithmeticFunction

def Gap (e : ℕ) : Prop :=
  e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86

set_option synthInstance.maxSize 4096 in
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

def forbidden (e : ℕ) : ℕ :=
  if e = 18 then 17
  else if e = 26 then 7429
  else if e = 42 then 14411869
  else if e = 46 then 784363
  else if e = 78 then 480623127057642809
  else if e = 86 then 45309574949627 else 1

def disallowed (e : ℕ) : Finset ℕ :=
  if e = 18 then {17}
  else if e = 26 then {17, 19, 23}
  else if e = 42 then {41, 17, 23, 29, 31}
  else if e = 46 then {17, 37, 29, 43}
  else if e = 78 then {67, 37, 71, 41, 47, 17, 19, 53, 23, 59, 61}
  else if e = 86 then {67, 73, 79, 19, 83, 53, 23, 61} else ∅

private lemma forbid {n e : ℕ} (hd : 63 ∣ n) (hn : ¬ Rep n e) :
    Nat.Coprime (forbidden e) (2*n) := by
  let l (q : ℕ) := [1,3,7,9,21,63,q,3*q]
  have he : forbidden e = ∏ p ∈ disallowed e, p := by
    by_cases h : e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    push Not at h
    simp [forbidden,disallowed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  rw [he]
  apply Nat.Coprime.prod_left
  intro p hm
  have hh : ∀ q ∈ disallowed e, q.Prime ∧ q.Coprime 2 ∧ q.Coprime 63 ∧ (l q).Nodup ∧
      (∀ d ∈ l q, d ∣ 63*q) ∧ (subsetMask (l q)).testBit e = true := by
    by_cases h : e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold l <;> decide +kernel
    push Not at h
    simp [disallowed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  obtain ⟨hp,h2,hc,hnd,hdiv,ht⟩ := hh p hm
  apply Nat.Coprime.mul_right h2
  apply hp.coprime_iff_not_dvd.mpr
  intro hpd
  have hu : 63*p ∣ n := hc.symm.mul_dvd_of_dvd_of_dvd hd hpd
  obtain ⟨u,hu',hs⟩ := from_bits hnd hdiv ht
  exact hn ⟨u,fun d hm => (hu' d hm).trans hu,hs⟩

-- A short backward search always hits a subset sum.
private def Near (m c δ : ℕ) : Prop := ∀ i ≤ c, ∃ j ≤ i, i < j+δ ∧ Rep m j

private structure Dense (m c : ℕ) : Prop where
  near : Near m c 3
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
  nearOK m c 3 l ∧
  (∀ i : Fin 87, i.val%4 = 2 → ¬ Gap i.val → (subsetMask l).testBit i.val = true) ∧
  fullMask (subsetMask l ||| ((1 <<< 87)-1)) c

set_option synthInstance.maxSize 4096 in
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

private def ps : List ℕ := [17,19,23,29,31,37,41,43,47,53]

private def layer (B : ℕ) : List ℕ :=
  if B = 63 then [1,3,7,9,21,63]
  else if B = 189 then [1,3,7,9,21,27,63,189]
  else [1,3,7,9,21,49,63,147,441]

private def layers (B c : ℕ) (L : List ℕ) : List ℕ :=
  (L.flatMap (fun t => (layer B).map (t*·))).filter (· ≤ c)

private def bound (p : ℕ) := if 29 ≤ p then 31 else if 19 ≤ p then 37 else 41

private def ready (B p q : ℕ) : Prop :=
  denseOK (B*p*q) (31*p*q) (layers B (31*p*q) [1,p,q,p*q]) ∧
  nearOK (B*p) (31*p) 8 (layers B (31*p) [1,p]) ∧
  nearOK (B*q) (31*q) 19 (layers B (31*q) [1,q])

private instance (B p q : ℕ) : Decidable (ready B p q) := by unfold ready; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma small63 : ∀ p ∈ ps, ∀ q ∈ ps, p < q → q ≤ bound p → ready 63 p q := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma small189 : ∀ p ∈ ps, ∀ q ∈ ps, p < q → p ≤ 31 → ready 189 p q := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
private lemma small441 : ∀ p ∈ ps, ∀ q ∈ ps, p < q → p ≤ 31 → ready 441 p q := by
  decide +kernel

private lemma seed {B p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpB : p.Coprime B) (hqB : q.Coprime B)
    (hl : 17 ≤ p) (hlt : p < q) (hu : p ≤ 31) (hu' : q ≤ 53)
    (hc : B = 63 → q ≤ bound p) (hB : B = 63 ∨ B = 189 ∨ B = 441)
    (hpu : 0 < u) (hqv : 0 < v) : Dense (B*(p^u*q^v)) (31*(p^u*q^v)) := by
  have hh : ∀ i : Fin 54, i.val.Prime → 17 ≤ i.val → i.val ∈ ps := by decide
  have hpm : p ∈ ps := hh ⟨p,by omega⟩ hp hl
  have hqm : q ∈ ps := hh ⟨q,by omega⟩ hq (by change 17 ≤ q; omega)
  have hr : ready B p q := by
    rcases hB with rfl | rfl | rfl
    · exact small63 p hpm q hqm hlt (hc rfl)
    · exact small189 p hpm q hqm hlt hu
    · exact small441 p hpm q hqm hlt hu
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hcop : ¬ q ∣ B*p*1 := by
    rw [mul_one]
    exact hq.coprime_iff_not_dvd.mp (hqB.mul_right hpq.symm)
  have hd : Dense (B*p*1*q^1) (31*p*1*q^1) := by simpa using of_dense hr.1
  have hv := raise_to (of_near hr.2.1) (by decide : 0 < 1) hq.pos hcop
    (by omega) hd hqv
  have hcp : ¬ p ∣ B*q*q^(v-1) :=
    hp.coprime_iff_not_dvd.mp ((hpB.mul_right hpq).mul_right (hpq.pow_right _))
  have he : q*q^(v-1) = q^v := by rw [← pow_succ',Nat.sub_add_cancel hqv]
  have hd' : Dense (B*q*q^(v-1)*p^1) (31*q*q^(v-1)*p^1) := by
    rw [pow_one,mul_assoc B q,mul_assoc 31 q,he,mul_right_comm B,mul_right_comm 31]
    simpa using hv
  have hw := raise_to (of_near hr.2.2) (pow_pos hq.pos (v-1)) hp.pos hcp (by omega) hd' hpu
  rw [mul_assoc B q,mul_assoc 31 q,he,mul_right_comm B,mul_right_comm 31] at hw
  simpa only [mul_assoc] using hw

-- Among seven primes, at least five are at least 23.
private def minprod (i : ℕ) := if i = 7 then 17^2*23^5 else 17^i

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 17 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  have floor (R : Finset ℕ) (hR : R ⊆ T) (k : ℕ) (hk : ∀ r ∈ R, k ≤ r) :
      k^R.card ≤ ∏ p ∈ R, p^f p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (hk p hm).trans (Nat.le_self_pow (hf p (hR hm)).ne' p))
  unfold minprod
  split
  next h =>
    let U := T.filter (· < 23)
    have ht : U ⊆ T := filter_subset _ _
    have hu : U.card ≤ 2 := by
      have hs : U ⊆ {17,19} := by
        intro p hm
        obtain ⟨hp',hl⟩ := hp p (ht hm)
        have hh : ∀ i : Fin 23, i.val.Prime → 17 ≤ i.val → i.val ∈ ({17,19} : Finset ℕ) := by decide
        exact hh ⟨p,(mem_filter.mp hm).2⟩ hp' hl
      exact (card_le_card hs).trans (by decide)
    have hx := floor U ht 17 (fun p hm => (hp p (ht hm)).2)
    have hy := floor (T \ U) sdiff_subset 23 (fun p hm => by
      obtain ⟨hp',hu'⟩ := mem_sdiff.mp hm
      exact le_of_not_gt (fun h => hu' (mem_filter.mpr ⟨hp',h⟩)))
    rw [card_sdiff_of_subset ht,h] at hy
    rw [← prod_sdiff ht]
    have hz : ∀ i : Fin 3, 17^2*23^5 ≤ 23^(7-i.val)*17^i.val := by decide
    exact (hz ⟨U.card,by omega⟩).trans (Nat.mul_le_mul hy hx)
  exact floor T (Subset.refl T) 17 (fun p hm => (hp p hm).2)

-- The size cap gives p ≤ 9 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all {B : ℕ}
    (hB : ∀ p : ℕ, p.Prime → 17 ≤ p → p.Coprime B)
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (P : Finset ℕ) (hne : 2 ≤ P.card) (hP : P ⊆ S) (hseed : Dense (B*(∏ p ∈ P, p^f p)) (31*(∏ p ∈ P, p^f p)))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 16000000000000000000) :
    Dense (B*(∏ r ∈ S, r^f r)) (31*(∏ r ∈ S, r^f r)) := by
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
      have hh : Dense (B*X) (31*X) := by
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
      have ht0 : 2 ≤ T.card := hne.trans (card_le_card hpT)
      have hstep : p ≤ 9*X := by
        by_contra! h
        have hn : minprod T.card * (9*minprod T.card)^(8-T.card) ≤ 16000000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(8-S.card) ≤ 16000000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 2 ≤ i.val → 16000000000000000000 < minprod i.val * (9*minprod i.val)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ ht0)
      have hcop : p.Coprime (B*X) := by
        apply Nat.Coprime.mul_right (hB p hpr (hp p hm).2)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hx : 289 ≤ X := by
        have ht : ∀ i : Fin 8, 2 ≤ i.val → 289 ≤ minprod i.val := by decide
        exact (ht ⟨T.card,by omega⟩ ht0).trans hl
      have hcop' : ¬ p ∣ B*X*1 := by rw [mul_one]; exact hpr.coprime_iff_not_dvd.mp hcop
      have hs' : Dense (B*X*1*p^0) (31*X*1*p^0) := by simpa using hh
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

-- Among seven eligible primes, the product of p/(p-1) is largest
-- on the first seven. Compare the set differences at (w+1)/w.
private def trial (L D z k w : ℕ) (F : Finset ℕ) : Prop :=
  F.card = 7 ∧ 0 < w ∧ (∀ t ∈ F, 2 ≤ t ∧ t ≤ w+1) ∧
  (∀ i : Fin (w+1), i.val.Prime → k < i.val → i.val ∈ F) ∧
  L*(z+1)*(∏ p ∈ F, p) ≤ D*z*(∏ p ∈ F, (p-1))

set_option synthInstance.maxSize 4096 in
private instance (L D z k w : ℕ) (F : Finset ℕ) : Decidable (trial L D z k w F) := by
  unfold trial
  infer_instance

private lemma test_bound {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (f : ℕ → ℕ)
    {p q L D z k : ℕ} (hm : p ∈ S) (hq : ∀ r ∈ S.erase p, q ≤ r)
    (ha : D*(∏ i ∈ S, i^f i) < L*(∏ i ∈ S, sigma 1 (i^f i)))
    (hz : 0 < z) (hl : z+1 ≤ p) (w : ℕ) (F : Finset ℕ) (ht : trial L D z k w F) :
    q ≤ k := by
  by_contra! h
  obtain ⟨hF,hw,hU',hV',hnum⟩ := ht
  let T := S.erase p
  let C := T ∩ F
  let U := F \ C
  let V := T \ C
  have hT : T ⊆ S := erase_subset _ _
  have hs : C ⊆ T := inter_subset_left
  have ht : C ⊆ F := inter_subset_right
  have he : V.card = U.card := by
    have hc' : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hm; omega
    unfold V U
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,hc',hF]
  have hV := sp_prod V f w (fun r hr => by
    obtain ⟨hr',hn⟩ := mem_sdiff.mp hr
    refine ⟨(hp r (hT hr')).1,?_⟩
    by_contra! hh
    exact hn (mem_inter.mpr ⟨hr',hV' ⟨r,hh⟩ (hp r (hT hr')).1 (h.trans_le (hq r hr'))⟩))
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
  have hu := Nat.mul_le_mul (sp_power (hp p hm).1 hl (f p)) hh
  unfold T at hu
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (z+1),mul_prod_erase S (fun p => sigma 1 (p^f p)) hm,
    mul_prod_erase S (fun p => p^f p) hm] at hu
  have hpF : 0 < ∏ p ∈ F, (p-1) := prod_pos (fun p hp => by have := (hU' p hp).1; omega)
  have hh' := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos hz hpF)
  apply (not_le_of_gt hh')
  calc
    _ = L*((z*(∏ p ∈ F, (p-1)))*(∏ p ∈ S, sigma 1 (p^f p))) := by ring
    _ ≤ L*(((z+1)*(∏ p ∈ F, p))*(∏ p ∈ S, p^f p)) := Nat.mul_le_mul_left _ hu
    _ = (L*(z+1)*(∏ p ∈ F, p))*(∏ p ∈ S, p^f p) := by ring
    _ ≤ (D*z*(∏ p ∈ F, (p-1)))*(∏ p ∈ S, p^f p) := Nat.mul_le_mul_right _ hnum
    _ = _ := by ring

private lemma bounds {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p) (f : ℕ → ℕ)
    {p q a b : ℕ} (hm : p ∈ S) (hq : ∀ r ∈ S.erase p, q ≤ r) (hlt : p < q)
    (hcase : (a = 2 ∧ 1 ≤ b) ∨ (a = 3 ∧ b = 1))
    (ha : 2*(3^a*7^b*(∏ i ∈ S, i^f i)) <
      sigma 1 (3^a)*sigma 1 (7^b)*(∏ i ∈ S, sigma 1 (i^f i))) :
    p ≤ 31 ∧ q ≤ 53 ∧ (a = 2 → b = 1 → q ≤ bound p) := by
  have h3 : sigma 1 (3^2) = 13 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [sum_range_succ]
  have h3' : sigma 1 (3^3) = 40 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [sum_range_succ]
  have h7 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; norm_num [sum_range_succ]
  have hr : 189*(sigma 1 (3^a)*sigma 1 (7^b)) ≤ 320*(3^a*7^b) := by
    rcases hcase with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
    · have hh := sp_power (p:=7) (R:=6) (by decide) (by decide) b
      rw [h3]
      omega
    rw [h3',h7]
    decide
  have hh : 378*(∏ i ∈ S, i^f i) < 320*(∏ i ∈ S, sigma 1 (i^f i)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^a*7^b)
    calc
      _ = 189*(2*(3^a*7^b*(∏ i ∈ S, i^f i))) := by ring
      _ < 189*(sigma 1 (3^a)*sigma 1 (7^b)*(∏ i ∈ S, sigma 1 (i^f i))) :=
        Nat.mul_lt_mul_of_pos_left ha (by decide)
      _ ≤ (320*(3^a*7^b))*(∏ i ∈ S, sigma 1 (i^f i)) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hp17 := (hp p hm).2
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hp37 : 37 ≤ p := by
      by_contra! h'
      have hg : ∀ i : Fin 37, i.val.Prime → i.val ≤ 31 := by decide
      exact (not_le_of_gt h) (hg ⟨p,h'⟩ (hp p hm).1)
    have hq37 : q ≤ 37 := test_bound hc hp f hm hq hh (by decide : 0 < 36) hp37
      66 {41,43,47,53,59,61,67} (by decide +kernel)
    omega
  · exact test_bound hc hp f hm hq hh (by decide : 0 < 16) hp17
      82 {59,61,67,71,73,79,83} (by decide +kernel)
  intro ha' hb'
  rw [ha',hb',h3,h7,← mul_assoc 2] at ha
  unfold bound
  split
  next h =>
    exact test_bound hc hp f hm hq ha (by decide : 0 < 28) h
      60 {37,41,43,47,53,59,61} (by decide +kernel)
  split
  next h =>
    exact test_bound hc hp f hm hq ha (by decide : 0 < 18) h
      66 {41,43,47,53,59,61,67} (by decide +kernel)
  exact test_bound hc hp f hm hq ha (by decide : 0 < 16) hp17
    70 {43,47,53,59,61,67,71} (by decide +kernel)

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (a b : ℕ) :
    p.Coprime (3^a*7^b) := by
  exact Nat.Coprime.mul_right
    (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right _)
    (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right _)

private lemma solve : OMA.E470SmallAssembly.Interval := by
  intro S f a b hc hp hf hcase
  dsimp only
  intro hcap ha e he hmod
  let X := ∏ p ∈ S, p^f p
  let n := 3^a*7^b*X
  by_cases hrep : Rep n e
  · exact Or.inl hrep
  by_cases hg : Gap e
  · have ha2 : 2 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hd : 63 ∣ n := (Nat.mul_dvd_mul (pow_dvd_pow 3 ha2)
      (pow_dvd_pow 7 hb1)).trans (dvd_mul_right _ X)
    exact Or.inr ⟨hg,forbid hd hrep⟩
  have hs : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hs
  have hm : p ∈ S := S.min'_mem hs
  have ht : (S.erase p).Nonempty := card_pos.mp (by have := card_erase_add_one hm; omega)
  let q := (S.erase p).min' ht
  have hq : q ∈ S.erase p := (S.erase p).min'_mem ht
  have hqm : q ∈ S := mem_of_mem_erase hq
  have hpq : p < q := lt_of_le_of_ne (S.min'_le q hqm) (mem_erase.mp hq).1.symm
  obtain ⟨hu,hv,hw⟩ := bounds hc hp f hm (fun r hr => (S.erase p).min'_le r hr) hpq hcase ha
  let B := 3^a*7^(min b 2)
  have hB : (B = 63 ∨ B = 189 ∨ B = 441) ∧ (B = 63 → q ≤ bound p) := by
    unfold B
    rcases hcase with ⟨ha',hb⟩ | ⟨ha',hb⟩
    · by_cases h : b = 1
      · rw [ha',h]
        exact ⟨.inl rfl,fun _ => hw ha' h⟩
      rw [ha',min_eq_right (by omega : 2 ≤ b)]
      exact ⟨.inr (.inr rfl),fun h => False.elim ((by decide : (3:ℕ)^2*7^2 ≠ 63) h)⟩
    rw [ha',hb]
    exact ⟨.inr (.inl rfl),fun h => False.elim ((by decide : (3:ℕ)^3*7^1 ≠ 63) h)⟩
  have hb (r : ℕ) (hr : r.Prime) (hl : 17 ≤ r) : r.Coprime B := coprime_base hr hl a (min b 2)
  have hd : Dense (B*X) (31*X) := by
    have hsub : ({p,q} : Finset ℕ) ⊆ S := insert_subset hm (singleton_subset_iff.mpr hqm)
    apply dense_all hb S hc.le f hp hf {p,q} (by simp [hpq.ne]) hsub
    · rw [prod_insert (by simp [hpq.ne]),prod_singleton]
      exact seed (hp p hm).1 (hp q hqm).1 (hb p (hp p hm).1 (hp p hm).2)
        (hb q (hp q hqm).1 (hp q hqm).2) (hp p hm).2 hpq hu hv hB.2 hB.1
        (hf p hm) (hf q hqm)
    intro r _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    omega
  have hr : Rep (B*X) e := by
    by_cases hl : e < 87
    · exact hd.low e hl hmod hg
    exact hd.high e (by change e < 18*X at he; omega) (by omega)
  obtain ⟨t,ht,hsum⟩ := hr
  have hdiv : B*X ∣ n := Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow 7 (min_le_left b 2)))
    (dvd_refl X)
  exact Or.inl ⟨t,fun d hm => (ht d hm).trans hdiv,hsum⟩

end OMA.E470NoFiveDenseSmall

/-
Search for a solution to A σ(X) = B X + e with X supported on
eight primes ≥ 17. The geometric mean of each subset gives a
lower bound on its product. This restricts the search for repeated
factors. For the squarefree part, Euclidean division bounds the
possible solutions to a two-variable linear equation. With just
two primes left, check the congruence for their product and the
discriminant for their sum. All the finite checks are made with
kernel reduction.
-/
namespace OMA.E470SmallPair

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

end OMA.E470SmallPair

namespace OMA.E470NoFiveSmall
open Finset ArithmeticFunction

def forbidden (e : ℕ) : ℕ :=
  if e = 18 then 17
  else if e = 26 then 7429
  else if e = 42 then 14411869
  else if e = 46 then 784363
  else if e = 78 then 480623127057642809
  else if e = 86 then 45309574949627 else 1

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
    else if a ≤ 86 then false
    else if v == 0 then true
    else if b ≤ 86 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+86)/a) v

def test (a b : Nat) : Bool :=
  cut 70 a b ((2000000000000000000000+86)/a) (2000000000000000000000/b)

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 86) (fuel a b u v x y : Nat)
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

structure Valid (S : Finset ℕ) (f : ℕ → ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  he : e = 2 ∨ e = 6 ∨ e = 14 ∨ e = 18 ∨ e = 26 ∨ e = 42 ∨ e = 46 ∨ e = 78 ∨ e = 86
  hM : Nat.Coprime (forbidden e) (b*X S f)
  hcap : b*X S f < limit
  heq : a*Y S f = b*X S f + e

variable {S : Finset ℕ} {f : ℕ → ℕ} {r a b e : ℕ}

def sieve (a b : ℕ) : Bool :=
  let g := Nat.gcd a b
  6%g == 0 || 14%g == 0 ||
  (18%g == 0 && Nat.gcd 17 b == 1) ||
  (26%g == 0 && Nat.gcd 7429 b == 1) ||
  (42%g == 0 && Nat.gcd 14411869 b == 1) ||
  (46%g == 0 && Nat.gcd 784363 b == 1) ||
  (78%g == 0 && Nat.gcd 480623127057642809 b == 1) ||
  (86%g == 0 && Nat.gcd 45309574949627 b == 1)

set_option maxHeartbeats 800000 in
private lemma Valid.sift (h : Valid S f r a b e) : sieve a b = true := by
  have hg : Nat.gcd a b ∣ e := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) (X S f))).mp
    rw [← h.heq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _
  have hm : Nat.gcd (forbidden e) b = 1 := h.hM.of_dvd_right (dvd_mul_right _ _)
  have hz := Nat.mod_eq_zero_of_dvd hg
  have he := h.he
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rcases he with hy | hy | hy | hy | hy | hy | hy | hy | hy <;> subst e
  · have ht := Nat.mod_eq_zero_of_dvd (hg.trans (by decide : 2 ∣ 6))
    simp [ht]
  all_goals
    first
    | solve | simp [hz]
    | norm_num [forbidden] at hm
      simp [hz,hm]

private lemma Valid.erase (h : Valid S f r a b e) {p : ℕ} (hp : p ∈ S) :
    Valid (S.erase p) f (r-1) (a*sigma 1 (p^f p)) (b*p^f p) e := by
  refine ⟨?_,fun q hq => h.hp q (mem_of_mem_erase hq),fun q hq => h.hf q (mem_of_mem_erase hq),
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
def candidate (r a b : ℕ) : ℕ :=
  let k := r*a/(b-a+1)+(r-1)/2
  if (b+1)*k^r ≤ a*(k+1)^r then k
  else if (b+1)*(k-1)^r ≤ a*(k-1+1)^r then k-1 else 0

def floorProd (r a b : ℕ) : ℕ := (max 17 (candidate r a b))^r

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

def block (r a b : ℕ) : Bool := decide (limit ≤ b*floorProd r a b)

private lemma Valid.unblocked (h : Valid S f r a b e) (hr : 2 ≤ r) :
    block r a b = false := by
  have hh := product_bound h hr (Subset.refl S)
  rw [h.hc] at hh
  exact decide_eq_false (not_le_of_gt ((Nat.mul_le_mul_left b hh).trans_lt h.hcap))

-- The odd-prime wheel also excludes composite candidates early in the scans.
private def rough (q : ℕ) : Bool :=
  if q ≤ 167 then Nat.gcd q 15015 == 1
  else Nat.gcd q 481473710367991963528473107950567214598209565303106537707981745635 == 1

private lemma rough_prime (p : ℕ) (hp : p.Prime) (hl : 17 ≤ p) : rough p = true := by
  have good (N : ℕ) (F : Finset ℕ) (he : N = ∏ r ∈ F, r)
      (hF : ∀ r ∈ F, r.Prime ∧ r < p) : Nat.gcd p N = 1 := by
    rw [he]
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes hp (hF r hr).1).mpr (hF r hr).2.ne'
  unfold rough
  split
  · let F : Finset ℕ := {3,5,7,11,13}
    have hs : ∀ r ∈ F, r.Prime ∧ r < 17 := by unfold F; decide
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

private lemma scan_false (stop next : ℕ → Bool) (p : ℕ) (hp : p.Prime) (hl : 17 ≤ p)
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
  [2,6,14,18,26,42,46,78,86].all (fun e => E470SmallPair.test 1 a b e limit q)

def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, q => block 2 a b || test (4*a) b || pairs a b q
  | j+1, a, b, q =>
    let r := j+3
    if block r a b then true
    else if test (2^r*a) b then true
    else scan (stopAt r a b) (fun x =>
      !sieve (a*(x+1)) (b*x) || check j (a*(x+1)) (b*x) (x+2)) 2100 q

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

private lemma pairs_false (h : Valid S f 2 a b e) (hs : ∀ p ∈ S, f p = 1) {q : ℕ}
    (hl : ∀ p ∈ S, q ≤ p) : pairs a b q = false := by
  have hmem : e ∈ [2,6,14,18,26,42,46,78,86] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h.he
  have ha : 0 < a := by
    by_contra! hz
    have he := h.heq
    rw [show a = 0 by omega,zero_mul] at he
    have := h.he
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
  have hf := E470SmallPair.test_false 1 ha op or' (hl p hp) (hl r hr) hc he
  apply Bool.eq_false_of_not_eq_true
  intro hh
  unfold pairs at hh
  have := List.all_eq_true.mp hh e hmem
  simp [hf] at this

private lemma check_false (j a b q : ℕ) (S : Finset ℕ) (h : Valid S f (j+2) a b e)
    (hs : ∀ p ∈ S, f p = 1) (hq : Odd q) (hl : ∀ p ∈ S, q ≤ p) :
    check j a b q = false := by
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

def powers (m a b q : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    if limit ≤ m*q^t then true
    else if !sieve (a*geom q t) (b*q^t) || next (a*geom q t) (b*q^t) then
      powers m a b q next fuel (t+1)
    else false

def extra : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b => block 2 a b
  | j+1, lo, a, b =>
    let r := j+3
    let m := b*floorProd (j+2) a b
    if block r a b then true
    else check (j+1) a b 17 &&
      scan (fun q => decide (limit ≤ m*q^2))
        (fun q => powers m a b q (extra j (q+2)) 20 2) 8900 lo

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
private lemma extra_false (j a b lo : ℕ) (S : Finset ℕ) (h : Valid S f (j+2) a b e)
    (ho : Odd lo) (hlo : ∀ p ∈ S, f p ≠ 1 → lo ≤ p) :
    extra j lo a b = false := by
  induction j generalizing lo a b S with
  | zero => exact h.unblocked (by decide)
  | succ j ih =>
    have hh : block (j+3) a b = false := h.unblocked (by omega)
    rw [extra,if_neg (by rw [hh]; decide)]
    apply Bool.and_eq_false_iff.mpr
    by_cases hs : ∀ p ∈ S, f p = 1
    · left
      exact check_false (j+1) a b 17 S h hs (by decide) (fun p hm => (h.hp p hm).2)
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
    let m := b*floorProd (j+2) a b
    have he : Valid (S.erase p) f (j+2) (a*sigma 1 (p^f p)) (b*p^f p) e := h.erase hm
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

theorem exclude {a b : ℕ} (ht : extra 6 17 a b = true) :
    ∀ (S : Finset ℕ) (f : ℕ → ℕ) (e : ℕ), ¬ Valid S f 8 a b e := by
  intro S f e h
  have := extra_false 6 a b 17 S h (by decide) (fun p hm _ => (h.hp p hm).2)
  rw [ht] at this
  contradiction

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

private def mass19 := 45486*floorProd 6 39624 45486
private def stop19 (q : ℕ) := decide (limit ≤ mass19*q^2)
private def next19 (q : ℕ) := powers mass19 39624 45486 q (extra 4 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain19 : check 5 39624 45486 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run19q21 : segment stop19 next19 143 21 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last19 : scan stop19 next19 8757 307 = true := by decide +kernel

private lemma case19 : extra 5 21 39624 45486 = true := by
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain19,?_⟩
  change scan stop19 next19 8900 21 = true
  apply splice stop19 next19 143 8757 21 run19q21
  exact last19

private def mass63 := 126*floorProd 7 104 126
private def stop63 (q : ℕ) := decide (limit ≤ mass63*q^2)
private def next63 (q : ℕ) := powers mass63 104 126 q (extra 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain63 : check 6 104 126 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q17 : segment stop63 next63 1 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma later19 : powers mass63 104 126 19 (extra 5 21) 19 3 = true := by decide +kernel

private lemma run63q19 : segment stop63 next63 1 19 = true := by
  have hs : next63 19 = true := by
    unfold next63
    rw [powers]
    split
    · rfl
    have hh : extra 5 (19+2) (104*geom 19 2) (126*19^2) = true := case19
    rw [hh]
    simp [later19]
  simp [segment,hs]

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q21 : segment stop63 next63 4 21 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q29 : segment stop63 next63 1 29 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q31 : segment stop63 next63 6 31 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q43 : segment stop63 next63 9 43 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q61 : segment stop63 next63 33 61 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q127 : segment stop63 next63 231 127 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q589 : segment stop63 next63 1170 589 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q2929 : segment stop63 next63 2049 2929 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run63q7027 : segment stop63 next63 3302 7027 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last63 : scan stop63 next63 2093 13631 = true := by decide +kernel

private lemma case63 : extra 6 17 104 126 = true := by
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain63,?_⟩
  change scan stop63 next63 8900 17 = true
  apply splice stop63 next63 1 8899 17 run63q17
  apply splice stop63 next63 1 8898 19 run63q19
  apply splice stop63 next63 4 8894 21 run63q21
  apply splice stop63 next63 1 8893 29 run63q29
  apply splice stop63 next63 6 8887 31 run63q31
  apply splice stop63 next63 9 8878 43 run63q43
  apply splice stop63 next63 33 8845 61 run63q61
  apply splice stop63 next63 231 8614 127 run63q127
  apply splice stop63 next63 1170 7444 589 run63q589
  apply splice stop63 next63 2049 5395 2929 run63q2929
  apply splice stop63 next63 3302 2093 7027 run63q7027
  exact last63

private def mass189 := 378*floorProd 7 320 378
private def stop189 (q : ℕ) := decide (limit ≤ mass189*q^2)
private def next189 (q : ℕ) := powers mass189 320 378 q (extra 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain189 : check 6 320 378 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q17 : segment stop189 next189 1 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q19 : segment stop189 next189 5 19 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q29 : segment stop189 next189 9 29 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q47 : segment stop189 next189 73 47 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q193 : segment stop189 next189 702 193 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run189q1597 : segment stop189 next189 1602 1597 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last189 : scan stop189 next189 6508 4801 = true := by decide +kernel

private lemma case189 : extra 6 17 320 378 = true := by
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain189,?_⟩
  change scan stop189 next189 8900 17 = true
  apply splice stop189 next189 1 8899 17 run189q17
  apply splice stop189 next189 5 8894 19 run189q19
  apply splice stop189 next189 9 8885 29 run189q29
  apply splice stop189 next189 73 8812 47 run189q47
  apply splice stop189 next189 702 8110 193 run189q193
  apply splice stop189 next189 1602 6508 1597 run189q1597
  exact last189

private def mass441 := 882*floorProd 7 741 882
private def stop441 (q : ℕ) := decide (limit ≤ mass441*q^2)
private def next441 (q : ℕ) := powers mass441 741 882 q (extra 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain441 : check 6 741 882 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run441q17 : segment stop441 next441 12 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run441q41 : segment stop441 next441 100 41 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run441q241 : segment stop441 next441 780 241 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last441 : scan stop441 next441 8008 1801 = true := by decide +kernel

private lemma case441 : extra 6 17 741 882 = true := by
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain441,?_⟩
  change scan stop441 next441 8900 17 = true
  apply splice stop441 next441 12 8888 17 run441q17
  apply splice stop441 next441 100 8788 41 run441q41
  apply splice stop441 next441 780 8008 241 run441q241
  exact last441

private def mass3087 := 6174*floorProd 7 5200 6174
private def stop3087 (q : ℕ) := decide (limit ≤ mass3087*q^2)
private def next3087 (q : ℕ) := powers mass3087 5200 6174 q (extra 5 (q+2)) 20 2

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma plain3087 : check 6 5200 6174 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3087q17 : segment stop3087 next3087 7 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma run3087q31 : segment stop3087 next3087 35 31 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma last3087 : scan stop3087 next3087 8858 101 = true := by decide +kernel

private lemma case3087 : extra 6 17 5200 6174 = true := by
  rw [extra]
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨plain3087,?_⟩
  change scan stop3087 next3087 8900 17 = true
  apply splice stop3087 next3087 7 8893 17 run3087q17
  apply splice stop3087 next3087 35 8858 31 run3087q31
  exact last3087

set_option maxRecDepth 24576 in
set_option maxHeartbeats 26000000 in
private lemma other : ∀ b : Fin 16, 4 ≤ b.val → extra 6 17 (13*geom 7 b.val) (2*(9*7^b.val)) = true := by decide +kernel

private lemma solve : OMA.E470SmallAssembly.Exclusion := by
  intro S f a b hc hp hf hcase hu
  dsimp only
  intro hn e hgap hM heq
  have hv : Valid S f 8 (geom 3 a * geom 7 b) (2*(3^a*7^b)) e := by
    refine ⟨hc,hp,hf,by positivity,hgap,?_,?_,?_⟩
    · rw [mul_assoc 2]
      exact hM
    · rw [mul_assoc 2]
      unfold X limit
      omega
    · rw [geom_eq Nat.prime_three,geom_eq (by decide : Nat.Prime 7),mul_assoc 2]
      exact heq
  rcases hcase with ⟨rfl,hb⟩ | ⟨rfl,rfl⟩
  · by_cases h : b = 1
    · subst b
      exact exclude case63 S f e hv
    by_cases h2 : b = 2
    · subst b
      exact exclude case441 S f e hv
    by_cases h3 : b = 3
    · subst b
      exact exclude case3087 S f e hv
    exact exclude (other ⟨b,hu⟩ (by change 4 ≤ b; omega)) S f e hv
  · exact exclude case189 S f e hv

end Gaps
end OMA.E470NoFiveSmall

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2.H4 :=
  OMA.E470SmallAssembly.assemble OMA.E470NoFiveDenseSmall.solve OMA.E470NoFiveSmall.Gaps.solve
