import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
Let X be the product of the seven other distinct primes. Deficiency
of 3675 X implies X > 178^7 by a Bernoulli estimate. The size cap
forces n / (25725 X) < 7, hence n = 25725 X by the exact valuations.

Since σ(25725) = 49600, the excess σ(n) - 2n is a positive multiple of
50. Deficiency of 3675 X also gives an upper bound of 129 X. We realize
the interval [18,5000 X] by subset sums of divisors of 25725 X, starting
with the divisors of 25725 and adjoining one prime of X at a time.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470FiveSquareSevenCube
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
  [1,3,5,7,15,21,25,35,49,75,105,147,175,245,343,525,735,1029,1225,1715,3675,5145,8575]

private lemma seed_rep (x : ℕ) (h : 18 ≤ x) (hx : x ≤ 5000) : Rep 25725 x := by
  have hh : checkBitsRange (subsetMask seed) 18 5000 = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show seed.Nodup by decide) (testBit_of_checkBitsRange hh h hx)
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ seed, d ∣ 25725) d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (X : ℕ) := ∀ x : ℕ, 18 ≤ x → x ≤ 5000*X → Rep (25725*X) x

private lemma grow {p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense X)
    (hfree : ¬ p ∣ 25725*X) (hstep : p ≤ 250*X) : Dense (p*X) := by
  intro x hmin hmax
  have hm : 25725 * (p*X) = p*(25725*X) := by ring
  rw [hm]
  by_cases hsmall : x ≤ 5000*X
  · obtain ⟨t,ht,hs⟩ := h x hmin hsmall
    exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_left _ _), hs⟩
  let y := (x-18)/p
  let z := (x-18)%p+18
  have he : z + p*y = x := by
    unfold z y
    have := Nat.mod_add_div (x-18) p
    omega
  have hy : 18 ≤ y := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hy' : y ≤ 5000*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p * (5000*X) = 5000*(p*X) by ring]
    omega
  obtain ⟨a,ha,hsa⟩ := h z (by unfold z; omega) (by unfold z; have := Nat.mod_lt (x-18) hp; omega)
  obtain ⟨b,hb,hsb⟩ := h y hy hy'
  have hd : Disjoint a (b.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro t ht htb
    obtain ⟨v,_,rfl⟩ := mem_image.mp htb
    exact hfree ((dvd_mul_right p v).trans (ha _ ht))
  refine ⟨a ∪ b.image (p*·), ?_, ?_⟩
  · intro t ht
    rcases mem_union.mp ht with h1 | h2
    · exact (ha t h1).trans (dvd_mul_left _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    exact Nat.mul_dvd_mul_left p (hb v hv)
  · rw [sum_union hd, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh),
        ← mul_sum, hsa, hsb, he]

-- Removing the largest prime first gives the growth bound at each step.
private lemma dense_all (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 20 ≤ p)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 39000000000000000) :
    Dense (∏ r ∈ S, r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let p := S.max' hs
      have hp : p ∈ S := S.max'_mem hs
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hp
      let X := ∏ r ∈ T, r
      have he : p*X = ∏ r ∈ S, r := mul_prod_erase S (fun r => r) hp
      have hh : Dense X := by
        refine ih T (erase_ssubset hp) (by omega) (fun r hr => hS r (hT hr)) ?_
        intro r hr
        rw [show 7-T.card = 7-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (S.le_max' r (hT hr))
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : 20^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (hS r (hT hr)).2)
      have hstep : p ≤ 250*X := by
        by_contra! h
        have hn : 20^T.card * (250*20^T.card)^(7-T.card) ≤ 39000000000000000 := by
          have hhi := hlim p hp
          rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have ht : ∀ i : Fin 7, 39000000000000000 < 20^i.val * (250*20^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ 25725*X := by
        intro h
        rcases hpr.dvd_mul.mp h with hb | hx
        · rw [show 25725 = 3 * 5^2 * 7^3 by decide] at hb
          have hlp := (hS p hp).2
          rcases hpr.dvd_mul.mp hb with h35 | h7
          · rcases hpr.dvd_mul.mp h35 with h3 | h5
            · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
            · have := Nat.le_of_dvd (by decide : 0 < 5) (hpr.dvd_of_dvd_pow h5); omega
          · have := Nat.le_of_dvd (by decide : 0 < 7) (hpr.dvd_of_dvd_pow h7); omega
        · have hx' : p ∈ X.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,hx,(lt_of_lt_of_le (by positivity) hl).ne'⟩
          have hf : X.primeFactors = T := Nat.primeFactors_prod (fun r hr => (hS r (hT hr)).1)
          rw [hf] at hx'
          exact notMem_erase _ _ hx'
      rw [← he]
      exact grow hpr.pos (lt_of_lt_of_le (by positivity) hl) hh hfree hstep
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
      simpa [Dense] using seed_rep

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

-- Multiplication of the seven pointwise estimates compares Y / X to (1 + 1/R)^7.
private lemma lower_bound (T : Finset ℕ) (hc : T.card = 7)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^7) :
    (R+1)^7 * (∏ p ∈ T, p) ≤ R^7 * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^7 * X^R ≤ (R^R)^7 * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^7 * X)^(R+1) ≤ (R^7 * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^7 * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm 7]
        ring
      _ ≤ ((R^R)^7 * Y^(R+1)) * R^7 := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^7), ← pow_mul, ← pow_mul, Nat.mul_comm 7]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))


set_option maxHeartbeats 1000000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hdef h3 hcard h9 h5 h7 _ hv5 hv7
  have hn0 := ho.pos
  have hpow : 5^2 ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mpr hv5.ge
  have hpow7 : 7^3 ∣ n := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hn0.ne').mpr hv7.ge
  have hb : 25725 ∣ n :=
    (show Nat.Coprime (3 * 5^2) (7^3) by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 3 (5^2) by decide).mul_dvd_of_dvd_of_dvd h3 hpow) hpow7
  let A : Finset ℕ := {3,5,7}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hS : S.card = 7 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 3 by decide]
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hcop (p : ℕ) (hp : p ∈ S) : Nat.Coprime 25725 p := by
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    change Nat.Coprime (3 * 5^2 * 7^3) p
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hp').mpr (Ne.symm hne.2.1)).pow_left 2))
      (((Nat.coprime_primes (by decide : Nat.Prime 7) hp').mpr (Ne.symm hne.2.2)).pow_left 3)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hx : 0 < X := Nat.pos_of_dvd_of_pos hdiv hn0
  have hcopX : Nat.Coprime 25725 X := Nat.Coprime.prod_right hcop
  have hbig : 25725 * X ∣ n := hcopX.mul_dvd_of_dvd_of_dvd hb hdiv
  have hdvd : 3675 * X ∣ n :=
    dvd_trans (Nat.mul_dvd_mul (by decide : 3675 ∣ 25725) (dvd_refl X)) hbig
  have hlt : 3675 * X < n := by
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 3675 < 25725) hx) (Nat.le_of_dvd hn0 hbig)
  have hsmall := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hsmall
  have hs : sigma 1 (3675 * X) < 2 * (3675 * X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsmall _
  have hsig : sigma 1 3675 = 7068 := by
    have h3s : sigma 1 3 = 4 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
    have h7s : sigma 1 (7^2) = 57 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; decide
    rw [show 3675 = 3 * 5^2 * 7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 * 5^2) (7^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5^2)),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hprime]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hprime p hp)
  have hratio : 7068 * Y < 7350 * X := by
    have hc : Nat.Coprime 3675 X := Nat.Coprime.of_dvd_left (by decide : 3675 ∣ 25725) hcopX
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig, hsX] at hs
    clear * - hs
    omega
  have hbound : 178^7 < X := by
    by_contra! h
    have hprod : 179^7 * X ≤ 178^7 * Y :=
      lower_bound S hS (fun p hp => (hprime p hp).pos) 178 (by decide) h
    clear * - hx hprod hratio
    omega
  have hprime20 (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 20 ≤ p := by
    refine ⟨hprime p hp, ?_⟩
    let Z := ∏ r ∈ S.erase p, r
    have hx' : p * Z = X := mul_prod_erase S (fun r => r) hp
    have hy' : (p+1) * Z ≤ Y := by
      rw [show Y = (p+1) * ∏ r ∈ S.erase p, (r+1) from
        (mul_prod_erase S (fun r => r+1) hp).symm]
      exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have hh : 7068 * (p+1) < 7350 * p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=Z)
      rw [mul_assoc, mul_assoc, hx']
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy') hratio
    clear * - hh
    omega
  obtain ⟨k,hk⟩ := hbig
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hk7 : k < 7 := by
    by_contra! h
    have hle : 25725 * 178^7 * 7 ≤ n := by
      rw [hk]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbound.le) h
    exact (not_lt_of_ge ((show 10^21 ≤ 25725 * 178^7 * 7 by decide).trans hle)) hn
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have h2k : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (dvd_trans h hkn)
  have h3k : ¬ 3 ∣ k := by
    intro h
    apply h9
    rw [hk]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 25725) X) h
  have h5k : ¬ 5 ∣ k := by
    intro h
    have hd : 5^3 ∣ n := by
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 5^2 ∣ 25725) X) h
    have := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mp hd
    clear * - this hv5
    omega
  have hone : k = 1 := by
    have hcheck : ∀ i : Fin 7, 0 < i.val → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val →
        ¬ 5 ∣ i.val → i.val = 1 := by decide
    exact hcheck ⟨k,hk7⟩ hk0 h2k h3k h5k
  rw [hone, mul_one] at hk
  have hsig' : sigma 1 25725 = 49600 := by
    have h3s : sigma 1 3 = 4 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
    have h7s : sigma 1 (7^3) = 400 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; decide
    rw [show 25725 = 3 * 5^2 * 7^3 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 * 5^2) (7^3)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5^2)),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hu : X ≤ 39000000000000000 := by clear * - hk hn; omega
  have hd : Dense X := dense_all S hS.le hprime20 (by
    intro p _
    rw [hS, Nat.sub_self, pow_zero, mul_one]
    exact hu)
  let e := sigma 1 n - 2*n
  have hpos : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have he : 50 ≤ e ∧ e ≤ 129 * X := by
    unfold e
    rw [hk, isMultiplicative_sigma.map_mul_of_coprime hcopX, hsig', hsX] at hpos ⊢
    clear * - hratio hpos
    omega
  have hr : Rep n e := by
    rw [hk]
    exact hd e (by omega) (by omega)
  obtain ⟨t,ht,hst⟩ := hr
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d htd
  have hle : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  exact Nat.mem_properDivisors.mpr ⟨ht d htd, by clear * - hx hk he hle; omega⟩

end OMA.E470FiveSquareSevenCube

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := OMA.E470FiveSquareSevenCube.solve_all
