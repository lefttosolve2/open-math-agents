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

/-
Use all seven distinct primes outside {3,5,7}. Their squarefree product X
satisfies X > 142^7 by a Bernoulli bound on the divisor sum of 13125 X.
The quotient n / (65625 X) is then either 1 or 5. In both cases the excess
is small compared to X and has restricted residues modulo 6.
We realize the excess as a sum of divisors of 13125 X by growing a dense
interval whenever a new prime is attached.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470Seven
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
  [1,3,5,7,15,21,25,35,75,105,125,175,375,525,625,875,1875,2625,4375]

private lemma seed_rep (x : ℕ) (h : 18 ≤ x) (hx : x ≤ 5000) : Rep 13125 x := by
  have hh : checkBitsRange (subsetMask seed) 18 5000 = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show seed.Nodup by decide) (testBit_of_checkBitsRange hh h hx)
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ seed, d ∣ 13125) d (List.mem_toFinset.mp (ht hd)),hs⟩

private lemma small_rep (x : ℕ) (hx : x < 18) (he : x % 2 = 0) (hr : x % 3 ≠ 2) :
    Rep 13125 x := by
  let D := [1,3,5,7,15]
  have hh : ∀ i : Fin 18, i.val % 2 = 0 → i.val % 3 ≠ 2 →
      (subsetMask D).testBit i.val = true := by unfold D; decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show D.Nodup by unfold D; decide)
    (hh ⟨x,hx⟩ he hr)
  exact ⟨t,fun d hd => (by unfold D; decide : ∀ d ∈ D, d ∣ 13125) d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (X : ℕ) := ∀ x : ℕ, 18 ≤ x → x ≤ 5000*X → Rep (13125*X) x

private lemma grow {p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense X)
    (hfree : ¬ p ∣ 13125*X) (hstep : p ≤ 250*X) : Dense (p*X) := by
  intro x hmin hmax
  have hm : 13125 * (p*X) = p*(13125*X) := by ring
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

private lemma dense_all (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 20 ≤ p)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 16000000000000000) :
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
        have hn : 20^T.card * (250*20^T.card)^(7-T.card) ≤ 16000000000000000 := by
          have hhi := hlim p hp
          rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have ht : ∀ i : Fin 7, 16000000000000000 < 20^i.val * (250*20^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ 13125*X := by
        intro h
        rcases hpr.dvd_mul.mp h with hb | hx
        · rw [show 13125 = 3 * 5^4 * 7 by decide] at hb
          have hlp := (hS p hp).2
          rcases hpr.dvd_mul.mp hb with h35 | h7
          · rcases hpr.dvd_mul.mp h35 with h3 | h5
            · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
            · have := Nat.le_of_dvd (by decide : 0 < 5) (hpr.dvd_of_dvd_pow h5); omega
          · have := Nat.le_of_dvd (by decide : 0 < 7) h7; omega
        · have hx' : p ∈ X.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,hx,(lt_of_lt_of_le (by positivity) hl).ne'⟩
          have hf : X.primeFactors = T := Nat.primeFactors_prod (fun r hr => (hS r (hT hr)).1)
          rw [hf] at hx'
          exact notMem_erase _ _ hx'
      rw [← he]
      exact grow hpr.pos (lt_of_lt_of_le (by positivity) hl) hh hfree hstep
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
      simpa [Dense] using seed_rep

private lemma residue (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 20 ≤ p) :
    (∏ p ∈ S, (p+1)) % 3 = 0 ∨ (∏ p ∈ S, (p+1)) % 3 = 2^S.card % 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpr := (hS p (mem_insert_self _ _)).1
    have hg := (hS p (mem_insert_self _ _)).2
    have hne : ¬ 3 ∣ p := fun h => (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
    rw [prod_insert hp,card_insert_of_notMem hp,pow_succ',Nat.mul_mod,Nat.mul_mod 2]
    rcases ih (fun r hr => hS r (mem_insert_of_mem hr)) with h | h
    · simp [h]
    · rcases show (p+1)%3 = 0 ∨ (p+1)%3 = 2 by omega with hh | hh
      · simp [hh]
      · right; rw [hh,h]

private lemma case_sigma (a : ℕ) :
    sigma 1 (3*5^a*7) = 4 * (∑ i ∈ range (a+1), 5^i) * 8 := by
  have h3s : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  have h7s : sigma 1 7 = 8 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) (by decide : Nat.Prime 7)
  have hc : Nat.Coprime (3*5^a) 7 :=
    Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 5 7).pow_left _)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right a),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]

set_option maxHeartbeats 500000 in
lemma solve_case (S : Finset ℕ) (hc : S.card = 7) (hS : ∀ p ∈ S, p.Prime ∧ 20 ≤ p)
    (hratio : 24992 * (∏ p ∈ S, (p+1)) < 26250 * (∏ p ∈ S, p))
    (B : ℕ) (hB : B = 65625 ∨ B = 328125)
    (hn : B * (∏ p ∈ S, p) < 10^21) (ha : (B * ∏ p ∈ S, p).Abundant) :
    (B * ∏ p ∈ S, p).Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  change 24992 * Y < 26250 * X at hratio
  change B * X < 10^21 at hn
  change (B * X).Abundant at ha
  have hX : 0 < X := prod_pos (fun p hp => (hS p hp).1.pos)
  have hu : X ≤ 16000000000000000 := by rcases hB with rfl | rfl <;> omega
  have hd : Dense X := dense_all S hc.le hS (by
    intro p _
    rw [hc, Nat.sub_self, pow_zero, mul_one]
    exact hu)
  have hy : Y % 3 = 0 ∨ Y % 3 = 2 := by
    have h := residue S hS
    rw [hc] at h
    exact h
  have hcop : B.Coprime X := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpr,hge⟩ := hS p hp
    have h (a : ℕ) : Nat.Coprime (3*5^a*7) p := by
      exact Nat.Coprime.mul_left
        (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hpr).mpr (by omega))
          (((Nat.coprime_primes (by decide : Nat.Prime 5) hpr).mpr (by omega)).pow_left a))
        ((Nat.coprime_primes (by decide : Nat.Prime 7) hpr).mpr (by omega))
    rcases hB with rfl | rfl
    · exact h 5
    · exact h 6
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S (fun p hp => (hS p hp).1)]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hS p hp).1
  let e := sigma 1 (B*X) - 2*(B*X)
  have he : e ≤ 5000 * X ∧ e % 2 = 0 ∧ e % 3 ≠ 2 := by
    have hab : 2*(B*X) < sigma 1 (B*X) := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    unfold e
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsX] at hab ⊢
    clear * - hB hy hratio hab
    rcases hB with rfl | rfl
    · have hσ : sigma 1 65625 = 124992 := by
        rw [show 65625 = 3*5^5*7 by decide,case_sigma]; decide
      rw [hσ] at hab ⊢
      omega
    · have hσ : sigma 1 328125 = 624992 := by
        rw [show 328125 = 3*5^6*7 by decide,case_sigma]; decide
      rw [hσ] at hab ⊢
      omega
  have hr : Rep (13125*X) e := by
    by_cases h : 18 ≤ e
    · exact hd e h he.1
    obtain ⟨t,ht,hs⟩ := small_rep e (by omega) he.2.1 he.2.2
    exact ⟨t,fun d ht' => (ht d ht').trans (dvd_mul_right _ _),hs⟩
  obtain ⟨t,ht,hs⟩ := hr
  apply pseudoperfect_of_excess_subset ha _ hs
  intro d htd
  have hd' := ht d htd
  have hle := Nat.le_of_dvd (Nat.mul_pos (by decide) hX) hd'
  have hdiv : 13125 ∣ B := by rcases hB with rfl | rfl <;> decide
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans (Nat.mul_dvd_mul hdiv (dvd_refl X)),
    hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hX)⟩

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


set_option maxHeartbeats 650000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro n hn ho ha hdef h3 hcard h9 h5 h7 h11 hv5 hv7
  have hn0 := ho.pos
  have hpow : 5^5 ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mpr hv5.1
  have hb : 65625 ∣ n :=
    (show Nat.Coprime (3 * 5^5) 7 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 3 (5^5) by decide).mul_dvd_of_dvd_of_dvd h3 hpow) h7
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
  have hcop (p : ℕ) (hp : p ∈ S) : Nat.Coprime 65625 p := by
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    change Nat.Coprime (3 * 5^5 * 7) p
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hp').mpr (Ne.symm hne.2.1)).pow_left 5))
      ((Nat.coprime_primes (by decide : Nat.Prime 7) hp').mpr (Ne.symm hne.2.2))
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hx : 0 < X := Nat.pos_of_dvd_of_pos hdiv hn0
  have hcopX : Nat.Coprime 65625 X := Nat.Coprime.prod_right hcop
  have hbig : 65625 * X ∣ n := hcopX.mul_dvd_of_dvd_of_dvd hb hdiv
  have hdvd : 13125 * X ∣ n :=
    dvd_trans (Nat.mul_dvd_mul (by decide : 13125 ∣ 65625) (dvd_refl X)) hbig
  have hlt : 13125 * X < n := by
    have := Nat.le_of_dvd hn0 hbig
    omega
  have hsmall := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hsmall
  have hs : sigma 1 (13125 * X) < 2 * (13125 * X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig : sigma 1 13125 = 24992 := by
    have h3s : sigma 1 3 = 4 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
    have h7s : sigma 1 7 = 8 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) (by decide : Nat.Prime 7)
    rw [show 13125 = 3 * 5^4 * 7 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 * 5^4) 7),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5^4)),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hprime]
    apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hprime p hp)
  have hratio : 24992 * Y < 26250 * X := by
    have hc : Nat.Coprime 13125 X := Nat.Coprime.of_dvd_left (by decide : 13125 ∣ 65625) hcopX
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig, hsX] at hs
    omega
  have hbound : 142^7 < X := by
    by_contra! h
    have hprod : 143^7 * X ≤ 142^7 * Y :=
      lower_bound S hS (fun p hp => (hprime p hp).pos) 142 (by decide) h
    omega
  have hprime20 (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 20 ≤ p := by
    refine ⟨hprime p hp, ?_⟩
    let Z := ∏ r ∈ S.erase p, r
    have hx' : p * Z = X := mul_prod_erase S (fun r => r) hp
    have hy' : (p+1) * Z ≤ Y := by
      rw [show Y = (p+1) * ∏ r ∈ S.erase p, (r+1) from
        (mul_prod_erase S (fun r => r+1) hp).symm]
      exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
    have hh : 24992 * (p+1) < 26250 * p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=Z)
      rw [mul_assoc, mul_assoc, hx']
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy') hratio
    omega
  obtain ⟨k,hk⟩ := hbig
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hk14 : k < 14 := by
    by_contra! h
    have hle : 65625 * 142^7 * 14 ≤ n := by
      rw [hk]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbound.le) h
    exact (not_lt_of_ge ((show 10^21 ≤ 65625 * 142^7 * 14 by decide).trans hle)) hn
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have h2k : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (dvd_trans h hkn)
  have h3k : ¬ 3 ∣ k := by
    intro h
    apply h9
    rw [hk]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 65625) X) h
  have h7k : ¬ 7 ∣ k := by
    intro h
    have hd : 7^2 ∣ n := by
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 7 ∣ 65625) X) h
    have := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hn0.ne').mp hd
    omega
  have h11k : ¬ 11 ∣ k := fun h => h11 (dvd_trans h hkn)
  have h13k : ¬ 13 ∣ k := by
    intro h
    have hp : 13 ∈ S := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨by decide, dvd_trans h hkn, hn0.ne'⟩, by decide⟩
    exact (by decide : ¬ 20 ≤ (13:ℕ)) (hprime20 13 hp).2
  have hcases : k = 1 ∨ k = 5 := by
    have hcheck : ∀ i : Fin 14, 0 < i.val → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val →
        ¬ 7 ∣ i.val → ¬ 11 ∣ i.val → ¬ 13 ∣ i.val → i.val = 1 ∨ i.val = 5 := by decide
    exact hcheck ⟨k,hk14⟩ hk0 h2k h3k h7k h11k h13k
  rcases hcases with rfl | rfl
  · rw [mul_one] at hk
    rw [hk] at hn ha hdef ⊢
    exact solve_case S hS hprime20 hratio 65625 (Or.inl rfl) hn ha
  · have he : n = 328125 * X := hk.trans (by ring)
    rw [he] at hn ha hdef ⊢
    exact solve_case S hS hprime20 hratio 328125 (Or.inr rfl) hn ha

end OMA.E470Seven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := OMA.E470Seven.solve_all
