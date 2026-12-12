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
Let B = 3·5^a·7^b with a = 3 or 4 and b = 1 or 2. Write n = B X k,
where X is the squarefree product of the seven other primes.
Deficiency of 525 X gives p ≥ 18 for every p dividing X. When k > 1,
deficiency of B X improves the product bound to X > 138^7, hence k
is a single repeated prime. A weighted Bernoulli estimate, counting
that prime twice in the size bound, even forces B = 2625 in this case.

In all cases the excess is at most 2300 X, and small excesses avoid
the missing subset sums of the divisors of 2625. An induction adjoining
the primes of X realizes the entire interval [18,2300 X].

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470BoundedPowers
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
  [1,3,5,7,15,21,25,35,75,105,125,175,375,525,875]

private lemma seed_rep (x : ℕ) (h : 18 ≤ x) (hx : x ≤ 2300) : Rep 2625 x := by
  have hh : checkBitsRange (subsetMask seed) 18 2300 = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show seed.Nodup by decide) (testBit_of_checkBitsRange hh h hx)
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ seed, d ∣ 2625) d (List.mem_toFinset.mp (ht hd)),hs⟩

private lemma small_rep (x : ℕ) (hx : x < 18) (he : x ≠ 2) (hr : x ≠ 14) (ht : x ≠ 17) :
    Rep 2625 x := by
  let D := [1,3,5,7,15]
  have hh : ∀ i : Fin 18, i.val ≠ 2 → i.val ≠ 14 → i.val ≠ 17 →
      (subsetMask D).testBit i.val = true := by unfold D; decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show D.Nodup by unfold D; decide)
    (hh ⟨x,hx⟩ he hr ht)
  exact ⟨t,fun d hd => (by unfold D; decide : ∀ d ∈ D, d ∣ 2625) d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (X : ℕ) := ∀ x : ℕ, 18 ≤ x → x ≤ 2300*X → Rep (2625*X) x

-- Adjust the quotient at the two gaps 14 and 17 in the seed interval.
private lemma grow {p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense X)
    (hfree : ¬ p ∣ 2625*X) (hstep : p ≤ 340*X) : Dense (p*X) := by
  intro x hmin hmax
  have hm : 2625 * (p*X) = p*(2625*X) := by ring
  rw [hm]
  by_cases hsmall : x ≤ 2300*X
  · obtain ⟨t,ht,hs⟩ := h x hmin hsmall
    exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_left _ _), hs⟩
  let q := (x-18)/p
  let r := (x-18)%p+18
  have he : r + p*q = x := by
    unfold r q
    have := Nat.mod_add_div (x-18) p
    omega
  have hr : 18 ≤ r ∧ r < p+18 := by unfold r; have := Nat.mod_lt (x-18) hp; omega
  have hq : 6 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ 2300*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p * (2300*X) = 2300*(p*X) by ring]
    omega
  have split : ∃ y z : ℕ, 6 ≤ y ∧ y ≤ 2300*X ∧ y ≠ 14 ∧ y ≠ 17 ∧
      18 ≤ z ∧ z ≤ 2300*X ∧ z + p*y = x := by
    by_cases hh : q = 14 ∨ q = 17
    · refine ⟨q-1,r+p,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals try omega
      rw [Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
      omega
    exact ⟨q,r,by omega,by omega,by omega,by omega,by omega,by omega,he⟩
  obtain ⟨y,z,hy,hy',h14,h17,hz,hz',heq⟩ := split
  obtain ⟨a,ha,hsa⟩ := h z hz hz'
  have rep : Rep (2625*X) y := by
    by_cases h18 : 18 ≤ y
    · exact h y h18 hy'
    obtain ⟨t,ht,hs⟩ := small_rep y (by omega) (by omega) h14 h17
    exact ⟨t,fun d ht' => (ht d ht').trans (dvd_mul_right _ _),hs⟩
  obtain ⟨b,hb,hsb⟩ := rep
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
        ← mul_sum, hsa, hsb, heq]

-- Remove the largest prime first. The size cap controls every induction step.
private lemma dense_all (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 18 ≤ p)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 381000000000000000) :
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
      have hl : 18^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (hS r (hT hr)).2)
      have hstep : p ≤ 340*X := by
        by_contra! h
        have hn : 18^T.card * (340*18^T.card)^(7-T.card) ≤ 381000000000000000 := by
          have hhi := hlim p hp
          rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have ht : ∀ i : Fin 7, 381000000000000000 < 18^i.val * (340*18^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ 2625*X := by
        intro h
        rcases hpr.dvd_mul.mp h with hb | hx
        · rw [show 2625 = 3 * 5^3 * 7 by decide] at hb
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

private lemma residue (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 18 ≤ p) :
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


-- At a repeated prime, square the pointwise estimate with exponent 80.
set_option maxHeartbeats 700000 in
private lemma weighted (T : Finset ℕ) (hc : T.card = 6)
    (hp : ∀ p ∈ T, 0 < p) (p : ℕ) (hp0 : 0 < p)
    (hX : p^2 * (∏ r ∈ T, r) ≤ 79^2 * 159^6) :
    (80*160^6) * (p * ∏ r ∈ T, r) ≤ (79*159^6) * ((p+1) * ∏ r ∈ T, (r+1)) := by
  let Z := ∏ r ∈ T, r
  let W := ∏ r ∈ T, (r+1)
  have hb : (160^160)^6 * Z^159 ≤ (159^159)^6 * W^160 := by
    have h := prod_le_prod (s:=T) (f:=fun r => (159+1)^(159+1) * r^159)
      (g:=fun r => 159^159 * (r+1)^(159+1)) (fun _ _ => Nat.zero_le _)
      (fun r h => pointwise_bound 159 r (by decide) (hp r h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc, show 159+1=160 by decide] at h
    exact h
  have hd : 80^160 * p^158 ≤ 79^158 * (p+1)^160 := by
    have h := Nat.pow_le_pow_left (pointwise_bound 79 p (by decide) hp0) 2
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    simpa only [show 79+1=80 by decide, show 79*2=158 by decide, show 80*2=160 by decide] using h
  have hh (x y : ℕ) :
      (80*160^6 * (x*y))^160 = (80^160 * x^158) * ((160^160)^6 * y^159) * (x^2*y) := by
    ring
  have hu (x y : ℕ) :
      (79*159^6 * (x*y))^160 = (79^158 * x^160) * ((159^159)^6 * y^160) * (79^2*159^6) := by
    ring
  have hn : (80*160^6 * (p*Z))^160 ≤ (79*159^6 * ((p+1)*W))^160 := by
    rw [hh,hu]
    exact Nat.mul_le_mul (Nat.mul_le_mul hd hb) hX
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by decide)))

private lemma sigma_square (a : ℕ) :
    sigma 1 (3*5^a*7^2) = 4 * (∑ i ∈ range (a+1), 5^i) * 57 := by
  have h3s : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  have h7s : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]; decide
  have hc : Nat.Coprime (3*5^a) (7^2) :=
    (Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 5 7).pow_left _)).pow_right _
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right a),
      h3s, h7s, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]

private def Bases (B : ℕ) : Prop := B = 2625 ∨ B = 13125 ∨ B = 18375 ∨ B = 91875

private lemma sig525 : sigma 1 525 = 992 := by
  rw [show 525 = 3*5^2*7 by decide, case_sigma]; decide
private lemma sig2625 : sigma 1 2625 = 4992 := by
  rw [show 2625 = 3*5^3*7 by decide, case_sigma]; decide
private lemma sig13125 : sigma 1 13125 = 24992 := by
  rw [show 13125 = 3*5^4*7 by decide, case_sigma]; decide
private lemma sig18375 : sigma 1 18375 = 35568 := by
  rw [show 18375 = 3*5^3*7^2 by decide, sigma_square]; decide
private lemma sig91875 : sigma 1 91875 = 178068 := by
  rw [show 91875 = 3*5^4*7^2 by decide, sigma_square]; decide

private lemma ordinary (B X Y : ℕ) (hB : Bases B) (hcop : B.Coprime X)
    (hy : Y % 3 = 0 ∨ Y % 3 = 2) (hsX : sigma 1 X = Y)
    (hr : 992 * Y < 1050 * X)
    (hr' : B = 91875 → 35568 * Y < 36750 * X) :
    let e := sigma 1 (B*X) - 2*(B*X)
    e ≤ 2300 * X ∧ e % 2 = 0 ∧ e % 3 ≠ 2 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsX]
  rcases hB with rfl | rfl | rfl | rfl
  · rw [sig2625]; omega
  · rw [sig13125]; omega
  · rw [sig18375]; omega
  · specialize hr' rfl
    rw [sig91875]; omega

private lemma prime_ratio (S : Finset ℕ) (p : ℕ) (hp : p ∈ S)
    (a b : ℕ) (h : a * (∏ r ∈ S, (r+1)) < b * (∏ r ∈ S, r)) : a * (p+1) < b * p := by
  let Z := ∏ r ∈ S.erase p, r
  have hx : p * Z = ∏ r ∈ S, r := mul_prod_erase S (fun r => r) hp
  have hy : (p+1) * Z ≤ ∏ r ∈ S, (r+1) := by
    rw [← mul_prod_erase S (fun r => r+1) hp]
    exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _))
  apply Nat.lt_of_mul_lt_mul_right (a:=Z)
  rw [mul_assoc, mul_assoc, hx]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy) h

private lemma repeated_base (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ r ∈ S, r.Prime) (B k : ℕ) (hB : Bases B) (hkm : k ∈ S)
    (hn : B * (∏ r ∈ S, r) * k < 10^21)
    (hr : sigma 1 B * (∏ r ∈ S, (r+1)) < 2 * (B * ∏ r ∈ S, r)) : B = 2625 := by
  by_contra hne
  let T := S.erase k
  let X := ∏ r ∈ S, r
  let Y := ∏ r ∈ S, (r+1)
  have hcard : T.card = 6 := by
    have h : T.card+1 = 7 := (card_erase_add_one hkm).trans hc
    omega
  have hbig : 13125 ≤ B := by unfold Bases at hB; omega
  have hx : k * (∏ r ∈ T, r) = X := mul_prod_erase S (fun r => r) hkm
  have hy : (k+1) * (∏ r ∈ T, (r+1)) = Y := mul_prod_erase S (fun r => r+1) hkm
  have hcap : k^2 * (∏ r ∈ T, r) ≤ 79^2 * 159^6 := by
    rw [sq, mul_assoc, hx, mul_comm]
    have hh : 13125 * (X*k) < 10^21 := by
      rw [← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.mul_le_mul_right X hbig)) hn
    clear * - hh
    omega
  have hh := weighted T hcard (fun r hm => (hp r (mem_of_mem_erase hm)).pos) k
    (hp k hkm).pos hcap
  rw [hx, hy] at hh
  change sigma 1 B * Y < 2 * (B * X) at hr
  clear * - hB hne hr hh
  rcases hB with rfl | rfl | rfl | rfl
  · contradiction
  · rw [sig13125] at hr; omega
  · rw [sig18375] at hr; omega
  · rw [sig91875] at hr; omega

-- For X = k Z, multiplicativity gives σ(2625 X k) = k σ(2625 X) + σ(2625 Z).
private lemma repeat_excess (S : Finset ℕ) (hp : ∀ r ∈ S, r.Prime)
    (k : ℕ) (hkm : k ∈ S) (hk : 20 ≤ k)
    (hcop : Nat.Coprime 2625 (∏ r ∈ S, r))
    (hr : sigma 1 (2625 * ∏ r ∈ S, r) < 2 * (2625 * ∏ r ∈ S, r)) :
    let X := ∏ r ∈ S, r
    let n := 2625 * X * k
    let e := sigma 1 n - 2*n
    e ≤ 2300 * X ∧ e % 2 = 0 ∧ e % 3 ≠ 2 := by
  let X := ∏ r ∈ S, r
  let T := S.erase k
  let Z := ∏ r ∈ T, r
  have hp' := hp k hkm
  have hx : k * Z = X := mul_prod_erase S (fun r => r) hkm
  have hc : Nat.Coprime 2625 Z := Nat.Coprime.of_dvd_right
    (show Z ∣ X by rw [← hx]; exact dvd_mul_left _ _) hcop
  have hkc : Nat.Coprime k (2625 * Z) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.Coprime.of_dvd_right
        (show k ∣ X by rw [← hx]; exact dvd_mul_right _ _) hcop).symm
    · apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp' (hp q (mem_of_mem_erase hq))).mpr
        (Ne.symm (mem_erase.mp hq).1)
  have hks : sigma 1 k = k + 1 := by
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) hp'
  have hks2 : sigma 1 (k^2) = k^2 + k + 1 := by
    rw [sigma_one_apply_prime_pow hp']
    simp [sum_range_succ]
    ring
  have hz : sigma 1 (2625 * Z) < 2 * (2625 * Z) := by
    change sigma 1 (2625 * X) < 2 * (2625 * X) at hr
    rw [show 2625 * X = k * (2625 * Z) by rw [← hx]; ring,
      isMultiplicative_sigma.map_mul_of_coprime hkc, hks] at hr
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [show k * (2 * (2625 * Z)) = 2 * (k * (2625 * Z)) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hr
  have hdecomp : sigma 1 (2625 * X * k) =
      k * sigma 1 (2625 * X) + sigma 1 (2625 * Z) := by
    rw [show 2625 * X * k = k^2 * (2625 * Z) by rw [← hx]; ring,
      show 2625 * X = k * (2625 * Z) by rw [← hx]; ring,
      isMultiplicative_sigma.map_mul_of_coprime (hkc.pow_left 2),
      isMultiplicative_sigma.map_mul_of_coprime hkc, hks, hks2]
    ring
  have hl : 20 * Z ≤ X := hx ▸ Nat.mul_le_mul_right Z hk
  have hi : k * sigma 1 (2625 * X) ≤ 2 * (2625 * X * k) := by
    rw [show 2 * (2625 * X * k) = k * (2 * (2625 * X)) by ring]
    exact Nat.mul_le_mul_left _ hr.le
  have hd : sigma 1 (2625 * X * k) = 4992 * (k * sigma 1 X + sigma 1 Z) := by
    rw [hdecomp,isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hc,sig2625]
    ring
  change sigma 1 (2625*X*k) - 2*(2625*X*k) ≤ 2300 * X ∧ _
  have hmod : (sigma 1 (2625 * X * k) - 2*(2625 * X * k)) % 2 = 0 ∧
      (sigma 1 (2625 * X * k) - 2*(2625 * X * k)) % 3 ≠ 2 := by
    rw [hd, mul_assoc (2625:ℕ)]
    clear * - hk
    omega
  refine ⟨?_,hmod⟩
  clear * - hdecomp hz hi hl
  omega

private lemma repeated (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ r ∈ S, r.Prime) (B k : ℕ) (hB : Bases B) (hk : 1 < k)
    (hmem : ∀ r : ℕ, r.Prime → r ∣ k → r ∈ S)
    (hcop : B.Coprime (∏ r ∈ S, r))
    (hsX : sigma 1 (∏ r ∈ S, r) = ∏ r ∈ S, (r+1))
    (hn : B * (∏ r ∈ S, r) * k < 10^21)
    (hr : sigma 1 (B * ∏ r ∈ S, r) < 2 * (B * ∏ r ∈ S, r)) :
    let X := ∏ r ∈ S, r
    let e := sigma 1 (B*X*k) - 2*(B*X*k)
    e ≤ 2300 * X ∧ e % 2 = 0 ∧ e % 3 ≠ 2 := by
  let X := ∏ r ∈ S, r
  let Y := ∏ r ∈ S, (r+1)
  have hr' := hr
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsX] at hr'
  change sigma 1 B * Y < 2 * (B * X) at hr'
  have hratio : 4992 * Y < 5250 * X := by
    clear * - hr' hB
    rcases hB with rfl | rfl | rfl | rfl
    · rw [sig2625] at hr'; omega
    · rw [sig13125] at hr'; omega
    · rw [sig18375] at hr'; omega
    · rw [sig91875] at hr'; omega
  have hbound : 138^7 < X := by
    by_contra! h
    have hprod : 139^7 * X ≤ 138^7 * Y :=
      lower_bound S hc (fun p hm => (hp p hm).pos) 138 (by decide) h
    clear * - hprod hratio
    omega
  have hsmall : k < 400 := by
    by_contra! h
    have hb : 2625 ≤ B := by unfold Bases at hB; omega
    have hle := Nat.mul_le_mul (Nat.mul_le_mul hb hbound.le) h
    exact (not_lt_of_ge ((show 10^21 ≤ 2625 * 138^7 * 400 by decide).trans hle)) hn
  have hlarge (p : ℕ) (h : p ∈ S) : 20 ≤ p := by
    have hh := prime_ratio S p h 4992 5250 hratio
    clear * - hh
    omega
  have hpk : k.Prime := by
    by_contra h
    have hm := hlarge k.minFac (hmem _ (Nat.minFac_prime hk.ne') (Nat.minFac_dvd k))
    have hle : 20^2 ≤ k := (Nat.pow_le_pow_left hm _).trans (Nat.minFac_sq_le_self (by omega) h)
    exact (not_lt_of_ge hle) hsmall
  have hkm := hmem k hpk (dvd_refl k)
  have he := repeated_base S hc hp B k hB hkm hn hr'
  subst B
  exact repeat_excess S hp k hkm (hlarge k hkm) hcop hr

set_option maxHeartbeats 800000 in
private lemma finish (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ r ∈ S, r.Prime) (n B k : ℕ) (hB : Bases B)
    (hk : n = B * (∏ p ∈ S, p) * k)
    (hmem : ∀ r : ℕ, r.Prime → r ∣ k → r ∈ S)
    (hcop : B.Coprime (∏ r ∈ S, r))
    (hn : n < 10^21) (hn0 : 0 < n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : n.Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  change n = B * X * k at hk
  have hx : 0 < X := prod_pos (fun r hm => (hp r hm).pos)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hp]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm)
  have hbig : B * X ∣ n := ⟨k,hk⟩
  have hle := Nat.le_of_dvd hn0 hbig
  have hb : 2625 ∣ B := by rcases hB with rfl | rfl | rfl | rfl <;> decide
  have hb' : 2625 ≤ B := Nat.le_of_dvd (by unfold Bases at hB; omega) hb
  have hn' : 2625 * X ≤ n := (Nat.mul_le_mul_right X hb').trans hle
  have hproper (d : ℕ) (hd : d ∣ B) (hlt : d*X < n) :
      sigma 1 (d*X) < 2 * (d*X) := by
    have hsmall := hdef _ (Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul hd (dvd_refl X)).trans hbig,hlt⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsmall _
  have hr : 992 * Y < 1050 * X := by
    have hdiv := dvd_trans (by decide : 525 ∣ 2625) hb
    have h := hproper 525 hdiv ((Nat.mul_lt_mul_of_pos_right (by decide) hx).trans_le hn')
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_left hdiv hcop),
      sig525, hsX, ← mul_assoc] at h
    exact h
  have hprime (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 18 ≤ p := by
    have hh := prime_ratio S p hm 992 1050 hr
    refine ⟨hp p hm, ?_⟩
    clear * - hh
    omega
  let e := sigma 1 n - 2*n
  have he : e ≤ 2300 * X ∧ e % 2 = 0 ∧ e % 3 ≠ 2 := by
    by_cases h : k = 1
    · rw [h,mul_one] at hk
      have hy : Y % 3 = 0 ∨ Y % 3 = 2 := by
        have hr' := residue S hprime
        rw [hc] at hr'
        exact hr'
      have hr' (hB' : B = 91875) : 35568 * Y < 36750 * X := by
        have hdiv : 18375 ∣ B := by rw [hB']; decide
        have hlt : 18375 * X < n := by
          rw [hk,hB']
          exact Nat.mul_lt_mul_of_pos_right (by decide) hx
        have ht := hproper 18375 hdiv hlt
        rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_left hdiv hcop),
          sig18375, hsX, ← mul_assoc] at ht
        exact ht
      unfold e
      rw [hk]
      exact ordinary B X Y hB hcop hy hsX hr hr'
    · have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
      have hk' : 1 < k := by omega
      have hlt : B*X < n := by
        rw [hk]
        exact lt_mul_of_one_lt_right (Nat.pos_of_dvd_of_pos hbig hn0) hk'
      have ht := hproper B (dvd_refl _) hlt
      unfold e
      rw [hk]
      exact repeated S hc hp B k hB hk' hmem hcop hsX (hk ▸ hn) ht
  have hu : X ≤ 381000000000000000 := by clear * - hn' hn; omega
  have hd : Dense X := dense_all S hc.le hprime (by
    intro p _
    rw [hc, Nat.sub_self, pow_zero, mul_one]
    exact hu)
  have hr' : Rep (2625*X) e := by
    by_cases h : 18 ≤ e
    · exact hd e h he.1
    obtain ⟨t,ht,hs⟩ := small_rep e (by omega) (by omega) (by omega) (by omega)
    exact ⟨t,fun d ht' => (ht d ht').trans (dvd_mul_right _ _),hs⟩
  obtain ⟨t,ht,hst⟩ := hr'
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d htd
  have hde : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  exact Nat.mem_properDivisors.mpr ⟨(ht d htd).trans
    ((Nat.mul_dvd_mul hb (dvd_refl X)).trans hbig), by clear * - hx hn' he hde; omega⟩

set_option maxHeartbeats 600000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hdef h3 hcard h9 h5 h7 _ hv5 hv7
  have hn0 := ho.pos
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
  let a := n.factorization 5
  let b := n.factorization 7
  let B := 3*5^a*7^b
  let X := ∏ r ∈ S, r
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have hB : Bases B := by
    have hb := p7.factorization_pos_of_dvd hn0.ne' h7
    have haa : a = 3 ∨ a = 4 := by unfold a; omega
    have hbb : b = 1 ∨ b = 2 := by unfold b; omega
    unfold Bases B
    rcases haa with h | h <;> rcases hbb with g | g <;> rw [h,g] <;> decide
  have hpow5 : 5^a ∣ n := (p5.pow_dvd_iff_le_factorization hn0.ne').mpr le_rfl
  have hpow7 : 7^b ∣ n := (p7.pow_dvd_iff_le_factorization hn0.ne').mpr le_rfl
  have hb : B ∣ n := by
    have hc : Nat.Coprime (3*5^a) (7^b) :=
      (Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 5 7).pow_left _)).pow_right _
    exact hc.mul_dvd_of_dvd_of_dvd
      (((by decide : Nat.Coprime 3 5).pow_right a).mul_dvd_of_dvd_of_dvd h3 hpow5) hpow7
  have hcop : Nat.Coprime B X := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hne := (mem_sdiff.mp hp).2
    simp [A] at hne
    have hp' := hprime p hp
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne.1))
        (((Nat.coprime_primes p5 hp').mpr (Ne.symm hne.2.1)).pow_left a))
      (((Nat.coprime_primes p7 hp').mpr (Ne.symm hne.2.2)).pow_left b)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hb hdiv
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have hmem (p : ℕ) (hp : p.Prime) (hd : p ∣ k) : p ∈ S := by
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd.trans hkn,hn0.ne'⟩,?_⟩
    simp [A]
    refine ⟨?_,?_,?_⟩ <;> rintro rfl
    · apply h9
      rw [hk]
      have h3B : 3 ∣ B := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left h3B X) hd
    · have h5B : 5^a ∣ B := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have h : 5^(a+1) ∣ n := by
        rw [hk,pow_succ]
        exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left h5B X) hd
      exact Nat.not_succ_le_self a ((p5.pow_dvd_iff_le_factorization hn0.ne').mp h)
    · have h7B : 7^b ∣ B := dvd_mul_left _ _
      have h : 7^(b+1) ∣ n := by
        rw [hk,pow_succ]
        exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left h7B X) hd
      exact Nat.not_succ_le_self b ((p7.pow_dvd_iff_le_factorization hn0.ne').mp h)
  exact finish S hS hprime n B k hB hk hmem hcop hn hn0 ha hdef

end OMA.E470BoundedPowers

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.E470BoundedPowers.solve_all
