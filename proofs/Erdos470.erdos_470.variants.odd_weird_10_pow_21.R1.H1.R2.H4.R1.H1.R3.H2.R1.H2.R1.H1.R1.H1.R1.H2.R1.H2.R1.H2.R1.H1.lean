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

/-!
# A small-excess criterion when the valuations at 5 and 7 are 2 and 1

Let X be the squarefree product of the other seven primes. If the
cofactor k in n = 525 X k is composite, the square of its least prime
divisor p is at most k. Applying Bernoulli with weights 3 at p and
1 at the remaining primes contradicts deficiency of 525 X.
If k = 1, parity and reduction modulo 3 exclude both gaps 2 and 14.
If k is prime, these gaps force k = 2 mod 3 and each of the other six
primes to be 1 mod 3. We exclude both product equations by sorting the remaining primes
and applying a bounded Euclidean descent to the last two products.
The final Boolean computations are checked by the Lean kernel.

The weighted estimate and the excess argument extend the ones for
valuations (2,2) and (3,1) in PR #273155.
-/

namespace OMA.E470LastSquare5
open Finset ArithmeticFunction

/-- Dense subset sums of the divisors of the squarefree extension. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S.card = 7 → (∀ p ∈ S, p.Prime ∧ 18 ≤ p) →
    (∃ p ∈ S, p ≤ 210) → (∀ T ⊆ S, T.card = 6 → 25^6 < ∏ p ∈ T, p) →
    (∏ p ∈ S, p) ≤ 2000000000000000000 →
    ∀ x : ℕ, x ≤ 449 * (∏ p ∈ S, p) → x ≠ 2 → x ≠ 14 → x ≠ 17 →
      ∃ t : Finset ℕ, (∀ a ∈ t, a ∣ 525 * (∏ p ∈ S, p)) ∧ ∑ a ∈ t, a = x

/-- Rule out the product equation for excess 2. -/
def H2 : Prop :=
  ∀ (p : ℕ) (T : Finset ℕ), p.Prime → 18 ≤ p → p % 3 = 2 → T.card = 6 →
    (∀ q ∈ T, q.Prime ∧ 18 ≤ q ∧ q % 3 = 1) →
    525 * p^2 * (∏ q ∈ T, q) < 10^21 →
    992 * (p^2+p+1) * (∏ q ∈ T, (q+1)) ≠ 1050 * p^2 * (∏ q ∈ T, q) + 2

/-- Rule out the product equation for excess 14. -/
def H3 : Prop :=
  ∀ (p : ℕ) (T : Finset ℕ), p.Prime → 18 ≤ p → p % 3 = 2 → T.card = 6 →
    (∀ q ∈ T, q.Prime ∧ 18 ≤ q ∧ q % 3 = 1) →
    525 * p^2 * (∏ q ∈ T, q) < 10^21 →
    992 * (p^2+p+1) * (∏ q ∈ T, (q+1)) ≠ 1050 * p^2 * (∏ q ∈ T, q) + 14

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


private lemma sig525 : sigma 1 525 = 992 := by
  rw [show 525 = 3*5^2*7 by decide, case_sigma]; decide
-- At a repeated prime, cube the pointwise estimate with exponent 53.
set_option maxHeartbeats 700000 in
private lemma weighted (T : Finset ℕ) (hc : T.card = 6)
    (hp : ∀ p ∈ T, 0 < p) (p : ℕ) (hp0 : 0 < p)
    (hX : p^3 * (∏ r ∈ T, r) ≤ 52^3 * 158^6) :
    (53*159^6) * (p * ∏ r ∈ T, r) ≤ (52*158^6) * ((p+1) * ∏ r ∈ T, (r+1)) := by
  let Z := ∏ r ∈ T, r
  let W := ∏ r ∈ T, (r+1)
  have hb : (159^159)^6 * Z^158 ≤ (158^158)^6 * W^159 := by
    have h := prod_le_prod (s:=T) (f:=fun r => (158+1)^(158+1) * r^158)
      (g:=fun r => 158^158 * (r+1)^(158+1)) (fun _ _ => Nat.zero_le _)
      (fun r h => pointwise_bound 158 r (by decide) (hp r h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc, show 158+1=159 by decide] at h
    exact h
  have hd : 53^159 * p^156 ≤ 52^156 * (p+1)^159 := by
    have h := Nat.pow_le_pow_left (pointwise_bound 52 p (by decide) hp0) 3
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    simpa only [show 52+1=53 by decide, show 52*3=156 by decide, show 53*3=159 by decide] using h
  have hh (x y : ℕ) :
      (53*159^6 * (x*y))^159 = (53^159 * x^156) * ((159^159)^6 * y^158) * (x^3*y) := by
    ring
  have hu (x y : ℕ) :
      (52*158^6 * (x*y))^159 = (52^156 * x^159) * ((158^158)^6 * y^159) * (52^3*158^6) := by
    ring
  have hn : (53*159^6 * (p*Z))^159 ≤ (52*158^6 * ((p+1)*W))^159 := by
    rw [hh,hu]
    exact Nat.mul_le_mul (Nat.mul_le_mul hd hb) hX
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by decide)))

private lemma no_composite (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ r ∈ S, r.Prime) (k : ℕ) (hkm : k ∈ S)
    (hn : 525 * (∏ r ∈ S, r) * k^2 < 10^21)
    (hr : 992 * (∏ r ∈ S, (r+1)) < 2 * (525 * ∏ r ∈ S, r)) : False := by
  let T := S.erase k
  let X := ∏ r ∈ S, r
  let Y := ∏ r ∈ S, (r+1)
  have hcard : T.card = 6 := by
    have h : T.card+1 = 7 := (card_erase_add_one hkm).trans hc
    omega
  have hx : k * (∏ r ∈ T, r) = X := mul_prod_erase S (fun r => r) hkm
  have hy : (k+1) * (∏ r ∈ T, (r+1)) = Y := mul_prod_erase S (fun r => r+1) hkm
  have hcap : k^3 * (∏ r ∈ T, r) ≤ 52^3 * 158^6 := by
    rw [show k^3 = k^2*k by ring, mul_assoc, hx, mul_comm]
    have hh : 525 * (X*k^2) < 10^21 := by rw [← mul_assoc]; exact hn
    clear * - hh
    omega
  have hh := weighted T hcard (fun r hm => (hp r (mem_of_mem_erase hm)).pos) k
    (hp k hkm).pos hcap
  rw [hx, hy] at hh
  change 992 * Y < 2 * (525 * X) at hr
  clear * - hr hh
  omega

/-- A repeated prime leaves just two possible small even gaps.
They imply very rigid congruences on all the prime factors. -/
private lemma gaps (h2 : H2) (h3 : H3) (p : ℕ) (T : Finset ℕ)
    (hp : p.Prime) (hge : 18 ≤ p) (ht : T.card = 6)
    (hq : ∀ q ∈ T, q.Prime ∧ 18 ≤ q)
    (hn : 525 * p^2 * (∏ q ∈ T, q) < 10^21) (g : ℕ) (hg : g = 2 ∨ g = 14)
    (he : 992 * (p^2+p+1) * (∏ q ∈ T, (q+1)) = 1050 * p^2 * (∏ q ∈ T, q) + g) : False := by
  have hc : ¬ 3 ∣ 992 * (p^2+p+1) * (∏ q ∈ T, (q+1)) := by
    rw [he, mul_assoc (1050:ℕ)]
    omega
  have hp3 : p % 3 = 2 := by
    have hn3 : ¬ 3 ∣ p := fun hd => (show 3 ≠ p by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
    by_contra hh
    have h1 : p % 3 = 1 := by omega
    apply hc
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.add_mod (p^2) p, Nat.pow_mod, h1]
  have hq3 : ∀ q ∈ T, q.Prime ∧ 18 ≤ q ∧ q % 3 = 1 := by
    intro q hm
    obtain ⟨hpr,hlo⟩ := hq q hm
    refine ⟨hpr,hlo,?_⟩
    have hn3 : ¬ 3 ∣ q := fun hd => (show 3 ≠ q by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd)
    by_contra h
    have hd : 3 ∣ q+1 := by omega
    exact hc (dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun r => r+1) hm)) _)
  rcases hg with rfl | rfl
  · exact h2 p T hp hge hp3 ht hq3 hn he
  · exact h3 p T hp hge hp3 ht hq3 hn he

private lemma repeat_excess (h2 : H2) (h3 : H3) (S : Finset ℕ) (hcard : S.card = 7) (hp : ∀ r ∈ S, r.Prime)
    (hprime : ∀ q ∈ S, q.Prime ∧ 18 ≤ q)
    (k : ℕ) (hkm : k ∈ S) (hk : 18 ≤ k)
    (hcop : Nat.Coprime 525 (∏ r ∈ S, r))
    (hr : sigma 1 (525 * ∏ r ∈ S, r) < 2 * (525 * ∏ r ∈ S, r))
    (hn : 525 * (∏ r ∈ S, r) * k < 10^21) :
    let X := ∏ r ∈ S, r
    let n := 525 * X * k
    let e := sigma 1 n - 2*n
    e ≤ 449 * X ∧ e ≠ 2 ∧ e ≠ 14 ∧ e ≠ 17 := by
  let X := ∏ r ∈ S, r
  let T := S.erase k
  let Z := ∏ r ∈ T, r
  have hp' := hp k hkm
  have hx : k * Z = X := mul_prod_erase S (fun r => r) hkm
  have hc : Nat.Coprime 525 Z := Nat.Coprime.of_dvd_right
    (show Z ∣ X by rw [← hx]; exact dvd_mul_left _ _) hcop
  have hkc : Nat.Coprime k (525 * Z) := by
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
  have hz : sigma 1 (525 * Z) < 2 * (525 * Z) := by
    change sigma 1 (525 * X) < 2 * (525 * X) at hr
    rw [show 525 * X = k * (525 * Z) by rw [← hx]; ring,
      isMultiplicative_sigma.map_mul_of_coprime hkc, hks] at hr
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [show k * (2 * (525 * Z)) = 2 * (k * (525 * Z)) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hr
  have hdecomp : sigma 1 (525 * X * k) =
      k * sigma 1 (525 * X) + sigma 1 (525 * Z) := by
    rw [show 525 * X * k = k^2 * (525 * Z) by rw [← hx]; ring,
      show 525 * X = k * (525 * Z) by rw [← hx]; ring,
      isMultiplicative_sigma.map_mul_of_coprime (hkc.pow_left 2),
      isMultiplicative_sigma.map_mul_of_coprime hkc, hks, hks2]
    ring
  have hl : 18 * Z ≤ X := hx ▸ Nat.mul_le_mul_right Z hk
  have hi : k * sigma 1 (525 * X) ≤ 2 * (525 * X * k) := by
    rw [show 2 * (525 * X * k) = k * (2 * (525 * X)) by ring]
    exact Nat.mul_le_mul_left _ hr.le
  let W := ∏ q ∈ T, (q+1)
  have hsZ : sigma 1 Z = W := by
    unfold Z W
    rw [isMultiplicative_sigma.map_prod_of_prime T (fun q hq => hp q (mem_of_mem_erase hq))]
    apply prod_congr rfl
    intro q hq
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hp q (mem_of_mem_erase hq))
  have heq : 525 * X * k = 525 * k^2 * Z := by rw [← hx]; ring
  have hd : sigma 1 (525 * X * k) = 992 * (k^2+k+1) * W := by
    rw [show 525 * X * k = k^2 * (525 * Z) by rw [← hx]; ring,
        isMultiplicative_sigma.map_mul_of_coprime (hkc.pow_left 2), hks2,
        isMultiplicative_sigma.map_mul_of_coprime hc, sig525, hsZ]
    ring
  let e := sigma 1 (525*X*k) - 2*(525*X*k)
  have bound : e ≤ 449 * X := by
    unfold e
    clear * - hdecomp hz hi hl
    omega
  have even : e % 2 = 0 := by
    unfold e
    rw [hd,mul_assoc (992:ℕ)]
    omega
  have avoid (a : ℕ) (ha : a = 2 ∨ a = 14) (he : e = a) : False := by
    refine gaps h2 h3 k T hp' hk ?_ (fun q hq => hprime q (mem_of_mem_erase hq))
      (heq ▸ hn) a ha ?_
    · have ht : T.card + 1 = 7 := (card_erase_add_one hkm).trans hcard
      omega
    · change 992 * (k^2+k+1) * W = 1050 * k^2 * Z + a
      unfold e at he
      rw [hd, heq] at he
      rw [show 1050 * k^2 * Z = 2 * (525*k^2*Z) by ring]
      omega
  exact ⟨bound,avoid 2 (Or.inl rfl),avoid 14 (Or.inr rfl),by change e ≠ 17; omega⟩

set_option maxHeartbeats 800000 in
private lemma finish (h1 : H1) (h2 : H2) (h3 : H3) (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ r ∈ S, r.Prime) (n k : ℕ)
    (hk : n = 525 * (∏ p ∈ S, p) * k)
    (hmem : ∀ r : ℕ, r.Prime → r ∣ k → r ∈ S)
    (hcop : Nat.Coprime 525 (∏ r ∈ S, r))
    (hn : n < 10^21) (hn0 : 0 < n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : n.Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  change n = 525 * X * k at hk
  have hx : 0 < X := prod_pos (fun r hm => (hp r hm).pos)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S hp]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm)
  have hbig : 525 * X ∣ n := ⟨k,hk⟩
  have hn' := Nat.le_of_dvd hn0 hbig
  have hproper (d : ℕ) (hd : d ∣ 525) (hlt : d*X < n) :
      sigma 1 (d*X) < 2 * (d*X) := by
    have hsmall := hdef _ (Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul hd (dvd_refl X)).trans hbig,hlt⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsmall _
  have hratio (T : Finset ℕ) (ht : T ⊆ S) (hlt : T.card < 7) :
      992 * (∏ r ∈ T, (r+1)) < 1050 * (∏ r ∈ T, r) := by
    have hss : T ⊂ S := ⟨ht, fun h => by have := card_le_card h; omega⟩
    obtain ⟨r,hr,hr'⟩ := exists_of_ssubset hss
    let Z := ∏ q ∈ T, q
    have hz : 0 < Z := prod_pos (fun q hq => (hp q (ht hq)).pos)
    have hd : Z ∣ ∏ q ∈ S.erase r, q :=
      prod_dvd_prod_of_subset _ _ _ (fun q hq => mem_erase.mpr
        ⟨fun h => hr' (h ▸ hq), ht hq⟩)
    have hdX : r * Z ∣ X := by
      unfold X
      rw [← mul_prod_erase S (fun r => r) hr]
      exact Nat.mul_dvd_mul_left _ hd
    have hzX : Z < X := (lt_mul_of_one_lt_left hz (hp r hr).one_lt).trans_le
      (Nat.le_of_dvd hx hdX)
    have hd' := (dvd_mul_left Z r).trans hdX
    have hsm := hdef _ (Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_left 525 hd').trans hbig,
       (Nat.mul_lt_mul_of_pos_left hzX (by decide : 0 < 525)).trans_le hn'⟩)
    have hs : sigma 1 (525*Z) < 2 * (525*Z) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
      exact Nat.add_lt_add_right hsm _
    have hsZ : sigma 1 Z = ∏ q ∈ T, (q+1) := by
      unfold Z
      rw [isMultiplicative_sigma.map_prod_of_prime T (fun q hq => hp q (ht hq))]
      apply prod_congr rfl
      intro q hq
      simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp q (ht hq))
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_right hd' hcop),
      sig525, hsZ, ← mul_assoc] at hs
    exact hs
  have hprime (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 18 ≤ p := by
    have h := hratio {p} (singleton_subset_iff.mpr hm) (by simp)
    rw [prod_singleton, prod_singleton] at h
    exact ⟨hp p hm, by omega⟩
  have hsix : ∀ T ⊆ S, T.card = 6 → 25^6 < ∏ q ∈ T, q := by
    intro T ht ht6
    by_contra! hle
    have hb := lower_bound T ht6 (fun q h => (hp q (ht h)).pos) 25 (by decide) hle
    have hh := hratio T ht (by omega)
    omega
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hmin : ∃ p ∈ S, p ≤ 210 := by
    by_contra! h
    have hX : 210^7 ≤ X := by
      rw [← hc, ← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (h r hr).le)
    by_cases hk1 : k = 1
    · have hr : 210^7 * Y ≤ 211^7 * X := by
        have hb := prod_le_prod (s:=S) (f:=fun p => 210*(p+1)) (g:=fun p => 211*p)
          (fun _ _ => Nat.zero_le _) (fun p hq => by have := h p hq; omega)
        simp only [prod_mul_distrib, prod_const, hc] at hb
        have iden : (∏ i ∈ S, 211*i) = 211^7 * X := by
          calc
            _ = (∏ _i ∈ S, 211) * (∏ i ∈ S, i) :=
              prod_mul_distrib (f := fun _ : ℕ => 211) (g := fun i => i)
            _ = _ := by rw [prod_const, hc]
        exact hb.trans_eq iden
      have ha' : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
      rw [hk,hk1,mul_one,isMultiplicative_sigma.map_mul_of_coprime hcop,sig525,hsX] at ha'
      clear * - hr ha'
      omega
    · have hkm := hmem k.minFac (Nat.minFac_prime hk1) (Nat.minFac_dvd k)
      have hm := Nat.le_of_dvd hk0 (Nat.minFac_dvd k)
      have hklo := h _ hkm
      have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 525 hX) (show 210 ≤ k by omega)
      omega
  let e := sigma 1 n - 2*n
  have he : e ≤ 449 * X ∧ e ≠ 2 ∧ e ≠ 14 ∧ e ≠ 17 := by
    by_cases hk1 : k = 1
    · have hdiv : 105 ∣ 525 := by decide
      have h := hproper 105 hdiv ((Nat.mul_lt_mul_of_pos_right (by decide) hx).trans_le hn')
      have hs105 : sigma 1 105 = 192 := by
        rw [show 105 = 3*5^1*7 by decide, case_sigma]; decide
      rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_left hdiv hcop),
        hs105, hsX] at h
      have hr : Y % 3 = 0 ∨ Y % 3 = 2 := by
        have hr := residue S hprime
        rw [hc] at hr
        exact hr
      unfold e
      rw [hk,hk1,mul_one,isMultiplicative_sigma.map_mul_of_coprime hcop,sig525,hsX]
      clear * - h hr
      omega
    · have hlt : 525*X < n := by
        rw [hk]
        exact lt_mul_of_one_lt_right (Nat.pos_of_dvd_of_pos hbig hn0) (by omega)
      have ht := hproper 525 (dvd_refl _) hlt
      have hkp : k.Prime := by
        by_contra hnp
        have hm := Nat.minFac_sq_le_self hk0 hnp
        have hkm := hmem k.minFac (Nat.minFac_prime hk1) (Nat.minFac_dvd k)
        have hb : 525 * X * k.minFac^2 < 10^21 :=
          (Nat.mul_le_mul_left _ hm).trans_lt (by rw [← hk]; exact hn)
        have hh := ht
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsX, sig525] at hh
        exact no_composite S hc hp k.minFac hkm hb hh
      have hkm := hmem k hkp (dvd_refl k)
      unfold e
      rw [hk]
      exact repeat_excess h2 h3 S hc hp hprime k hkm (hprime k hkm).2 hcop ht (hk ▸ hn)
  have hu : X ≤ 2000000000000000000 := by clear * - hn' hn; omega
  obtain ⟨t,ht,hst⟩ := h1 S hc hprime hmin hsix hu e he.1 he.2.1 he.2.2.1 he.2.2.2
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d htd
  have hde : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  exact Nat.mem_properDivisors.mpr ⟨(ht d htd).trans hbig, by clear * - hx hn' he hde; omega⟩

private theorem reduce : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 hgap n hn ho ha hdef h3 hcard h9 h5 h7 _ hv5 hv7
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
  have hB : B = 525 := by unfold B a b; rw [hv5,hv7]; decide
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
  rw [hB] at hk hcop
  exact finish h1 h2 hgap S hS hprime n k hk hmem hcop hn hn0 ha hdef


namespace E470Search

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 7 then false
    else if v == 0 then true
    else if b ≤ 7 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+7)/a) v

def test (a b : Nat) : Bool :=
  cut 27 a b ((10^21+7)/a) (10^21/b)

def sift (q : Nat) : Bool :=
  q % 5 != 0 && q % 7 != 0 && q % 11 != 0 && q % 13 != 0 && q % 17 != 0

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 10^21 ≤ b*q^r then true
    else if a*(q+1)^r ≤ b*q^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+6)
    else false

def block (r a b : Nat) : Bool :=
  decide (10^21 ≤ b*(r*a/(b-a+8))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => block 3 a b || test (8*a) b
  | depth+1, a, b, q =>
    let r := depth+4
    if block r a b then true
    else if depth == 0 && test (16*a) b then true
    else scan r a b (fun x => check depth (a*(x+1)) (b*x) (x+6)) 128 q

def run : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, p =>
    if (!sift p || check 3 (496*(p^2+p+1)) (525*p^2) 19) then run fuel (p+6)
    else false

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 7) (fuel a b u v x y : Nat)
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

private lemma sift_true {q : Nat} (hp : q.Prime) (hq : 18 ≤ q) : sift q = true := by
  have h (d : Nat) (h1 : 1 < d) (h2 : d < 18) : q % d ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  simp [sift, h 5 (by decide) (by decide), h 7 (by decide) (by decide),
    h 11 (by decide) (by decide), h 13 (by decide) (by decide), h 17 (by decide) (by decide)]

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


private lemma bern (R r : ℕ) : (R+r) * R^r ≤ R*(R+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,← mul_assoc R]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    nlinarith only [Nat.zero_le (r*R^r)]

private structure Valid (S : Finset ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 18 ≤ p ∧ p%3 = 1
  hb : 0 < b
  he : 0 < e
  he7 : e ≤ 7
  hcap : b*(∏ p ∈ S, p) < 10^21
  heq : a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e

variable {S : Finset ℕ} {r a b e : ℕ}

private lemma cap (h : Valid S r a b e) (hr : 0 < r) :
    b * (r*a/(b-a+8))^r < 10^21 := by
  let R := r*a/(b-a+8)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  apply lt_of_le_of_lt _ h.hcap
  apply Nat.mul_le_mul_left
  change R^r ≤ X
  by_contra! hlt
  have hR : 0 < R := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow hr.ne'] at hlt
    omega
  have hlow : (R+1)^r * X ≤ R^r * Y :=
    lower_bound S r h.hc (fun p hp => (h.hp p hp).1.pos) R hR hlt.le
  have hc : (b+8)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+8) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+8) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+8)*R^r) = ((b+8)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+8)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+8)*X) = ((b+8)*R^r)*X := by ring
      _ ≤ a*(R+1)^r * X := Nat.mul_le_mul_right _ hhi
      _ = a*((R+1)^r * X) := by ring
      _ ≤ a*(R^r*Y) := Nat.mul_le_mul_left a hlow
      _ = _ := by ring
  have heq : a*Y = b*X+e := h.heq
  have he := h.he7
  rw [add_mul] at hh
  omega

private lemma test_false (h : Valid S r a b e) : test (2^r*a) b = false := by
  have hd : 2^r ∣ ∏ q ∈ S, (q+1) := by
    rw [← h.hc, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := (h.hp q hq).1.odd_of_ne_two (by have := (h.hp q hq).2.1; omega)
    obtain ⟨i,hi⟩ := hq'
    exact ⟨i+1, by omega⟩
  obtain ⟨x,hx⟩ := hd
  let y := ∏ q ∈ S, q
  have heq : 2^r*a*x = b*y + e := by
    rw [mul_comm (2^r) a, mul_assoc, ← hx]
    exact h.heq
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
  have hcap : b*y < 10^21 := h.hcap
  exact cut_false h.he h.he7 _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he7; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S r a b e) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 10^21 ∧ b*q^r < a*(q+1)^r := by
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
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h.hcap, ?_⟩
  have ht : b*X < a*Y := h.heq ▸ Nat.lt_add_of_pos_right h.he
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*q^r*X = q^r*(b*X) := by ring
    _ < q^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hq)
    _ = a*(q^r*Y) := by ring
    _ ≤ a*((q+1)^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma scan_false (h : Valid S r a b e) (p : Nat) (hp : p ∈ S)
    (hmin : ∀ x ∈ S, p ≤ x) (next : Nat → Bool) (hn : next p = false)
    (fuel q : Nat) (hq : q ≤ p) (hq' : q%6 = 1) :
    scan r a b next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨h1,h2⟩ := cutoff h (fun x hx => hq.trans (hmin x hx)) (by omega)
    rw [scan, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    obtain ⟨hpr,hp18,hp3⟩ := h.hp p hp
    by_cases he : q = p
    · rw [he, sift_true hpr hp18, hn]; rfl
    have hp6 : p%6 = 1 := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      omega
    split
    · exact ih _ (by omega) (by omega)
    · rfl

private lemma check_false (j a b q : Nat) (S : Finset Nat) (h : Valid S (j+3) a b e)
    (hq : q%6 = 1) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have hc := cap h (by decide)
    have ht : test (8*a) b = false := test_false h
    simp only [check, block, decide_eq_false (not_le_of_gt hc), ht, Bool.false_or]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht : (j == 0 && test (16*a) b) = false := by
      by_cases hj : j = 0
      · subst j
        exact (show test (16*a) b = false from test_false h)
      · simp [hj]
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp18,hp3⟩ := h.hp p hp
    have hp6 : p%6 = 1 := by
      obtain ⟨t,ht'⟩ := hpr.odd_of_ne_two (by omega)
      omega
    have hx : Valid (S.erase p) (j+3) (a*(p+1)) (b*p) e := by
      refine ⟨?_,fun x hm => h.hp x (mem_of_mem_erase hm),Nat.mul_pos h.hb hpr.pos,
        h.he,h.he7,?_,?_⟩
      · have hcard := h.hc
        have := card_erase_add_one hp
        omega
      · rw [mul_assoc,mul_prod_erase S (fun x => x) hp]
        exact h.hcap
      · rw [mul_assoc, mul_assoc b, mul_prod_erase S (fun x => x) hp,
          mul_prod_erase S (fun x => x+1) hp]
        exact h.heq
    have hl : ∀ x ∈ S.erase p, p+6 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx18,hx3⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have hs' := scan_false h p hp hmin (fun x => check j (a*(x+1)) (b*x) (x+6))
      (ih _ _ _ _ hx (by omega) hl) 128 q (hlo p hp) hq
    have hb : block (j+4) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, hs', Bool.false_eq_true, if_false]

private lemma run_bound {p : Nat} (hp : p.Prime) (hp18 : 18 ≤ p) (hp3 : p%3 = 2)
    (h : Valid S 6 (496*(p^2+p+1)) (525*p^2) e)
    (fuel t : Nat) (ht : t ≤ p) (ht6 : t%6 = 5) (hpass : run fuel t = true) :
    t + 6*fuel ≤ p := by
  have hp6 : p%6 = 5 := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    omega
  induction fuel generalizing t with
  | zero => simpa using ht
  | succ fuel ih =>
    rw [run] at hpass
    split at hpass
    next hq =>
      have hne : t ≠ p := by
        rintro rfl
        have hs := check_false 3 _ _ 19 S h (by decide) (by
          intro q hq
          obtain ⟨_,h18,h3⟩ := h.hp q hq
          omega)
        rw [sift_true hp hp18,hs] at hq
        contradiction
      have hh := ih (t+6) (by omega) (by omega) hpass
      omega
    · contradiction

private lemma upperP {p : Nat} (hp : 18 ≤ p)
    (h : Valid S 6 (496*(p^2+p+1)) (525*p^2) e) : p < 1400 := by
  have hc := cap h (by decide)
  have hd : 100 ≤ 6 * (496*(p^2+p+1))/(525*p^2-496*(p^2+p+1)+8) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    omega
  have hh := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 6)) hc
  by_contra! h'
  have := Nat.pow_le_pow_left h' 2
  omega

-- Work in disjoint intervals of p to keep each kernel computation small.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma close {p : Nat} (hp : p.Prime) (hp18 : 18 ≤ p) (hp3 : p%3 = 2)
    (h : Valid S 6 (496*(p^2+p+1)) (525*p^2) e) : False := by
  have lower : 23 ≤ p := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have upper := upperP hp18 h
  have hr := run_bound hp hp18 hp3 h
  have lower : 35 ≤ p := hr 2 23 lower (by decide) (by decide +kernel)
  have lower : 47 ≤ p := hr 2 35 lower (by decide) (by decide +kernel)
  have lower : 59 ≤ p := hr 2 47 lower (by decide) (by decide +kernel)
  have lower : 77 ≤ p := hr 3 59 lower (by decide) (by decide +kernel)
  have lower : 95 ≤ p := hr 3 77 lower (by decide) (by decide +kernel)
  have lower : 131 ≤ p := hr 6 95 lower (by decide) (by decide +kernel)
  have lower : 197 ≤ p := hr 11 131 lower (by decide) (by decide +kernel)
  have lower : 323 ≤ p := hr 21 197 lower (by decide) (by decide +kernel)
  have lower : 503 ≤ p := hr 30 323 lower (by decide) (by decide +kernel)
  have lower : 797 ≤ p := hr 49 503 lower (by decide) (by decide +kernel)
  have lower : 1439 ≤ p := hr 107 797 lower (by decide) (by decide +kernel)
  omega

lemma solve2 : H2 := by
  intro p S hp hp18 hp3 hc hq hcap heq
  apply close (e:=1) (S:=S) hp hp18 hp3
  refine ⟨hc,hq,by have := hp.pos; positivity,by decide,by decide,hcap,?_⟩
  nlinarith only [heq]

lemma solve14 : H3 := by
  intro p S hp hp18 hp3 hc hq hcap heq
  apply close (e:=7) (S:=S) hp hp18 hp3
  refine ⟨hc,hq,by have := hp.pos; positivity,by decide,by decide,hcap,?_⟩
  nlinarith only [heq]

end E470Search
end OMA.E470LastSquare5

namespace OMA.E470Subset525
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

private def seed : List ℕ :=
  [1,3,5,7,15,21,25,35,75,105,175]

private lemma seed_rep (x : ℕ) (h : 18 ≤ x) (hx : x ≤ 449) : Rep 525 x := by
  have hh : checkBitsRange (subsetMask seed) 18 449 = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show seed.Nodup by decide) (testBit_of_checkBitsRange hh h hx)
  exact ⟨t,fun d hd => (by decide : ∀ d ∈ seed, d ∣ 525) d (List.mem_toFinset.mp (ht hd)),hs⟩

private lemma small_rep (x : ℕ) (hx : x < 18) (he : x ≠ 2) (hr : x ≠ 14) (ht : x ≠ 17) :
    Rep 525 x := by
  let D := [1,3,5,7,15]
  have hh : ∀ i : Fin 18, i.val ≠ 2 → i.val ≠ 14 → i.val ≠ 17 →
      (subsetMask D).testBit i.val = true := by unfold D; decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (show D.Nodup by unfold D; decide)
    (hh ⟨x,hx⟩ he hr ht)
  exact ⟨t,fun d hd => (by unfold D; decide : ∀ d ∈ D, d ∣ 525) d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (X : ℕ) := ∀ x : ℕ, 18 ≤ x → x ≤ 449*X → Rep (525*X) x

-- The quotient may land in one of the gaps 2, 14 or 17 in the seed.
private lemma grow {p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense X)
    (hfree : ¬ p ∣ 525*X) (hstep : p ≤ 210*X) : Dense (p*X) := by
  intro x hmin hmax
  have hm : 525 * (p*X) = p*(525*X) := by ring
  rw [hm]
  by_cases hsmall : x ≤ 449*X
  · obtain ⟨t,ht,hs⟩ := h x hmin hsmall
    exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_left _ _), hs⟩
  let q := (x-18)/p
  let r := (x-18)%p+18
  have he : r + p*q = x := by
    unfold r q
    have := Nat.mod_add_div (x-18) p
    omega
  have hr : 18 ≤ r ∧ r < p+18 := by unfold r; have := Nat.mod_lt (x-18) hp; omega
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ 449*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p * (449*X) = 449*(p*X) by ring]
    omega
  have split : ∃ y z : ℕ, 1 ≤ y ∧ y ≠ 2 ∧ y ≤ 449*X ∧ y ≠ 14 ∧ y ≠ 17 ∧
      18 ≤ z ∧ z ≤ 449*X ∧ z + p*y = x := by
    by_cases hh : q = 2 ∨ q = 14 ∨ q = 17
    · refine ⟨q-1,r+p,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals try omega
      rw [Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
      omega
    exact ⟨q,r,by omega,by omega,by omega,by omega,by omega,by omega,by omega,he⟩
  obtain ⟨y,z,hy,h2,hy',h14,h17,hz,hz',heq⟩ := split
  obtain ⟨a,ha,hsa⟩ := h z hz hz'
  have rep : Rep (525*X) y := by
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

private lemma dense_all (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 18 ≤ p)
    (hmin : S.Nonempty → ∃ r ∈ S, r ≤ 210)
    (hsix : ∀ U ⊆ S, U.card = 6 → 25^6 < ∏ r ∈ U, r)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 2000000000000000000) :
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
      have hmins := hmin hs
      have hminT : T.Nonempty → ∃ r ∈ T, r ≤ 210 := by
        rintro ⟨t,ht⟩
        obtain ⟨r,hr,hrb⟩ := hmins
        by_cases heq : r = p
        · exact ⟨t, ht, (S.le_max' t (hT ht)).trans (by omega)⟩
        · exact ⟨r,mem_erase.mpr ⟨heq,hr⟩,hrb⟩
      have hh : Dense X := by
        refine ih T (erase_ssubset hp) (by omega) (fun r hr => hS r (hT hr)) hminT
          (fun U hU => hsix U (hU.trans hT)) ?_
        intro r hr
        rw [show 7-T.card = 7-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (S.le_max' r (hT hr))
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : 18^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (hS r (hT hr)).2)
      have hstep : p ≤ 210*X := by
        by_contra! h
        have hhi := hlim p hp
        rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
        by_cases ht : T.card = 0
        · obtain ⟨r,hr,hrb⟩ := hmins
          have heq : r = p := by
            by_contra hn
            have hrt : r ∈ T := mem_erase.mpr ⟨hn,hr⟩
            exact (by omega : ¬ 0 < T.card) (card_pos.mpr ⟨r,hrt⟩)
          rw [ht,pow_zero] at hl
          omega
        by_cases ht6 : T.card = 6
        · have hx : 25^6 < X := hsix T hT ht6
          rw [ht6,show 7 - 6 = 1 by decide,pow_one] at hhi
          have hu := Nat.mul_le_mul hx.le (show 210 * 25^6 ≤ p by omega)
          omega
        have hn : 18^T.card * (210*18^T.card)^(7-T.card) ≤ 2000000000000000000 :=
          (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have check : ∀ i : Fin 6, 0 < i.val →
            2000000000000000000 < 18^i.val * (210*18^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (check ⟨T.card,by omega⟩ (Nat.pos_of_ne_zero ht))
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ 525*X := by
        intro h
        rcases hpr.dvd_mul.mp h with hb | hx
        · rw [show 525 = 3 * 5^2 * 7 by decide] at hb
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

theorem certificate : OMA.E470LastSquare5.H1 := by
  intro S hc hS hmin hsix hlim x hx h2 h14 h17
  have d := dense_all S hc.le hS (fun _ => hmin) hsix (by
    intro p _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    exact hlim)
  by_cases hl : 18 ≤ x
  · exact d x hl hx
  obtain ⟨t,ht,hs⟩ := small_rep x (by omega) h2 h14 h17
  exact ⟨t,fun a ha => (ht a ha).trans (dvd_mul_right _ _),hs⟩

end OMA.E470Subset525

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.E470LastSquare5.reduce OMA.E470Subset525.certificate
    OMA.E470LastSquare5.E470Search.solve2 OMA.E470LastSquare5.E470Search.solve14
