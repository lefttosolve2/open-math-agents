import OMAReductions.R_oeis_a389368_R1
import Mathlib

/-
# A389368, first hundred inputs

Any periodic orbit in the reduced state space other than 1 has period
at least 146. A small certificate tests possible minima below 9725. Above
this threshold the mean exponent of the removed factors of two lies
strictly between the Farey neighbors 202/87 and 137/59.

This separates recurrence to a finite set from the obstruction of a long
cycle. Neither hypothesis needs a bound on the time taken to reach 1.
-/

namespace OMA.R_oeis_a389368_R1_H1_R3

open OMA.S_oeis_a389368

/-- Every orbit under consideration visits some finite interval infinitely often. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ B : ℕ, ∀ K : ℕ, ∃ i : ℕ, K ≤ i ∧ a^[i] (a n) ≤ B

/-- No reachable minimum of a cycle of least period at least 146. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∀ i : ℕ, let x := a^[i] (a n)
    (∀ j : ℕ, x ≤ a^[j] x) → ∀ d : ℕ, 146 ≤ d →
    (∀ j : ℕ, 0 < j → j < d → a^[j] x ≠ x) → a^[d] x ≠ x

lemma normalized (n : ℕ) :
    a n = ordCompl[2] (ordCompl[3] (5 * A007310 n + 1)) := by
  rw [a, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]
  have hf : (ordCompl[3] (5 * A007310 n + 1)).factorization 2 =
      (5 * A007310 n + 1).factorization 2 := by
    rw [Nat.factorization_ordCompl]
    simp
  rw [hf]

lemma state (n : ℕ) : 0 < a n ∧ ¬ 2 ∣ a n ∧ ¬ 3 ∣ a n := by
  rw [normalized]
  have hp := Nat.ordCompl_pos 3 (by omega : 5 * A007310 n + 1 ≠ 0)
  refine ⟨Nat.ordCompl_pos 2 hp.ne', Nat.not_dvd_ordCompl Nat.prime_two hp.ne', ?_⟩
  intro hd
  exact Nat.not_dvd_ordCompl Nat.prime_three (by omega : 5 * A007310 n + 1 ≠ 0)
    (hd.trans (Nat.ordCompl_dvd _ _))

lemma state_iter (x i : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    0 < a^[i] x ∧ ¬ 2 ∣ a^[i] x ∧ ¬ 3 ∣ a^[i] x := by
  cases i with
  | zero => exact hx
  | succ i => rw [Function.iterate_succ_apply']; exact state _

lemma odd_step (x : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    a x = ordCompl[2] (5 * x - 3) := by
  have heq : 5 * A007310 x + 1 = 3 ^ 1 * (5 * x - 3) := by
    simp only [A007310, if_pos (show x % 2 = 1 by omega), pow_one]
    omega
  rw [normalized, heq, Nat.ordCompl_self_pow_mul _ _ Nat.prime_three,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr (by omega))]

lemma step_eq (x : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    ∃ r : ℕ, 2 ^ r * a x = 5 * x - 3 := by
  rw [odd_step x hx]
  exact ⟨(5 * x - 3).factorization 2, Nat.ordProj_mul_ordCompl_eq_self _ _⟩

-- uses note #2282215
-- Low-bit identity by AtTheGallows.
lemma low_bit (r q : ℕ) (hq : ¬ 2 ∣ q) :
    ((2^r*q) ^^^ (2^r*q-1)) + 1 = 2 * 2^r := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    have hm : (q ^^^ (q-1)) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have hd : (q ^^^ (q-1)) / 2 = 0 := by
      rw [Nat.xor_div_two, show (q-1)/2 = q/2 by omega, Nat.xor_self]
    omega
  | succ r ih =>
    let z := 2^r*q
    have hq0 : 0 < q := by omega
    have hz : 0 < z := by dsimp [z]; positivity
    have hm : (2*z ^^^ (2*z-1)) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have hd : (2*z ^^^ (2*z-1)) / 2 = z ^^^ (z-1) := by
      rw [Nat.xor_div_two, show 2*z/2=z by omega, show (2*z-1)/2=z-1 by omega]
    rw [pow_succ', mul_assoc]
    change (z ^^^ (z-1))+1 = 2 * 2^r at ih
    change (2*z ^^^ (2*z-1))+1 = 2*(2*2^r)
    omega

lemma fast_step (x : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    a x = (let u := 5 * x - 3
           u / (((u ^^^ (u - 1)) + 1) / 2)) := by
  obtain ⟨r, hr⟩ := step_eq x hx
  have h := low_bit r (a x) (state x).2.1
  rw [hr] at h
  dsimp only
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← hr,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- Accumulate the exact factors of two removed along a large orbit. -/
lemma telescope (x : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x)
    (hmin : ∀ i : ℕ, 9725 ≤ a^[i] x) (t : ℕ) :
    ∃ k : ℕ, 2 ^ k * a^[t] x ≤ 5 ^ t * x ∧
      48622 ^ t * x ≤ 9725 ^ t * (2 ^ k * a^[t] x) := by
  induction t with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨k, hi, lo⟩ := ih
    obtain ⟨r, hr⟩ := step_eq _ (state_iter x t hx)
    have hsize := hmin t
    refine ⟨k+r, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', pow_add, mul_assoc, hr]
      calc
        _ ≤ 2 ^ k * (5 * a^[t] x) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 5 * (2 ^ k * a^[t] x) := by ring
        _ ≤ 5 * (5 ^ t * x) := Nat.mul_le_mul_left _ hi
        _ = _ := by ring
    · have hratio : 48622 * a^[t] x ≤ 9725 * (5 * a^[t] x - 3) := by omega
      rw [Function.iterate_succ_apply', pow_add 2 k r, mul_assoc (2 ^ k), hr]
      calc
        _ = 48622 * (48622 ^ t * x) := by ring
        _ ≤ 48622 * (9725 ^ t * (2 ^ k * a^[t] x)) := Nat.mul_le_mul_left _ lo
        _ = 9725 ^ t * 2 ^ k * (48622 * a^[t] x) := by ring
        _ ≤ 9725 ^ t * 2 ^ k * (9725 * (5 * a^[t] x - 3)) := Nat.mul_le_mul_left _ hratio
        _ = _ := by ring

/-- The two adjacent fractions have determinant one, so the denominator
of a fraction strictly between them is at least 87 + 59. -/
lemma period_bound (d k : ℕ) (hd : 0 < d)
    (lo : 48622 ^ d ≤ 9725 ^ d * 2 ^ k) (hi : 2 ^ k ≤ 5 ^ d) : 146 ≤ d := by
  have upper : 59 * k < 137 * d := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 59 k, pow_mul, pow_mul]
    refine (Nat.pow_le_pow_left hi 59).trans_lt ?_
    rw [← pow_mul, mul_comm d 59, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 5 ^ 59 < 2 ^ 137) hd.ne'
  have lower : 202 * d < 87 * k := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := (9725 ^ d) ^ 87)
    calc
      _ = (9725 ^ 87 * 2 ^ 202) ^ d := by
        rw [mul_pow, ← pow_mul, mul_comm d 87, pow_mul, pow_mul]
      _ < (48622 ^ 87) ^ d := Nat.pow_lt_pow_left (by decide) hd.ne'
      _ = (48622 ^ d) ^ 87 := by rw [← pow_mul, mul_comm 87 d, pow_mul]
      _ ≤ (9725 ^ d * 2 ^ k) ^ 87 := Nat.pow_le_pow_left lo _
      _ = _ := by rw [mul_pow, mul_comm 87 k, pow_mul]
  omega

lemma large_period (x d : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x)
    (hmin : ∀ i : ℕ, 9725 ≤ a^[i] x) (hd : 0 < d) (hret : a^[d] x = x) :
    146 ≤ d := by
  obtain ⟨k, hu, hl⟩ := telescope x hx hmin d
  rw [hret] at hu hl
  rw [← mul_assoc] at hl
  exact period_bound d k hd (Nat.le_of_mul_le_mul_right hl hx.1)
    (Nat.le_of_mul_le_mul_right hu hx.1)

/- Stop at the first non-increase relative to the initial minimum.
If the stopped value is different from the minimum at step 145, this
minimum cannot belong to a cycle of period at most 145. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma check_minima :
    ∀ i : Fin 98, ∀ j : Fin 100, let x := 100 * i.val + j.val
      1 < x → ¬ 2 ∣ x → ¬ 3 ∣ x →
        (let f := fun y : ℕ => let u := 5 * y - 3
                               u / (((u ^^^ (u - 1)) + 1) / 2)
         (fun y => if y ≤ x then y else f y)^[144] (f x) ≠ x) := by
  intro i
  fin_cases i <;> decide +kernel

lemma small_period (x d : ℕ) (hx : 1 < x) (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x)
    (hsmall : x < 9725) (hmin : ∀ i : ℕ, x ≤ a^[i] x)
    (hd : 0 < d) (hret : a^[d] x = x)
    (hfirst : ∀ i : ℕ, 0 < i → i < d → a^[i] x ≠ x) : 146 ≤ d := by
  by_contra! hshort
  let f := fun y : ℕ => let u := 5 * y - 3
                        u / (((u ^^^ (u - 1)) + 1) / 2)
  let g := fun y => if y ≤ x then y else f y
  have hx' : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x := ⟨by omega, h2, h3⟩
  have agree (i : ℕ) (hi : i < d) : g^[i] (f x) = a^[i+1] x := by
    induction i with
    | zero => exact (fast_step x hx').symm
    | succ i ih =>
      have hgt := lt_of_le_of_ne (hmin (i+1)) (hfirst (i+1) (by omega) hi).symm
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply' a (i+1) x]
      simp only [g, if_neg (not_le.mpr hgt)]
      exact (fast_step _ (state_iter x (i+1) hx')).symm
  have hit : g^[d-1] (f x) = x := by
    rw [agree _ (by omega), Nat.sub_add_cancel hd, hret]
  have final : g^[144] (f x) = x := by
    rw [show 144 = (145-d)+(d-1) by omega, Function.iterate_add_apply, hit]
    exact Function.iterate_fixed (show g x = x by simp [g]) _
  have hc := check_minima ⟨x / 100, by omega⟩ ⟨x % 100, by omega⟩
  dsimp only at hc
  rw [show 100 * (x / 100) + x % 100 = x by omega] at hc
  exact hc hx h2 h3 final

/-- Any return to a value above one takes at least 146 steps.
Choose the least state of its orbit and then that state's first return. -/
theorem period_lower_bound {z d : ℕ} (hz : 1 < z) (hd : 0 < d) (hret : a^[d] z = z) :
    146 ≤ d := by
  classical
  have ex : ∃ x : ℕ, ∃ i : ℕ, a^[i] z = x := ⟨z, 0, rfl⟩
  let x := Nat.find ex
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  change a^[i] z = x at hi
  have hmin (j : ℕ) : x ≤ a^[j] x :=
    Nat.find_min' ex ⟨j+i, by rw [Function.iterate_add_apply, hi]⟩
  have hback : a^[d] x = x := by
    rw [← hi, ← Function.iterate_add_apply, add_comm d i, Function.iterate_add_apply, hret]
  have hstate : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x := by
    have h := state (a^[d-1] x)
    rw [← Function.iterate_succ_apply' a (d-1) x, show (d-1).succ = d by omega, hback] at h
    exact h
  have hne : x ≠ 1 := by
    intro h
    have hfix : a 1 = 1 := by rw [fast_step 1 (by decide)]; decide
    have he : a^[d*i] z = z := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hret i
    have hi' : i ≤ d*i := by simpa using Nat.mul_le_mul_right i hd
    have he' : a^[d*i] z = 1 := by
      rw [← Nat.sub_add_cancel hi', Function.iterate_add_apply, hi, h]
      exact Function.iterate_fixed hfix _
    omega
  rcases lt_or_ge x 9725 with hs | hs
  · have ret : ∃ t : ℕ, 0 < t ∧ a^[t] x = x := ⟨d, hd, hback⟩
    obtain ⟨hp, hr⟩ := Nat.find_spec ret
    have first (j : ℕ) (hj : 0 < j) (hj' : j < Nat.find ret) : a^[j] x ≠ x :=
      fun h => hj'.not_ge (Nat.find_min' ret ⟨hj, h⟩)
    exact (small_period x _ (by omega) hstate.2.1 hstate.2.2 hs hmin hp hr first).trans
      (Nat.find_min' ret ⟨hd, hback⟩)
  · exact large_period x d hstate (fun j => hs.trans (hmin j)) hd hback

lemma periodic_visit (y B : ℕ) (h : ∀ K : ℕ, ∃ i : ℕ, K ≤ i ∧ a^[i] y ≤ B) :
    ∃ x : ℕ, (∃ i : ℕ, a^[i] y = x) ∧ ∃ d : ℕ, 0 < d ∧ a^[d] x = x := by
  choose u hu hv using h
  let t : ℕ → ℕ := Nat.rec (u 0) (fun _ prev => u (prev + 1))
  have mono : StrictMono t := strictMono_nat_of_lt_succ fun i => hu (t i + 1)
  have bounded (i : ℕ) : a^[t i] y ≤ B := by
    cases i with
    | zero => exact hv 0
    | succ j => exact hv (t j + 1)
  let w : ℕ → Fin (B+1) := fun i => ⟨a^[t i] y, Nat.lt_succ_of_le (bounded i)⟩
  obtain ⟨i, j, hne, hw⟩ := Finite.exists_ne_map_eq_of_infinite w
  have ordered : ∃ i j, i < j ∧ w i = w j := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨i, j, hl, hw⟩
    · exact ⟨j, i, hl, hw.symm⟩
  obtain ⟨i, j, hij, heq⟩ := ordered
  have lt := mono hij
  refine ⟨a^[t i] y, ⟨t i, rfl⟩, t j - t i, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
  exact congrArg Fin.val heq.symm

theorem main : H1 → H2 → OMA.R_oeis_a389368_R1.H1 := by
  classical
  intro visits cycles n hn hn1
  obtain ⟨B, hb⟩ := visits n hn1 hn
  have ex := periodic_visit (a n) B hb
  let x := Nat.find ex
  obtain ⟨⟨i, hi⟩, hd⟩ := Nat.find_spec ex
  change a^[i] (a n) = x at hi
  change ∃ d : ℕ, 0 < d ∧ a^[d] x = x at hd
  let d := Nat.find hd
  have hpos : 0 < d := (Nat.find_spec hd).1
  have hret : a^[d] x = x := (Nat.find_spec hd).2
  have hfirst (j : ℕ) (hj : 0 < j) (hj' : j < d) : a^[j] x ≠ x :=
    fun heq => hj'.not_ge (Nat.find_min' hd ⟨hj, heq⟩)
  have hmin (j : ℕ) : x ≤ a^[j] x := by
    apply Nat.find_min' ex
    refine ⟨⟨j+i, by rw [Function.iterate_add_apply, hi]⟩, d, hpos, ?_⟩
    rw [← Function.iterate_add_apply, add_comm d j, Function.iterate_add_apply, hret]
  have hx := state_iter (a n) i (state n)
  rw [hi] at hx
  by_cases hone : x = 1
  · exact ⟨i+1, by rw [Function.iterate_succ_apply, hi, hone]⟩
  have hlong := period_lower_bound (show 1 < x by omega) hpos hret
  have hc := cycles n hn1 hn i
  rw [hi] at hc
  exact (hc hmin d hlong hfirst hret).elim

end OMA.R_oeis_a389368_R1_H1_R3
