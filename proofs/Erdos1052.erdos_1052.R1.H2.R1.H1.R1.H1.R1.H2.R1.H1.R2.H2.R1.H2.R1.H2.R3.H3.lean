import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Range
import Mathlib.Tactic.SplitIfs

/- Uses the merged open-math-agents main reduction, licensed Apache-2.0. -/

open scoped BigOperators
namespace LeastPrimePotential

def pot (W : ℕ → ℚ) (n : ℕ) : ℚ :=
  n.factorization.sum (fun p e => (e : ℚ) * W p)

@[simp] theorem pot_one (W : ℕ → ℚ) : pot W 1 = 0 := by
  simp [pot]

theorem pot_mul (W : ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    pot W (a * b) = pot W a + pot W b := by
  simp only [pot, Nat.factorization_mul ha hb]
  apply Finsupp.sum_add_index'
  · intro p
    simp
  · intro p a b
    push_cast
    ring

theorem pot_prime (W : ℕ → ℚ) {p : ℕ} (hp : p.Prime) : pot W p = W p := by
  simp [pot, hp.factorization]

theorem pot_pow (W : ℕ → ℚ) {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    pot W (a ^ k) = (k : ℚ) * pot W a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pot_mul W (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring

theorem pot_prod (W : ℕ → ℚ) {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x ≠ 0) : pot W (∏ x ∈ S, f x) = ∑ x ∈ S, pot W (f x) := by
  simp only [pot, Nat.factorization_prod hf]
  exact (Finsupp.sum_finsetSum_index (fun p => by simp)
    (fun p a b => by push_cast; ring)).symm

theorem pot_nonneg (W : ℕ → ℚ) (hW : ∀ p, 0 ≤ W p) (n : ℕ) : 0 ≤ pot W n := by
  unfold pot Finsupp.sum
  exact Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (hW p)

theorem pot_ge_prime (W : ℕ → ℚ) (hW : ∀ p, 0 ≤ W p)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) : W p ≤ pot W n := by
  have hv : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn hd
  have hm : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have ht : (n.factorization p : ℚ) * W p ≤ pot W n := by
    unfold pot Finsupp.sum
    exact Finset.single_le_sum
      (fun r hr => mul_nonneg (Nat.cast_nonneg _) (hW r)) hm
  have hvq : (1 : ℚ) ≤ n.factorization p := by exact_mod_cast hv
  nlinarith [mul_le_mul_of_nonneg_right hvq (hW p)]

set_option maxHeartbeats 2000000 in
theorem balance_budget (W : ℕ → ℚ) (hW : ∀ p, 0 ≤ W p) (h2 : W 2 = 0)
    (m : ℕ) (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (h257 : 257 ∣ 2 ^ m + 1)
    (E : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q)) :
    (∑ q ∈ Q, (pot W (q + 1) - W q)) ≤ 5 * W 3 + W 19 := by
  have hA : (2 : ℕ) ^ m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hS : (∏ q ∈ Q, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => Nat.succ_ne_zero q)
  have hP : (∏ q ∈ Q, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hp2 (k : ℕ) : pot W (2 ^ k) = 0 := by
    rw [pot_pow W (by decide), pot_prime W Nat.prime_two, h2]
    ring
  have hC1 : pot W 2097152 = 0 := by
    simpa only [show (2097152 : ℕ) = 2 ^ 21 by norm_num] using hp2 21
  have hC2 : pot W 1186569 = 5 * W 3 + W 19 + W 257 := by
    rw [show (1186569 : ℕ) = 3 ^ 5 * 19 * 257 by norm_num,
      pot_mul W (by norm_num) (by norm_num),
      pot_mul W (by norm_num) (by norm_num), pot_pow W (by norm_num)]
    rw [pot_prime W Nat.prime_three, pot_prime W (by norm_num : Nat.Prime 19),
      pot_prime W (by norm_num : Nat.Prime 257)]
    norm_num
  have hPP : pot W (∏ q ∈ Q, q) = ∑ q ∈ Q, W q := by
    rw [pot_prod W Q (fun q => q) (fun q hq => (hp q hq).ne_zero)]
    exact Finset.sum_congr rfl (fun q hq => pot_prime W (hp q hq))
  have hPS : pot W (∏ q ∈ Q, (q + 1)) = ∑ q ∈ Q, pot W (q + 1) :=
    pot_prod W Q (fun q : ℕ => q + 1) (fun q hq => Nat.succ_ne_zero q)
  have he := congrArg (pot W) E
  rw [pot_mul W (mul_ne_zero hA (by norm_num)) hS,
    pot_mul W hA (by norm_num), hC1, add_zero, hPS,
    pot_mul W (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)) hP,
    pot_mul W (pow_ne_zero _ (by norm_num)) (by norm_num),
    hp2 (m + 1), hC2, zero_add, hPP] at he
  have hb := pot_ge_prime W hW hA (by norm_num : Nat.Prime 257) h257
  rw [Finset.sum_sub_distrib]
  linarith

theorem product_one_sub_ge (S : Finset ℕ) (f : ℕ → ℚ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    1 - ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 - f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have ha0 := hf0 a (Finset.mem_insert_self a S)
      have ha1 := hf1 a (Finset.mem_insert_self a S)
      have hS0 : ∀ x ∈ S, 0 ≤ f x := fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
      have hS1 : ∀ x ∈ S, f x ≤ 1 := fun x hx => hf1 x (Finset.mem_insert_of_mem hx)
      have h := ih hS0 hS1
      have hs : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg hS0
      have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha1)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith [mul_nonneg ha0 hs]

set_option maxHeartbeats 1000000 in
theorem product_bound (Q : Finset ℕ) (_hp : ∀ q ∈ Q, 0 < q)
    (hb : (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) ≤ 1 / 9) :
    (∏ q ∈ Q, (((q : ℚ) + 1) / q)) ≤ 9 / 8 := by
  have hh := product_one_sub_ge Q (fun q => 1 / ((q : ℚ) + 1))
    (fun q hq => by positivity) (fun q hq => by
      have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
      exact (div_le_one (by linarith : (0 : ℚ) < q + 1)).mpr (by linarith))
  have hqeq : ∀ q ∈ Q, 1 - 1 / ((q : ℚ) + 1) = (q : ℚ) / (q + 1) := by
    intro q hq
    have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    field_simp [show ((q : ℚ) + 1) ≠ 0 by positivity]
    ring
  have hprod : (∏ q ∈ Q, ((q : ℚ) / (q + 1))) ≥ 8 / 9 := by
    rw [Finset.prod_congr rfl hqeq] at hh
    linarith
  have hnonzero : (∏ q ∈ Q, ((q : ℚ) / (q + 1))) ≠ 0 := by linarith
  have heq : (∏ q ∈ Q, (((q : ℚ) + 1) / q)) =
      (∏ q ∈ Q, ((q : ℚ) / (q + 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    simp only [inv_div]
  rw [heq]
  apply (inv_le_comm₀ (by linarith : (0 : ℚ) < ∏ q ∈ Q, ((q : ℚ) / (q + 1))) (by norm_num : (0 : ℚ) < 9 / 8)).mpr
  norm_num only
  exact hprod

set_option maxHeartbeats 1000000 in
theorem balance_impossible_of_reciprocal_sum
    (m : ℕ) (Q : Finset ℕ) (hm : 8 ≤ m) (hp : ∀ q ∈ Q, q.Prime)
    (E : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q))
    (hsum : (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) ≤ 1 / 9) : False := by
  have hprod0 : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) := by
    apply Finset.prod_pos
    intro q hq
    exact_mod_cast (hp q hq).pos
  have hh := product_bound Q (fun q hq => (hp q hq).pos) hsum
  rw [Finset.prod_div_distrib] at hh
  have hu : (∏ q ∈ Q, ((q : ℚ) + 1)) ≤ (9 / 8) * (∏ q ∈ Q, (q : ℚ)) :=
    (div_le_iff₀ hprod0).mp hh
  have hE : ((2 : ℚ) ^ m + 1) * 2097152 * (∏ q ∈ Q, ((q : ℚ) + 1)) =
      (2 : ℚ) ^ (m + 1) * 1186569 * (∏ q ∈ Q, (q : ℚ)) := by
    have hh := congrArg (fun x : ℕ => (x : ℚ)) E
    push_cast at hh
    exact hh
  rw [pow_succ] at hE
  have ht : (256 : ℚ) ≤ (2 : ℚ) ^ m := by
    have hn : (2 : ℕ) ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast hn
  have hmulu := mul_le_mul_of_nonneg_left hu
    (by positivity : (0 : ℚ) ≤ ((2 : ℚ) ^ m + 1) * 2097152)
  have hpos : (0 : ℚ) < (110736 * (2 : ℚ) ^ m - 18874368) *
      (∏ q ∈ Q, (q : ℚ)) := mul_pos (by nlinarith) hprod0
  nlinarith

end LeastPrimePotential

namespace NodeBound

def weight (p : ℕ) : ℚ :=
  if p = 2 then 0 else
  if p = 3 then 1 / 112 else
  if p = 19 then 1 / 24 else
  if p = 37 then 1 / 72 else
  if p = 47 then 1 / 375 else
  if p = 53 then 1 / 136 else
  if p = 71 then 1 / 275 else
  if p = 73 then 1 / 4500 else
  if p = 127 then 1 / 10000 else
  if p = 191 then 1 / 300 else
  if p = 211 then 1 / 390 else
  if p = 283 then 1 / 10000 else
  if p = 421 then 1 / 6400 else
  if p < 37 then 1 else 1 / ((p : ℚ) - 1)

def smallBound (q : ℕ) : Prop :=
  37 ≤ q → q.Prime → q ≠ 47 → q ≠ 127 → q ≠ 8191 →
    1 / ((q : ℚ) + 1) + weight q ≤ LeastPrimePotential.pot weight (q + 1)

theorem weight_large {p : ℕ} (hp : 421 < p) : weight p = 1 / ((p : ℚ) - 1) := by
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have h19 : p ≠ 19 := by omega
  have h37 : p ≠ 37 := by omega
  have h47 : p ≠ 47 := by omega
  have h53 : p ≠ 53 := by omega
  have h71 : p ≠ 71 := by omega
  have h73 : p ≠ 73 := by omega
  have h127 : p ≠ 127 := by omega
  have h191 : p ≠ 191 := by omega
  have h211 : p ≠ 211 := by omega
  have h283 : p ≠ 283 := by omega
  have h421 : p ≠ 421 := by omega
  have hlt : ¬ p < 37 := by omega
  simp only [weight, if_neg h2, if_neg h3, if_neg h19, if_neg h37,
    if_neg h47, if_neg h53, if_neg h71, if_neg h73, if_neg h127,
    if_neg h191, if_neg h211, if_neg h283, if_neg h421, if_neg hlt]

set_option maxHeartbeats 5000000 in
theorem weight_small_table : ∀ p : Fin 422, p.val ≠ 2 → 1 / 10000 ≤ weight p := by
  decide +kernel

theorem weight_small {p : ℕ} (hp : p ≠ 2) (hbound : p ≤ 421) :
    1 / 10000 ≤ weight p :=
  weight_small_table ⟨p, by omega⟩ hp

theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  by_cases hp : p = 2
  · subst p
    norm_num [weight]
  by_cases hb : p ≤ 421
  · have hh := weight_small hp hb
    linarith
  · rw [weight_large (by omega)]
    have hh : (421 : ℚ) < p := by exact_mod_cast Nat.lt_of_not_ge hb
    exact div_nonneg (by norm_num) (by linarith)

theorem next_node_le {q r : ℕ} (hq : 20001 ≤ q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hsize : 2 * r ≤ q + 1) :
    1 / ((q : ℚ) + 1) + weight q ≤ weight r := by
  rw [weight_large (by omega)]
  have hqq : (20001 : ℚ) ≤ q := by exact_mod_cast hq
  have hrr : (2 : ℚ) ≤ r := by exact_mod_cast hr.two_le
  have hsz : (2 : ℚ) * r ≤ q + 1 := by exact_mod_cast hsize
  have hleft : 1 / ((q : ℚ) + 1) ≤ 1 / ((q : ℚ) - 1) := by
    apply one_div_le_one_div_of_le (by linarith : (0 : ℚ) < q - 1)
    linarith
  have hsum : 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) - 1) ≤ 2 / ((q : ℚ) - 1) := by
    calc
      _ ≤ 1 / ((q : ℚ) - 1) + 1 / ((q : ℚ) - 1) := add_le_add hleft (le_refl _)
      _ = 2 / ((q : ℚ) - 1) := by rw [← add_div]; norm_num
  apply hsum.trans
  by_cases hrsmall : r ≤ 421
  · apply le_trans _ (weight_small hr2 hrsmall)
    apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < q - 1) (by norm_num : (0 : ℚ) < 10000)).mpr
    linarith
  · rw [weight_large (by omega)]
    apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < q - 1) (by linarith : (0 : ℚ) < r - 1)).mpr
    linarith

theorem large_bound {q : ℕ} (hq : 20001 ≤ q) (hprime : q.Prime)
    (hpow : ∀ k : ℕ, q + 1 ≠ 2 ^ k)
    (hpot : ∀ r : ℕ, r.Prime → r ∣ q + 1 → weight r ≤ LeastPrimePotential.pot weight (q + 1)) :
    1 / ((q : ℚ) + 1) + weight q ≤ LeastPrimePotential.pot weight (q + 1) := by
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (by omega : q + 1 ≠ 0) 2 (by decide)
  have ht1 : t ≠ 1 := by
    intro hh
    apply hpow k
    simpa [hh] using he
  obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht1
  have hr2 : r ≠ 2 := by
    intro hh
    subst r
    exact ht hrt
  have hrd : r ∣ q + 1 := by
    rw [he]
    exact dvd_mul_of_dvd_right hrt _
  have h2d : 2 ∣ q + 1 := by
    obtain ⟨s, hs⟩ := hprime.odd_of_ne_two (by omega)
    exact ⟨s + 1, by omega⟩
  have hc : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hsize : 2 * r ≤ q + 1 := Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2d hrd)
  exact (next_node_le hq hr hr2 hsize).trans (hpot r hr hrd)


end NodeBound

namespace MersenneTail

theorem half_sum_range_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℚ) ^ k) ≤ 2 := by
  have he : (∑ k ∈ Finset.range N, (1 / 2 : ℚ) ^ k) =
      2 - 2 * (1 / 2 : ℚ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [he]
  have hp : 0 ≤ (1 / 2 : ℚ) ^ N := by positivity
  linarith

theorem half_sum_finset_le (S : Finset ℕ) :
    (∑ k ∈ S, (1 / 2 : ℚ) ^ k) ≤ 2 := by
  have hsub : S ⊆ Finset.range (S.sup id + 1) := by
    intro k hk
    apply Finset.mem_range.mpr
    have hh := Finset.le_sup (f := id) hk
    exact Nat.lt_succ_of_le hh
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intros
    positivity)).trans (half_sum_range_le _)

theorem half_sum_finset_tail (S : Finset ℕ) (hS : ∀ k ∈ S, 13 ≤ k) :
    (∑ k ∈ S, (1 / 2 : ℚ) ^ k) ≤ 1 / 4096 := by
  have hi : Set.InjOn (fun k : ℕ => k - 13) S := by
    intro a ha b hb hab
    have h1 := hS a ha
    have h2 := hS b hb
    change a - 13 = b - 13 at hab
    omega
  have he : (∑ k ∈ S, (1 / 2 : ℚ) ^ k) =
      (1 / 2 : ℚ) ^ 13 * ∑ k ∈ S.image (fun k => k - 13), (1 / 2 : ℚ) ^ k := by
    rw [Finset.sum_image hi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hn : 13 + (k - 13) = k := by have := hS k hk; omega
    rw [← pow_add, hn]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (half_sum_finset_le (S.image (fun k => k - 13)))
    (by norm_num : 0 ≤ (1 / 2 : ℚ) ^ 13)
  norm_num at hh ⊢
  exact hh

theorem mersenne_exponent_seven_or_large (q k : ℕ) (hq : q.Prime)
    (hlo : 37 ≤ q) (he : q + 1 = 2 ^ k) : k = 7 ∨ 13 ≤ k := by
  by_cases hk : 13 ≤ k
  · exact Or.inr hk
  left
  have heq : q = 2 ^ k - 1 := by omega
  subst q
  have hlt : k < 13 := by omega
  interval_cases k <;> first | rfl | omega | norm_num at hq

theorem mersenne_127_or_large (q : ℕ) (hq : q.Prime) (hlo : 37 ≤ q)
    (hpow : ∃ k : ℕ, q + 1 = 2 ^ k) : q = 127 ∨ 8191 ≤ q := by
  obtain ⟨k, he⟩ := hpow
  rcases mersenne_exponent_seven_or_large q k hq hlo he with hk | hk
  · left
    rw [hk] at he
    norm_num at he
    omega
  · right
    have hn : 8192 ≤ 2 ^ k := by
      calc
        8192 = 2 ^ 13 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

set_option maxHeartbeats 1000000 in
theorem mersenne_power_weight_le (k : ℕ) (hk : 13 ≤ k) :
    (1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) ≤ 3 * (1 / 2 : ℚ) ^ k := by
  have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ k := by
    calc
      (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
  have hp : 0 < (2 : ℚ) ^ k := by positivity
  have hm : 0 < (2 : ℚ) ^ k - 2 := by linarith only [h4]
  have hd : 1 / ((2 : ℚ) ^ k - 2) ≤ 2 / (2 : ℚ) ^ k := by
    apply (div_le_div_iff₀ hm hp).mpr
    linarith only [h4]
  rw [one_div_pow]
  calc
    1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2) ≤
        1 / (2 : ℚ) ^ k + 2 / (2 : ℚ) ^ k := add_le_add le_rfl hd
    _ = 3 * (1 / (2 : ℚ) ^ k) := by rw [← add_div]; norm_num [div_eq_mul_inv]

theorem mersenne_exponent_sum_le (S : Finset ℕ)
    (hS : ∀ k ∈ S, k = 7 ∨ 13 ≤ k) :
    (∑ k ∈ S, if k = 7 then (1 / 128 + 1 / 10000 : ℚ)
      else 1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) ≤ 1 / 100 := by
  let T := S.erase 7
  have hT : ∀ k ∈ T, 13 ≤ k := by
    intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk7, hkS⟩
    exact (hS k hkS).resolve_left hk7
  have ht : (∑ k ∈ T, (1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2))) ≤ 3 / 4096 := by
    calc
      _ ≤ ∑ k ∈ T, 3 * (1 / 2 : ℚ) ^ k :=
        Finset.sum_le_sum (fun k hk => mersenne_power_weight_le k (hT k hk))
      _ = 3 * ∑ k ∈ T, (1 / 2 : ℚ) ^ k := (Finset.mul_sum ..).symm
      _ ≤ 3 * (1 / 4096 : ℚ) := mul_le_mul_of_nonneg_left (half_sum_finset_tail T hT) (by norm_num)
      _ = 3 / 4096 := by norm_num
  have hzero : (0 : ℚ) ≤ 1 / 128 + 1 / 10000 := by norm_num
  by_cases h7 : 7 ∈ S
  · rw [← Finset.sum_erase_add _ _ h7]
    simp only [ite_true]
    have hh : (∑ k ∈ S.erase 7, if k = 7 then (1 / 128 + 1 / 10000 : ℚ)
      else 1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) =
      ∑ k ∈ T, (1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_neg (Finset.mem_erase.mp hk).1]
    rw [hh]
    linarith
  · have he : T = S := Finset.erase_eq_self.mpr h7
    have hh : (∑ k ∈ S, if k = 7 then (1 / 128 + 1 / 10000 : ℚ)
      else 1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) =
      ∑ k ∈ T, (1 / (2 : ℚ) ^ k + 1 / ((2 : ℚ) ^ k - 2)) := by
      rw [he]
      apply Finset.sum_congr rfl
      intro k hk
      have hk7 : k ≠ 7 := by
        intro hk7
        subst k
        exact h7 hk
      rw [if_neg hk7]
    rw [hh]
    linarith

theorem mersenne_sum_le (M : Finset ℕ) (W : ℕ → ℚ)
    (hp : ∀ q ∈ M, q.Prime) (hlo : ∀ q ∈ M, 37 ≤ q)
    (hpow : ∀ q ∈ M, ∃ k : ℕ, q + 1 = 2 ^ k)
    (h127 : W 127 = 1 / 10000)
    (hW : ∀ q ∈ M, q ≠ 127 → W q = 1 / ((q : ℚ) - 1)) :
    (∑ q ∈ M, (1 / ((q : ℚ) + 1) + W q)) ≤ 1 / 100 := by
  classical
  let e : ℕ → ℕ := fun q => if hq : q ∈ M then Classical.choose (hpow q hq) else 0
  have he : ∀ q ∈ M, q + 1 = 2 ^ e q := by
    intro q hq
    simpa only [e, dif_pos hq] using Classical.choose_spec (hpow q hq)
  have hi : Set.InjOn e M := by
    intro q hq r hr heq
    have hqeq := he q hq
    have hreq := he r hr
    rw [heq] at hqeq
    omega
  have hS : ∀ k ∈ M.image e, k = 7 ∨ 13 ≤ k := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    exact mersenne_exponent_seven_or_large q (e q) (hp q hq) (hlo q hq) (he q hq)
  have hsum := mersenne_exponent_sum_le (M.image e) hS
  rw [Finset.sum_image hi] at hsum
  have hterm : ∀ q ∈ M, 1 / ((q : ℚ) + 1) + W q =
      if e q = 7 then (1 / 128 + 1 / 10000 : ℚ)
      else 1 / (2 : ℚ) ^ e q + 1 / ((2 : ℚ) ^ e q - 2) := by
    intro q hq
    have hnat := he q hq
    have hrat : (q : ℚ) + 1 = (2 : ℚ) ^ e q := by exact_mod_cast hnat
    by_cases hk7 : e q = 7
    · rw [if_pos hk7]
      rw [hk7] at hnat
      norm_num at hnat
      have hq127 : q = 127 := by omega
      subst q
      rw [h127]
      norm_num
    · rw [if_neg hk7]
      have hk13 : 13 ≤ e q :=
        (hS (e q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)).resolve_left hk7
      have hn : 8192 ≤ 2 ^ e q := by
        calc
          8192 = 2 ^ 13 := by norm_num
          _ ≤ 2 ^ e q := Nat.pow_le_pow_right (by norm_num) hk13
      have hq127 : q ≠ 127 := by omega
      rw [hW q hq hq127, hrat]
      have hh : (q : ℚ) - 1 = (2 : ℚ) ^ e q - 2 := by linarith
      rw [hh]
  have heq : (∑ q ∈ M, (1 / ((q : ℚ) + 1) + W q)) =
      ∑ q ∈ M, if e q = 7 then (1 / 128 + 1 / 10000 : ℚ)
        else 1 / (2 : ℚ) ^ e q + 1 / ((2 : ℚ) ^ e q - 2) :=
    Finset.sum_congr rfl hterm
  rw [heq]
  exact hsum

end MersenneTail

namespace ResidualPrime37

open LeastPrimePotential NodeBound MersenneTail
open scoped BigOperators

def extra47 : ℚ := 47 / 2000 - 1 / 112

theorem extra47_nonneg : 0 ≤ extra47 := by norm_num [extra47]

theorem node47 :
    1 / ((47 : ℚ) + 1) + weight 47 = pot weight 48 + extra47 := by
  decide +kernel

theorem node_bound (hsmall : ∀ q : Fin 20001, smallBound q)
    {q : ℕ} (hlo : 37 ≤ q) (hp : q.Prime) (h47 : q ≠ 47)
    (hpow : ∀ k : ℕ, q + 1 ≠ 2 ^ k) :
    1 / ((q : ℚ) + 1) + weight q ≤ pot weight (q + 1) := by
  by_cases hbig : 20001 ≤ q
  · exact large_bound hbig hp hpow (fun r hr hd =>
      pot_ge_prime weight weight_nonneg (Nat.succ_ne_zero q) hr hd)
  · have h127 : q ≠ 127 := by
      intro he
      subst q
      exact hpow 7 (by norm_num)
    have h8191 : q ≠ 8191 := by
      intro he
      subst q
      exact hpow 13 (by norm_num)
    exact hsmall ⟨q, by omega⟩ hlo hp h47 h127 h8191

theorem source257 (m : ℕ) (hphase : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  have hm : m = 16 * (m / 16) + 8 := by
    have h := Nat.div_add_mod m 16
    omega
  have hmod : 2 ^ (16 * (m / 16)) % 257 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  apply Nat.dvd_of_mod_eq_zero
  rw [hm, pow_add, Nat.add_mod, Nat.mul_mod, hmod]
  norm_num

set_option maxHeartbeats 2000000 in
theorem reciprocal_sum_le (hsmall : ∀ q : Fin 20001, smallBound q)
    (m : ℕ) (Q : Finset ℕ) (hphase : m % 16 = 8)
    (hp : ∀ q ∈ Q, q.Prime) (hlo : ∀ q ∈ Q, 37 ≤ q)
    (E : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q)) :
    (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) ≤ 1 / 9 := by
  classical
  let M := Q.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  have hMsub : M ⊆ Q := Finset.filter_subset _ _
  have hMpow : ∀ q ∈ M, ∃ k : ℕ, q + 1 = 2 ^ k := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have htail : (∑ q ∈ M, (1 / ((q : ℚ) + 1) + weight q)) ≤ 1 / 100 := by
    apply mersenne_sum_le M weight (fun q hq => hp q (hMsub hq))
      (fun q hq => hlo q (hMsub hq)) hMpow
    · norm_num [weight]
    · intro q hq h127
      have hlarge := (mersenne_127_or_large q (hp q (hMsub hq))
        (hlo q (hMsub hq)) (hMpow q hq)).resolve_left h127
      exact weight_large (by omega)
  have hterm : ∀ q ∈ Q,
      1 / ((q : ℚ) + 1) + weight q ≤ pot weight (q + 1) +
        (if q = 47 then extra47 else 0) +
        (if ∃ k : ℕ, q + 1 = 2 ^ k then 1 / ((q : ℚ) + 1) + weight q else 0) := by
    intro q hq
    by_cases hpow : ∃ k : ℕ, q + 1 = 2 ^ k
    · rw [if_pos hpow]
      have hpot := pot_nonneg weight weight_nonneg (q + 1)
      have hextra : 0 ≤ if q = 47 then extra47 else 0 := by
        split_ifs <;> first | exact extra47_nonneg | exact le_refl 0
      linarith
    · rw [if_neg hpow, add_zero]
      by_cases h47 : q = 47
      · subst q
        rw [if_pos rfl]
        exact node47.le
      · rw [if_neg h47, add_zero]
        exact node_bound hsmall (hlo q hq) (hp q hq) h47
          (fun k hk => hpow ⟨k, hk⟩)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib] at hsum
  have h47sum : (∑ q ∈ Q, if q = 47 then extra47 else 0) ≤ extra47 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_refl _ | exact extra47_nonneg
  have hMsum : (∑ q ∈ Q, if ∃ k : ℕ, q + 1 = 2 ^ k
      then 1 / ((q : ℚ) + 1) + weight q else 0) ≤ 1 / 100 := by
    rw [← Finset.sum_filter]
    exact htail
  have hbudget := balance_budget weight weight_nonneg (by norm_num [weight])
    m Q hp (source257 m hphase) E
  rw [Finset.sum_sub_distrib] at hbudget
  have htotal : 5 * weight 3 + weight 19 + extra47 + 1 / 100 ≤ (1 / 9 : ℚ) := by
    norm_num [weight, extra47]
  linarith

theorem impossible (hsmall : ∀ q : Fin 20001, smallBound q)
    (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m) (hphase : m % 16 = 8)
    (hp : ∀ q ∈ Q, q.Prime) (hlo : ∀ q ∈ Q, 37 ≤ q)
    (E : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q)) : False := by
  exact balance_impossible_of_reciprocal_sum m Q (by omega) hp E
    (reciprocal_sum_le hsmall m Q hphase hp hlo E)

end ResidualPrime37
namespace NodeFinite

theorem pot_list (W : ℕ → ℚ) (n : ℕ) :
    LeastPrimePotential.pot W n = (n.primeFactorsList.map W).sum := by
  calc
    _ = n.factorization.sum (fun p e => e • W p) := by
      simp only [LeastPrimePotential.pot, nsmul_eq_mul]
    _ = (n.factorization.mapDomain W).toMultiset.sum := by
      rw [Finsupp.sum_toMultiset, Finsupp.sum_mapDomain_index]
      · intro b
        simp
      · intro b m r
        exact add_nsmul b m r
    _ = (n.factorization.toMultiset.map W).sum := by
      rw [Finsupp.toMultiset_map]
    _ = (n.primeFactorsList.map W).sum := by
      rw [Nat.factorization_eq_primeFactorsList_multiset,
        Multiset.toFinsupp_toMultiset]
      simp

def bad : Finset ℕ := {63, 93, 95, 105, 141, 145, 187, 253, 255, 291, 375, 381, 507, 511, 565, 583, 841, 1015, 1023, 1131, 1167, 1683, 2031, 2047, 2263, 2335, 3367, 4063, 4095, 4527, 4671, 6735, 8127, 9055, 16255, 16383, 18111}

def trialFactorAux : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, k =>
      if n < k * k then n else if k ∣ n then k else trialFactorAux f n (k + 2)

theorem trialFactorAux_eq (f n k : ℕ) (hn : n < (k + 2 * f) * (k + 2 * f)) :
    trialFactorAux f n k = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
      have hn' : n < k * k := by simpa using hn
      rw [trialFactorAux, Nat.minFacAux, if_pos hn']
  | succ f ih =>
      rw [trialFactorAux, Nat.minFacAux]
      split_ifs with hlt hdiv
      · rfl
      · rfl
      · apply ih
        convert hn using 1; congr 1 <;> omega

def trialFactor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else trialFactorAux n n 3

theorem trialFactor_eq (n : ℕ) : trialFactor n = n.minFac := by
  rw [trialFactor, Nat.minFac]
  split_ifs
  · rfl
  · exact trialFactorAux_eq n n 3 (by nlinarith)

def fastFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n ≤ 1 then [] else trialFactor n :: fastFactors f (n / trialFactor n)

theorem fastFactors_eq (f n : ℕ) (hn : n < 2 ^ f) :
    fastFactors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero =>
      have hn0 : n = 0 := by norm_num at hn; omega
      subst n
      simp [fastFactors]
  | succ f ih =>
      rcases n with _ | n
      · simp [fastFactors]
      rcases n with _ | n
      · simp [fastFactors]
      have hp : (n + 2).minFac.Prime := Nat.minFac_prime (by omega)
      have hd : (n + 2) / (n + 2).minFac < 2 ^ f := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        calc
          n + 2 < 2 ^ (f + 1) := hn
          _ = 2 ^ f * 2 := by rw [pow_succ]
          _ ≤ 2 ^ f * (n + 2).minFac := Nat.mul_le_mul_left _ hp.two_le
      change (if n + 2 ≤ 1 then [] else trialFactor (n + 2) ::
        fastFactors f ((n + 2) / trialFactor (n + 2))) = (n + 2).primeFactorsList
      rw [if_neg (by omega), trialFactor_eq, Nat.primeFactorsList]
      exact congrArg (List.cons _) (ih _ hd)

def checkOne (q : ℕ) : Bool := decide
  (37 ≤ q → q % 2 = 1 → q ∉ bad → q ≠ 47 → q ≠ 127 → q ≠ 8191 →
    1 / ((q : ℚ) + 1) + NodeBound.weight q ≤
      ((fastFactors 16 (q + 1)).map NodeBound.weight).sum)

def checkRange (start count : ℕ) : Bool :=
  (List.range' start count).all checkOne

theorem checkRange_join (s a b : ℕ)
    (h1 : checkRange s a = true) (h2 : checkRange (s + a) b = true) :
    checkRange s (a + b) = true := by
  unfold checkRange at *
  rw [← List.range'_append_1, List.all_append, h1, h2]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check00 : checkRange 0 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check01 : checkRange 512 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check02 : checkRange 1024 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check03 : checkRange 1536 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check04 : checkRange 2048 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check05 : checkRange 2560 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check06 : checkRange 3072 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check07 : checkRange 3584 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check08 : checkRange 4096 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check09 : checkRange 4608 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check10 : checkRange 5120 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check11 : checkRange 5632 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check12 : checkRange 6144 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check13 : checkRange 6656 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check14 : checkRange 7168 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check15 : checkRange 7680 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check16 : checkRange 8192 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check17 : checkRange 8704 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check18 : checkRange 9216 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check19 : checkRange 9728 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check20 : checkRange 10240 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check21 : checkRange 10752 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check22 : checkRange 11264 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check23 : checkRange 11776 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check24 : checkRange 12288 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check25 : checkRange 12800 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check26 : checkRange 13312 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check27 : checkRange 13824 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check28 : checkRange 14336 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check29 : checkRange 14848 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check30 : checkRange 15360 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check31 : checkRange 15872 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check32 : checkRange 16384 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check33 : checkRange 16896 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check34 : checkRange 17408 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check35 : checkRange 17920 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check36 : checkRange 18432 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check37 : checkRange 18944 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check38 : checkRange 19456 512 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem check39 : checkRange 19968 33 = true := by decide +kernel

theorem full_check : checkRange 0 20001 = true := by
  have h01 : checkRange 0 1024 = true :=
    checkRange_join 0 512 512 check00 check01
  have h02 : checkRange 0 1536 = true :=
    checkRange_join 0 1024 512 h01 check02
  have h03 : checkRange 0 2048 = true :=
    checkRange_join 0 1536 512 h02 check03
  have h04 : checkRange 0 2560 = true :=
    checkRange_join 0 2048 512 h03 check04
  have h05 : checkRange 0 3072 = true :=
    checkRange_join 0 2560 512 h04 check05
  have h06 : checkRange 0 3584 = true :=
    checkRange_join 0 3072 512 h05 check06
  have h07 : checkRange 0 4096 = true :=
    checkRange_join 0 3584 512 h06 check07
  have h08 : checkRange 0 4608 = true :=
    checkRange_join 0 4096 512 h07 check08
  have h09 : checkRange 0 5120 = true :=
    checkRange_join 0 4608 512 h08 check09
  have h10 : checkRange 0 5632 = true :=
    checkRange_join 0 5120 512 h09 check10
  have h11 : checkRange 0 6144 = true :=
    checkRange_join 0 5632 512 h10 check11
  have h12 : checkRange 0 6656 = true :=
    checkRange_join 0 6144 512 h11 check12
  have h13 : checkRange 0 7168 = true :=
    checkRange_join 0 6656 512 h12 check13
  have h14 : checkRange 0 7680 = true :=
    checkRange_join 0 7168 512 h13 check14
  have h15 : checkRange 0 8192 = true :=
    checkRange_join 0 7680 512 h14 check15
  have h16 : checkRange 0 8704 = true :=
    checkRange_join 0 8192 512 h15 check16
  have h17 : checkRange 0 9216 = true :=
    checkRange_join 0 8704 512 h16 check17
  have h18 : checkRange 0 9728 = true :=
    checkRange_join 0 9216 512 h17 check18
  have h19 : checkRange 0 10240 = true :=
    checkRange_join 0 9728 512 h18 check19
  have h20 : checkRange 0 10752 = true :=
    checkRange_join 0 10240 512 h19 check20
  have h21 : checkRange 0 11264 = true :=
    checkRange_join 0 10752 512 h20 check21
  have h22 : checkRange 0 11776 = true :=
    checkRange_join 0 11264 512 h21 check22
  have h23 : checkRange 0 12288 = true :=
    checkRange_join 0 11776 512 h22 check23
  have h24 : checkRange 0 12800 = true :=
    checkRange_join 0 12288 512 h23 check24
  have h25 : checkRange 0 13312 = true :=
    checkRange_join 0 12800 512 h24 check25
  have h26 : checkRange 0 13824 = true :=
    checkRange_join 0 13312 512 h25 check26
  have h27 : checkRange 0 14336 = true :=
    checkRange_join 0 13824 512 h26 check27
  have h28 : checkRange 0 14848 = true :=
    checkRange_join 0 14336 512 h27 check28
  have h29 : checkRange 0 15360 = true :=
    checkRange_join 0 14848 512 h28 check29
  have h30 : checkRange 0 15872 = true :=
    checkRange_join 0 15360 512 h29 check30
  have h31 : checkRange 0 16384 = true :=
    checkRange_join 0 15872 512 h30 check31
  have h32 : checkRange 0 16896 = true :=
    checkRange_join 0 16384 512 h31 check32
  have h33 : checkRange 0 17408 = true :=
    checkRange_join 0 16896 512 h32 check33
  have h34 : checkRange 0 17920 = true :=
    checkRange_join 0 17408 512 h33 check34
  have h35 : checkRange 0 18432 = true :=
    checkRange_join 0 17920 512 h34 check35
  have h36 : checkRange 0 18944 = true :=
    checkRange_join 0 18432 512 h35 check36
  have h37 : checkRange 0 19456 = true :=
    checkRange_join 0 18944 512 h36 check37
  have h38 : checkRange 0 19968 = true :=
    checkRange_join 0 19456 512 h37 check38
  have h39 : checkRange 0 20001 = true :=
    checkRange_join 0 19968 33 h38 check39
  exact h39

end NodeFinite


namespace NodeFinite

set_option maxHeartbeats 1000000 in
theorem bad_not_prime : ∀ q ∈ bad, ¬ q.Prime := by
  intro q hq
  simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 1000000 in
theorem small_test_of_check (hcheck : checkRange 0 20001 = true) :
    ∀ q : Fin 20001, NodeBound.smallBound q := by
  intro q hlo hp h47 h127 h8191
  have hodd : (q : ℕ) % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hbad : (q : ℕ) ∉ bad := by
    intro hmem
    exact bad_not_prime q hmem hp
  have hmem : (q : ℕ) ∈ List.range' 0 20001 :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, q.isLt⟩
  have hc : checkOne q = true := (List.all_eq_true.mp hcheck) q hmem
  have hh := of_decide_eq_true hc
  have hn : (q : ℕ) + 1 < 2 ^ 16 := by
    have hq := q.isLt
    norm_num
    omega
  rw [fastFactors_eq 16 ((q : ℕ) + 1) hn] at hh
  rw [pot_list]
  exact hh hlo hodd hbad h47 h127 h8191

end NodeFinite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3.H3 := by
  intro m Q hm hphase hp hbalance _ hlo
  exact ResidualPrime37.impossible
    (NodeFinite.small_test_of_check NodeFinite.full_check) m Q hm hphase
    (fun q hq => (hp q hq).1) hlo hbalance
