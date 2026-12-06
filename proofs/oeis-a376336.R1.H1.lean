import OMAReductions.R_oeis_a376336_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Ring.NegOnePow


namespace A376336Packed

open scoped BigOperators
open Finset.HasAntidiagonal

private theorem boundedDigits (b : ℤ) (i : ℕ) (d : ℕ → ℤ) (hb : 1 < b)
    (hd : ∀ k < i, 0 ≤ d k ∧ d k < b) :
    0 ≤ ∑ k ∈ Finset.range i, d k * b ^ k ∧ (∑ k ∈ Finset.range i, d k * b ^ k) < b ^ i := by
  have hp : 0 < b := by omega
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hl, hh⟩ := ih (fun k hk => hd k (by omega))
    obtain ⟨hi0, hi1⟩ := hd i (by omega)
    rw [Finset.sum_range_succ, pow_succ]
    refine ⟨add_nonneg hl (mul_nonneg hi0 (pow_nonneg hp.le i)), ?_⟩
    calc
      _ < b ^ i + d i * b ^ i := add_lt_add_of_lt_of_le hh le_rfl
      _ = (d i + 1) * b ^ i := by ring
      _ ≤ b * b ^ i := mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hp.le i)
      _ = b ^ i * b := mul_comm _ _

theorem digitInPackedSum (b : ℤ) (i : ℕ) (d : ℕ → ℤ) (hb : 1 < b)
    (hd : ∀ k ≤ i, 0 ≤ d k ∧ d k < b) :
    ((∑ k ∈ Finset.range (i + 1), d k * b ^ k) / b ^ i) % b = d i := by
  obtain ⟨hl, hu⟩ := boundedDigits b i d hb (fun k hk => hd k hk.le)
  have hz : b ^ i ≠ 0 := (pow_pos (by omega : 0 < b) i).ne'
  rw [Finset.sum_range_succ, Int.add_mul_ediv_right _ _ hz, Int.ediv_eq_zero_of_lt hl hu,
    zero_add, Int.emod_eq_of_lt (hd i le_rfl).1 (hd i le_rfl).2]

theorem truncatedEval (b : ℤ) (i : ℕ) (p : Polynomial ℤ) :
    p.eval b % b ^ (i + 1) = (∑ k ∈ Finset.range (i + 1), p.coeff k * b ^ k) % b ^ (i + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Int.add_emod, hp, hq]
    simp only [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
    exact (Int.add_emod _ _ _).symm
  | monomial n a =>
    rw [Polynomial.eval_monomial]
    by_cases h : n < i + 1
    · have hsum : (∑ k ∈ Finset.range (i + 1), (Polynomial.monomial n a).coeff k * b ^ k) =
          a * b ^ n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn
          simp [Polynomial.coeff_monomial, Ne.symm hkn]
        · intro hn
          exact (hn (Finset.mem_range.mpr h)).elim
      rw [hsum]
    · have hsum : (∑ k ∈ Finset.range (i + 1), (Polynomial.monomial n a).coeff k * b ^ k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkn : n ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [Polynomial.coeff_monomial, hkn]
      rw [hsum, Int.zero_emod]
      exact Int.emod_eq_zero_of_dvd ⟨a * b ^ (n - (i + 1)), by
        rw [show b ^ n = b ^ (i + 1) * b ^ (n - (i + 1)) by
          rw [← pow_add]; congr 1; omega]
        ring⟩

private theorem offset_eq_geom (b : ℤ) (i : ℕ) (hb : 1 < b) :
    (b ^ i - 1) / (b - 1) = ∑ k ∈ Finset.range i, b ^ k := by
  rw [← geom_sum_mul, Int.mul_ediv_cancel _ (by omega : b - 1 ≠ 0)]

theorem packedCoeff (b mid : ℤ) (i : ℕ) (p : Polynomial ℤ) (hb : 1 < b)
    (hd : ∀ k ≤ i, 0 ≤ p.coeff k + mid ∧ p.coeff k + mid < b) :
    ((((p.eval b + mid * ((b ^ (i + 1) - 1) / (b - 1))) % b ^ (i + 1)) / b ^ i) % b) =
      p.coeff i + mid := by
  let d := fun k => p.coeff k + mid
  have hs : (∑ k ∈ Finset.range (i + 1), p.coeff k * b ^ k) +
      mid * (∑ k ∈ Finset.range (i + 1), b ^ k) = ∑ k ∈ Finset.range (i + 1), d k * b ^ k := by
    simp only [d, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have ⟨hl, hh⟩ := boundedDigits b (i + 1) d hb (fun k hk => hd k (by omega))
  rw [offset_eq_geom b (i + 1) hb, Int.add_emod, truncatedEval, ← Int.add_emod, hs,
    Int.emod_eq_of_lt hl hh]
  exact digitInPackedSum b i d hb hd

private theorem digit_mod (b w : ℤ) (i : ℕ) (hb : 1 < b) :
    ((w % b ^ (i + 1)) / b ^ i) % b = (w / b ^ i) % b := by
  have hz : b ^ i ≠ 0 := (pow_pos (by omega : 0 < b) _).ne'
  have he : w % b ^ (i + 1) + (w / b ^ (i + 1) * b) * b ^ i = w := by
    rw [mul_assoc, ← pow_succ', Int.emod_add_ediv_mul]
  calc
    _ = ((w % b ^ (i + 1)) / b ^ i + (w / b ^ (i + 1)) * b) % b :=
      (Int.add_mul_emod_self_right ..).symm
    _ = _ := by rw [← Int.add_mul_ediv_right _ _ hz, he]

theorem packedWideCoeff (b mid : ℤ) (i count : ℕ) (p : Polynomial ℤ) (hb : 1 < b)
    (hi : i < count) (hd : ∀ k ≤ i, 0 ≤ p.coeff k + mid ∧ p.coeff k + mid < b) :
    ((((p.eval b + mid * ((b ^ count - 1) / (b - 1))) % b ^ count) / b ^ i) % b) =
      p.coeff i + mid := by
  let w := (p.eval b + mid * ((b ^ count - 1) / (b - 1))) % b ^ count
  change (w / b ^ i) % b = _
  rw [← digit_mod b w i hb]
  have he : w % b ^ (i + 1) =
      (p.eval b + mid * ((b ^ (i + 1) - 1) / (b - 1))) % b ^ (i + 1) := by
    dsimp only [w]
    rw [Int.emod_emod_of_dvd _ (pow_dvd_pow b (by omega : i + 1 ≤ count)),
      offset_eq_geom b count hb, offset_eq_geom b (i + 1) hb]
    have hsub : Finset.range (i + 1) ⊆ Finset.range count := Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_sdiff hsub, mul_add, add_left_comm]
    have hdiv : b ^ (i + 1) ∣ mid * ∑ k ∈ Finset.range count \ Finset.range (i + 1), b ^ k := by
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro k hk
      exact pow_dvd_pow b (by have := (Finset.mem_sdiff.mp hk).2; simp only [Finset.mem_range, not_lt] at this; exact this)
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, mul_comm (b ^ (i + 1)) q, add_comm, Int.add_mul_emod_self_right]
  rw [he]
  exact packedCoeff b mid i p hb hd

set_option maxHeartbeats 600000 in
theorem coeffPowerBound (p : Polynomial ℤ) (count : ℕ)
    (hp : ∀ i < count, Int.natAbs (p.coeff i) ≤ 1) (j i : ℕ) (hi : i < count) :
    |(p ^ j).coeff i| ≤ (count : ℤ) ^ j := by
  induction j generalizing i with
  | zero =>
    rcases i with _ | i <;> simp [Polynomial.coeff_one]
  | succ j ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    calc
      _ ≤ ∑ t ∈ antidiagonal i, |(p ^ j).coeff t.1 * p.coeff t.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ antidiagonal i, (count : ℤ) ^ j := by
        apply Finset.sum_le_sum
        intro t ht
        have he := mem_antidiagonal.mp ht
        have h1 := ih t.1 (by omega)
        have h2 : |p.coeff t.2| ≤ 1 := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hp t.2 (by omega)
        rw [abs_mul, ← mul_one ((count : ℤ) ^ j)]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (i + 1 : ℤ) * (count : ℤ) ^ j := by simp [Finset.Nat.card_antidiagonal]
      _ ≤ (count : ℤ) * (count : ℤ) ^ j := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = _ := mul_comm _ _

end A376336Packed


namespace A376336Euler

open Filter
open scoped BigOperators Polynomial PowerSeries

abbrev eulerIndices : Finset ℤ := Int.instLocallyFiniteOrder.finsetIcc (-126 : ℤ) 126

/-- The finite Euler polynomial containing every term of degree at most 23562. -/
noncomputable def eulerPoly : ℤ[X] :=
  ∑ k ∈ A376336Euler.eulerIndices, Polynomial.monomial (pentagonal k) (k.negOnePow : ℤ)

private theorem bounded_index {k : ℤ} (h : pentagonal k ≤ 23562) :
    k ∈ A376336Euler.eulerIndices := by
  change k ∈ Finset.Icc (-126 : ℤ) 126
  rw [Finset.mem_Icc]
  constructor
  · by_contra! hlow
    have hlt : pentagonal (-126) < pentagonal k :=
      pentagonal_strictAntiOn (show k ∈ Set.Iic 0 by change k ≤ 0; omega)
        (by decide : (-126 : ℤ) ∈ Set.Iic 0) hlow
    have hb : 23562 ≤ pentagonal (-126) := by decide
    omega
  · by_contra! hhigh
    have hlt : pentagonal 126 < pentagonal k :=
      pentagonal_strictMonoOn (by decide : (126 : ℤ) ∈ Set.Ici 0)
        (show k ∈ Set.Ici 0 by change 0 ≤ k; omega) hhigh
    have hb : 23562 ≤ pentagonal 126 := by decide
    omega

private theorem coeff_euler (i : ℕ) (hi : i ≤ 23562) :
    eulerPoly.coeff i = (PowerSeries.pentagonalSeries ℤ).coeff i := by
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := bounded_index hi
    calc
      eulerPoly.coeff (pentagonal k) = (k.negOnePow : ℤ) := by
        simp [eulerPoly, Polynomial.coeff_monomial, hk]
      _ = _ := by
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
        rfl
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h, eulerPoly, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [Polynomial.coeff_monomial, if_neg (fun eq => h ⟨k, eq⟩)]

theorem coeff_abs_le (i : ℕ) (hi : i ≤ 23562) : Int.natAbs (eulerPoly.coeff i) ≤ 1 := by
  rw [coeff_euler i hi]
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with hk | hk
    · simp [Int.negOnePow_even _ hk]
    · simp [Int.negOnePow_odd _ hk]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]
    decide

private theorem coeff_prod_range (m i : ℕ) (hi : i < m) :
    (∏ j ∈ Finset.range m, (1 - PowerSeries.X ^ (j + 1) : ℤ⟦X⟧)).coeff i =
      (PowerSeries.pentagonalSeries ℤ).coeff i := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  let s := t ∪ Finset.range m
  have hr : Finset.range m ⊆ s := Finset.subset_union_right
  have hlarge := ht s Finset.subset_union_left
  rw [← Finset.prod_sdiff hr, mul_comm,
    PowerSeries.coeff_mul_prod_one_sub_of_lt_order] at hlarge
  · exact hlarge
  · intro j hj
    have hjm : m ≤ j := Nat.le_of_not_gt (fun h => (Finset.mem_sdiff.1 hj).2 (Finset.mem_range.2 h))
    rw [PowerSeries.order_X_pow, Nat.cast_lt]
    omega

private theorem coeff_pow_agree {p q : ℤ[X]} {n : ℕ}
    (h : ∀ i ≤ n, p.coeff i = q.coeff i) (e : ℕ) :
    ∀ i ≤ n, (p ^ e).coeff i = (q ^ e).coeff i := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro i hi
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    have hsum : ij.1 + ij.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    rw [ih _ (by omega), h _ (by omega)]

theorem tau_eq (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 23563) :
    OMA.S_oeis_a376336.tau m = (eulerPoly ^ 24).coeff (m - 1) := by
  let q : ℤ[X] := ∏ j ∈ Finset.Icc 1 m, (1 - Polynomial.X ^ j)
  have hq : (q : ℤ⟦X⟧) = ∏ j ∈ Finset.range m, (1 - PowerSeries.X ^ (j + 1)) := by
    change Polynomial.coeToPowerSeries.ringHom q = _
    dsimp only [q]
    rw [map_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [add_comm]
  have hcoeff : ∀ i ≤ m - 1, q.coeff i = eulerPoly.coeff i := by
    intro i hi
    rw [← Polynomial.coeff_coe, hq, coeff_prod_range m i (by omega), coeff_euler i (by omega)]
  rw [OMA.S_oeis_a376336.tau, Finset.prod_pow]
  exact coeff_pow_agree hcoeff 24 _ le_rfl

end A376336Euler


namespace A376336Numeric

open scoped BigOperators

def size : ℕ := 23563
def radix : ℤ := 2 ^ 384
def tauMidpoint : ℤ := 2 ^ 383
def modulus : ℤ := radix ^ size

def evalEuler : ℤ :=
  ∑ k ∈ A376336Euler.eulerIndices, (k.negOnePow : ℤ) * radix ^ pentagonal k

private def step (a b : ℤ) : ℤ := (a * b) % modulus

def exponent24 (a : ℤ) : ℤ :=
  let x := a % modulus
  let x3 := step (step x x) x
  let x6 := step x3 x3
  let x12 := step x6 x6
  step x12 x12

private theorem step_mod (a b : ℤ) : step (a % modulus) (b % modulus) = (a * b) % modulus :=
  (Int.mul_emod a b modulus).symm

theorem exponent24_eq (a : ℤ) : exponent24 a = a ^ 24 % modulus := by
  have h2 : step (a % modulus) (a % modulus) = a ^ 2 % modulus := by
    rw [step_mod, pow_two]
  have h3 : step (a ^ 2 % modulus) (a % modulus) = a ^ 3 % modulus := by
    rw [step_mod]
    exact congrArg (· % modulus) (pow_succ a 2).symm
  have sq (j : ℕ) : step (a ^ j % modulus) (a ^ j % modulus) = a ^ (j + j) % modulus := by
    rw [step_mod, pow_add]
  simp only [exponent24, h2, h3, sq]

def offset : ℤ := tauMidpoint * ((modulus - 1) / (radix - 1))

def pack : ℤ := (exponent24 evalEuler + offset) % modulus

theorem pack_eq : pack = (evalEuler ^ 24 + offset) % modulus := by
  rw [pack, exponent24_eq, Int.add_emod, Int.emod_emod]
  exact (Int.add_emod _ _ _).symm

def readAt (word : ℤ) (m : ℕ) : ℤ := word / radix ^ (m - 1) % radix - tauMidpoint

end A376336Numeric
namespace A376336Finite

open A376336Euler A376336Packed A376336Numeric
open OMA.S_oeis_a376336

private theorem evalEuler_eq : eulerPoly.eval radix = evalEuler := by
  simp only [eulerPoly, evalEuler, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

private theorem read_tau (m : ℕ) (hm : 1 ≤ m) (hmmax : m ≤ size) : readAt pack m = tau m := by
  have hidx : m - 1 < size := by omega
  have hmid : (size : ℤ) ^ 24 < tauMidpoint := by decide
  have hbase : 2 * tauMidpoint = radix := by decide
  have hd : ∀ k ≤ m - 1, 0 ≤ (eulerPoly ^ 24).coeff k + tauMidpoint ∧
      (eulerPoly ^ 24).coeff k + tauMidpoint < radix := by
    intro k hk
    have hbound := coeffPowerBound eulerPoly size
      (fun i hi => coeff_abs_le i (by unfold size at hi; omega)) 24 k (hk.trans_lt hidx)
    have hpair := abs_le.mp hbound
    omega
  have h := packedWideCoeff radix tauMidpoint (m - 1) size (eulerPoly ^ 24) (by decide) hidx hd
  rw [Polynomial.eval_pow, evalEuler_eq] at h
  rw [readAt, pack_eq, offset, modulus, h, add_sub_cancel_right]
  exact (tau_eq m hm hmmax).symm

private def checked (word : ℤ) (n : ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest => (decide (1 ≤ m ∧ m ≤ n ^ 2 ∧ m ≤ size) &&
      decide (readAt word m % (n : ℤ) = 0)) && checked word (n + 1) rest

private theorem witnessSound (rows : List ℕ) (start : ℕ) (hc : checked pack start rows = true)
    (n : ℕ) (hl : start ≤ n) (hu : n < start + rows.length) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := by
  induction rows generalizing start with
  | nil => simp at hu; omega
  | cons m rest ih =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le hl with he | hlt
    · subst n
      refine ⟨m, hc.1.1.1, hc.1.1.2.1, Int.dvd_iff_emod_eq_zero.mpr ?_⟩
      rw [← read_tau m hc.1.1.1 hc.1.1.2.2]
      exact hc.1.2
    · simp only [List.length_cons] at hu
      exact ih (start + 1) hc.2 (by omega) (by omega)

private def indices1 : List ℕ := [1, 2, 2, 2, 5, 2, 3, 2, 3, 5, 8, 2, 7, 3, 5, 4, 239, 3, 89, 8, 3, 8, 4, 2, 25]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified1 : checked pack 1 indices1 = true := by decide +kernel
private theorem range1 (n : ℕ) (hl : 1 ≤ n) (hu : n < 26) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices1 1 verified1 n hl hu

private def indices26 : List ℕ := [7, 6, 3, 13, 5, 139, 4, 8, 239, 5, 3, 191, 89, 11, 8, 257, 3, 19, 8, 10, 4, 67, 6, 15, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified26 : checked pack 26 indices26 = true := by decide +kernel
private theorem range26 (n : ℕ) (hl : 26 ≤ n) (hu : n < 51) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices26 26 verified26 n hl hu

private def indices51 : List ℕ := [239, 7, 107, 6, 8, 6, 89, 13, 61, 8, 9, 139, 3, 4, 35, 8, 31, 239, 5, 5, 137, 6, 2069, 191, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified51 : checked pack 51 indices51 = true := by decide +kernel
private theorem range51 (n : ℕ) (hl : 51 ≤ n) (hu : n < 76) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices51 51 verified51 n hl hu

private def indices76 : List ℕ := [178, 19, 11, 25, 8, 9, 257, 227, 3, 239, 19, 26, 8, 59, 10, 7, 4, 278, 67, 89, 6, 863, 15, 24, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified76 : checked pack 76 indices76 = true := by decide +kernel
private theorem range76 (n : ℕ) (hl : 76 ≤ n) (hu : n < 101) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices76 76 verified76 n hl hu

private def indices101 : List ℕ := [269, 239, 797, 7, 5, 107, 223, 6, 243, 8, 191, 6, 1567, 89, 5, 26, 21, 61, 257, 8, 152, 18, 257, 139, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified101 : checked pack 101 indices101 = true := by decide +kernel
private theorem range101 (n : ℕ) (hl : 101 ≤ n) (hu : n < 126) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices101 101 verified101 n hl hu

private def indices126 : List ℕ := [3, 121, 8, 38, 35, 1051, 8, 89, 31, 15, 239, 331, 5, 239, 10, 134, 137, 56, 6, 59, 2069, 15, 191, 11, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified126 : checked pack 126 indices126 = true := by decide +kernel
private theorem range126 (n : ℕ) (hl : 126 ≤ n) (hu : n < 151) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices126 126 verified126 n hl hu

private def indices151 : List ℕ := [701, 178, 478, 19, 139, 11, 1667, 50, 107, 8, 5, 18, 97, 514, 8, 227, 463, 6, 77, 239, 89, 19, 463, 26, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified151 : checked pack 151 indices151 = true := by decide +kernel
private theorem range151 (n : ℕ) (hl : 151 ≤ n) (hu : n < 176) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices151 151 verified151 n hl hu

private def indices176 : List ℕ := [8, 122, 59, 625, 10, 701, 7, 9, 4, 955, 278, 757, 67, 6, 89, 5437, 8, 2549, 863, 35, 15, 359, 24, 1277, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified176 : checked pack 176 indices176 = true := by decide +kernel
private theorem range176 (n : ℕ) (hl : 176 ≤ n) (hu : n < 201) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices176 176 verified176 n hl hu

private def indices201 : List ℕ := [62, 269, 13, 239, 1285, 797, 9, 14, 712, 5, 4297, 107, 137, 223, 19, 6, 139, 243, 2069, 8, 461, 191, 577, 6, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified201 : checked pack 201 indices201 = true := by decide +kernel
private theorem range201 (n : ℕ) (hl : 201 ≤ n) (hu : n < 226) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices201 201 verified201 n hl hu

private def indices226 : List ℕ := [1567, 1663, 178, 4157, 5, 24, 26, 653, 21, 335, 122, 50, 257, 1789, 8, 16, 152, 18, 18, 15, 257, 623, 278, 227, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified226 : checked pack 226 indices226 = true := by decide +kernel
private theorem range226 (n : ℕ) (hl : 226 ≤ n) (hu : n < 251) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices226 226 verified226 n hl hu

private def indices251 : List ℕ := [571, 3, 19, 242, 239, 8, 1153, 38, 271, 35, 32, 1051, 23563, 8, 535, 89, 59, 31, 2351, 15, 1117, 239, 14, 331, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified251 : checked pack 251 indices251 = true := by decide +kernel
private theorem range251 (n : ℕ) (hl : 251 ≤ n) (hu : n < 276) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices251 251 verified251 n hl hu

private def indices276 : List ℕ := [10, 443, 239, 417, 10, 3911, 134, 83, 274, 89, 56, 257, 6, 3989, 59, 863, 2131, 2903, 15, 109, 191, 24, 11, 7, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified276 : checked pack 276 indices276 = true := by decide +kernel
private theorem range276 (n : ℕ) (hl : 276 ≤ n) (hu : n < 301) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices276 276 verified276 n hl hu

private def indices301 : List ℕ := [19, 701, 269, 178, 45, 478, 1129, 19, 797, 139, 173, 14, 5041, 1667, 10, 50, 1789, 107, 104, 8, 446, 5, 3433, 18, 175]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified301 : checked pack 301 indices301 = true := by decide +kernel
private theorem range301 (n : ℕ) (hl : 301 ≤ n) (hu : n < 326) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices301 301 verified301 n hl hu

private def indices326 : List ℕ := [97, 243, 514, 201, 8, 1051, 227, 382, 463, 155, 6, 149, 77, 2099, 239, 337, 89, 57, 38, 5, 463, 929, 26, 1163, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified326 : checked pack 326 indices326 = true := by decide +kernel
private theorem range326 (n : ℕ) (hl : 326 ≤ n) (hu : n < 351) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices326 326 verified326 n hl hu

private def indices351 : List ℕ := [33, 8, 839, 122, 269, 59, 257, 1250, 27, 10, 4231, 701, 152, 7, 2069, 18, 169, 4, 514, 955, 243, 278, 853, 757, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified351 : checked pack 351 indices351 = true := by decide +kernel
private theorem range351 (n : ℕ) (hl : 351 ≤ n) (hu : n < 376) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices351 351 verified351 n hl hu

private def indices376 : List ℕ := [134, 91, 6, 3449, 178, 242, 5437, 401, 8, 19, 2549, 57, 863, 1033, 35, 263, 15, 2102, 359, 25, 24, 853, 1277, 89, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified376 : checked pack 376 indices376 = true := by decide +kernel
private theorem range376 (n : ℕ) (hl : 376 ≤ n) (hu : n < 401) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m :=
  witnessSound indices376 376 verified376 n hl hu

theorem finite : OMA.R_oeis_a376336_R1.H1 := by
  intro n hn hu
  let k := (n - 1) / 25
  have hk : k < 16 := by dsimp [k]; omega
  have hl : 1 + 25 * k ≤ n := by dsimp [k]; omega
  have hh : n < (1 + 25 * k) + 25 := by dsimp [k]; omega
  interval_cases k
  · exact range1 n hl hh
  · exact range26 n hl hh
  · exact range51 n hl hh
  · exact range76 n hl hh
  · exact range101 n hl hh
  · exact range126 n hl hh
  · exact range151 n hl hh
  · exact range176 n hl hh
  · exact range201 n hl hh
  · exact range226 n hl hh
  · exact range251 n hl hh
  · exact range276 n hl hh
  · exact range301 n hl hh
  · exact range326 n hl hh
  · exact range351 n hl hh
  · exact range376 n hl hh

end A376336Finite

theorem OMA.solution : OMA.R_oeis_a376336_R1.H1 := A376336Finite.finite
