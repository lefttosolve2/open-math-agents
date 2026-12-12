import OMAStatements.S_mo_373692
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

open OMA.S_mo_373692 Finset
open scoped BigOperators

namespace OMA.P_mo_373692

lemma prod_range (n : ℕ) (f : ℕ → ℚ) :
    prodFin n f = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => rw [prodFin, ih, Finset.prod_range_succ]

lemma sum_range (n : ℕ) (f : ℕ → ℚ) :
    sumFin n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]

lemma fact_ne (n : ℕ) : (fact n : ℚ) ≠ 0 := by
  induction n with
  | zero => norm_num [fact]
  | succ n ih =>
    rw [fact, Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) ih

lemma rising (a : ℚ) (n : ℕ) :
    (∏ j ∈ range n, a * ((j : ℚ) + 1)) = a ^ n * (fact n : ℚ) := by
  induction n with
  | zero => simp [fact]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, fact, Nat.cast_mul, Nat.cast_succ]
    ring

lemma sign (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    (-1 : ℚ) ^ (2 * m + 1 - k) = (-1) ^ (k + 1) := by
  apply neg_one_pow_congr
  constructor <;> rintro ⟨r, hr⟩
  · refine ⟨m + 1 - r, ?_⟩
    omega
  · refine ⟨m + 1 - r, ?_⟩
    omega

lemma euler (a : ℚ) (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    prodFin (2 * m + 2) (fun j => if j = k then 1 else a * ((k : ℚ) - j)) =
      (-1 : ℚ) ^ (k + 1) * a ^ (2 * m + 1) * (fact k : ℚ) *
        (fact (2 * m + 1 - k) : ℚ) := by
  let f := fun j : ℕ => if j = k then 1 else a * ((k : ℚ) - j)
  have hp : (∏ j ∈ range k, f j) = a ^ k * (fact k : ℚ) := by
    rw [← rising, ← Finset.prod_range_reflect f k]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : k - 1 - j + (j + 1) = k := by omega
    have hc := congrArg (fun n : ℕ => (n : ℚ)) he
    push_cast at hc
    simp only [f, if_neg (show k - 1 - j ≠ k by omega)]
    congr 1
    linarith
  have hs : (∏ j ∈ range (2 * m + 1 - k), f (k + 1 + j)) =
      (-a) ^ (2 * m + 1 - k) * (fact (2 * m + 1 - k) : ℚ) := by
    rw [← rising]
    apply Finset.prod_congr rfl
    intro j _
    simp only [f, if_neg (show k + 1 + j ≠ k by omega), Nat.cast_add, Nat.cast_one]
    ring
  change prodFin (2 * m + 2) f = _
  rw [prod_range, show 2 * m + 2 = (k + 1) + (2 * m + 1 - k) by omega,
    Finset.prod_range_add, Finset.prod_range_succ, hp, hs]
  simp only [f, if_pos rfl, mul_one]
  rw [show -a = (-1 : ℚ) * a by ring, mul_pow, sign m k hk]
  have ha := pow_add a k (2 * m + 1 - k)
  rw [show k + (2 * m + 1 - k) = 2 * m + 1 by omega] at ha
  rw [ha]
  ring

lemma tangent (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k =
      (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) * (fact k : ℚ) *
        (fact (2 * m + 1 - k) : ℚ) := by
  unfold tangentEuler
  convert euler 2 m k hk using 2
  funext j
  split <;> simp only [sl2Weight] <;> ring

lemma tangent_ne (m k : ℕ) (hk : k ≤ 2 * m + 1) : tangentEuler m k ≠ 0 := by
  rw [tangent m k hk]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))) (fact_ne _)) (fact_ne _)

lemma reflected (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    sl2Weight m (2 * m + 1 - k) = -sl2Weight m k ∧
    tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
  constructor
  · simp only [sl2Weight, Nat.cast_sub hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  · rw [tangent m _ (by omega), tangent m k hk, show 2 * m + 1 - (2 * m + 1 - k) = k by omega,
      pow_succ, sign m k hk]
    ring

lemma cancel_residues (m : ℕ) (hm : 1 ≤ m) :
    jkPositiveSum m + jkNegativeSum m = 0 := by
  have he : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  unfold jkPositiveSum jkNegativeSum
  rw [sum_range, sum_range, ← Finset.sum_range_reflect (fun k => fixedPointResidue m (m + 1 + k))]
  have h : (∑ k ∈ range (m + 1), fixedPointResidue m (m + 1 + (m + 1 - 1 - k))) =
      ∑ k ∈ range (m + 1), -fixedPointResidue m k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show m + 1 + (m + 1 - 1 - k) = 2 * m + 1 - k by omega]
    obtain ⟨hw, ht⟩ := reflected m k (by omega)
    simp [fixedPointResidue, hw, ht, he.neg_pow, div_neg]
  rw [h, Finset.sum_neg_distrib, add_neg_cancel]

lemma closed_formula (m : ℕ) (hm : 1 ≤ m) :
    sl2IntersectionNumber m = kirwanBinomialFormula m := by
  unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
  rw [sum_range, sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hp : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m - 1) * 4 := by
    rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]
    norm_num
  rw [fixedPointResidue, tangent m k (by omega), hp, neg_one_pow_eq_ite]
  have hf := fact_ne k
  have hg := fact_ne (2 * m + 1 - k)
  have hb : (2 : ℚ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  split <;> field_simp <;> ring

lemma effective_formula (m : ℕ) (hm : 1 ≤ m) :
    psl2IntersectionNumber m = sl2IntersectionNumber m := by
  unfold psl2IntersectionNumber sl2IntersectionNumber jkPositiveSum
  rw [sum_range, sum_range, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have ht :
      prodFin (2 * m + 2) (fun j => if j = k then 1 else
        sl2Weight m j / 2 - sl2Weight m k / 2) =
      (-1 : ℚ) ^ (k + 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by
    have h := euler 1 m k (by omega)
    simp only [one_pow, mul_one] at h
    convert h using 2
    funext j
    split <;> simp only [sl2Weight] <;> ring
  have hp : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m - 2) * 8 := by
    rw [show 2 * m + 1 = (2 * m - 2) + 3 by omega, pow_add]
    norm_num
  rw [ht, div_pow, fixedPointResidue, tangent m k (by omega), hp]
  have hf := fact_ne k
  have hg := fact_ne (2 * m + 1 - k)
  have hb : (2 : ℚ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp <;> ring

end OMA.P_mo_373692

open OMA.P_mo_373692

theorem OMA.solution : type_of% @OMA.S_mo_373692.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    exact ⟨fun k hk => ⟨tangent m k hk, tangent_ne m k hk⟩, reflected m, cancel_residues m hm⟩
  · intro m hm
    exact ⟨closed_formula m hm, effective_formula m hm⟩
  · unfold Part3
    decide +kernel
  · unfold Part4
    decide +kernel
