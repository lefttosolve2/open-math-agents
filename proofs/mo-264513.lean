import OMAStatements.S_mo_264513
import Mathlib

namespace P_mo_264513

open Polynomial
open OMA.S_mo_264513

private lemma add_pow_two_pow {K : Type*} [Field K] [CharP K 2] (x y : K) :
    ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow x y k, add_pow_char]

private lemma sum_pow_two_pow {K : Type*} [Field K] [CharP K 2] {ι : Type*}
    (s : Finset ι) (f : ι → K) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow, ih]

private lemma linearized_add {K : Type*} [Field K] [CharP K 2]
    (a : Fin 11 → K) (x y : K) :
    linearized a (x + y) = linearized a x + linearized a y := by
  unfold linearized
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_two_pow, mul_add]

private lemma linearized_zero {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K) :
    linearized a 0 = 0 := by
  unfold linearized
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (pow_ne_zero i.val (by norm_num : (2 : ℕ) ≠ 0)), mul_zero]

private lemma linearized_sum {K : Type*} [Field K] [CharP K 2] {ι : Type*}
    (a : Fin 11 → K) (s : Finset ι) (f : ι → K) :
    linearized a (∑ i ∈ s, f i) = ∑ i ∈ s, linearized a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [linearized_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, linearized_add, ih]

private lemma pow_2048_eq {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 23) :
    z ^ 2048 = z := by
  have h1 : (2048 : ℕ) = 23 * 89 + 1 := by norm_num
  rw [h1, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul, pow_one]

private lemma pow_mod_23 {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 23) (n : ℕ) :
    z ^ n = z ^ (n % 23) := by
  conv_lhs => rw [← Nat.div_add_mod n 23]
  rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]

private lemma pow_inj_23 {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 23)
    {a b : ℕ} (ha : a < 23) (hb : b < 23) (hab : z ^ a = z ^ b) : a = b := by
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := hz.pow_eq_one
    rw [h0, zero_pow (by norm_num : 23 ≠ 0)] at h1
    exact zero_ne_one h1
  rcases le_total a b with hle | hle
  · have hsub : z ^ (b - a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a hz0)
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab]
    have hdvd := hz.dvd_of_pow_eq_one (b - a) hsub
    rcases hdvd with ⟨k, hk⟩
    omega
  · have hsub : z ^ (a - b) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero b hz0)
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab]
    have hdvd := hz.dvd_of_pow_eq_one (a - b) hsub
    rcases hdvd with ⟨k, hk⟩
    omega

private lemma pow_23_eq_one_iff {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 23) (y : K) :
    y ^ 23 = 1 → ∃ k : Fin 23, y = z ^ k.val := by
  classical
  intro hy
  let P : Polynomial K := Polynomial.X ^ 23 - 1
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial K => p.coeff 23) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      ↓reduceIte, show (23 : ℕ) ≠ 0 by decide, sub_zero, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1
  have hPdeg : P.natDegree ≤ 23 := by
    dsimp [P]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  let S : Finset K := Finset.univ.image (fun k : Fin 23 => z ^ k.val)
  have hScard : S.card = 23 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (pow_inj_23 hz i.isLt j.isLt hij)
  have hSsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm k.val 23, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  by_contra hnot
  have hy_not : y ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    exact hnot ⟨k, hk.symm⟩
  have hy_root : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    simp [P, hy]
  have hsub2 : insert y S ⊆ P.roots.toFinset := Finset.insert_subset hy_root hSsub
  have hle1 : (insert y S).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub2
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  rw [Finset.card_insert_of_notMem hy_not, hScard] at hle1
  omega

private lemma pow_two_inj {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 23) :
    Function.Injective (fun i : Fin 11 => z ^ (2 ^ i.val)) := by
  intro i j hij
  dsimp only at hij
  rw [pow_mod_23 hz (2 ^ i.val), pow_mod_23 hz (2 ^ j.val)] at hij
  have hmod : 2 ^ i.val % 23 = 2 ^ j.val % 23 :=
    pow_inj_23 hz (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hij
  have hdec : ∀ i j : Fin 11, 2 ^ i.val % 23 = 2 ^ j.val % 23 → i = j := by decide +kernel
  exact hdec i j hmod

private lemma coeff_pow_2048 {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K) (f : Fin 23 → Fin 23)
    (hf : ∀ j : Fin 23, linearized a (z ^ j.val) = z ^ (f j).val) :
    ∀ i : Fin 11, (a i) ^ 2048 = a i := by
  let w : Fin 11 → K := fun i => z ^ (2 ^ i.val)
  let V : Matrix (Fin 11) (Fin 11) K := Matrix.vandermonde w
  have hdet : V.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr ((pow_two_inj hz).ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
  let a' : Fin 11 → K := fun i => (a i) ^ 2048
  have hmul : V.transpose.mulVec a' = V.transpose.mulVec a := by
    ext j
    have hj23 : j.val < 23 := by omega
    let j23 : Fin 23 := ⟨j.val, hj23⟩
    have hlhs : V.transpose.mulVec a j = z ^ (f j23).val := by
      rw [Matrix.mulVec, dotProduct]
      calc ∑ i : Fin 11, V.transpose j i * a i
          = ∑ i : Fin 11, a i * (z ^ j.val) ^ (2 ^ i.val) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [V, w, Matrix.vandermonde_apply, ← pow_mul, mul_comm]
        _ = linearized a (z ^ j.val) := rfl
        _ = z ^ (f j23).val := hf j23
    have hpow : (V.transpose.mulVec a j) ^ 2048 = V.transpose.mulVec a' j := by
      have h2048 : (2048 : ℕ) = 2 ^ 11 := by norm_num
      rw [h2048, Matrix.mulVec, dotProduct, sum_pow_two_pow]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← h2048]
      have hV : V.transpose j i ^ 2048 = V.transpose j i := by
        simp only [Matrix.transpose_apply, V, Matrix.vandermonde_apply, w]
        rw [← pow_mul, ← pow_mul,
          show 2 ^ i.val * (j.val * 2048) = 2048 * (2 ^ i.val * j.val) by ring,
          pow_mul, pow_2048_eq hz, pow_mul]
      rw [hV]
    rw [← hpow, hlhs, ← pow_mul, mul_comm _ 2048, pow_mul, pow_2048_eq hz]
  have hzero : V.transpose.mulVec (a' - a) = 0 := by
    rw [Matrix.mulVec_sub, hmul, sub_self]
  have hinv := congrArg (fun v => V.transpose⁻¹.mulVec v) hzero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  intro i
  have := congrFun hinv i
  simpa [a', sub_eq_zero] using this

/-! ### Binary Golay code minimum weight (`≥ 7`) via `decide +kernel` -/

private def polyMulNat (a b : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0

private def popcount23 (x : ℕ) : ℕ :=
  (List.range 23).foldl (fun acc i => if x.testBit i then acc + 1 else acc) 0

private def m1Mask : ℕ := 2787  -- X^11 + X^9 + X^7 + X^6 + X^5 + X + 1
private def m2Mask : ℕ := 3189  -- X^11 + X^10 + X^6 + X^5 + X^4 + X^2 + 1

private lemma m1_min_weight_grid :
    ∀ a : Fin 64, ∀ b : Fin 64, a.val * 64 + b.val ≠ 0 →
      7 ≤ popcount23 (polyMulNat (a.val * 64 + b.val) m1Mask) := by
  decide +kernel

private lemma m2_min_weight_grid :
    ∀ a : Fin 64, ∀ b : Fin 64, a.val * 64 + b.val ≠ 0 →
      7 ≤ popcount23 (polyMulNat (a.val * 64 + b.val) m2Mask) := by
  decide +kernel

private lemma m1_min_weight :
    ∀ q : Fin 4096, q.val ≠ 0 → 7 ≤ popcount23 (polyMulNat q.val m1Mask) := by
  intro q hq
  have h := m1_min_weight_grid ⟨q.val / 64, by omega⟩ ⟨q.val % 64, by omega⟩ (by dsimp; omega)
  rwa [show q.val / 64 * 64 + q.val % 64 = q.val by omega] at h

private lemma m2_min_weight :
    ∀ q : Fin 4096, q.val ≠ 0 → 7 ≤ popcount23 (polyMulNat q.val m2Mask) := by
  intro q hq
  have h := m2_min_weight_grid ⟨q.val / 64, by omega⟩ ⟨q.val % 64, by omega⟩ (by dsimp; omega)
  rwa [show q.val / 64 * 64 + q.val % 64 = q.val by omega] at h

private lemma m1_diffs :
    let S : List ℕ := [0, 1, 5, 6, 7, 9, 11]
    ∀ d : Fin 23, d.val ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, (a + 23 - b) % 23 = d.val := by
  decide +kernel

private lemma m2_diffs :
    let S : List ℕ := [0, 2, 4, 5, 6, 10, 11]
    ∀ d : Fin 23, d.val ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, (a + 23 - b) % 23 = d.val := by
  decide +kernel

private noncomputable def maskToPoly (mask : ℕ) (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range n, if mask.testBit i then Polynomial.X ^ i else 0

private lemma coeff_maskToPoly (mask n k : ℕ) :
    (maskToPoly mask n).coeff k = if k < n ∧ mask.testBit k then 1 else 0 := by
  unfold maskToPoly
  rw [Polynomial.finset_sum_coeff]
  by_cases hkn : k < n
  · rw [Finset.sum_eq_single k]
    · split_ifs with h1 h2 h2
      · simp
      · simp_all
      · simp_all
      · simp
    · intro b _ hbk
      split_ifs
      · simp [Polynomial.coeff_X_pow, Ne.symm hbk]
      · simp
    · intro hk; exact (hk (Finset.mem_range.mpr hkn)).elim
  · rw [if_neg (by tauto)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := by
      have := Finset.mem_range.mp hb
      omega
    split_ifs
    · simp [Polynomial.coeff_X_pow, Ne.symm hbk]
    · simp

private lemma natDegree_maskToPoly_11 {mask : ℕ} (h11 : mask.testBit 11 = true)
    (hlt : mask < 4096) :
    (maskToPoly mask 12).natDegree = 11 ∧ (maskToPoly mask 12).Monic := by
  have hle : (maskToPoly mask 12).natDegree ≤ 11 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_maskToPoly, if_neg (by omega)]
  have hc11 : (maskToPoly mask 12).coeff 11 = 1 := by
    rw [coeff_maskToPoly, if_pos ⟨by omega, h11⟩]
  have hge : 11 ≤ (maskToPoly mask 12).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hc11]; exact one_ne_zero
  have hdeg : (maskToPoly mask 12).natDegree = 11 := by omega
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc11]

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  match v with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma testBit_polyMulNat_eq_coeff (qVal mask k : ℕ)
    (hq : qVal < 4096) (hm : mask < 4096) (hk : k < 23) :
    ((maskToPoly qVal 12 * maskToPoly mask 12).coeff k = 1) ↔
      (polyMulNat qVal mask).testBit k = true := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a i => if qVal.testBit i then a ^^^ (mask <<< i) else a) acc).testBit k =
      Bool.xor (acc.testBit k)
        (l.foldl (fun b i =>
          if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then !b else b) false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      have hstep : ∀ (ys : List ℕ) (b0 : Bool),
          ys.foldl (fun b i =>
            if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then !b else b) b0 =
          Bool.xor b0 (ys.foldl (fun b i =>
            if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then !b else b) false) := by
        intro ys
        induction ys with
        | nil => intro b0; simp
        | cons y ys' ih' =>
          intro b0
          simp only [List.foldl_cons]
          rw [ih', ih' (if qVal.testBit y ∧ y ≤ k ∧ mask.testBit (k - y) then !false else false)]
          by_cases hcond : qVal.testBit y ∧ y ≤ k ∧ mask.testBit (k - y) <;>
            simp [hcond] <;> cases b0 <;> simp
      rw [hstep xs]
      by_cases hqbit : qVal.testBit x
      · rw [if_pos hqbit, Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hxk : x ≤ k
        · by_cases hmbit : mask.testBit (k - x)
          · simp only [hqbit, hxk, hmbit, and_self, ↓reduceIte, Bool.not_false,
              decide_true, Bool.true_and]
            rw [hstep xs true]
            generalize xs.foldl (fun b i =>
              if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then !b else b) false = b
            cases acc.testBit k <;> cases b <;> rfl
          · simp [hqbit, hxk, hmbit]
        · simp [hqbit, hxk]
      · simp [hqbit]
  have hbit : (polyMulNat qVal mask).testBit k =
      (List.range 12).foldl (fun b i =>
        if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then !b else b) false := by
    unfold polyMulNat
    rw [hfold, Nat.zero_testBit, Bool.false_xor]
  rw [hbit, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (maskToPoly qVal 12).coeff a * (maskToPoly mask 12).coeff b)]
  have hsum_eq :
      ∑ i ∈ Finset.range (k + 1),
        (maskToPoly qVal 12).coeff i * (maskToPoly mask 12).coeff (k - i) =
      ∑ i ∈ Finset.range 12,
        if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0 := by
    have h1 : ∑ i ∈ Finset.range (k + 1),
        (maskToPoly qVal 12).coeff i * (maskToPoly mask 12).coeff (k - i) =
        ∑ i ∈ Finset.range (k + 1),
          if i < 12 ∧ qVal.testBit i ∧ i ≤ k ∧ k - i < 12 ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      rw [coeff_maskToPoly, coeff_maskToPoly]
      split_ifs <;> simp_all
    rw [h1]
    have h12 : ∀ i : ℕ, i ≤ k → mask.testBit (k - i) = true → k - i < 12 := by
      intro i _ hmb
      by_contra hge
      have hpow : mask < 2 ^ (k - i) :=
        lt_of_lt_of_le hm ((show (4096 : ℕ) = 2 ^ 12 by norm_num) ▸
          Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hpow] at hmb
      exact Bool.false_ne_true hmb
    have hq12 : ∀ i : ℕ, qVal.testBit i = true → i < 12 := by
      intro i hqb
      by_contra hge
      have hpow : qVal < 2 ^ i :=
        lt_of_lt_of_le hq ((show (4096 : ℕ) = 2 ^ 12 by norm_num) ▸
          Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hpow] at hqb
      exact Bool.false_ne_true hqb
    calc ∑ i ∈ Finset.range (k + 1),
            (if i < 12 ∧ qVal.testBit i ∧ i ≤ k ∧ k - i < 12 ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0)
        = ∑ i ∈ Finset.range (k + 1) ∪ Finset.range 12,
            (if i < 12 ∧ qVal.testBit i ∧ i ≤ k ∧ k - i < 12 ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0) := by
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          have hgt : ¬ i ≤ k := fun h => hi (Finset.mem_range.mpr (by omega))
          rw [if_neg (fun h => hgt h.2.2.1)]
      _ = ∑ i ∈ Finset.range (k + 1) ∪ Finset.range 12,
            (if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hcond : qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i)
          · rw [if_pos ⟨hq12 i hcond.1, hcond.1, hcond.2.1, h12 i hcond.2.1 hcond.2.2, hcond.2.2⟩,
              if_pos hcond]
          · rw [if_neg (by tauto), if_neg hcond]
      _ = ∑ i ∈ Finset.range 12,
            (if qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i) then (1 : ZMod 2) else 0) := by
          refine (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm
          have hge : ¬ i < 12 := fun h => hi (Finset.mem_range.mpr h)
          rw [if_neg (fun h => hge (hq12 i h.1))]
  rw [hsum_eq]
  have hparity : ∀ (P : ℕ → Prop) [DecidablePred P] (n : ℕ),
      (∑ i ∈ Finset.range n, if P i then (1 : ZMod 2) else 0) = 1 ↔
      (List.range n).foldl (fun b i => if P i then !b else b) false = true := by
    intro P _ n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      set s := ∑ i ∈ Finset.range m, if P i then (1 : ZMod 2) else 0
      set b := (List.range m).foldl (fun b i => if P i then !b else b) false
      by_cases hPm : P m
      · rw [if_pos hPm, if_pos hPm]
        rcases zmod2_eq_zero_or_one s with hs0 | hs1
        · have hb : b = false := by
            cases hb' : b
            · rfl
            · have := ih.mpr hb'; rw [hs0] at this; exact absurd this (by decide)
          simp [hs0, hb]
        · have hb : b = true := ih.mp hs1
          simp [hs1, hb]
      · rw [if_neg hPm, if_neg hPm, add_zero]
        exact ih
  exact hparity (fun i => qVal.testBit i ∧ i ≤ k ∧ mask.testBit (k - i)) 12

private lemma popcount23_eq_card (x : ℕ) :
    popcount23 x = (Finset.univ.filter (fun k : Fin 23 => x.testBit k.val = true)).card := by
  have hrange : ∀ n : ℕ,
      (List.range n).foldl (fun acc i => if x.testBit i then acc + 1 else acc) 0 =
      ((Finset.range n).filter (fun i => x.testBit i = true)).card := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      split_ifs with hx
      · rw [Finset.card_insert_of_notMem]
        intro hmem
        have := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
        omega
      · rfl
  unfold popcount23
  rw [hrange 23]
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun a _ b _ hab => congrArg Fin.val hab)
    (fun k hk => ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (Finset.mem_filter.mp hk).2⟩, rfl⟩)

private lemma testBit_add_two_pow {a m j : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit j = if j = m then true else a.testBit j := by
  by_cases hjm : j = m
  · subst hjm
    rw [if_pos rfl, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
      Nat.div_eq_of_lt ha]
    simp
  · rw [if_neg hjm]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
      have heven : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨t, ht⟩
      rw [ht]
      simp [Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    · have h1 : a + 2 ^ m < 2 ^ j := by
        have h2 : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at h2
        omega
      have h2 : a < 2 ^ j := lt_trans ha (Nat.pow_lt_pow_right (by norm_num) hgt)
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma sum_two_pow_range (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma poly_to_mask_12 (q : Polynomial (ZMod 2)) (hqdeg : q.natDegree ≤ 11) :
    ∃ qVal : ℕ, qVal < 4096 ∧ maskToPoly qVal 12 = q := by
  let qVal : ℕ := ∑ i ∈ Finset.range 12, if q.coeff i = 1 then 2 ^ i else 0
  have hlt : qVal < 4096 := by
    have hle : qVal ≤ ∑ i ∈ Finset.range 12, 2 ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hsum : ∑ i ∈ Finset.range 12, 2 ^ i = 4095 := by decide
    omega
  have hbit : ∀ k : ℕ, k < 12 → (qVal.testBit k = true ↔ q.coeff k = 1) := by
    intro k hk
    have hgen : ∀ (n : ℕ) (f : ℕ → Bool),
        ∀ j < n, (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit j = f j := by
      intro n f
      induction n with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [Finset.sum_range_succ]
        set S := ∑ i ∈ Finset.range m, if f i then 2 ^ i else 0
        have hSlt : S < 2 ^ m := by
          have h1 : S ≤ ∑ i ∈ Finset.range m, 2 ^ i :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          have h2 := sum_two_pow_range m
          omega
        by_cases hjm : j < m
        · by_cases hfm : f m
          · rw [if_pos hfm, testBit_add_two_pow hSlt, if_neg (by omega)]
            exact ih j hjm
          · rw [if_neg hfm, add_zero]
            exact ih j hjm
        · have hjeq : j = m := by omega
          subst hjeq
          by_cases hfm : f j
          · rw [if_pos hfm, testBit_add_two_pow hSlt, if_pos rfl, hfm]
          · rw [if_neg hfm, add_zero, Nat.testBit_lt_two_pow hSlt]
            simp [hfm]
    have h := hgen 12 (fun i => decide (q.coeff i = 1)) k hk
    have heq : (∑ i ∈ Finset.range 12, if decide (q.coeff i = 1) then 2 ^ i else 0) = qVal := by
      dsimp [qVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q.coeff i = 1 <;> simp [hi]
    rw [heq] at h
    rw [h]
    simp
  refine ⟨qVal, hlt, ?_⟩
  ext k
  rw [coeff_maskToPoly]
  by_cases hk : k < 12
  · have hb := hbit k hk
    have hq2 := zmod2_eq_zero_or_one (q.coeff k)
    by_cases h1 : q.coeff k = 1
    · rw [if_pos ⟨hk, hb.mpr h1⟩, h1]
    · have h0 : q.coeff k = 0 := by rcases hq2 with h0 | h1' <;> tauto
      have hnb : ¬ qVal.testBit k = true := fun ht => h1 (hb.mp ht)
      rw [if_neg (fun h => hnb h.2), h0]
  · rw [if_neg (by omega)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma eval₂_pow_two_pow {K : Type*} [Field K] [CharP K 2]
    (ι : ZMod 2 →+* K) (r : Polynomial (ZMod 2)) (x : K) (k : ℕ) :
    r.eval₂ ι (x ^ (2 ^ k)) = (r.eval₂ ι x) ^ (2 ^ k) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, sum_pow_two_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ k) i]
  congr 1
  rcases zmod2_eq_zero_or_one (r.coeff i) with h0 | h1
  · rw [h0, map_zero, zero_pow (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))]
  · rw [h1, map_one, one_pow]

private lemma no_small_rel {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23) (mMask : ℕ) (h11 : mMask.testBit 11 = true)
    (hlt : mMask < 4096)
    (hmin : ∀ q : Fin 4096, q.val ≠ 0 → 7 ≤ popcount23 (polyMulNat q.val mMask))
    (hm_root : (maskToPoly mMask 12).eval₂ (ZMod.castHom (dvd_refl 2) K) z = 0)
    (c : Fin 23 → ZMod 2)
    (hsum : ∑ k : Fin 23, (ZMod.castHom (dvd_refl 2) K (c k)) * z ^ k.val = 0)
    (hne : 0 < (Finset.univ.filter (fun k : Fin 23 => c k ≠ 0)).card)
    (hle : (Finset.univ.filter (fun k : Fin 23 => c k ≠ 0)).card ≤ 6) :
    False := by
  classical
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let m : Polynomial (ZMod 2) := maskToPoly mMask 12
  obtain ⟨hm_deg, hm_monic⟩ := natDegree_maskToPoly_11 h11 hlt
  change m.natDegree = 11 at hm_deg
  change m.Monic at hm_monic
  let p : Polynomial (ZMod 2) := ∑ k : Fin 23, Polynomial.C (c k) * Polynomial.X ^ k.val
  have hp_coeff : ∀ k : Fin 23, p.coeff k.val = c k := by
    intro k
    dsimp [p]
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (show k.val ≠ b.val from fun h => hbk (Fin.ext h.symm)), mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hp_coeff_ge : ∀ n : ℕ, 23 ≤ n → p.coeff n = 0 := by
    intro n hn
    dsimp [p]
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (show n ≠ b.val by omega), mul_zero]
  have hp_deg : p.natDegree ≤ 22 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => hp_coeff_ge n (by omega)
  have hp_ne : p ≠ 0 := by
    rcases Finset.card_pos.mp hne with ⟨k, hk⟩
    have hck : c k ≠ 0 := (Finset.mem_filter.mp hk).2
    intro h0
    have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k.val) h0
    rw [hp_coeff k, Polynomial.coeff_zero] at this
    exact hck this
  have hp_eval : p.eval₂ ι z = 0 := by
    dsimp [p]
    rw [Polynomial.eval₂_finset_sum]
    have h1 : ∑ k : Fin 23, (Polynomial.C (c k) * Polynomial.X ^ k.val).eval₂ ι z =
        ∑ k : Fin 23, ι (c k) * z ^ k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [h1]
    exact hsum
  let q : Polynomial (ZMod 2) := p /ₘ m
  let r : Polynomial (ZMod 2) := p %ₘ m
  have hdiv : r + m * q = p := Polynomial.modByMonic_add_div p m
  have hr_eval : r.eval₂ ι z = 0 := by
    have h1 := congrArg (fun f : Polynomial (ZMod 2) => f.eval₂ ι z) hdiv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hm_root, zero_mul, add_zero, hp_eval] at h1
    exact h1
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hrmap_ne : r.map ι ≠ 0 := by
      intro h0
      exact hr_ne (Polynomial.map_injective ι ι.injective (by rw [h0, Polynomial.map_zero]))
    have hrmap_deg : (r.map ι).natDegree < 11 := by
      have h1 : (r.map ι).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
      have h2 : r.degree < m.degree := Polynomial.degree_modByMonic_lt p hm_monic
      have h3 : r.natDegree < m.natDegree := by
        rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree hm_monic.ne_zero] at h2
        exact WithBot.coe_lt_coe.mp h2
      omega
    let W : Finset K := Finset.univ.image (fun i : Fin 11 => z ^ (2 ^ i.val))
    have hWcard : W.card = 11 := by
      rw [Finset.card_image_of_injective _ (pow_two_inj hz)]
      simp
    have hWsub : W ⊆ (r.map ι).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hrmap_ne, Polynomial.IsRoot,
        Polynomial.eval_map]
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [eval₂_pow_two_pow, hr_eval, zero_pow (pow_ne_zero i.val (by norm_num : (2 : ℕ) ≠ 0))]
    have hle1 : W.card ≤ (r.map ι).roots.toFinset.card := Finset.card_le_card hWsub
    have hle2 : (r.map ι).roots.toFinset.card ≤ (r.map ι).roots.card := Multiset.toFinset_card_le _
    have hle3 : (r.map ι).roots.card ≤ (r.map ι).natDegree := Polynomial.card_roots' _
    omega
  rw [hr_zero, zero_add] at hdiv
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiv
    exact hp_ne hdiv.symm
  have hq_deg : q.natDegree ≤ 11 := by
    have h1 : p.natDegree = m.natDegree + q.natDegree := by
      rw [← hdiv, Polynomial.natDegree_mul hm_monic.ne_zero hq_ne]
    omega
  obtain ⟨qVal, hqVal_lt, hqVal_eq⟩ := poly_to_mask_12 q hq_deg
  have hqVal_ne : qVal ≠ 0 := by
    intro h0
    rw [h0] at hqVal_eq
    have : maskToPoly 0 12 = 0 := by
      ext k; rw [coeff_maskToPoly]; simp
    rw [this] at hqVal_eq
    exact hq_ne hqVal_eq.symm
  have hpop_ge : 7 ≤ popcount23 (polyMulNat qVal mMask) :=
    hmin ⟨qVal, hqVal_lt⟩ hqVal_ne
  rw [popcount23_eq_card] at hpop_ge
  have hfilt_eq :
      Finset.univ.filter (fun k : Fin 23 => (polyMulNat qVal mMask).testBit k.val = true) =
      Finset.univ.filter (fun k : Fin 23 => c k ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← testBit_polyMulNat_eq_coeff qVal mMask k.val hqVal_lt hlt k.isLt, hqVal_eq]
    have hmul : q * m = p := by rw [mul_comm, hdiv]
    rw [hmul, hp_coeff k]
    rcases zmod2_eq_zero_or_one (c k) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [hfilt_eq] at hpop_ge
  omega

private lemma inj_of_golay {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K) (f : Fin 23 → Fin 23)
    (hf : ∀ j : Fin 23, linearized a (z ^ j.val) = z ^ (f j).val)
    (mMask : ℕ) (S : List ℕ)
    (h11 : mMask.testBit 11 = true) (hlt : mMask < 4096)
    (hmin : ∀ q : Fin 4096, q.val ≠ 0 → 7 ≤ popcount23 (polyMulNat q.val mMask))
    (hm_root : (maskToPoly mMask 12).eval₂ (ZMod.castHom (dvd_refl 2) K) z = 0)
    (hS_nodup : S.Nodup) (hS_len : S.length = 7)
    (hS_sum : (S.map (fun d => z ^ d)).sum = 0)
    (hS_diffs : ∀ d : Fin 23, d.val ≠ 0 → ∃ u ∈ S, ∃ v ∈ S, (u + 23 - v) % 23 = d.val) :
    Function.Injective f := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  intro j k hjk
  by_contra hne
  let d : Fin 23 := ⟨(j.val + 23 - k.val) % 23, Nat.mod_lt _ (by norm_num)⟩
  have hd_ne : d.val ≠ 0 := by
    dsimp [d]
    intro h0
    have hjk_eq : j.val = k.val := by omega
    exact hne (Fin.ext hjk_eq)
  rcases hS_diffs d hd_ne with ⟨u, huS, v, hvS, huv⟩
  have huv_ne : u ≠ v := by
    intro heq
    subst heq
    have : (u + 23 - u) % 23 = 0 := by omega
    rw [this] at huv
    exact hd_ne huv.symm
  let r : ℕ := (k.val + 23 - v % 23) % 23
  let shift : ℕ → Fin 23 := fun x => ⟨(r + x) % 23, Nat.mod_lt _ (by norm_num)⟩
  have hshift_v : shift v = k := by
    apply Fin.ext
    dsimp [shift, r]
    omega
  have hshift_u : shift u = j := by
    apply Fin.ext
    dsimp [shift, r, d] at huv ⊢
    omega
  -- Multiply ∑ d ∈ S, z^d = 0 by z^r and apply linearized a
  have hlist_mul_sum : ∀ (c0 : K) (l : List K), c0 * l.sum = (l.map (fun y => c0 * y)).sum := by
    intro c0 l
    induction l with
    | nil => simp
    | cons x xs ih => simp [mul_add, ih]
  have hlist_sum_mul : ∀ (l : List K) (c0 : K), l.sum * c0 = (l.map (fun y => y * c0)).sum := by
    intro l c0
    induction l with
    | nil => simp
    | cons x xs ih => simp [add_mul, ih]
  have hsum_shifted : (S.map (fun x => z ^ (f (shift x)).val)).sum = 0 := by
    have hmul0 : (S.map (fun x => z ^ (shift x).val)).sum = 0 := by
      have h1 : (S.map (fun x => z ^ (shift x).val)).sum = z ^ r * (S.map (fun x => z ^ x)).sum := by
        rw [hlist_mul_sum]
        congr 1
        rw [List.map_map]
        refine List.map_congr_left fun x _ => ?_
        change z ^ ((r + x) % 23) = z ^ r * z ^ x
        rw [← pow_add, pow_mod_23 hz (r + x)]
      rw [h1, hS_sum, mul_zero]
    have hlin_list : ∀ l : List K, linearized a l.sum = (l.map (linearized a)).sum := by
      intro l
      induction l with
      | nil => simp [linearized_zero]
      | cons x xs ih => simp [linearized_add, ih]
    have h2 := congrArg (linearized a) hmul0
    rw [linearized_zero, hlin_list, List.map_map] at h2
    dsimp only [Function.comp_def] at h2
    have h3 : (S.map (fun x => linearized a (z ^ (shift x).val))) =
        S.map (fun x => z ^ (f (shift x)).val) :=
      List.map_congr_left fun x _ => hf (shift x)
    rw [h3] at h2
    exact h2
  -- Define mod-2 multiplicity c : Fin 23 → ZMod 2
  let c : Fin 23 → ZMod 2 := fun t =>
    (S.map (fun x => if f (shift x) = t then (1 : ZMod 2) else 0)).sum
  have hsum_c : ∑ t : Fin 23, ι (c t) * z ^ t.val = 0 := by
    have hι_list : ∀ l : List (ZMod 2), ι l.sum = (l.map ι).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]
    have h1 : ∀ t : Fin 23, ι (c t) * z ^ t.val =
        (S.map (fun x => if f (shift x) = t then z ^ t.val else 0)).sum := by
      intro t
      dsimp [c]
      rw [hι_list, hlist_sum_mul, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      change ι (if f (shift x) = t then (1 : ZMod 2) else 0) * z ^ t.val = _
      split_ifs <;> simp
    simp_rw [h1]
    have hswap : ∀ l : List ℕ,
        ∑ t : Fin 23, (l.map (fun x => if f (shift x) = t then z ^ t.val else 0)).sum =
        (l.map (fun x => z ^ (f (shift x)).val)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        rw [Finset.sum_eq_single (f (shift x))]
        · simp
        · intro b _ hbf; rw [if_neg (Ne.symm hbf)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hswap S]
    exact hsum_shifted
  -- Total parity of c is 7 = 1 in ZMod 2, so c is not identically 0
  have htot : ∑ t : Fin 23, c t = 1 := by
    have hswap2 : ∀ l : List ℕ,
        ∑ t : Fin 23, (l.map (fun x => if f (shift x) = t then (1 : ZMod 2) else 0)).sum =
        (l.length : ZMod 2) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have h1 : ∑ t : Fin 23, (if f (shift x) = t then (1 : ZMod 2) else 0) = 1 := by
          rw [Finset.sum_eq_single (f (shift x))]
          · simp
          · intro b _ hbf; rw [if_neg (Ne.symm hbf)]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1, add_comm]
    rw [hswap2 S, hS_len]
    decide
  have hc_ne : 0 < (Finset.univ.filter (fun t : Fin 23 => c t ≠ 0)).card := by
    rw [Finset.card_pos]
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hall0 : ∀ t : Fin 23, c t = 0 := by
      intro t
      by_contra ht
      have hmem : t ∈ Finset.univ.filter (fun t : Fin 23 => c t ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      rw [hnone] at hmem
      exact Finset.notMem_empty t hmem
    have h0 : ∑ t : Fin 23, c t = 0 := Finset.sum_eq_zero fun t _ => hall0 t
    rw [htot] at h0
    exact one_ne_zero h0
  -- Because f (shift u) = f j = f k = f (shift v), u and v cancel in c via Finset!
  let Sfin : Finset ℕ := S.toFinset
  let S' : Finset ℕ := (Sfin.erase u).erase v
  have hS'_card : S'.card = 5 := by
    have hcardS : Sfin.card = 7 := by
      dsimp [Sfin]; rw [List.toFinset_card_of_nodup hS_nodup, hS_len]
    dsimp [S']
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, hcardS]
    · exact List.mem_toFinset.mpr huS
    · exact Finset.mem_erase.mpr ⟨Ne.symm huv_ne, List.mem_toFinset.mpr hvS⟩
  have hc_eq_S' : ∀ t : Fin 23,
      c t = ∑ x ∈ S', if f (shift x) = t then (1 : ZMod 2) else 0 := by
    intro t
    let g : ℕ → ZMod 2 := fun x => if f (shift x) = t then (1 : ZMod 2) else 0
    have h1 : c t = ∑ x ∈ Sfin, g x := by
      dsimp [c, Sfin, g]
      exact (List.sum_toFinset g hS_nodup).symm
    rw [h1]
    have hu_mem : u ∈ Sfin := List.mem_toFinset.mpr huS
    have hv_mem : v ∈ Sfin.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv_ne, List.mem_toFinset.mpr hvS⟩
    rw [← Finset.add_sum_erase Sfin g hu_mem, ← Finset.add_sum_erase (Sfin.erase u) g hv_mem]
    have hguv : g u = g v := by dsimp [g]; rw [hshift_u, hshift_v, hjk]
    have hadd0 : ∀ b : ZMod 2, b + b = 0 := fun b => by
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
    rw [← add_assoc, hguv, hadd0, zero_add]
  have hc_le : (Finset.univ.filter (fun t : Fin 23 => c t ≠ 0)).card ≤ 6 := by
    have hsub : Finset.univ.filter (fun t : Fin 23 => c t ≠ 0) ⊆
        S'.image (fun x => f (shift x)) := by
      intro t ht
      have hct : c t ≠ 0 := (Finset.mem_filter.mp ht).2
      rw [hc_eq_S' t] at hct
      by_contra hnot
      rw [Finset.mem_image] at hnot
      push Not at hnot
      have h0 : ∑ x ∈ S', (if f (shift x) = t then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => if_neg (hnot x hx)
      exact hct h0
    have h1 := Finset.card_le_card hsub
    have h2 : (S'.image (fun x => f (shift x))).card ≤ S'.card := Finset.card_image_le
    omega
  exact no_small_rel hz mMask h11 hlt hmin hm_root c hsum_c hc_ne hc_le

private lemma golay_poly_factor {K : Type*} [Field K] [CharP K 2] (z : K) :
    (z + 1) * (z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1) *
      (z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1) = z ^ 23 + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hid :
      (z + 1) * (z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1) *
        (z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1) =
      z ^ 23 + 1 + 2 * (z + z ^ 2 + z ^ 3 + z ^ 4 + 2 * z ^ 5 + 3 * z ^ 6 + 3 * z ^ 7 +
        2 * z ^ 8 + 2 * z ^ 9 + 3 * z ^ 10 + 5 * z ^ 11 + 5 * z ^ 12 + 3 * z ^ 13 +
        2 * z ^ 14 + 2 * z ^ 15 + 3 * z ^ 16 + 3 * z ^ 17 + 2 * z ^ 18 + z ^ 19 +
        z ^ 20 + z ^ 21 + z ^ 22) := by ring
  rw [hid, h2, zero_mul, add_zero]

private lemma eval₂_m1 {K : Type*} [Field K] [CharP K 2] (z : K) :
    (maskToPoly m1Mask 12).eval₂ (ZMod.castHom (dvd_refl 2) K) z =
      z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1 := by
  have hpoly : maskToPoly m1Mask 12 =
      Polynomial.X ^ 11 + Polynomial.X ^ 9 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 5 + Polynomial.X + 1 := by
    unfold maskToPoly m1Mask
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show (2787 : ℕ).testBit 0 = true from rfl,
        show (2787 : ℕ).testBit 1 = true from rfl,
        show (2787 : ℕ).testBit 2 = false from rfl,
        show (2787 : ℕ).testBit 3 = false from rfl,
        show (2787 : ℕ).testBit 4 = false from rfl,
        show (2787 : ℕ).testBit 5 = true from rfl,
        show (2787 : ℕ).testBit 6 = true from rfl,
        show (2787 : ℕ).testBit 7 = true from rfl,
        show (2787 : ℕ).testBit 8 = false from rfl,
        show (2787 : ℕ).testBit 9 = true from rfl,
        show (2787 : ℕ).testBit 10 = false from rfl,
        show (2787 : ℕ).testBit 11 = true from rfl]
    simp only [↓reduceIte, Bool.false_eq_true, pow_zero, pow_one, add_zero]
    ring
  rw [hpoly]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]

private lemma eval₂_m2 {K : Type*} [Field K] [CharP K 2] (z : K) :
    (maskToPoly m2Mask 12).eval₂ (ZMod.castHom (dvd_refl 2) K) z =
      z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1 := by
  have hpoly : maskToPoly m2Mask 12 =
      Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 +
        Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
    unfold maskToPoly m2Mask
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show (3189 : ℕ).testBit 0 = true from rfl,
        show (3189 : ℕ).testBit 1 = false from rfl,
        show (3189 : ℕ).testBit 2 = true from rfl,
        show (3189 : ℕ).testBit 3 = false from rfl,
        show (3189 : ℕ).testBit 4 = true from rfl,
        show (3189 : ℕ).testBit 5 = true from rfl,
        show (3189 : ℕ).testBit 6 = true from rfl,
        show (3189 : ℕ).testBit 7 = false from rfl,
        show (3189 : ℕ).testBit 8 = false from rfl,
        show (3189 : ℕ).testBit 9 = false from rfl,
        show (3189 : ℕ).testBit 10 = true from rfl,
        show (3189 : ℕ).testBit 11 = true from rfl]
    simp only [↓reduceIte, Bool.false_eq_true, pow_zero, add_zero]
    ring
  rw [hpoly]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]

end P_mo_264513

theorem OMA.solution : type_of% @OMA.S_mo_264513.main := by
  intro K _ _ z hz a
  constructor
  · intro h23
    have hex : ∀ j : Fin 23, ∃ k : Fin 23, OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ k.val :=
      fun j => P_mo_264513.pow_23_eq_one_iff hz _ (h23 j)
    let f : Fin 23 → Fin 23 := fun j => Classical.choose (hex j)
    have hf : ∀ j : Fin 23, OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ (f j).val :=
      fun j => Classical.choose_spec (hex j)
    refine ⟨P_mo_264513.coeff_pow_2048 hz a f hf, ?_⟩
    have hz1 : z + 1 ≠ 0 := by
      intro h0
      have hzeq : z = 1 := by
        have := congrArg (· + (1 : K)) h0
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact this
      have h1 : z ^ 1 = 1 := by rw [pow_one, hzeq]
      have hdvd := hz.dvd_of_pow_eq_one 1 h1
      omega
    have hprod0 : (z + 1) * (z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1) *
        (z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1) = 0 := by
      rw [P_mo_264513.golay_poly_factor, hz.pow_eq_one, CharTwo.add_self_eq_zero]
    have hcase : (z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1 = 0) ∨
        (z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1 = 0) := by
      rcases mul_eq_zero.mp hprod0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact (hz1 h1).elim
        · exact Or.inl h2
      · exact Or.inr h3
    have hf_inj : Function.Injective f := by
      rcases hcase with hm1 | hm2
      · refine P_mo_264513.inj_of_golay hz a f hf P_mo_264513.m1Mask [0, 1, 5, 6, 7, 9, 11]
          (by decide) (by decide) P_mo_264513.m1_min_weight ?_ (by decide) (by decide) ?_
          P_mo_264513.m1_diffs
        · rw [P_mo_264513.eval₂_m1]; exact hm1
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one,
            add_zero]
          linear_combination hm1
      · refine P_mo_264513.inj_of_golay hz a f hf P_mo_264513.m2Mask [0, 2, 4, 5, 6, 10, 11]
          (by decide) (by decide) P_mo_264513.m2_min_weight ?_ (by decide) (by decide) ?_
          P_mo_264513.m2_diffs
        · rw [P_mo_264513.eval₂_m2]; exact hm2
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, add_zero]
          linear_combination hm2
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun j => hf j⟩
  · rintro ⟨_, σ, hσ⟩ j
    rw [hσ j, ← pow_mul, mul_comm (σ j).val 23, pow_mul, hz.pow_eq_one, one_pow]
