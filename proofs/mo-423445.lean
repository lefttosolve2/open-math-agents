import OMAStatements.S_mo_423445
import Mathlib
-- Credit: @pankajarm
namespace OMA.X170w3C

open OMA.S_mo_423445

/-! Combinatorial layers. -/

theorem choose_eq_nat : ∀ n k : ℕ, choose n k = Nat.choose n k
  | _, 0 => by simp [choose]
  | 0, _ + 1 => by simp [choose]
  | n + 1, k + 1 => by
    rw [choose, choose_eq_nat n k, choose_eq_nat n (k + 1), Nat.choose_succ_succ']

theorem sr_succ (n : ℕ) (f : ℕ → ℕ) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sr_congr : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ i < n, f i = g i) →
    sumRange n f = sumRange n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [sr_succ, sr_succ, sr_congr n f g (fun i hi => h i (by omega)), h n (by omega)]

theorem sr_const : ∀ (n c : ℕ), sumRange n (fun _ => c) = n * c
  | 0, c => by simp [sumRange]
  | n + 1, c => by rw [sr_succ, sr_const n c]; ring

def lay1 (n : ℕ) (g : Bool → ℕ) : ℕ := sumRange n (fun i1 => g (n == i1 + 1))
def run2 (n : ℕ) (g : Bool → ℕ) : ℕ := sumRange n (fun i2 => lay1 i2 g)
def lay2 (n : ℕ) (h : Bool → Bool → ℕ) : ℕ :=
  sumRange n (fun i2 => lay1 i2 (fun b1 => h b1 (n == i2 + 1)))
def run3 (n : ℕ) (h : Bool → Bool → ℕ) : ℕ := sumRange n (fun i3 => lay2 i3 h)
def lay3 (n : ℕ) (k : Bool → Bool → Bool → ℕ) : ℕ :=
  sumRange n (fun i3 => lay2 i3 (fun b1 b2 => k b1 b2 (n == i3 + 1)))
def run4 (n : ℕ) (W : Bool → Bool → Bool → ℕ) : ℕ := sumRange n (fun i4 => lay3 i4 W)

theorem beq_false_of_lt {n i : ℕ} (h : i < n) : (n + 1 == i + 1) = false := by
  simp; omega

theorem lay1_succ (n : ℕ) (g : Bool → ℕ) : lay1 (n + 1) g = n * g false + g true := by
  unfold lay1
  rw [sr_succ, sr_congr n _ (fun _ => g false) (fun i hi => by rw [beq_false_of_lt hi]),
    sr_const]
  simp

theorem run2_form : ∀ (n : ℕ) (g : Bool → ℕ),
    run2 (n + 1) g = n * g true + Nat.choose n 2 * g false
  | 0, g => by simp [run2, run3, run4, lay1, lay2, lay3, sumRange]
  | n + 1, g => by
    unfold run2 at *
    rw [sr_succ]
    have := run2_form n g
    unfold run2 at this
    rw [this, lay1_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    ring

theorem lay2_succ (n : ℕ) (h : Bool → Bool → ℕ) :
    lay2 (n + 1) h = run2 n (fun b => h b false) + lay1 n (fun b => h b true) := by
  unfold lay2 run2
  rw [sr_succ, sr_congr n _ (fun i2 => lay1 i2 (fun b => h b false))
    (fun i hi => by rw [beq_false_of_lt hi])]
  simp

theorem lay2_form (n : ℕ) (h : Bool → Bool → ℕ) :
    lay2 (n + 2) h = h true true + n * (h true false + h false true) +
      Nat.choose n 2 * h false false := by
  rw [lay2_succ, run2_form, lay1_succ]; ring

theorem run3_form : ∀ (n : ℕ) (h : Bool → Bool → ℕ),
    run3 (n + 2) h = n * h true true + Nat.choose n 2 * (h true false + h false true) +
      Nat.choose n 3 * h false false
  | 0, h => by simp [run2, run3, run4, lay1, lay2, lay3, sumRange]
  | n + 1, h => by
    have := run3_form n h
    unfold run3 at *
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sr_succ, this, lay2_form,
      Nat.choose_succ_succ' n 2, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    ring

theorem lay3_succ (n : ℕ) (k : Bool → Bool → Bool → ℕ) :
    lay3 (n + 1) k = run3 n (fun a b => k a b false) + lay2 n (fun a b => k a b true) := by
  unfold lay3 run3
  rw [sr_succ, sr_congr n _ (fun i3 => lay2 i3 (fun a b => k a b false))
    (fun i hi => by rw [beq_false_of_lt hi])]
  simp

theorem lay3_form (n : ℕ) (k : Bool → Bool → Bool → ℕ) :
    lay3 (n + 3) k = Nat.choose n 3 * k false false false +
      Nat.choose n 2 * (k true false false + k false true false + k false false true) +
      n * (k true true false + k true false true + k false true true) +
      k true true true := by
  rw [lay3_succ, run3_form, lay2_form]; ring

theorem run4_form : ∀ (n : ℕ) (W : Bool → Bool → Bool → ℕ),
    run4 (n + 3) W = Nat.choose n 4 * W false false false +
      Nat.choose n 3 * (W true false false + W false true false + W false false true) +
      Nat.choose n 2 * (W true true false + W true false true + W false true true) +
      n * W true true true
  | 0, W => by simp [run2, run3, run4, lay1, lay2, lay3, sumRange]
  | n + 1, W => by
    have := run4_form n W
    unfold run4 at *
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, sr_succ, this, lay3_form,
      Nat.choose_succ_succ' n 3, Nat.choose_succ_succ' n 2, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right]
    ring

theorem run4_all (d : ℕ) (W : Bool → Bool → Bool → ℕ) :
    run4 d W = Nat.choose (d - 3) 4 * W false false false +
      Nat.choose (d - 3) 3 * (W true false false + W false true false + W false false true) +
      Nat.choose (d - 3) 2 * (W true true false + W true false true + W false true true) +
      (d - 3) * W true true true := by
  rcases Nat.lt_or_ge d 3 with h | h
  · interval_cases d <;> simp [run2, run3, run4, lay1, lay2, lay3, sumRange]
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    rw [run4_form]; simp

def cls (b1 b2 b3 : Bool) : QuadType :=
  match b1, b2, b3 with
  | false, false, false => .skew4
  | true,  false, false => .onePair
  | false, true,  false => .onePair
  | false, false, true  => .onePair
  | true,  false, true  => .twoDisjPairs
  | true,  true,  false => .chain3Plus1
  | false, true,  true  => .chain3Plus1
  | true,  true,  true  => .chain4

theorem classify_eq (i1 i2 i3 i4 : ℕ) :
    classifyQuad i1 i2 i3 i4 = cls (i2 == i1 + 1) (i3 == i2 + 1) (i4 == i3 + 1) := by
  unfold classifyQuad cls
  cases (i2 == i1 + 1) <;> cases (i3 == i2 + 1) <;> cases (i4 == i3 + 1) <;> rfl

theorem sumQuads_eq (d : ℕ) (W : Bool → Bool → Bool → ℕ) :
    sumQuads d (fun i1 i2 i3 i4 => W (i2 == i1 + 1) (i3 == i2 + 1) (i4 == i3 + 1)) =
      run4 d W := rfl

theorem count_eq (d : ℕ) (t : QuadType) :
    countQuads d t = run4 d (fun b1 b2 b3 => if cls b1 b2 b3 == t then 1 else 0) := by
  unfold countQuads
  simp only [classify_eq]
  rfl

theorem total_eq (d : ℕ) :
    totalSmoothQuadrisecants d = run4 d (fun b1 b2 b3 => smoothTransversalCount (cls b1 b2 b3)) := by
  unfold totalSmoothQuadrisecants
  simp only [classify_eq]
  rfl

theorem c2 : ∀ n : ℕ, (2 * (Nat.choose n 2 : ℚ)) = n * (n - 1)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast
    linear_combination c2 n

theorem c3 : ∀ n : ℕ, (6 * (Nat.choose n 3 : ℚ)) = n * (n - 1) * (n - 2)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.choose_succ_succ']; push_cast
    linear_combination c3 n + 3 * c2 n

theorem c4 : ∀ n : ℕ, (24 * (Nat.choose n 4 : ℚ)) = n * (n - 1) * (n - 2) * (n - 3)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.choose_succ_succ']; push_cast
    linear_combination c4 n + 4 * c3 n

theorem sum_choose (d : ℕ) :
    Nat.choose (d - 3) 4 + 3 * Nat.choose (d - 3) 3 + Nat.choose (d - 3) 2 +
      2 * Nat.choose (d - 3) 2 + (d - 3) = Nat.choose d 4 := by
  rcases Nat.lt_or_ge d 3 with h | h
  · interval_cases d <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 := c4 (n + 3)
    push_cast at e1
    qify
    linear_combination (1 / 24 : ℚ) * c4 n + (1 / 2 : ℚ) * c3 n + (3 / 2 : ℚ) * c2 n -
      (1 / 24 : ℚ) * e1

theorem part_counts (d : ℕ) :
    countQuads d .skew4 = choose (d - 3) 4 ∧
      countQuads d .onePair = 3 * choose (d - 3) 3 ∧
      countQuads d .twoDisjPairs = choose (d - 3) 2 ∧
      countQuads d .chain3Plus1 = 2 * choose (d - 3) 2 ∧
      (3 ≤ d → countQuads d .chain4 = d - 3) ∧
      countQuads d .skew4 + countQuads d .onePair + countQuads d .twoDisjPairs +
        countQuads d .chain3Plus1 + countQuads d .chain4 = choose d 4 := by
  simp only [count_eq, run4_all, choose_eq_nat, cls, beq_iff_eq, reduceCtorEq]
  simp only [if_true, if_false]
  refine ⟨by ring, by ring, by ring, by ring, fun _ => by ring, ?_⟩
  rw [← sum_choose d]
  ring

theorem cayley (d : ℕ) (hd : 4 ≤ d) :
    12 * totalSmoothQuadrisecants d = (d - 2) * (d - 3) * (d - 3) * (d - 4) := by
  rw [total_eq, run4_all]
  simp only [cls, smoothTransversalCount]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  rw [show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 4 = k by omega]
  have e1 := c4 (k + 1)
  have e2 := c3 (k + 1)
  have e3 := c2 (k + 1)
  push_cast at e1 e2 e3
  qify
  linear_combination e1 + 6 * e2 + 6 * e3

theorem wong (d : ℕ) (hd : 2 ≤ d) :
    2 * choose d 4 = totalSmoothQuadrisecants d + (d - 2) * choose (d - 2) 2 := by
  rw [total_eq, run4_all, choose_eq_nat, choose_eq_nat]
  simp only [cls, smoothTransversalCount]
  rcases Nat.lt_or_ge d 3 with h | h
  · interval_cases d; decide
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  rw [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega]
  have e1 := c4 (k + 3)
  have e2 := c4 k
  have e3 := c3 k
  have e4 := c2 k
  have e5 := c2 (k + 1)
  push_cast at e1 e5
  qify
  linear_combination (1 / 12 : ℚ) * e1 - (1 / 12 : ℚ) * e2 - (1 / 2 : ℚ) * e3 -
    (1 / 2 : ℚ) * e4 - ((k + 1) / 2 : ℚ) * e5

/-! Plucker geometry. -/

theorem meet_of_projEq {q L A : PluckerVec} (h : ProjEq q L) (hL : LinesMeet L A) :
    LinesMeet q A := by
  obtain ⟨c1, c2, hc1, _, h1, h2, h3, h4, h5, h6⟩ := h
  unfold LinesMeet pluckerPair at *
  have e : c1 * (q.p01 * A.p23 - q.p02 * A.p13 + q.p03 * A.p12 +
      q.p12 * A.p03 - q.p13 * A.p02 + q.p23 * A.p01) =
      c2 * (L.p01 * A.p23 - L.p02 * A.p13 + L.p03 * A.p12 +
      L.p12 * A.p03 - L.p13 * A.p02 + L.p23 * A.p01) := by
    linear_combination A.p23 * h1 - A.p13 * h2 + A.p12 * h3 + A.p03 * h4 - A.p02 * h5 +
      A.p01 * h6
  rw [hL, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hc1

theorem projEq_mk (q L : PluckerVec) (c : ℤ) (hc : c ≠ 0)
    (h1 : q.p01 = c * L.p01) (h2 : q.p02 = c * L.p02) (h3 : q.p03 = c * L.p03)
    (h4 : q.p12 = c * L.p12) (h5 : q.p13 = c * L.p13) (h6 : q.p23 = c * L.p23) :
    ProjEq q L :=
  ⟨1, c, one_ne_zero, hc, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring,
    by rw [h4]; ring, by rw [h5]; ring, by rw [h6]; ring⟩

theorem configA :
    (skewA0.OnGrassmannian ∧ skewA1.OnGrassmannian ∧ skewA2.OnGrassmannian ∧ skewA3.OnGrassmannian ∧
      ¬ LinesMeet skewA0 skewA1 ∧ ¬ LinesMeet skewA0 skewA2 ∧ ¬ LinesMeet skewA0 skewA3 ∧
      ¬ LinesMeet skewA1 skewA2 ∧ ¬ LinesMeet skewA1 skewA3 ∧ ¬ LinesMeet skewA2 skewA3 ∧
      lineE0E1.OnGrassmannian ∧ lineE2E3.OnGrassmannian ∧ ¬ ProjEq lineE0E1 lineE2E3 ∧
      (∀ q : PluckerVec, q.OnGrassmannian →
        ((LinesMeet q skewA0 ∧ LinesMeet q skewA1 ∧ LinesMeet q skewA2 ∧ LinesMeet q skewA3) ↔
        (ProjEq q lineE0E1 ∨ ProjEq q lineE2E3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet,
    pluckerPair, skewA0, skewA1, skewA2, skewA3, lineE0E1, lineE2E3]; done)
  · rintro ⟨c1, c2, hc1, hc2, h1, -⟩
    simp [lineE0E1, lineE2E3] at h1
    exact hc1 h1
  · intro q ⟨hnz, hquad⟩
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      simp only [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3] at h0 h1 h2 h3
      have a13 : q.p13 = 0 := by linarith
      have a02 : q.p02 = 0 := by linarith
      have a03 : q.p03 = 0 := by linarith
      have a12 : q.p12 = 0 := by linarith
      rw [a02, a03] at hquad
      simp only [zero_mul, sub_zero, add_zero] at hquad
      unfold PluckerVec.IsNonzero at hnz
      by_cases h01 : q.p01 = 0
      · have h23 : q.p23 ≠ 0 := by
          simpa [h01, a02, a03, a12, a13] using hnz
        right
        exact projEq_mk q lineE2E3 q.p23 h23 (by simp [lineE2E3, h01]) (by simp [lineE2E3, a02])
          (by simp [lineE2E3, a03]) (by simp [lineE2E3, a12]) (by simp [lineE2E3, a13])
          (by simp [lineE2E3])
      · have h23 : q.p23 = 0 := (mul_eq_zero.mp hquad).resolve_left h01
        left
        exact projEq_mk q lineE0E1 q.p01 h01 (by simp [lineE0E1]) (by simp [lineE0E1, a02])
          (by simp [lineE0E1, a03]) (by simp [lineE0E1, a12]) (by simp [lineE0E1, a13])
          (by simp [lineE0E1, h23])
    · rintro (h | h)
      all_goals exact ⟨meet_of_projEq h (by unfold LinesMeet; decide), meet_of_projEq h (by unfold LinesMeet; decide),
        meet_of_projEq h (by unfold LinesMeet; decide), meet_of_projEq h (by unfold LinesMeet; decide)⟩


theorem cfgB_trans (q : PluckerVec) (hq : q.OnGrassmannian) :
    ((LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineB3) ↔
        (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2)) := by
  obtain ⟨hnz, hquad⟩ := hq
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3] at h0 h1 h2 h3
    have a23 : q.p23 = 0 := by linarith
    have a03 : q.p03 = 0 := by linarith
    have a01 : q.p01 = 0 := by linarith
    have a12 : q.p12 = 0 := by linarith
    rw [a01, a03] at hquad
    simp only [zero_mul, add_zero, zero_sub, neg_eq_zero] at hquad
    unfold PluckerVec.IsNonzero at hnz
    by_cases h02 : q.p02 = 0
    · have h13 : q.p13 ≠ 0 := by
        simpa [a01, h02, a03, a12, a23] using hnz
      left
      exact projEq_mk q lineE1E3 q.p13 h13 (by simp [lineE1E3, a01]) (by simp [lineE1E3, h02])
        (by simp [lineE1E3, a03]) (by simp [lineE1E3, a12]) (by simp [lineE1E3])
        (by simp [lineE1E3, a23])
    · have h13 : q.p13 = 0 := (mul_eq_zero.mp hquad).resolve_left h02
      right
      exact projEq_mk q lineE0E2 q.p02 h02 (by simp [lineE0E2, a01]) (by simp [lineE0E2])
        (by simp [lineE0E2, a03]) (by simp [lineE0E2, a12]) (by simp [lineE0E2, h13])
        (by simp [lineE0E2, a23])
  · rintro (h | h)
    all_goals exact ⟨meet_of_projEq h (by unfold LinesMeet; decide),
      meet_of_projEq h (by unfold LinesMeet; decide),
      meet_of_projEq h (by unfold LinesMeet; decide), meet_of_projEq h (by unfold LinesMeet; decide)⟩

theorem cfgC_trans (q : PluckerVec) (hq : q.OnGrassmannian) :
    ((LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineC3) ↔
        (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2)) := by
  obtain ⟨hnz, hquad⟩ := hq
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3] at h0 h1 h2 h3
    have a23 : q.p23 = 0 := by linarith
    have a03 : q.p03 = 0 := by linarith
    have a01 : q.p01 = 0 := by linarith
    have a12 : q.p12 = 0 := by linarith
    rw [a01, a03] at hquad
    simp only [zero_mul, add_zero, zero_sub, neg_eq_zero] at hquad
    unfold PluckerVec.IsNonzero at hnz
    by_cases h02 : q.p02 = 0
    · have h13 : q.p13 ≠ 0 := by
        simpa [a01, h02, a03, a12, a23] using hnz
      left
      exact projEq_mk q lineE1E3 q.p13 h13 (by simp [lineE1E3, a01]) (by simp [lineE1E3, h02])
        (by simp [lineE1E3, a03]) (by simp [lineE1E3, a12]) (by simp [lineE1E3])
        (by simp [lineE1E3, a23])
    · have h13 : q.p13 = 0 := (mul_eq_zero.mp hquad).resolve_left h02
      right
      exact projEq_mk q lineE0E2 q.p02 h02 (by simp [lineE0E2, a01]) (by simp [lineE0E2])
        (by simp [lineE0E2, a03]) (by simp [lineE0E2, a12]) (by simp [lineE0E2, h13])
        (by simp [lineE0E2, a23])
  · rintro (h | h)
    all_goals exact ⟨meet_of_projEq h (by unfold LinesMeet; decide),
      meet_of_projEq h (by unfold LinesMeet; decide),
      meet_of_projEq h (by unfold LinesMeet; decide), meet_of_projEq h (by unfold LinesMeet; decide)⟩

theorem cfgD (q : PluckerVec) (hq : q.OnGrassmannian) (h0 : LinesMeet q lineE0E1)
    (h1 : LinesMeet q lineE1E2) (h2 : LinesMeet q lineE2E3) :
    PassesThroughE1 q ∨ PassesThroughE2 q := by
  obtain ⟨_, hquad⟩ := hq
  simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineE2E3] at h0 h1 h2
  have a23 : q.p23 = 0 := by linarith
  have a03 : q.p03 = 0 := by linarith
  have a01 : q.p01 = 0 := by linarith
  rw [a01, a03] at hquad
  simp only [zero_mul, add_zero, zero_sub, neg_eq_zero] at hquad
  rcases mul_eq_zero.mp hquad with h | h
  · exact Or.inl ⟨h, a03, a23⟩
  · exact Or.inr ⟨a01, a03, h⟩

theorem everything : type_of% @OMA.S_mo_423445.main := by
  refine ⟨configA, ?_, ?_, ?_, part_counts, cayley, wong⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cfgB_trans⟩
    all_goals norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair, PassesThroughE1, PassesThroughE2, PassesThroughE3, lineE0E1, lineE0E2, lineE1E2, lineE1E3, lineE2E3, lineB2, lineB3, lineC3]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cfgC_trans⟩
    all_goals norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair, PassesThroughE1, PassesThroughE2, PassesThroughE3, lineE0E1, lineE0E2, lineE1E2, lineE1E3, lineE2E3, lineB2, lineB3, lineC3]
  · refine ⟨?_, ?_, ?_, cfgD⟩
    all_goals norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair, PassesThroughE1, PassesThroughE2, PassesThroughE3, lineE0E1, lineE0E2, lineE1E2, lineE1E3, lineE2E3, lineB2, lineB3, lineC3]

end OMA.X170w3C

theorem OMA.solution : type_of% @OMA.S_mo_423445.main := OMA.X170w3C.everything
