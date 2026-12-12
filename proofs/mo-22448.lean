import OMAStatements.S_mo_22448
import Mathlib

namespace OMA.Sol22448
open OMA.S_mo_22448

theorem natPow_eq (n k : Nat) : natPow n k = n ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow, ih, pow_succ, mul_comm]

theorem pow_smul {m : Nat} (X : ProjIntersectionRing m) (p : Nat) (x : X.A) (k : Nat) :
    ringPow X (X.natSmul p x) (k + 1) = X.natSmul (p ^ (k + 1)) (ringPow X x (k + 1)) := by
  induction k with
  | zero =>
    simp only [ringPow, zero_add, pow_one]
    rw [X.natSmul_mul]
  | succ k ih =>
    rw [ringPow, ih, X.natSmul_mul, X.mul_natSmul, X.natSmul_natSmul, pow_succ p (k + 1),
      mul_comm (p ^ (k + 1)) p]
    rfl

theorem pull_pow {m : Nat} {X Y : ProjIntersectionRing m} (F : FiniteProjMorphism X Y)
    (y : Y.A) (k : Nat) : F.pull (ringPow Y y k) = ringPow X (F.pull y) k := by
  induction k with
  | zero => exact F.pull_one
  | succ k ih => simp only [ringPow]; rw [F.pull_mul, ih]

theorem part1 (m : Nat) (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y) :
    (F.mapDeg : Int) * projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X := by
  have hpp : ∀ y : Y.A, F.push (F.pull y) = Y.natSmul F.mapDeg y := by
    intro y
    have := F.proj_formula X.one y
    rw [X.one_mul, F.push_one, Y.natSmul_mul, Y.one_mul] at this
    exact this
  have h1 := F.degInt_push (F.pull (ringPow Y Y.H m))
  rw [hpp, Y.degInt_natSmul, pull_pow, F.pull_H] at h1
  unfold projDeg
  rw [h1, natPow_eq]
  cases m with
  | zero => simp [ringPow]
  | succ k => rw [pow_smul, X.degInt_natSmul]

theorem binom_lt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [binom]; rw [ih k (by omega), ih (k + 1) (by omega)]

theorem segre (a b k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [segrePow, prodOne]
    by_cases h : i.val = 0 ∧ j.val = 0
    · rw [if_pos h, if_pos (by omega), h.1]; rfl
    · rw [if_neg h, if_neg (by omega)]
  | succ k ih =>
    simp only [segrePow, prodAdd, mulH1, mulH2]
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [dif_pos rfl, dif_neg (by omega), ih]
      simp only [zero_add]
      by_cases h : j - 1 = k
      · rw [if_pos h, if_pos (by omega)]; try simp [binom]
      · rw [if_neg h, if_neg (by omega)]; try simp
    · rw [dif_neg (by omega), dif_pos rfl, ih]
      simp only [add_zero]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases h : i' = k
      · subst h; rw [if_pos rfl, if_pos rfl]
        have : binom i' (i' + 1) = 0 := binom_lt i' (i' + 1) (by omega)
        simp [binom, this]
      · rw [if_neg h, if_neg (by omega)]; try simp
    · rw [dif_neg (by omega), dif_neg (by omega), ih, ih]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases h : i' + 1 + j = k + 1
      · rw [if_pos (by omega), if_pos (by omega), if_pos h]
        simp only [binom]; push_cast; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg h]; simp

theorem sumsq (k : Nat) (m : Fin k → Int) :
    0 ≤ sumInt k (fun i => m i * m i) ∧
      ((∃ i : Fin k, m i ≠ 0) → 0 < sumInt k (fun i => m i * m i)) := by
  induction k with
  | zero => exact ⟨le_refl _, fun ⟨i, _⟩ => i.elim0⟩
  | succ k ih =>
    have ih' := ih (fun i => m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    simp only [sumInt]
    have h0 : 0 ≤ m 0 * m 0 := mul_self_nonneg _
    refine ⟨by linarith [ih'.1], ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨i, hil⟩ := i
    rcases i with _ | i
    · have : 0 < m 0 * m 0 := mul_self_pos.mpr hi
      linarith [ih'.1]
    · have := ih'.2 ⟨⟨i, by omega⟩, hi⟩
      linarith

end OMA.Sol22448

/-- Projection formula: `push ∘ pull = mapDeg •` and `pull (H^m) = polyDeg^m • H^m`, then compare
degrees; the Segre powers satisfy Pascal's rule; the blow-up pairing subtracts a sum of squares;
the rest is computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_22448.main := by
  open OMA.S_mo_22448 OMA.Sol22448 in
  refine ⟨part1, ?_, ?_, segre, ?_, by decide, ?_, ?_⟩
  · intro m X Y F hX hY
    have h := part1 m X Y F
    rw [hX, hY, mul_one, mul_one] at h
    have he : F.mapDeg = natPow F.polyDeg m := by exact_mod_cast h
    refine ⟨he, fun hm hp => ?_⟩
    rw [he, natPow_eq]
    calc F.polyDeg = F.polyDeg ^ 1 := (pow_one _).symm
      _ < F.polyDeg ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  · intro m X Y F h1
    have h := part1 m X Y F
    rw [h1] at h; simpa using h
  · intro a b
    unfold prodDegInt
    rw [segre]; simp
  · intro k d m
    have := sumsq k m
    unfold blowupPair
    exact ⟨by linarith [this.1], fun h => by linarith [this.2 h]⟩
  · refine ⟨?_, by decide⟩
    intro x y z
    simp only [cremonaMap]
    refine ⟨by ring, by ring, by ring⟩
