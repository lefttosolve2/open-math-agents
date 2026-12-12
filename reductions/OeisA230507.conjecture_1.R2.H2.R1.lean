import OMAReductions.R_OeisA230507_conjecture_1_R2

-- Credit: @billylubanski
-- Isolate the three central frequencies. The first moment is rotated by
-- a cube root of the target phase before imposing linear bounds. No control
-- of absolute values is required for the remaining signed major sum.
-- The tighter first-moment box through 375 allows a larger signed loss there.
-- The conjugation argument follows @scsa007316, desk note 1013794.

namespace OMA.R_OeisA230507_conjecture_1_R2_H2_R1

open Finset AddChar
open scoped ComplexConjugate

def H1 : Prop :=
  ∀ n : ℕ, 200 < n →
    let w : ℕ → ℂ := fun m =>
      if (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime then
        (Real.log (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) ^ 3 + 1) : ℝ)
      else 0
    let W := (∑ m ∈ Icc 1 n, w m).re
    let F := fun j : ZMod (3 * n + 1) =>
      ∑ m ∈ Icc 1 n, w m * ZMod.stdAddChar ((m : ZMod (3 * n + 1)) * j)
    ∃ u : ℂ, u ^ 3 = ZMod.stdAddChar (-(n : ZMod (3 * n + 1))) ∧
      (if n ≤ 375 then 73 else 71) * W ≤ 100 * (F 1 * u).re ∧
      100 * |(F 1 * u).im| ≤ (if n ≤ 375 then 34 else 37) * W

def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    let w : ℕ → ℂ := fun m =>
      if (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime then
        (Real.log (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) ^ 3 + 1) : ℝ)
      else 0
    let W := (∑ m ∈ Icc 1 n, w m).re
    let F := fun j : ZMod (3 * n + 1) =>
      ∑ m ∈ Icc 1 n, w m * ZMod.stdAddChar ((m : ZMod (3 * n + 1)) * j)
    let J : Finset (ZMod (3 * n + 1)) := by
      classical
      exact univ.filter fun j =>
        ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
          Int.natAbs ((j.val * q : ℕ) - (a * (3 * n + 1) : ℕ) : ℤ) * n ≤
            Nat.log 2 n * (3 * n + 1)
    let C := fun j : ZMod (3 * n + 1) =>
      F j ^ 3 * ZMod.stdAddChar (-((n : ZMod (3 * n + 1)) * j))
    0 - ((if n ≤ 375 then 5 / 4 else 11 / 10) * W ^ 3) ≤
      (∑ j ∈ ((J.erase 0).erase 1).erase (-1), C j).re

lemma cubicBox {W x y A B L : ℝ} (hw : 0 < W) (ha : 0 < A) (_hb : 0 ≤ B)
    (hgap : 0 < A ^ 2 - 3 * B ^ 2) (hc : L < 1 + 2 * A * (A ^ 2 - 3 * B ^ 2))
    (hx : A * W ≤ x) (hy : |y| ≤ B * W) :
    L * W ^ 3 < W ^ 3 + 2 * (x ^ 3 - 3 * x * y ^ 2) := by
  have hpos := mul_pos ha hw
  have hsq : (A * W) ^ 2 ≤ x ^ 2 := by nlinarith
  have hy2 : y ^ 2 ≤ (B * W) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hlo : (A ^ 2 - 3 * B ^ 2) * W ^ 2 ≤ x ^ 2 - 3 * y ^ 2 := by nlinarith
  have hmul := mul_le_mul hx hlo (by positivity) (hpos.le.trans hx)
  have hs := mul_lt_mul_of_pos_right hc (pow_pos hw 3)
  linarith only [hmul, hs]

lemma pairGain (n : ℕ) (W : ℝ) (z : ℂ) (hw : 0 < W)
    (hx : (if n ≤ 375 then 73 else 71) * W ≤ 100 * z.re)
    (hy : 100 * |z.im| ≤ (if n ≤ 375 then 34 else 37) * W) :
    (if n ≤ 375 then 5 / 4 else 11 / 10) * W ^ 3 < W ^ 3 + 2 * (z ^ 3).re := by
  have hcube : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [hcube]
  by_cases h : n ≤ 375
  · simp only [if_pos h] at hx hy ⊢
    exact cubicBox (A := 73/100) (B := 34/100) hw (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simp only [if_neg h] at hx hy ⊢
    exact cubicBox (A := 71/100) (B := 37/100) hw (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem main : H1 → H2 → OMA.R_OeisA230507_conjecture_1_R2.H2 := by
  classical
  intro low tail n hn
  let w : ℕ → ℂ := fun m =>
      if (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime then
        (Real.log (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) ^ 3 + 1) : ℝ)
      else 0
  let W := (∑ m ∈ Icc 1 n, w m).re
  let F := fun j : ZMod (3 * n + 1) =>
      ∑ m ∈ Icc 1 n, w m * ZMod.stdAddChar ((m : ZMod (3 * n + 1)) * j)
  let J : Finset (ZMod (3 * n + 1)) := by
      classical
      exact univ.filter fun j =>
        ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
          Int.natAbs ((j.val * q : ℕ) - (a * (3 * n + 1) : ℕ) : ℤ) * n ≤
            Nat.log 2 n * (3 * n + 1)
  let C := fun j : ZMod (3 * n + 1) =>
    F j ^ 3 * ZMod.stdAddChar (-((n : ZMod (3 * n + 1)) * j))
  change 0 < (∑ j ∈ J, C j).re
  have rwgt (m : ℕ) : conj (w m) = w m := by unfold w; split <;> simp
  have hwgt (m : ℕ) : 0 ≤ (w m).re := by
    unfold w
    split
    · simp only [Complex.ofReal_re]
      apply mul_nonneg <;> apply Real.log_nonneg <;>
        nlinarith [Nat.cast_nonneg (α := ℝ) m, show 0 ≤ (m:ℝ)^3 by positivity]
    · simp
  have hw1 : 0 < (w 1).re := by
    unfold w
    rw [if_pos (by decide), Complex.ofReal_re]
    exact mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hw : 0 < W := by
    unfold W
    rw [Complex.re_sum]
    exact sum_pos' (fun m _ => hwgt m) ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hw1⟩
  have h0 : (C 0).re = W ^ 3 := by
    have hF : F 0 = (W : ℂ) := by
      simp only [F, W, mul_zero, AddChar.map_zero_eq_one, mul_one, Complex.re_sum, Complex.ofReal_sum]
      exact sum_congr rfl fun m _ => by unfold w; split <;> simp
    simp [C, hF, ← Complex.ofReal_pow]
  have hneg : C (-1) = conj (C 1) := by
    have hF : F (-1) = conj (F 1) := by
      simp [F, mul_neg, AddChar.map_neg_eq_conj, rwgt]
    simp only [C, hF, map_mul, map_pow, mul_neg, AddChar.map_neg_eq_conj]
  have hlog : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).2 (by norm_num; omega)
  have hm : n ≤ Nat.log 2 n * (3 * n + 1) :=
    le_trans (by omega : n ≤ 3 * n + 1) (Nat.le_mul_of_pos_left _ hlog)
  have hval : (1 : ZMod (3 * n + 1)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < 3 * n + 1 by omega)
  have one_ne : (1 : ZMod (3 * n + 1)) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [hval, ZMod.val_zero] at hh
    omega
  let : NeZero (1 : ZMod (3 * n + 1)) := ⟨one_ne⟩
  have hvalneg : (-1 : ZMod (3 * n + 1)).val = 3 * n := by
    rw [ZMod.val_neg_of_ne_zero, hval]
    omega
  have hj0 : 0 ∈ J := by
    simp only [J, mem_filter, mem_univ, true_and]
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, hlog⟩, 0, by decide, by simp⟩
  have hj1 : 1 ∈ J.erase 0 := by
    simp only [J, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨one_ne, 1, mem_Icc.mpr ⟨le_rfl, hlog⟩, 0, by decide, ?_⟩
    simpa [hval] using hm
  have hjn : -1 ∈ (J.erase 0).erase 1 := by
    have hv : (-1 : ZMod (3 * n + 1)) ≠ 1 := by
      intro h
      have := congrArg ZMod.val h
      rw [hvalneg, hval] at this
      omega
    have hz : (-1 : ZMod (3 * n + 1)) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [hvalneg, ZMod.val_zero] at this
      omega
    simp only [J, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨hv, hz, 1, mem_Icc.mpr ⟨le_rfl, hlog⟩, 1, by decide, ?_⟩
    have heq : ((((-1 : ZMod (3*n+1)).val * 1 : ℕ) : ℤ) - ((1 * (3*n+1) : ℕ) : ℤ)) = -1 := by
      rw [hvalneg]
      omega
    rw [heq]
    simpa using hm
  obtain ⟨u, hu, hx, hy⟩ := low n hn
  have hphase : C 1 = (F 1 * u) ^ 3 := by simp only [C, mul_pow, hu, mul_one]
  have gain := pairGain n W (F 1 * u) hw hx hy
  have rest : -((if n ≤ 375 then 5 / 4 else 11 / 10) * W ^ 3) ≤
      (∑ j ∈ ((J.erase 0).erase 1).erase (-1), C j).re := by simpa only [zero_sub] using tail n hn
  rw [← add_sum_erase J C hj0, ← add_sum_erase _ C hj1, ← add_sum_erase _ C hjn]
  simp only [Complex.add_re, hneg, Complex.conj_re, h0, hphase]
  linarith only [gain, rest]

end OMA.R_OeisA230507_conjecture_1_R2_H2_R1
