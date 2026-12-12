import OMAStatements.S_mo_373692
import Mathlib
open OMA.S_mo_373692 Finset

theorem OMA.S_mo_373692.prodFin_eq (F : ℕ → ℚ) : ∀ n, prodFin n F = ∏ i ∈ range n, F i
  | 0 => by simp [prodFin]
  | n + 1 => by rw [prodFin, prod_range_succ, OMA.S_mo_373692.prodFin_eq F n]

theorem OMA.S_mo_373692.sumFin_eq (F : ℕ → ℚ) : ∀ n, sumFin n F = ∑ i ∈ range n, F i
  | 0 => by simp [sumFin]
  | n + 1 => by rw [sumFin, sum_range_succ, OMA.S_mo_373692.sumFin_eq F n]

theorem OMA.S_mo_373692.fact_eq : ∀ n, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [fact, OMA.S_mo_373692.fact_eq n, Nat.factorial_succ]

theorem OMA.S_mo_373692.L1 (c : ℚ) : ∀ k : ℕ,
    ∏ j ∈ range k, (c * ((k : ℚ) - j)) = c ^ k * (k.factorial : ℚ)
  | 0 => by simp
  | k + 1 => by
    rw [prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]
    rw [OMA.S_mo_373692.L1 c k, Nat.factorial_succ]
    push_cast; ring

theorem OMA.S_mo_373692.L2 (c : ℚ) (k : ℕ) : ∀ n : ℕ,
    ∏ j ∈ range (k + 1 + n), (if j = k then 1 else c * ((k : ℚ) - j)) =
      (-1) ^ n * c ^ (k + n) * (k.factorial : ℚ) * (n.factorial : ℚ)
  | 0 => by
    rw [add_zero, prod_range_succ, if_pos rfl, mul_one]
    rw [prod_congr rfl (fun j hj => if_neg (by simp at hj; omega)), OMA.S_mo_373692.L1]
    simp
  | n + 1 => by
    rw [show k + 1 + (n + 1) = (k + 1 + n) + 1 by omega, prod_range_succ,
      OMA.S_mo_373692.L2 c k n, if_neg (by omega), Nat.factorial_succ]
    push_cast; ring

theorem OMA.S_mo_373692.sgn (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    (-1 : ℚ) ^ (2 * m + 1 - k) = (-1) ^ (k + 1) := by
  have h1 : (-1 : ℚ) ^ (2 * m + 1 - k) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add, show 2 * m + 1 - k + (k + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
  have h2 : (-1 : ℚ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (2 * m + 1 - k) = (-1) ^ (2 * m + 1 - k) * ((-1) ^ (k + 1) * (-1) ^ (k + 1)) := by
        rw [h2, mul_one]
    _ = (-1) ^ (k + 1) := by rw [← mul_assoc, h1, one_mul]

theorem OMA.S_mo_373692.te_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k = (-1) ^ (k + 1) * 2 ^ (2 * m + 1) * (k.factorial : ℚ) *
      ((2 * m + 1 - k).factorial : ℚ) := by
  unfold tangentEuler
  rw [OMA.S_mo_373692.prodFin_eq, ← OMA.S_mo_373692.sgn m k hk]
  have h := OMA.S_mo_373692.L2 2 k (2 * m + 1 - k)
  rw [show k + 1 + (2 * m + 1 - k) = 2 * m + 2 by omega,
    show k + (2 * m + 1 - k) = 2 * m + 1 by omega] at h
  rw [← h]
  refine prod_congr rfl (fun j _ => ?_)
  split_ifs with hj
  · rfl
  · simp only [sl2Weight]; ring

theorem OMA.S_mo_373692.psl_prod (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    ∏ j ∈ range (2 * m + 2), (if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2) =
      (-1) ^ (k + 1) * (k.factorial : ℚ) * ((2 * m + 1 - k).factorial : ℚ) := by
  rw [← OMA.S_mo_373692.sgn m k hk]
  have h := OMA.S_mo_373692.L2 1 k (2 * m + 1 - k)
  rw [show k + 1 + (2 * m + 1 - k) = 2 * m + 2 by omega, one_pow, mul_one] at h
  rw [← h]
  refine prod_congr rfl (fun j _ => ?_)
  split_ifs with hj
  · rfl
  · simp only [sl2Weight]; ring

theorem OMA.S_mo_373692.w_refl (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := by
  simp only [sl2Weight]; rw [Nat.cast_sub hk]; push_cast; ring

theorem OMA.S_mo_373692.te_refl (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
  rw [OMA.S_mo_373692.te_eq m _ (by omega), OMA.S_mo_373692.te_eq m k hk,
    show 2 * m + 1 - (2 * m + 1 - k) = k by omega, pow_succ, OMA.S_mo_373692.sgn m k hk]
  ring

theorem OMA.S_mo_373692.res_refl (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    fixedPointResidue m (2 * m + 1 - k) = -fixedPointResidue m k := by
  unfold fixedPointResidue
  rw [OMA.S_mo_373692.w_refl m k hk, OMA.S_mo_373692.te_refl m k hk,
    Even.neg_pow ⟨m - 1, by omega⟩, div_neg]

theorem OMA.S_mo_373692.kir (m : ℕ) (hm : 1 ≤ m) :
    sl2IntersectionNumber m = kirwanBinomialFormula m := by
  unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
  rw [OMA.S_mo_373692.sumFin_eq, OMA.S_mo_373692.sumFin_eq, mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  simp at hk
  have h2 : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m - 1) * 4 := by
    rw [show 2 * m + 1 = 2 * m - 1 + 2 by omega, pow_add]; norm_num
  unfold fixedPointResidue
  rw [OMA.S_mo_373692.te_eq m k (by omega), h2]
  simp only [OMA.S_mo_373692.fact_eq]
  have f1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : ((2 * m + 1 - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rcases neg_one_pow_eq_or ℚ (k + 1) with h | h <;> rw [h] <;> field_simp <;> ring

/-- The tangent Euler class is ∏_{j≠k} 2(k−j) = (−1)^{k+1}2^{2m+1}k!(2m+1−k)!, so the
residues are odd under k ↦ 2m+1−k (giving the cancellation), the SL₂/PSL₂/Kirwan formulas agree
term by term after cancelling powers of 2, and the listed values are direct evaluations. -/
theorem OMA.solution : type_of% @OMA.S_mo_373692.main := by
  have te : ∀ m k, k ≤ 2 * m + 1 → tangentEuler m k = (-1) ^ (k + 1) * 2 ^ (2 * m + 1) *
      (k.factorial : ℚ) * ((2 * m + 1 - k).factorial : ℚ) := OMA.S_mo_373692.te_eq
  refine ⟨fun m hm => ⟨fun k hk => ⟨?_, ?_⟩, fun k hk => ⟨OMA.S_mo_373692.w_refl m k hk,
    OMA.S_mo_373692.te_refl m k hk⟩, ?_⟩, fun m hm => ⟨OMA.S_mo_373692.kir m hm, ?_⟩, ?_, ?_⟩
  · rw [te m k hk, OMA.S_mo_373692.fact_eq, OMA.S_mo_373692.fact_eq]
  · rw [te m k hk]; simp [Nat.factorial_ne_zero]
  · unfold jkPositiveSum jkNegativeSum
    rw [OMA.S_mo_373692.sumFin_eq, OMA.S_mo_373692.sumFin_eq]
    have : ∑ k ∈ range (m + 1), fixedPointResidue m (m + 1 + k) =
        ∑ k ∈ range (m + 1), -fixedPointResidue m (m + 1 - 1 - k) := by
      refine sum_congr rfl (fun k hk => ?_)
      simp at hk
      rw [← OMA.S_mo_373692.res_refl m (m + 1 - 1 - k) (by omega)]
      congr 1; omega
    rw [this, sum_neg_distrib, sum_range_reflect (fun k => fixedPointResidue m k)]; ring
  · unfold psl2IntersectionNumber sl2IntersectionNumber jkPositiveSum
    rw [OMA.S_mo_373692.sumFin_eq, OMA.S_mo_373692.sumFin_eq, mul_sum, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    simp at hk
    rw [OMA.S_mo_373692.prodFin_eq, OMA.S_mo_373692.psl_prod m k (by omega)]
    unfold fixedPointResidue
    rw [te m k (by omega)]
    have h2 : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m - 2) * 8 := by
      rw [show 2 * m + 1 = 2 * m - 2 + 3 by omega, pow_add]; norm_num
    rw [h2, div_pow]
    have f1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((2 * m + 1 - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rcases neg_one_pow_eq_or ℚ (k + 1) with h | h <;> rw [h] <;> field_simp <;> ring
  · have s2 : sl2IntersectionNumber 2 = 1 / 96 := by
      rw [OMA.S_mo_373692.kir 2 (by norm_num)]
      unfold kirwanBinomialFormula
      rw [OMA.S_mo_373692.sumFin_eq]
      simp [sum_range_succ, OMA.S_mo_373692.fact_eq, Nat.factorial, sl2Weight]
      norm_num
    refine ⟨?_, ?_, ?_, s2, ?_, ?_⟩
    · unfold fixedPointResidue; rw [te 2 0 (by norm_num)]
      norm_num [sl2Weight, Nat.factorial]
    · unfold fixedPointResidue; rw [te 2 1 (by norm_num)]
      norm_num [sl2Weight, Nat.factorial]
    · unfold fixedPointResidue; rw [te 2 2 (by norm_num)]
      norm_num [sl2Weight, Nat.factorial]
    · rw [s2]; norm_num [weightedProjSelfIntersection]
    · rw [s2]; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;>
    · rw [OMA.S_mo_373692.kir _ (by norm_num)]
      unfold kirwanBinomialFormula
      rw [OMA.S_mo_373692.sumFin_eq]
      simp [sum_range_succ, OMA.S_mo_373692.fact_eq, Nat.factorial, sl2Weight]
      norm_num
