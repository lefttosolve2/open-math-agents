import OMAStatements.S_mo_281382
import Mathlib

namespace OMA.P281382

theorem pts_eq (a b d N : ℤ) (hd : 0 < d) (c : ℚ × ℚ) (r2 : ℚ)
    (hc1 : c.1 = (a : ℚ) / d) (hc2 : c.2 = (b : ℚ) / d) (hr : r2 = (N : ℚ) / (d : ℚ) ^ 2) :
    OMA.S_mo_281382.pts c r2 = {p : ℤ × ℤ | (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N} := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  ext p
  simp only [OMA.S_mo_281382.pts, Set.mem_setOf_eq, hc1, hc2, hr]
  have key : ((p.1 : ℚ) - a / d) ^ 2 + ((p.2 : ℚ) - b / d) ^ 2
      = (((d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 : ℤ) : ℚ) / (d : ℚ) ^ 2 := by
    push_cast
    field_simp
  rw [key, div_left_inj' (pow_ne_zero 2 hd')]
  exact Int.cast_inj

theorem box_eq (a b d N B : ℤ)
    (hB : ∀ x y : ℤ, (d * x - a) ^ 2 + (d * y - b) ^ 2 = N → -B ≤ x ∧ x ≤ B ∧ -B ≤ y ∧ y ≤ B) :
    {p : ℤ × ℤ | (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N}
      = ↑((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
          (fun p : ℤ × ℤ => (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := hB x y h
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h⟩
  · intro h
    exact h.2

theorem count (a b d N B : ℤ) (hd : 0 < d) (c : ℚ × ℚ) (r2 : ℚ)
    (hc1 : c.1 = (a : ℚ) / d) (hc2 : c.2 = (b : ℚ) / d) (hr : r2 = (N : ℚ) / (d : ℚ) ^ 2)
    (hB : ∀ x y : ℤ, (d * x - a) ^ 2 + (d * y - b) ^ 2 = N → -B ≤ x ∧ x ≤ B ∧ -B ≤ y ∧ y ≤ B)
    (k : ℕ) (hk : ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
          (fun p : ℤ × ℤ => (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N)).card = k) :
    (OMA.S_mo_281382.pts c r2).ncard = k := by
  rw [pts_eq a b d N hd c r2 hc1 hc2 hr, box_eq a b d N B hB, Set.ncard_coe_finset, hk]

end OMA.P281382

open OMA.P281382 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_281382.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine count 1 1 2 2 1 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 4 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1)]
  · refine count 1 1 6 1250 6 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 5 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (6 * x - 1), sq_nonneg (6 * y - 1)]
  · refine count 1 0 2 25 3 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 6 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 0)]
  · refine count 9 5 22 276250 24 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 7 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (22 * x - 9), sq_nonneg (22 * y - 5)]
  · refine count 1 1 2 10 2 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 8 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1)]
  · refine count 1 1 6 8450 16 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 9 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (6 * x - 1), sq_nonneg (6 * y - 1)]
  · refine count 1 0 2 625 13 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ 10 (by decide)
    intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 0)]

