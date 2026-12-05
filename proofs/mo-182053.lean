import OMAStatements.S_mo_182053
open OMA.S_mo_182053
namespace OMAAux_S_mo_182053

theorem main_aux : ¬ ∃ A : Set (Event → ℝ), ∀ p q : Event, p 0 < q 0 → 0 < interval p q → IsLUB ((fun f : Event → ℝ => |f q - f p|) '' A) (Real.sqrt (interval p q))  := by
  rintro ⟨A, h⟩
  let p : Event := ![0, 0, 0, 0]
  let r : Event := ![1, 9 / 10, 0, 0]
  let q : Event := ![2, 0, 0, 0]
  have i1 : interval p r = 19 / 100 := by simp [interval, p, r]; norm_num
  have i2 : interval r q = 19 / 100 := by simp [interval, q, r]; norm_num
  have i3 : interval p q = 4 := by simp [interval, p, q]; norm_num
  have t1 : p 0 < r 0 := by simp [p, r]
  have t2 : r 0 < q 0 := by simp [q, r]
  have t3 : p 0 < q 0 := t1.trans t2
  have h1 := h p r t1 (by rw [i1]; norm_num)
  have h2 := h r q t2 (by rw [i2]; norm_num)
  have h3 := h p q t3 (by rw [i3]; norm_num)
  have le : Real.sqrt (interval p q) ≤ Real.sqrt (interval p r) + Real.sqrt (interval r q) := by
    refine h3.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    have a : |f r - f p| ≤ Real.sqrt (interval p r) := h1.1 ⟨f, hf, rfl⟩
    have b : |f q - f r| ≤ Real.sqrt (interval r q) := h2.1 ⟨f, hf, rfl⟩
    have := abs_sub_le (f q) (f r) (f p)
    simp only
    linarith
  rw [i1, i2, i3] at le
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have s : Real.sqrt (19 / 100) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [s4] at le
  linarith
end OMAAux_S_mo_182053

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by exact @OMAAux_S_mo_182053.main_aux
