import OMAStatements.S_mo_215491
import Mathlib
namespace OMA.S_mo_215491
lemma q1 {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) : (a ^ n) ^ (1 / n) = a := by
  rw [one_div]; exact Real.rpow_rpow_inv ha hn.ne'
lemma q2 {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) : (a ^ (1 / n)) ^ n = a := by
  rw [one_div]; exact Real.rpow_inv_rpow ha hn.ne'
lemma q3 {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (h1 : a ≤ 1) : a ^ n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg ha _, Real.rpow_le_one ha h1 hn.le⟩
lemma q4 {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (h1 : a ≤ 1) : a ^ (1/n) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg ha _, Real.rpow_le_one ha h1 (by positivity)⟩
end OMA.S_mo_215491
open OMA.S_mo_215491

open OMA.S_mo_215491 in
theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1 x hx
    obtain ⟨h0, h1⟩ := hx
    have hD : 0 < 1 - (1 - p) * x := by nlinarith
    have hE : 0 < 1 - (1 - p) * A1 p x := by
      unfold A1
      have : 1 - (1 - p) * ((1 - x) / (1 - (1 - p) * x)) = p / (1 - (1 - p) * x) := by
        field_simp; ring
      rw [this]; positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold A1; positivity
    · unfold A1; rw [div_le_one hD]; nlinarith
    · have hne := hD.ne'
      have e1 : 1 - A1 p x = p * x / (1 - (1 - p) * x) := by
        unfold A1; rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
      have e2 : 1 - (1 - p) * A1 p x = p / (1 - (1 - p) * x) := by
        unfold A1; rw [eq_div_iff hne, sub_mul, mul_assoc, div_mul_cancel₀ _ hne]; ring
      show (1 - A1 p x) / (1 - (1 - p) * A1 p x) = x
      rw [e1, e2, div_div_div_cancel_right₀ hne]
      field_simp
  · intro n hn x hx
    obtain ⟨h0, h1⟩ := hx
    have hy := q4 hn (sub_nonneg.2 h1) (by linarith)
    have hy' : 0 ≤ 1 - (1 - x) ^ (1 / n) := by linarith [hy.2]
    have hu := q3 hn hy' (by linarith [hy.1])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold A2; linarith [hu.2]
    · unfold A2; linarith [hu.1]
    · have e : 1 - A2 n x = (1 - (1 - x) ^ (1 / n)) ^ n := by unfold A2; ring
      have : A2 n (A2 n x) = 1 - (1 - (1 - A2 n x) ^ (1 / n)) ^ n := by
        unfold A2; ring_nf
      rw [this, e, q1 hn hy']
      have : (1:ℝ) - (1 - (1 - x) ^ (1 / n)) = (1 - x) ^ (1 / n) := by ring
      rw [this, q2 hn (sub_nonneg.2 h1)]; ring
  · intro n hn x hx
    obtain ⟨h0, h1⟩ := hx
    have hy := q3 hn h0 h1
    have hy' : 0 ≤ 1 - x ^ n := by linarith [hy.2]
    have hv := q4 hn hy' (by linarith [hy.1])
    refine ⟨?_, ?_⟩
    · exact hv
    · have : A3 n (A3 n x) = (1 - ((1 - x ^ n) ^ (1 / n)) ^ n) ^ (1 / n) := rfl
      rw [this, q2 hn hy']
      have : (1:ℝ) - (1 - x ^ n) = x ^ n := by ring
      rw [this, q1 hn h0]
