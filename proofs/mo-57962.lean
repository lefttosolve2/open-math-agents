import OMAStatements.S_mo_57962
import Mathlib

open OMA.S_mo_57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  set r : ℝ := Real.sqrt (b * c / (d * a))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  have h1r_pos : 0 < 1 + r := by linarith
  constructor
  · let x : ℝ := 1 / (2 * (1 + r))
    let y : ℝ := r / (2 * (1 + r))
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hy_pos : 0 < y := by dsimp [y]; positivity
    let l : ℝ := 1
    let α : ℝ := x / a
    let β : ℝ := y / b
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    let m : ℝ := y / (α * c)
    have hm_pos : 0 < m := by dsimp [m]; positivity
    refine ⟨l, m, α, β, one_pos, hm_pos, hα_pos, hβ_pos, ?_⟩
    have h11 : l * α * a = x := by dsimp [l, α]; field_simp [ha.ne']
    have h12 : l * β * b = y := by dsimp [l, β]; field_simp [hb.ne']
    have h21 : m * α * c = y := by dsimp [m]; field_simp [hα_pos.ne', hc.ne']
    have h22 : m * β * d = x := by
      have hr_mul : r ^ 2 * (d * a) = b * c := by
        rw [hr_sq, div_mul_cancel₀ _ (by positivity)]
      have hy_eq : y = r * x := by dsimp [x, y]; ring
      dsimp [m, α, β]
      rw [hy_eq]
      field_simp [ha.ne', hb.ne', hc.ne', hx_pos.ne']
      linear_combination hr_mul
    have hxy : x + y = 1 / 2 := by
      dsimp [x, y]
      field_simp [h1r_pos.ne']
    exact ⟨by rw [h11, h12, hxy], by rw [h21, h22, add_comm, hxy],
      by rw [h11, h21, hxy], by rw [h12, h22, add_comm, hxy]⟩
  · intro l m α β hl hm hα hβ ⟨h1, h2, h3, h4⟩
    have hsym : l * β * b = m * α * c := by linarith
    have hdiag : l * α * a = m * β * d := by linarith
    have hsq_eq : (l * β * b) ^ 2 = (l * α * a * r) ^ 2 := by
      have hda_ne : d * a ≠ 0 := by positivity
      have hcross : (l * β * b) ^ 2 * (d * a) = (l * α * a) ^ 2 * (b * c) := by
        calc (l * β * b) ^ 2 * (d * a)
            = (l * β * b) * (m * α * c) * (d * a) := by rw [sq, hsym]
          _ = (l * α * a) * (m * β * d) * (b * c) := by ring
          _ = (l * α * a) ^ 2 * (b * c) := by rw [← hdiag, sq]
      have hbc : b * c = r ^ 2 * (d * a) := by
        rw [hr_sq, div_mul_cancel₀ _ hda_ne]
      rw [hbc] at hcross
      have hfactor : ((l * β * b) ^ 2 - (l * α * a * r) ^ 2) * (d * a) = 0 := by linarith
      rcases mul_eq_zero.mp hfactor with h0 | hda0
      · linarith
      · exact absurd hda0 hda_ne
    have hratio : l * β * b = l * α * a * r := by
      have hpos1 : 0 < l * β * b := by positivity
      have hpos2 : 0 < l * α * a * r := by positivity
      nlinarith
    have hval : l * α * a = 1 / (2 * (1 + r)) := by
      have hmul : (l * α * a) * (2 * (1 + r)) = 1 := by linarith
      field_simp [h1r_pos.ne']
      linarith
    exact ⟨hval, hsym, hdiag⟩
