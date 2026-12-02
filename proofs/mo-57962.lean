import OMAStatements.S_mo_57962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  obtain ⟨r, hr, hr2, hrdef⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 * (d * a) = b * c ∧
      Real.sqrt (b * c / (d * a)) = r := by
    refine ⟨Real.sqrt (b * c / (d * a)), Real.sqrt_pos.mpr (by positivity), ?_, rfl⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rw [hrdef]
  have h1r : (0 : ℝ) < 1 + r := by linarith
  constructor
  · -- existence
    have hx0 : (0 : ℝ) < 1 / (2 * (1 + r)) := by positivity
    obtain ⟨x, hx, hxdef⟩ : ∃ x : ℝ, 0 < x ∧ x * (2 * (1 + r)) = 1 :=
      ⟨1 / (2 * (1 + r)), hx0, by field_simp⟩
    refine ⟨x / a, r * x / c, 1, r * a / b, by positivity, by positivity, one_pos, by positivity, ?_⟩
    have p1 : x / a * 1 * a = x := by field_simp
    have p2 : x / a * (r * a / b) * b = r * x := by field_simp
    have p3 : r * x / c * 1 * c = r * x := by field_simp
    have p4 : r * x / c * (r * a / b) * d = x := by
      field_simp
      linear_combination hr2
    unfold OMA.S_mo_57962.Balanced
    rw [p1, p2, p3, p4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro l m α β hl hm hα hβ hbal
    obtain ⟨h1, h2, h3, h4⟩ := hbal
    have hyz : l * β * b = m * α * c := by linarith
    have hxw : l * α * a = m * β * d := by linarith
    refine ⟨?_, hyz, hxw⟩
    have hx : 0 < l * α * a := by positivity
    have hy : 0 < l * β * b := by positivity
    have hprod : (l * α * a) ^ 2 * (b * c) = (l * β * b) ^ 2 * (d * a) := by
      have e : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (d * a) := by ring
      rw [← hxw, ← hyz] at e
      linear_combination e
    have hyx : l * β * b = r * (l * α * a) := by
      have hsq : (l * β * b) ^ 2 = (r * (l * α * a)) ^ 2 := by
        have hda : 0 < d * a := by positivity
        have e2 : ((l * β * b) ^ 2 - (r * (l * α * a)) ^ 2) * (d * a) = 0 := by
          linear_combination (-1 : ℝ) * hprod - (l * α * a) ^ 2 * hr2
        have e3 := (mul_eq_zero.mp e2).resolve_right (ne_of_gt hda)
        linarith
      exact (sq_eq_sq₀ hy.le (by positivity)).mp hsq
    rw [eq_div_iff (by positivity)]
    rw [hyx] at h1
    linear_combination 2 * h1
