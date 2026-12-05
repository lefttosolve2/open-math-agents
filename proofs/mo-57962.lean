import OMAStatements.S_mo_57962
open OMA.S_mo_57962
namespace OMAAux_S_mo_57962

theorem main_aux :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      (∃ l m α β : ℝ, 0 < l ∧ 0 < m ∧ 0 < α ∧ 0 < β ∧ Balanced a b c d l m α β) ∧
      ∀ l m α β : ℝ, 0 < l → 0 < m → 0 < α → 0 < β → Balanced a b c d l m α β →
        l * α * a = 1 / (2 * (1 + Real.sqrt (b * c / (d * a)))) ∧
          l * β * b = m * α * c ∧ l * α * a = m * β * d  := by
  intro a b c d ha hb hc hd
  set r := Real.sqrt (b * c / (d * a)) with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have r2 : r ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  have r2' : r ^ 2 * (d * a) = b * c := by
    rw [r2]
    field_simp
  constructor
  · set x : ℝ := 1 / (2 * (1 + r)) with hx
    set y : ℝ := r / (2 * (1 + r)) with hy
    have x0 : 0 < x := by positivity
    have y0 : 0 < y := by positivity
    have xy : x + y = 1 / 2 := by
      rw [hx, hy]
      field_simp
    have yr : y = r * x := by
      rw [hx, hy]
      ring
    have key : y ^ 2 * (a * d) = x ^ 2 * (b * c) := by
      rw [yr, ← r2']
      ring
    refine ⟨x / a, y / c, 1, y * a / (x * b), by positivity, by positivity, one_pos, by positivity, ?_⟩
    have e1 : x / a * 1 * a = x := by field_simp
    have e2 : x / a * (y * a / (x * b)) * b = y := by field_simp
    have e3 : y / c * 1 * c = y := by field_simp
    have e4 : y / c * (y * a / (x * b)) * d = x := by
      field_simp
      linear_combination key
    unfold OMA.S_mo_57962.Balanced
    rw [e1, e2, e3, e4]
    exact ⟨xy, by linarith, xy, by linarith⟩
  · intro l m α β hl hm hα hβ h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have yz : l * β * b = m * α * c := by linarith
    have xw : l * α * a = m * β * d := by linarith
    refine ⟨?_, yz, xw⟩
    set x := l * α * a with hx
    set y := l * β * b with hy
    have x0 : 0 < x := by rw [hx]; positivity
    have y0 : 0 < y := by rw [hy]; positivity
    have key : y ^ 2 = (r * x) ^ 2 := by
      have p : x * (m * β * d) * (b * c) = y * (m * α * c) * (a * d) := by
        rw [hx, hy]
        ring
      rw [← xw, ← yz] at p
      have ad : a * d ≠ 0 := by positivity
      apply mul_right_cancel₀ ad
      have : (r * x) ^ 2 * (a * d) = x ^ 2 * (b * c) := by
        rw [← r2']
        ring
      rw [this]
      linear_combination -p
    have yr : y = r * x := by
      have := (sq_eq_sq₀ y0.le (mul_nonneg r0.le x0.le)).mp key
      exact this
    have s : x * (1 + r) = 1 / 2 := by
      rw [mul_add, mul_one, mul_comm x r, ← yr]
      exact h1
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * s
end OMAAux_S_mo_57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by exact @OMAAux_S_mo_57962.main_aux
