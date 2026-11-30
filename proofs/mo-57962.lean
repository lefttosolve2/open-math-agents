import OMAStatements.S_mo_57962

-- Problem: 2 × 2 matrix scaling to row and column sums 1/2 (MathOverflow 57962)
-- Upstream: formal-conjectures statements/mo-57962.lean (declaration OMA.S_mo_57962.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- With x = λαa and y = λβb the sums force N = (x, y; y, x), and x·x·bc = y·y·ad since the
-- scalings cancel; so y = s x with s = √(bc/(da)) and x = 1/(2(1+s)).

namespace OMA.P57962

open OMA.S_mo_57962

theorem sq_s {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt (b * c / (d * a)) ^ 2 = b * c / (d * a) :=
  Real.sq_sqrt (by positivity)

theorem forced {a b c d l m α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hl : 0 < l) (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (h : Balanced a b c d l m α β) :
    l * α * a = 1 / (2 * (1 + Real.sqrt (b * c / (d * a)))) ∧
      l * β * b = m * α * c ∧ l * α * a = m * β * d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hyz : l * β * b = m * α * c := by linarith
  have hxw : l * α * a = m * β * d := by linarith
  refine ⟨?_, hyz, hxw⟩
  set s := Real.sqrt (b * c / (d * a)) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 := sq_s ha hb hc hd
  rw [← hs_def] at hs2
  set x := l * α * a with hx
  set y := l * β * b with hy
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  -- x * x * (b c) = y * y * (a d)
  have key : x * x * (b * c) = y * y * (a * d) := by
    have e1 : x * x * (b * c) = x * (m * β * d) * (b * c) := by rw [← hxw]
    have e2 : y * y * (a * d) = y * (m * α * c) * (a * d) := by rw [← hyz]
    rw [e1, e2, hx, hy]; ring
  have hxy : x + y = 1 / 2 := h1
  clear_value x y
  have hsx : y = s * x := by
    have : y ^ 2 = (s * x) ^ 2 := by
      rw [show (s * x) ^ 2 = s ^ 2 * x ^ 2 by ring, hs2, div_mul_eq_mul_div,
        eq_div_iff (by positivity)]
      linear_combination -key
    exact (sq_eq_sq₀ hy0.le (by positivity)).1 this
  rw [hsx] at hxy
  field_simp
  nlinarith [hxy]

theorem exists_bal {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ l m α β : ℝ, 0 < l ∧ 0 < m ∧ 0 < α ∧ 0 < β ∧ Balanced a b c d l m α β := by
  set s := Real.sqrt (b * c / (d * a)) with hs_def
  have hs2 := sq_s ha hb hc hd
  rw [← hs_def] at hs2
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  set x := 1 / (2 * (1 + s)) with hx
  have hx0 : 0 < x := by positivity
  have hxs : x + s * x = 1 / 2 := by rw [hx]; field_simp
  clear_value x s
  refine ⟨1, s * x * a / (x * c), x / a, s * x / b, one_pos, by positivity, by positivity,
    by positivity, ?_, ?_, ?_, ?_⟩
  · have e : 1 * (x / a) * a + 1 * (s * x / b) * b = x + s * x := by field_simp
    rw [e]; exact hxs
  · have e : s * x * a / (x * c) * (x / a) * c + s * x * a / (x * c) * (s * x / b) * d =
        s * x + s ^ 2 * x * (a * d) / (b * c) := by field_simp
    rw [e, hs2]
    have e2 : s * x + b * c / (d * a) * x * (a * d) / (b * c) = s * x + x := by
      field_simp
    rw [e2]; linarith
  · have e : 1 * (x / a) * a + s * x * a / (x * c) * (x / a) * c = x + s * x := by
      field_simp
    rw [e]; exact hxs
  · have e : 1 * (s * x / b) * b + s * x * a / (x * c) * (s * x / b) * d =
        s * x + s ^ 2 * x * (a * d) / (b * c) := by field_simp
    rw [e, hs2]
    have e2 : s * x + b * c / (d * a) * x * (a * d) / (b * c) = s * x + x := by
      field_simp
    rw [e2]; linarith

end OMA.P57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  exact ⟨OMA.P57962.exists_bal ha hb hc hd,
    fun l m α β hl hm hα hβ h => OMA.P57962.forced ha hb hc hd hl hm hα hβ h⟩
