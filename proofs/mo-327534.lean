import OMAStatements.S_mo_327534

open OMA.S_mo_327534

theorem OMA.solution : type_of% @OMA.S_mo_327534.main := by
  intro x y hx0 hx1 hy hxy
  have hD1 : 0 < x^2 + y^2 := by positivity
  have hD2 : 0 < (x-1)^2 + y^2 := by positivity
  have h1x : 0 < 1 - x := by linarith
  have ht3 : 0 < x^2 + y^2 - x := by linarith
  have hD1ne : x^2 + y^2 ≠ 0 := hD1.ne'
  have hD2ne : (x-1)^2 + y^2 ≠ 0 := hD2.ne'
  have h1xne : 1 - x ≠ 0 := h1x.ne'
  have hxne : x ≠ 0 := hx0.ne'
  have ht3ne : x^2 + y^2 - x ≠ 0 := ht3.ne'
  have ht3n : -x + x^2 + y^2 ≠ 0 := by intro h; apply ht3ne; linarith
  refine ⟨x, x / (x^2+y^2), (1-x) / ((x-1)^2+y^2), hx0, hx1, by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_lt_one hD1]; exact hxy
  · rw [div_lt_one hD2]; nlinarith
  set b := x / (x^2+y^2) with hb
  set c := (1-x) / ((x-1)^2+y^2) with hc
  set t₁ := (x^2+y^2)*(1-x) with ht₁
  set t₂ := ((x-1)^2+y^2)*x with ht₂
  have h1 : t₁ ≠ 0 := mul_ne_zero hD1ne h1xne
  have h2 : t₂ ≠ 0 := mul_ne_zero hD2ne hxne
  refine ⟨((x - (1 + c*(x-1)))/t₁, (0 - c*y)/t₁), ((b*x - x)/t₂, (b*y - 0)/t₂),
    (((1 + c*(x-1)) - b*x)/(x^2+y^2-x), (c*y - b*y)/(x^2+y^2-x)), t₁, t₂, x^2+y^2-x,
    by positivity, by positivity, ht3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp only <;> field_simp
  · constructor <;> simp only <;> field_simp
  · constructor <;> simp only <;> field_simp
  · constructor <;> simp only [hb, hc, ht₁, ht₂] <;> field_simp [ht3n, ht3ne] <;> ring
  · constructor <;> simp only [hb, hc, ht₁, ht₂] <;> field_simp [ht3n, ht3ne] <;> ring
  · constructor <;> simp only [hb, hc, ht₁, ht₂] <;> field_simp [ht3n, ht3ne] <;> ring
