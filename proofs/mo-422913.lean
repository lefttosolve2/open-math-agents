import OMAStatements.S_mo_422913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hX0 Y hY
  constructor
  swap
  · rintro ⟨c, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
  intro hXY
  have hx : ∀ i j, X j i = - X i j := fun i j => by
    have := congrFun (congrFun hX i) j; simpa [Matrix.transpose_apply] using this
  have hy : ∀ i j, Y j i = - Y i j := fun i j => by
    have := congrFun (congrFun hY i) j; simpa [Matrix.transpose_apply] using this
  have eX : X = !![0, X 0 1, X 0 2; -X 0 1, 0, X 1 2; -X 0 2, -X 1 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [hx 0 0, hx 1 1, hx 2 2, hx 0 1, hx 0 2, hx 1 2]
  have eY : Y = !![0, Y 0 1, Y 0 2; -Y 0 1, 0, Y 1 2; -Y 0 2, -Y 1 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [hy 0 0, hy 1 1, hy 2 2, hy 0 1, hy 0 2, hy 1 2]
  clear hx hy hX hY
  rw [eX, eY] at hXY
  rw [eX] at hX0 ⊢
  rw [eY]
  generalize X 0 1 = p at *
  generalize X 0 2 = q at *
  generalize X 1 2 = r at *
  generalize Y 0 1 = s at *
  generalize Y 0 2 = t at *
  generalize Y 1 2 = u at *
  have h01 := congrFun (congrFun hXY 0) 1
  have h02 := congrFun (congrFun hXY 0) 2
  have h12 := congrFun (congrFun hXY 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01 h02 h12
  have hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    apply hX0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rcases hne with hp | hq | hr
  · refine ⟨s / p, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
  · by_cases hp : p = 0
    · subst hp
      have hs : s = 0 := by
        have : s * q = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hq
      subst hs
      refine ⟨t / q, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
    · refine ⟨s / p, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
  · by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp hq
        have hs : s = 0 := by
          have : s * r = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hr
        have ht : t = 0 := by
          have : t * r = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hr
        subst hs ht
        refine ⟨u / r, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
      · subst hp
        have hs : s = 0 := by
          have : s * q = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hq
        subst hs
        refine ⟨t / q, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
    · refine ⟨s / p, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
