import OMAStatements.S_mo_360489

namespace OMA_Helpers

abbrev V := Fin 2 → ZMod 2

def q : QuadraticForm (ZMod 2) V := QuadraticMap.proj 0 1

def ell : Module.Dual (ZMod 2) V :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 0 + LinearMap.proj 1

private theorem polar_formula (x y : V) :
    QuadraticMap.polarBilin q x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    q, QuadraticMap.proj_apply, Pi.add_apply]
  ring

private theorem eq_zero_of_coords (x : V) (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem q_nondegenerate : (QuadraticMap.polarBilin q).Nondegenerate := by
  have hleft (x : V) (hx : ∀ y, QuadraticMap.polarBilin q x y = 0) : x = 0 := by
    apply eq_zero_of_coords
    · simpa only [polar_formula, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, add_zero, zero_add] using hx ![0, 1]
    · simpa only [polar_formula, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, add_zero, zero_add] using hx ![1, 0]
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  have hsym : QuadraticMap.polarBilin q y x = QuadraticMap.polarBilin q x y := by
    rw [polar_formula, polar_formula]
    ring
  exact hsym.trans (hy x)

theorem ell_ne_zero : ell ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h (![1, 0] : V)
  change (1 : ZMod 2) + 0 = 0 at h'
  exact (by decide : (1 : ZMod 2) + 0 ≠ 0) h'

theorem ell_invariant (f : q.IsometryEquiv q) (v : V) : ell (f v) = ell v := by
  classical
  have hval (x : V) : ell x = if x = 0 ∨ q x = 1 then 0 else 1 := by
    have hz : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        exact eq_zero_of_coords x h0 h1
    have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hbit (x 0) with h0 | h0 <;> rcases hbit (x 1) with h1 | h1
    all_goals simp [hz, q, ell, QuadraticMap.proj_apply, h0, h1]
    decide
  have hfzero : f v = 0 ↔ v = 0 := f.toLinearEquiv.map_eq_zero_iff
  simp only [hval, hfzero, f.map_app]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360489.main) := by
  intro h
  exact OMA_Helpers.ell_ne_zero
    (h 1 (by decide) OMA_Helpers.q OMA_Helpers.q_nondegenerate
      OMA_Helpers.ell OMA_Helpers.ell_invariant)
