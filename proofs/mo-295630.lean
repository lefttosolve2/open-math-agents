import OMAStatements.S_mo_295630
import Mathlib

open scoped BigOperators

lemma not_flat_prod : ¬ Module.Flat ℤ (ℤ × ZMod 2) := by
  intro h
  letI : Module.Flat ℤ (ℤ × ZMod 2) := h
  letI : Module.IsTorsionFree ℤ (ℤ × ZMod 2) := inferInstance
  have hz : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by
    ext
    · norm_num
    · change (2 : ZMod 2) = 0
      norm_num
      rfl
  have hne : (2 : ℤ) ≠ 0 := by norm_num
  have hone : ((0, 1) : ℤ × ZMod 2) ≠ 0 := by
    intro e
    have es := congrArg Prod.snd e
    norm_num at es
  exact (smul_ne_zero hne hone) hz

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  constructor
  · intro z
    rfl
  constructor
  · exact not_flat_prod
  · intro R _ x y hx hxx hy hyy
    have hxy : 2*x*y = 0 := by
      calc
        2*x*y = (2*x)*y := by ring
        _ = 0 := by rw [hx]; simp
    have hs : 2*(x+y) = 0 := by
      calc
        2 * (x + y) = 2*x + 2*y := by ring
        _ = 0 := by rw [hx, hy]; simp
    have hi : (x+y)^2 = x+y := by
      calc
        (x+y)^2 = x^2 + 2*x*y + y^2 := by ring
        _ = x+y := by rw [hxx, hxy, hyy]; simp
    have hn : 2 * (-x) = 0 := by
      calc
        2 * (-x) = -(2*x) := by ring
        _ = 0 := by rw [hx]; simp
    have hni : (-x)^2 = -x := by
      calc
        (-x)^2 = x^2 := by ring
        _ = x := hxx
        _ = -x := by
          apply eq_neg_of_add_eq_zero_left
          simpa [two_mul] using hx
    exact ⟨hs, hi, hn, hni⟩
