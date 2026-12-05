import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x,y,z,hxyz,rfl,rfl,rfl⟩
    have h : z = -(x+y) := by linear_combination hxyz
    rw [h]
    ring
  · intro h
    by_cases hX : X = 0
    · subst X
      have hsub : (Y-Z)*(Y-Z) = 0 := by simpa [pow_two] using h
      have he : Y = Z := sub_eq_zero.mp ((mul_eq_zero.mp hsub).elim id id)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by decide)
      exact ⟨0, y, -y, by ring, by simp, hy, by simpa [neg_sq, he] using hy⟩
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by decide)
      have hxne : x ≠ 0 := by
        intro hz
        exact hX (by simpa [hz] using hx.symm)
      let y := (Z-X-Y)/(2*x)
      have hxy : 2*x*y = Z-X-Y := by
        dsimp [y]
        exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hxne)
      have hsq : (Z-X-Y)^2 = 4*X*Y := by linear_combination h
      have hy : y^2 = Y := by
        change ((Z-X-Y)/(2*x))^2 = Y
        rw [div_pow, mul_pow, hx, hsq]
        norm_num
        field_simp
      refine ⟨x,y,-(x+y), by ring, hx, hy, ?_⟩
      calc
        _ = x^2 + y^2 + 2*x*y := by ring
        _ = Z := by rw [hx, hy, hxy]; ring
