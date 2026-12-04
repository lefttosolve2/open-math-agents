import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x,y,z,h,rfl,rfl,rfl⟩
    have hz : z = -(x+y) := by linear_combination h
    rw [hz]
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by norm_num)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by norm_num)
    have hf : ((x+y)^2 - Z) * ((x-y)^2 - Z) = 0 := by
      calc
        _ = (X+Y-Z)^2 - 4*X*Y := by rw [← hx, ← hy]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hf with h1 | h2
    · refine ⟨x,y,-(x+y),by ring,hx,hy,?_⟩
      convert sub_eq_zero.mp h1 using 1 <;> ring
    · refine ⟨x,-y,-(x-y),by ring,hx,by simpa using hy,?_⟩
      convert sub_eq_zero.mp h2 using 1 <;> ring
