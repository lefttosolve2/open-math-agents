import OMAStatements.S_mo_385743
import Mathlib

def OMA.phi240 (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | DihedralGroup.r z => DihedralGroup.r (m * z)
  | DihedralGroup.sr z => DihedralGroup.sr (m * z)

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  refine ⟨{ toFun := OMA.phi240 m, map_one' := ?_, map_mul' := ?_ }, ?_, ?_, ?_⟩
  · show DihedralGroup.r (m * 0) = DihedralGroup.r 0
    rw [mul_zero]
  · rintro (a | a) (b | b) <;>
      simp only [OMA.phi240, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> congr 1 <;> ring
  · have hm' : (m : ℤ) ≠ 0 := hm
    rintro (a | a) (b | b) h <;> simp only [MonoidHom.coe_mk, OneHom.coe_mk, OMA.phi240,
      DihedralGroup.r.injEq, DihedralGroup.sr.injEq, reduceCtorEq] at h
    · exact congrArg _ (mul_left_cancel₀ hm h)
    · exact congrArg _ (mul_left_cancel₀ hm h)
  · intro z; rfl
  · intro z; rfl
