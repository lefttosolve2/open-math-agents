import OMAStatements.S_mo_22597

open OMA.S_mo_22597

namespace OMA.P_mo_22597

instance instLR : LieRing ℚ := LieRing.ofAssociativeRing

instance instLA : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

def G : TwoTermDGLA ℚ ℚ where
  act := LinearMap.mul ℚ ℚ
  d := 0
  rep := by
    intro a b x
    simp only [LinearMap.mul_apply']
    rw [show ⁅a, b⁆ = a * b - b * a from rfl]
    ring
  deriv := by
    intro a b
    simp

lemma t0 : twistedD G 0 = 0 := by
  ext a
  simp [twistedD, G]

lemma t1 (a : ℚ) : twistedD G 1 a = -a := by
  simp [twistedD, G]

end OMA.P_mo_22597

open OMA.P_mo_22597

theorem OMA.solution : type_of% @OMA.S_mo_22597.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, G, 1,
    one_ne_zero, ?_, ?_⟩
  · intro h
    have h2 := LinearMap.congr_fun h 1
    rw [t0, t1] at h2
    norm_num at h2
  · refine ⟨fun e => ?_⟩
    have hx : (1 : ℚ) ∈ LinearMap.ker (twistedD G 0) := by
      rw [t0]
      exact LinearMap.mem_ker.mpr rfl
    have hy : ∀ y : LinearMap.ker (twistedD G 1), y = 0 := by
      rintro ⟨y, hy⟩
      rw [LinearMap.mem_ker, t1] at hy
      apply Subtype.ext
      simpa using hy
    have h3 := e.injective ((hy (e ⟨1, hx⟩)).trans (hy (e 0)).symm)
    have h4 := congrArg Subtype.val h3
    norm_num at h4
