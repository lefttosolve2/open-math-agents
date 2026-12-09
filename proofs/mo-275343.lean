-- Credit: @longvvy
import OMAStatements.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A h
  have hz : (A.map (Int.castRingHom (ZMod 2))).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, fun h0 => ?_, ?_⟩
    · have := congrFun h0 ⟨0, hn⟩
      simp at this
    · ext j
      simp only [Matrix.vecMul, dotProduct, one_mul, Matrix.map_apply, Pi.zero_apply,
        eq_intCast, Int.coe_castRingHom]
      rw [← Int.cast_sum]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 (h j))
  have h2 : ((A.det : ℤ) : ZMod 2) = 0 :=
    (RingHom.map_det (Int.castRingHom (ZMod 2)) A).trans hz
  constructor
  · intro h1
    rw [h1] at h2
    simp at h2
  · intro h1
    rw [h1] at h2
    simp at h2
