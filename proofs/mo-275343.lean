import OMAStatements.S_mo_275343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  have h1 := RingHom.map_det (Int.castRingHom (ZMod 2)) A
  have hdet : ((A.det : ℤ) : ZMod 2) = 0 := by
    have e : ((A.det : ℤ) : ZMod 2) = Int.castRingHom (ZMod 2) A.det := rfl
    rw [e, h1, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hn⟩
      simp at this
    · ext j
      simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [← map_sum]
      obtain ⟨r, hr⟩ := hA j
      rw [hr, map_add, ← two_mul]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_mul]
  constructor
  · intro h; rw [h] at hdet; exact absurd hdet (by decide)
  · intro h; rw [h] at hdet; exact absurd hdet (by decide)
