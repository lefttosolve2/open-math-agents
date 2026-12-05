import OMAStatements.S_mo_370196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  let alg : Algebra R R := (frobenius R p).toAlgebra
  have hflat : (frobenius R p).Flat ↔ @Module.Flat R R _ _ alg.toModule := Iff.rfl
  rw [hflat, @Module.Flat.iff_forall_isTrivialRelation R R _ _ alg.toModule]
  have hsmul : ∀ r m : R,
      @HSMul.hSMul R R R (@instHSMul R R alg.toModule.toSMul) r m = r ^ p * m :=
    fun r m => rfl
  constructor
  · intro h n a x hx
    have hx' : ∑ i, @HSMul.hSMul R R R (@instHSMul R R alg.toModule.toSMul) (a i) (x i) = 0 := by
      simp only [hsmul]
      exact hx
    obtain ⟨k, b, y, h1, h2⟩ := @h n a x hx'
    refine ⟨k, b, y, fun i => ?_, h2⟩
    have := h1 i
    simp only [hsmul] at this
    exact this
  · intro h n a x hx
    simp only [hsmul] at hx
    obtain ⟨k, b, y, h1, h2⟩ := h n a x hx
    refine ⟨k, b, y, fun i => ?_, h2⟩
    simp only [hsmul]
    exact h1 i
