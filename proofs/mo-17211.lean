import OMAStatements.S_mo_17211
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨fun p _ k _ _ _ => inferInstance, fun p _ R _ _ _ P hP => ?_, fun p _ => ?_⟩
  · refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    have : CharP (R ⧸ P) p := by
      refine CharP.quotient' p P fun x hx => ?_
      by_contra hne
      have hz : ((x : ZMod p)) ≠ 0 := by
        intro h0
        apply hne
        have := map_natCast (ZMod.castHom (dvd_refl p) R) x
        rw [← this, h0, map_zero]
      have h1 : (x : ZMod p) * (x : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hz
      have h2 := congrArg (ZMod.castHom (dvd_refl p) R) h1
      rw [map_mul, map_one, map_natCast] at h2
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one, ← h2]
      exact P.mul_mem_right _ hx
    infer_instance
  · refine Infinite.of_injective (fun n : ℕ => (WittVector.mk p (fun i => if i = n then (1 : ZMod p) else 0))) ?_
    intro a b hab
    have := congrArg (fun w => WittVector.coeff w a) hab
    simp only [WittVector.coeff_mk] at this
    by_contra h
    exact h (by simpa using this)

