import OMAStatements.S_mo_17211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨fun p _ k _ _ _ => inferInstance, fun p _ R _ _ _ P hP => ?_, fun p _ => ?_⟩
  · refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    have hP' : P ≠ ⊤ := hP.ne_top
    haveI : CharP (R ⧸ P) p := by
      refine CharP.quotient' p P (fun x hx => ?_)
      let f : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
      by_cases h0 : (x : ZMod p) = 0
      · have := congrArg f h0
        rwa [map_natCast, map_zero] at this
      · exfalso
        have hu : IsUnit (f (x : ZMod p)) := (Ne.isUnit h0).map f
        rw [map_natCast] at hu
        exact hP' (Ideal.eq_top_of_isUnit_mem P hx hu)
    haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    exact inferInstance
  · by_contra h
    rw [not_infinite_iff_finite] at h
    exact IsDiscreteValuationRing.not_isField (WittVector p (ZMod p))
      (Finite.isField_of_domain _)
