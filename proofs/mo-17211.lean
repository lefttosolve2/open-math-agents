import OMAStatements.S_mo_17211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨fun p _ k _ _ _ => inferInstance, fun p _ R _ _ _ P hP => ?_, fun p _ => ?_⟩
  · refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    have hchar : ∀ x : ℕ, (x : R) ∈ P → (x : R) = 0 := by
      intro x hx
      by_contra hne
      have hz : (x : ZMod p) ≠ 0 := by
        intro h
        apply hne
        rw [ZMod.natCast_eq_zero_iff] at h
        exact (CharP.cast_eq_zero_iff R p x).mpr h
      have hu : IsUnit (x : R) := by
        have := hz.isUnit.map (ZMod.castHom (dvd_refl p) R)
        simpa using this
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
    haveI := CharP.quotient' p P hchar
    infer_instance
  · refine Infinite.of_injective (fun n : ℕ => (WittVector.equiv p).symm (n : ℤ_[p])) ?_
    intro a b h
    exact Nat.cast_injective ((WittVector.equiv p).symm.injective h)
