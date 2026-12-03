import OMAStatements.S_arxiv_2101_04517
import Mathlib

/-!
Let T be the linear automorphism of the ambient space that subtracts potential v times the
coordinate at infinity from the coordinate of v. The switched normals are the original normals
composed with T. Since T is surjective, composition with T is an injective linear map on linear
forms, so it preserves and reflects linear independence.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  obtain ⟨T, hT0, hT1⟩ : ∃ T : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ),
      (∀ x, T x none = x none) ∧
      (∀ x w, T x (some w) = x (some w) - potential w * x none) :=
    ⟨LinearMap.pi fun v => match v with
      | none => LinearMap.proj none
      | some w => LinearMap.proj (some w) - potential w • LinearMap.proj none,
      fun _ => rfl, fun _ _ => rfl⟩
  have hsurj : Function.Surjective T := by
    intro y
    refine ⟨fun v => match v with
      | none => y none
      | some w => y (some w) + potential w * y none, ?_⟩
    funext v
    cases v with
    | none => exact hT0 _
    | some w =>
      rw [hT1]
      show y (some w) + potential w * y none - potential w * y none = y (some w)
      ring
  have hker : LinearMap.ker (LinearMap.lcomp ℚ ℚ T) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearMap.lcomp_injective_of_surjective T hsurj)
  have hfun : OMA.S_arxiv_2101_04517.liftNormal src dst
      (fun e => -potential (src e) + gain e + potential (dst e))
      = LinearMap.lcomp ℚ ℚ T ∘ OMA.S_arxiv_2101_04517.liftNormal src dst gain := by
    funext o
    refine LinearMap.ext fun x => ?_
    cases o with
    | none =>
      show x none = T x none
      exact (hT0 x).symm
    | some e =>
      show x (some (src e)) - x (some (dst e))
          + (-potential (src e) + gain e + potential (dst e)) * x none
        = T x (some (src e)) - T x (some (dst e)) + gain e * T x none
      rw [hT1, hT1, hT0]
      ring
  rw [hfun]
  exact (LinearMap.linearIndependent_iff (LinearMap.lcomp ℚ ℚ T) hker).symm
