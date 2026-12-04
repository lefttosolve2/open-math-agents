import OMAStatements.S_mo_124540
import Mathlib

/-!
(A) A compatible family `a` gives `LinearMap.pi a`, which lands in the kernel of `constraints`;
its corestriction is the unique factorisation, and conversely the components of any factorisation
satisfy the arrow equations because its values lie in the kernel.
(B) A compatible family `b` gives `lsum b`, which kills every `relations (Pi.single e x)` and hence
the whole range (a map out of a finite product is determined on singles); it descends to the
quotient, uniquely since maps out of a quotient of a finite product are determined on `mkQ ∘ single`.
Conversely the image of `relations (Pi.single e x)` in the quotient is zero, giving the equations.
-/

open OMA.S_mo_124540 in
theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  intro K P E _ _ _ _ V _ _ s t f W _ _
  classical
  refine ⟨fun a => ?_, fun b => ?_⟩
  · constructor
    · intro h
      have hmem : ∀ w, LinearMap.pi a w ∈ LinearMap.ker (constraints s t f) := by
        intro w
        rw [LinearMap.mem_ker]
        funext e
        show f e (a (s e) w) - a (t e) w = 0
        exact sub_eq_zero.mpr (LinearMap.congr_fun (h e) w)
      refine ⟨LinearMap.codRestrict _ (LinearMap.pi a) hmem, fun v => LinearMap.ext fun w => rfl,
        fun u' hu' => LinearMap.ext fun w => Subtype.ext (funext fun v => ?_)⟩
      exact LinearMap.congr_fun (hu' v) w
    · rintro ⟨u, hu, -⟩ e
      refine LinearMap.ext fun w => ?_
      have hk := (u w).property
      rw [LinearMap.mem_ker] at hk
      have he : f e ((u w : ∀ v, V v) (s e)) - (u w : ∀ v, V v) (t e) = 0 := congr_fun hk e
      have h1 : (u w : ∀ v, V v) (s e) = a (s e) w := LinearMap.congr_fun (hu (s e)) w
      have h2 : (u w : ∀ v, V v) (t e) = a (t e) w := LinearMap.congr_fun (hu (t e)) w
      rw [h1, h2] at he
      exact sub_eq_zero.mp he
  · let B : (∀ v, V v) →ₗ[K] W := LinearMap.lsum K V K b
    have hB : ∀ v (x : V v), B (LinearMap.single K V v x) = b v x :=
      fun v x => LinearMap.lsum_piSingle K V K b v x
    have hrel : ∀ (e : E) (x : V (s e)), relations s t f (Pi.single e x) =
        (LinearMap.single K V (s e) - LinearMap.single K V (t e) ∘ₗ f e) x :=
      fun e x => LinearMap.lsum_piSingle K (fun e => V (s e)) K
        (fun e => LinearMap.single K V (s e) - LinearMap.single K V (t e) ∘ₗ f e) e x
    constructor
    · intro h
      have hcomp : B ∘ₗ relations s t f = 0 := by
        refine LinearMap.pi_ext fun e x => ?_
        rw [LinearMap.comp_apply, hrel e x, LinearMap.zero_apply, LinearMap.sub_apply, map_sub,
          LinearMap.comp_apply, hB, hB]
        exact sub_eq_zero.mpr (LinearMap.congr_fun (h e) x).symm
      have hle : LinearMap.range (relations s t f) ≤ LinearMap.ker B :=
        LinearMap.range_le_ker_iff.mpr hcomp
      have hex : ∀ v, (LinearMap.range (relations s t f)).liftQ B hle ∘ₗ
          (LinearMap.range (relations s t f)).mkQ ∘ₗ LinearMap.single K V v = b v :=
        fun v => LinearMap.ext fun x => hB v x
      refine ⟨(LinearMap.range (relations s t f)).liftQ B hle, hex, fun u' hu' => ?_⟩
      refine Submodule.linearMap_qext _ (LinearMap.pi_ext' fun v => ?_)
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hu' v, hex v]
    · rintro ⟨u, hu, -⟩ e
      refine LinearMap.ext fun x => ?_
      have hz : (LinearMap.range (relations s t f)).mkQ (relations s t f (Pi.single e x)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _
      rw [hrel e x, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hz
      have hz' := congrArg u hz
      rw [map_sub, map_zero] at hz'
      have h1 : u ((LinearMap.range (relations s t f)).mkQ (LinearMap.single K V (s e) x)) =
          b (s e) x := LinearMap.congr_fun (hu (s e)) x
      have h2 : u ((LinearMap.range (relations s t f)).mkQ (LinearMap.single K V (t e) (f e x))) =
          b (t e) (f e x) := LinearMap.congr_fun (hu (t e)) (f e x)
      rw [h1, h2] at hz'
      exact (sub_eq_zero.mp hz').symm
