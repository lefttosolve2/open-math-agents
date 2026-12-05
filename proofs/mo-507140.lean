import OMAStatements.S_mo_507140

open scoped ContDiff Manifold
open Manifold

namespace OMA.Disp

abbrev M0 : Type := OMA.S_mo_507140.E 0 ⊕ OMA.S_mo_507140.E 0

abbrev G0 : Type := Multiplicative (ZMod 2)

instance instSubE : Subsingleton (OMA.S_mo_507140.E 0) :=
  ⟨fun a b => by ext i; exact i.elim0⟩

instance instSubT (x : M0) : Subsingleton (TangentSpace 𝓘(ℝ, OMA.S_mo_507140.E 0) x) :=
  instSubE

def act (g : G0) (x : M0) : M0 := if g = 1 then x else x.swap

instance instMA : MulAction G0 M0 where
  smul := act
  one_smul x := by show act 1 x = x; simp [act]
  mul_smul a b x := by
    show act (a * b) x = act a (act b x)
    revert a b
    decide +revert

end OMA.Disp

open OMA.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  have hs : OMA.S_mo_507140.SmoothAction G0 0 M0 := by
    intro g
    show ContMDiff _ _ _ (act g)
    unfold act
    by_cases hg : g = 1
    · simp only [hg, if_true]; exact contMDiff_id
    · simp only [hg, if_false]; exact ContMDiff.swap
  have fr : Nonempty (OMA.S_mo_507140.EquivStableFraming G0 0 M0 PUnit PUnit
      (Representation.trivial ℝ G0 PUnit) (Representation.trivial ℝ G0 PUnit)) := by
    refine ⟨{ e := fun x => (LinearEquiv.ofSubsingleton _ _).toContinuousLinearEquiv,
              smooth := ?_, equivariant := ?_ }⟩
    · have : (fun p : TangentBundle 𝓘(ℝ, OMA.S_mo_507140.E 0) M0 × PUnit =>
          ((LinearEquiv.ofSubsingleton (TangentSpace 𝓘(ℝ, OMA.S_mo_507140.E 0) p.1.proj × PUnit)
            PUnit).toContinuousLinearEquiv : _ ≃L[ℝ] PUnit) (p.1.snd, p.2)) = fun _ => PUnit.unit :=
        funext fun _ => Subsingleton.elim _ _
      rw [this]; exact contMDiff_const
    · intros; exact Subsingleton.elim _ _
  obtain ⟨n, f, hf, heq⟩ := h G0 0 M0 hs PUnit PUnit _ _ fr
  have h1 : f (Sum.inl 0) = f (Sum.inr 0) := by
    have := heq (Multiplicative.ofAdd 1) (Sum.inl 0)
    have e : (Multiplicative.ofAdd (1 : ZMod 2)) • (Sum.inl 0 : M0) = Sum.inr 0 := by
      show act _ _ = _
      rfl
    rw [e] at this
    rw [this]
  exact Sum.inl_ne_inr (hf.isEmbedding.injective h1)
