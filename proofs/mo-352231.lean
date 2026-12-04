import OMAStatements.S_mo_352231
import Mathlib

open TopologicalSpace

/-- A pair (preimage assignment, function) satisfying all the incidence profiles
is exactly a continuous map together with its own preimage assignment. -/
def OMA.mo352231Equiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    {c : (Opens Y → Opens X) × (X → Y) // ∀ x, ∀ U : Opens Y, c.2 x ∈ U ↔ x ∈ c.1 U} ≃
      C(X, Y) where
  toFun c := ⟨c.1.2, by
    rw [continuous_def]
    intro s hs
    have : c.1.2 ⁻¹' s = (c.1.1 ⟨s, hs⟩ : Set X) := by
      ext x
      exact c.2 x ⟨s, hs⟩
    rw [this]
    exact (c.1.1 ⟨s, hs⟩).isOpen⟩
  invFun f := ⟨(fun U => ⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩, f), fun _ _ => Iff.rfl⟩
  left_inv c := by
    obtain ⟨⟨P, h⟩, hc⟩ := c
    apply Subtype.ext
    apply Prod.ext
    · funext U
      apply Opens.ext
      ext x
      exact hc x U
    · rfl
  right_inv f := by
    ext x
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  simp_rw [← Cardinal.mk_pi, ← Cardinal.mk_sigma]
  symm
  exact Cardinal.mk_congr ((Equiv.sigmaCongrRight fun P : Opens Y → Opens X =>
      (Equiv.subtypePiEquivPi (β := fun _ : X => Y)
        (p := fun x (y : Y) => ∀ U : Opens Y, y ∈ U ↔ x ∈ P U)).symm).trans
    ((Equiv.subtypeProdEquivSigmaSubtype
      (fun (P : Opens Y → Opens X) (h : X → Y) => ∀ x, ∀ U : Opens Y, h x ∈ U ↔ x ∈ P U)).symm.trans
      (OMA.mo352231Equiv X Y)))
