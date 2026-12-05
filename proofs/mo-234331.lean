import OMAStatements.S_mo_234331
import Mathlib

namespace G4aux234331
open OMA.S_mo_234331

universe u v
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

def lop (B : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R (R × L) :=
  (LinearMap.inr R R L) ∘ₗ (B x) ∘ₗ (LinearMap.snd R R L)

def rop (x : L) : Module.End R (R × L) :=
  (LinearMap.inr R R L) ∘ₗ (LinearMap.toSpanSingleton R L x) ∘ₗ (LinearMap.fst R R L)

@[simp] lemma lop_apply (B : L →ₗ[R] L →ₗ[R] L) (x : L) (p : R × L) :
    lop B x p = (0, B x p.2) := rfl

@[simp] lemma rop_apply (x : L) (p : R × L) : rop (R := R) x p = (0, p.1 • x) := rfl

def phi (B : L →ₗ[R] L →ₗ[R] L) : FreeAlgebra R (L ⊕ L) →ₐ[R] Module.End R (R × L) :=
  FreeAlgebra.lift R (Sum.elim (lop B) rop)

lemma phi_l (B : L →ₗ[R] L →ₗ[R] L) (x : L) : phi B (l R x) = lop B x := by
  simp [phi, l]

lemma phi_r (B : L →ₗ[R] L →ₗ[R] L) (x : L) : phi B (r R x) = rop x := by
  simp [phi, r]

lemma phi_rel (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    ∀ a b, Rel B a b → phi B a = phi B b := by
  intro a b h
  cases h with
  | la x y =>
    simp only [map_add, phi_l]
    refine LinearMap.ext fun p => ?_
    simp
  | ra x y =>
    simp only [map_add, phi_r]
    refine LinearMap.ext fun p => ?_
    simp
  | ls a x =>
    simp only [map_smul, phi_l]
    refine LinearMap.ext fun p => ?_
    simp
  | rs a x =>
    simp only [map_smul, phi_r]
    refine LinearMap.ext fun p => ?_
    simp [smul_comm a p.1 x]
  | ll x y =>
    simp only [map_sub, map_mul, phi_l]
    refine LinearMap.ext fun p => ?_
    simp [hB x y p.2]
  | lr x y =>
    simp only [map_sub, map_mul, phi_l, phi_r]
    refine LinearMap.ext fun p => ?_
    simp
  | rr x y =>
    simp only [map_add, map_mul, map_zero, phi_l, phi_r]
    refine LinearMap.ext fun p => ?_
    simp

end G4aux234331

open OMA.S_mo_234331 G4aux234331 in
theorem OMA.solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B hB
  refine ⟨?_, ?_⟩
  · let ρ : U B →ₐ[R] Module.End R (R × L) :=
      RingQuot.liftAlgHom R ⟨phi B, fun a b h => phi_rel B hB a b h⟩
    refine ⟨{ toFun := rightGen B, map_add' := ?_, map_smul' := ?_ },
      (LinearMap.snd R R L) ∘ₗ (LinearMap.applyₗ ((1 : R), (0 : L))) ∘ₗ ρ.toLinearMap,
      fun x => rfl, ?_, ?_⟩
    · intro x y
      unfold rightGen
      rw [RingQuot.mkAlgHom_rel R (Rel.ra x y), map_add]
    · intro a x
      unfold rightGen
      simp only [RingHom.id_apply]
      rw [RingQuot.mkAlgHom_rel R (Rel.rs a x), map_smul]
    · intro x
      simp [rightGen, ρ, phi_r]
    · intro x y
      show rightGen B (B x y) = leftGen B x * rightGen B y - rightGen B y * leftGen B x
      unfold rightGen leftGen
      rw [RingQuot.mkAlgHom_rel R (Rel.lr x y), map_sub, map_mul, map_mul]
  · rintro ⟨x, hx⟩ ⟨j, hj, hjb⟩
    apply hx
    apply hj
    rw [hjb, sub_self, map_zero]
