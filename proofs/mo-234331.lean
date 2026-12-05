import OMAStatements.S_mo_234331
import Mathlib
open OMA.S_mo_234331
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
private def lAct (B : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R (R × L) :=
  (0 : R × L →ₗ[R] R).prod ((B x).comp (LinearMap.snd R R L))
private def rAct (x : L) : Module.End R (R × L) :=
  (0 : R × L →ₗ[R] R).prod ((LinearMap.fst R R L).smulRight x)
private theorem lAct_apply (B : L →ₗ[R] L →ₗ[R] L) (x : L) (v : R × L) :
    lAct B x v = (0, B x v.2) := rfl
private theorem rAct_apply (x : L) (v : R × L) : rAct x v = (0, v.1 • x) := rfl
private def repFree (B : L →ₗ[R] L →ₗ[R] L) : F R L →ₐ[R] Module.End R (R × L) :=
  FreeAlgebra.lift R (Sum.elim (lAct B) rAct)
private theorem repFree_rel (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    ∀ ⦃a b⦄, Rel B a b → repFree B a = repFree B b := by
  intro a b h
  cases h <;> apply LinearMap.ext <;> intro v <;>
    simp only [repFree, l, r, map_add, map_smul, map_mul, map_sub, map_zero,
      FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      lAct_apply, rAct_apply, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq,
      Prod.fst, Prod.snd, zero_add, sub_zero, smul_zero, zero_smul, true_and,
      LinearMap.add_apply, LinearMap.smul_apply, smul_add, Prod.zero_eq_mk, eq_self] 
  · exact smul_comm _ _ _
  · exact eq_sub_iff_add_eq.mpr (hB _ _ _).symm
private def rep (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    U B →ₐ[R] Module.End R (R × L) :=
  RingQuot.liftAlgHom R ⟨repFree B, repFree_rel B hB⟩
private def rightLin (B : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] U B where
  toFun := rightGen B
  map_add' x y := by simpa [rightGen] using RingQuot.mkAlgHom_rel R (Rel.ra (B := B) x y)
  map_smul' a x := by simpa [rightGen] using RingQuot.mkAlgHom_rel R (Rel.rs (B := B) a x)
theorem OMA.solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B hB
  constructor
  · let p : U B →ₗ[R] L := (LinearMap.snd R R L).comp
      ((LinearMap.applyₗ ((1, 0) : R × L)).comp (rep B hB).toLinearMap)
    refine ⟨rightLin B, p, fun _ => rfl, ?_, ?_⟩
    · intro x
      change (rep B hB (rightGen B x) (1, 0)).2 = x
      simp [rep, rightGen, r, RingQuot.liftAlgHom_mkAlgHom_apply, repFree, rAct_apply]
    · intro x y
      change rightGen B (B x y) = leftGen B x * rightGen B y - rightGen B y * leftGen B x
      simpa [rightGen, leftGen] using RingQuot.mkAlgHom_rel R (Rel.lr (B := B) x y)
  · rintro ⟨x, hx⟩ ⟨j, hj, hcomm⟩
    apply hx
    apply hj
    simpa using hcomm x x
