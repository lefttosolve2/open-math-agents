import OMAStatements.S_mo_234331
import Mathlib

namespace OMA.S_mo_234331_Proof

open OMA.S_mo_234331

universe u v

private def LOp {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
    (B : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R (R × L) where
  toFun p := (0, B x p.2)
  map_add' p q := by ext <;> simp
  map_smul' a p := by ext <;> simp

private def ROp {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
    (x : L) : Module.End R (R × L) where
  toFun p := (0, p.1 • x)
  map_add' p q := by ext <;> simp [add_smul]
  map_smul' a p := by ext <;> simp [mul_smul]

private lemma main_proof (R : Type u) [CommRing R] (L : Type v) [AddCommGroup L] [Module R L]
    (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    (∃ i : L →ₗ[R] U B, ∃ p : U B →ₗ[R] L,
      (∀ x, i x = rightGen B x) ∧ Function.LeftInverse p i ∧
      (∀ x y, i (B x y) = leftGen B x * i y - i y * leftGen B x)) ∧
    ((∃ x, B x x ≠ 0) → ¬ ∃ j : L →ₗ[R] U B, Function.Injective j ∧
        ∀ x y, j (B x y) = j x * j y - j y * j x) := by
  constructor
  · let i : L →ₗ[R] U B :=
      { toFun := rightGen B
        map_add' := fun x y => by
          have h := RingQuot.mkAlgHom_rel R (Rel.ra (B := B) x y)
          simpa [rightGen, map_add] using h
        map_smul' := fun a x => by
          have h := RingQuot.mkAlgHom_rel R (Rel.rs (B := B) a x)
          simpa [rightGen, map_smul] using h }
    let φ₀ : F R L →ₐ[R] Module.End R (R × L) :=
      FreeAlgebra.lift R (Sum.elim (LOp B) (ROp (R := R)))
    have hφ₀_l : ∀ x : L, φ₀ (l R x) = LOp B x := fun x => by
      dsimp [φ₀, l]
      rw [FreeAlgebra.lift_ι_apply]
      rfl
    have hφ₀_r : ∀ x : L, φ₀ (r R x) = ROp (R := R) x := fun x => by
      dsimp [φ₀, r]
      rw [FreeAlgebra.lift_ι_apply]
      rfl
    have hrel : ∀ a b : F R L, Rel B a b → φ₀ a = φ₀ b := by
      intro a b hab
      cases hab with
      | la x y =>
        rw [map_add, hφ₀_l, hφ₀_l, hφ₀_l]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext <;> simp [LOp]
      | ra x y =>
        rw [map_add, hφ₀_r, hφ₀_r, hφ₀_r]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext <;> simp [ROp, smul_add]
      | ls s x =>
        rw [map_smul, hφ₀_l, hφ₀_l]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext <;> simp [LOp]
      | rs s x =>
        rw [map_smul, hφ₀_r, hφ₀_r]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext
        · simp [ROp]
        · exact smul_comm c s x
      | ll x y =>
        rw [map_sub, map_mul, map_mul, hφ₀_l, hφ₀_l, hφ₀_l]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext
        · simp [LOp]
        · change B (B x y) z = B x (B y z) - B y (B x z)
          rw [hB x y z]
          abel
      | lr x y =>
        rw [map_sub, map_mul, map_mul, hφ₀_r, hφ₀_l, hφ₀_r]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext
        · simp [LOp, ROp]
        · change c • B x y = B x (c • y) - (0 : R) • y
          rw [map_smul, zero_smul, sub_zero]
      | rr x y =>
        rw [map_zero, map_mul, map_add, hφ₀_r, hφ₀_r, hφ₀_l]
        apply LinearMap.ext; rintro ⟨c, z⟩
        ext
        · simp [LOp, ROp]
        · change ((0 : R) + (0 : R)) • y = 0
          rw [add_zero, zero_smul]
    let φ : U B →ₐ[R] Module.End R (R × L) :=
      RingQuot.liftAlgHom R ⟨φ₀, hrel⟩
    let p : U B →ₗ[R] L :=
      { toFun := fun u => (φ u (1, 0)).2
        map_add' := fun u v => by
          rw [map_add]
          rfl
        map_smul' := fun s u => by
          rw [map_smul]
          rfl }
    refine ⟨i, p, fun _ => rfl, ?_, ?_⟩
    · intro x
      change (φ (RingQuot.mkAlgHom R (Rel B) (r R x)) (1, 0)).2 = x
      have hlift : φ (RingQuot.mkAlgHom R (Rel B) (r R x)) = φ₀ (r R x) :=
        RingQuot.liftAlgHom_mkAlgHom_apply R φ₀ hrel (r R x)
      rw [hlift, hφ₀_r]
      change (1 : R) • x = x
      exact one_smul R x
    · intro x y
      have h := RingQuot.mkAlgHom_rel R (Rel.lr (B := B) x y)
      simpa [i, leftGen, rightGen, map_sub, map_mul] using h
  · rintro ⟨x, hxx⟩ ⟨j, hj_inj, hj_br⟩
    have h0 : j (B x x) = j 0 := by
      rw [hj_br x x, sub_self, map_zero]
    exact hxx (hj_inj h0)

end OMA.S_mo_234331_Proof

theorem OMA.solution : type_of% @OMA.S_mo_234331.main :=
  OMA.S_mo_234331_Proof.main_proof
