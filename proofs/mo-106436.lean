import OMAStatements.S_mo_106436

open OMA.S_mo_106436

namespace OMA.P_mo_106436_helper

universe u

private def PropHolds (M : CrossedModule.{u}) : Prop :=
  (∀ a b : M.G ⧸ M.d.range, a * b = b * a) ∧
    (∀ (q : M.G ⧸ M.d.range) (x : M.d.ker), pi1Act M q x = x)

private lemma prop_center (M : CrossedModule.{u}) : PropHolds (centerCrossedModule M) := by
  refine ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun g₁ g₂ => ?_
    change QuotientGroup.mk (g₁ * g₂) = QuotientGroup.mk (g₂ * g₁)
    congr 1
    exact Subtype.ext (g₂.2.1 g₁.1)
  · intro q x
    refine Quotient.inductionOn q fun _ => ?_
    rfl

private lemma kerMap_pi1Act {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂)
    (q : M₁.G ⧸ M₁.d.range) (x : M₁.d.ker) :
    kerMap φ (pi1Act M₁ q x) = pi1Act M₂ (cokerMap φ q) (kerMap φ x) := by
  refine Quotient.inductionOn q fun g => ?_
  ext
  exact φ.equivariant x.1 g

private lemma prop_iff_of_quasiIso {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂)
    (hφ : IsQuasiIso φ) : PropHolds M₁ ↔ PropHolds M₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hab, hact⟩
    refine ⟨?_, ?_⟩
    · intro a' b'
      rcases hφ.2.2 a' with ⟨a, rfl⟩
      rcases hφ.2.2 b' with ⟨b, rfl⟩
      rw [← map_mul, hab a b, map_mul]
    · intro q' x'
      rcases hφ.2.2 q' with ⟨q, rfl⟩
      rcases hφ.1.2 x' with ⟨x, rfl⟩
      rw [← kerMap_pi1Act, hact q x]
  · rintro ⟨hab, hact⟩
    refine ⟨?_, ?_⟩
    · intro a b
      apply hφ.2.1
      rw [map_mul, hab (cokerMap φ a) (cokerMap φ b), ← map_mul]
    · intro q x
      apply hφ.1.1
      rw [kerMap_pi1Act, hact (cokerMap φ q) (kerMap φ x)]

private lemma prop_of_rel {M₁ M₂ : CrossedModule.{u}}
    (hrel : QuasiIsoRelated M₁ M₂) : PropHolds M₁ ↔ PropHolds M₂ := by
  induction hrel with
  | rel _ _ h =>
    rcases h with ⟨⟨φ, hφ⟩⟩
    exact prop_iff_of_quasiIso φ hφ
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma solution_aux : ∀ (M₁ M₂ : CrossedModule.{u}),
    QuasiIsoRelated M₁ M₂ → IsQuasiAbelian M₂ →
    (∀ a b : M₁.G ⧸ M₁.d.range, a * b = b * a) ∧
      (∀ (q : M₁.G ⧸ M₁.d.range) (x : M₁.d.ker), pi1Act M₁ q x = x) := by
  intro M₁ M₂ hrel hqa
  have h2 : PropHolds M₂ := (prop_iff_of_quasiIso (centerIncl M₂) hqa).mp (prop_center M₂)
  exact (prop_of_rel hrel).mpr h2

end OMA.P_mo_106436_helper

theorem OMA.solution : type_of% @OMA.S_mo_106436.main :=
  OMA.P_mo_106436_helper.solution_aux
