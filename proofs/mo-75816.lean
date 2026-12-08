import OMAStatements.S_mo_75816
import Mathlib

theorem Yrel {G H : Type} [Group G] [Group H]
    (φ : (⊤ : Subgroup H) →* MulAut (⊤ : Subgroup G))
    (a : (⊤ : Subgroup G)) (b : (⊤ : Subgroup H)) :
    (QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ)))
      (Monoid.Coprod.inl ((φ b a : (⊤ : Subgroup G)) : G)) =
    ((QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ)))
      (Monoid.Coprod.inr (b : H)))⁻¹ *
    (QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ)))
      (Monoid.Coprod.inl (a : G)) *
    (QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ)))
      (Monoid.Coprod.inr (b : H)) := by
  have hr : (Monoid.Coprod.inr (b : H))⁻¹ * Monoid.Coprod.inl (a : G) *
      Monoid.Coprod.inr (b : H) * (Monoid.Coprod.inl (φ b a : G))⁻¹ ∈
      Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ) :=
    Subgroup.subset_normalClosure ⟨a, b, rfl⟩
  have : (QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ)))
      ((Monoid.Coprod.inr (b : H))⁻¹ * Monoid.Coprod.inl (a : G) *
      Monoid.Coprod.inr (b : H) * (Monoid.Coprod.inl (φ b a : G))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hr
  simp only [map_mul, map_inv] at this
  exact (mul_inv_eq_one.1 this).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75816.main) := by
  intro h
  let G := Equiv.Perm (Fin 3)
  let H := MulAut (⊤ : Subgroup G)
  let φ : (⊤ : Subgroup H) →* MulAut (⊤ : Subgroup G) := (⊤ : Subgroup H).subtype
  have hinj := h G H φ
  set π := QuotientGroup.mk' (Subgroup.normalClosure (OMA.S_mo_75816.relators ⊤ ⊤ φ))
  have key : ∀ (b1 b2 : (⊤ : Subgroup H)) (a : (⊤ : Subgroup G)),
      ((φ b1 (φ b2 a) : (⊤ : Subgroup G)) : G) = ((φ b2 (φ b1 a) : (⊤ : Subgroup G)) : G) := by
    intro b1 b2 a
    apply hinj
    simp only [MonoidHom.comp_apply]
    have h1 := Yrel φ a (b1 * b2)
    have h2 := Yrel φ a b1
    have h3 := Yrel φ (φ b1 a) b2
    rw [map_mul φ] at h1
    simp only [Subgroup.coe_mul, map_mul, mul_inv_rev] at h1
    rw [MulAut.mul_apply] at h1
    rw [h1, h3, h2]
    group
  let x : (⊤ : Subgroup G) := ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩
  let y : (⊤ : Subgroup G) := ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩
  have := key ⟨MulAut.conj x, Subgroup.mem_top _⟩ ⟨MulAut.conj y, Subgroup.mem_top _⟩ x
  simp [φ, x, y, MulAut.conj_apply] at this
  revert this
  decide
