import OMAStatements.S_mo_67009
import Mathlib

open OMA.S_mo_67009

namespace OMA.Sol67009

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

lemma heps (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

lemma hlift (ρ : Representation k G V) (h₁ h₂ : MonoidAlgebra k G)
    (hh : (annEnd ρ).ringCon.mk' h₁ = (annEnd ρ).ringCon.mk' h₂) :
    endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
  have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
  have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
  rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
  exact sub_eq_zero.mp (by simpa [map_sub] using hmem)

lemma mem_annI (ρ : Representation k G V) (x : QuotAlg ρ) :
    x ∈ annI ρ ↔ ∀ h : MonoidAlgebra k G, (annEnd ρ).ringCon.mk' h = x →
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0 := by
  unfold annI
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

lemma mk_mem_annI (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    (annEnd ρ).ringCon.mk' h ∈ annI ρ ↔
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • (LinearMap.id : Module.End k V) = 0 := by
  rw [mem_annI]
  constructor
  · intro H
    rw [← heps]
    exact H h rfl
  · intro H h' hh'
    rw [hlift ρ h' h hh', heps]
    exact H

variable [Fintype G] [Invertible (Fintype.card G : k)]

lemma mul_avg (h : MonoidAlgebra k G) :
    h * GroupAlgebra.average k G =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • GroupAlgebra.average k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, map_add, add_smul]
  | single g c =>
    have hs : (MonoidAlgebra.single g c : MonoidAlgebra k G) = c • MonoidAlgebra.single g 1 := by
      simp
    rw [hs, smul_mul_assoc, GroupAlgebra.mul_average_left, map_smul]
    simp

lemma avg_mul (h : MonoidAlgebra k G) :
    GroupAlgebra.average k G * h =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • GroupAlgebra.average k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => rw [mul_add, ih₁, ih₂, map_add, add_smul]
  | single g c =>
    have hs : (MonoidAlgebra.single g c : MonoidAlgebra k G) = c • MonoidAlgebra.single g 1 := by
      simp
    rw [hs, mul_smul_comm, GroupAlgebra.mul_average_right, map_smul]
    simp

lemma aug_avg :
    MonoidAlgebra.lift k k G (1 : G →* k) (GroupAlgebra.average k G) = 1 := by
  simp [GroupAlgebra.average, map_sum, Finset.card_univ]

end OMA.Sol67009

open OMA.Sol67009

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  letI : Invertible (Fintype.card G : k) := invertibleOfNonzero hcard
  have hcomm : ∀ y : QuotAlg ρ, (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) * y =
      y * (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) := by
    intro y
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
    rw [← map_mul, ← map_mul, avg_mul, mul_avg]
  have hidem : (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) *
      (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) =
      (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) := by
    rw [← map_mul, mul_avg, aug_avg, one_smul]
  refine ⟨TwoSidedIdeal.mk'
    {x : QuotAlg ρ | x * (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) = x}
    (by simp)
    (by
      intro x y hx hy
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      rw [add_mul, hx, hy])
    (by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [neg_mul, hx])
    (by
      intro x y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      rw [mul_assoc, hy])
    (by
      intro x y hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [mul_assoc, ← hcomm, ← mul_assoc, hx]), ?_, ?_⟩
  · rw [disjoint_iff]
    apply TwoSidedIdeal.ext
    intro x
    rw [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_bot]
    constructor
    · rintro ⟨hx1, hx2⟩
      obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      have hx1' := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hx1
      replace hx1 : (annEnd ρ).ringCon.mk' h *
          (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G) = (annEnd ρ).ringCon.mk' h := hx1'
      rw [mk_mem_annI] at hx2
      rcases smul_eq_zero.mp hx2 with h0 | h0
      · rw [← hx1, ← map_mul, mul_avg, h0, zero_smul, map_zero]
      · have hΦ : endActionAlgHom ρ h = 0 := by
          apply MulOpposite.unop_injective
          apply LinearMap.ext
          intro f
          have hf : f = f.comp LinearMap.id := rfl
          rw [hf, h0]
          simp
        rw [← map_zero (annEnd ρ).ringCon.mk']
        apply Quotient.sound
        show (annEnd ρ).ringCon h 0
        rw [TwoSidedIdeal.rel_iff, sub_zero, annEnd, TwoSidedIdeal.mem_ker]
        exact hΦ
    · rintro rfl
      exact ⟨TwoSidedIdeal.zero_mem _, TwoSidedIdeal.zero_mem _⟩
  · rw [codisjoint_iff]
    apply TwoSidedIdeal.ext
    intro x
    simp only [TwoSidedIdeal.mem_top, iff_true]
    rw [TwoSidedIdeal.mem_sup]
    refine ⟨x * (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G), ?_,
      x * (1 - (annEnd ρ).ringCon.mk' (GroupAlgebra.average k G)), ?_, ?_⟩
    · refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ?_
      show x * _ * _ = x * _
      rw [mul_assoc, hidem]
    · apply TwoSidedIdeal.mul_mem_left
      rw [← map_one (annEnd ρ).ringCon.mk', ← map_sub, mk_mem_annI, map_sub, map_one, aug_avg,
        sub_self, zero_smul]
    · rw [mul_sub, mul_one]
      abel
