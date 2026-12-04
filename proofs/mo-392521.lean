import OMAStatements.S_mo_392521
namespace OMA.X_mo_392521
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N H : Subgroup G) [N.Normal]

abbrev Q : Subgroup (G ⧸ N) := H.map (QuotientGroup.mk' N)

def inner : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) :=
  Quotient.lift (fun g : G => (g : G ⧸ (H ⊔ N : Subgroup G))) (by
    intro a b hab
    rw [QuotientGroup.eq]
    exact Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.mp hab))

def fwd : (G ⧸ N) ⧸ Q N H → G ⧸ (H ⊔ N : Subgroup G) :=
  Quotient.lift (inner N H) (by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    have h := QuotientGroup.leftRel_apply.mp hxy
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h
    obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp h
    change ((a : G ⧸ (H ⊔ N : Subgroup G))) = b
    rw [QuotientGroup.eq]
    have h2 : y⁻¹ * (a⁻¹ * b) ∈ N := by
      rw [← QuotientGroup.eq]
      exact hyeq
    have : a⁻¹ * b = y * (y⁻¹ * (a⁻¹ * b)) := by group
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right h2))

def bwd : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q N H :=
  Quotient.lift (fun g : G => (((g : G ⧸ N)) : (G ⧸ N) ⧸ Q N H)) (by
    intro a b hab
    have h := QuotientGroup.leftRel_apply.mp hab
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.mp h
    change ((((a : G ⧸ N)) : (G ⧸ N) ⧸ Q N H)) = (((b : G ⧸ N)) : (G ⧸ N) ⧸ Q N H)
    rw [QuotientGroup.eq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← hyz]
    refine Subgroup.mem_map.mpr ⟨y, hy, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq]
    simpa using hz)

theorem fwd_cont : Continuous (fwd N H) := by
  apply Continuous.quotient_lift
  apply Continuous.quotient_lift
  exact continuous_quotient_mk'

theorem bwd_cont : Continuous (bwd N H) := by
  apply Continuous.quotient_lift
  exact continuous_quotient_mk'.comp continuous_quotient_mk'

def e : ((G ⧸ N) ⧸ Q N H) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) where
  toFun := fwd N H
  invFun := bwd N H
  left_inv := by
    intro x
    induction x using QuotientGroup.induction_on with | H y => ?_
    induction y using QuotientGroup.induction_on with | H a => ?_
    rfl
  right_inv := by
    intro x
    induction x using QuotientGroup.induction_on with | H a => ?_
    rfl
  continuous_toFun := fwd_cont N H
  continuous_invFun := bwd_cont N H

theorem e_smul (g : G) (x : (G ⧸ N) ⧸ Q N H) :
    e N H (QuotientGroup.mk' N g • x) = g • e N H x := by
  induction x using QuotientGroup.induction_on with | H y => ?_
  induction y using QuotientGroup.induction_on with | H a => ?_
  rfl

end OMA.X_mo_392521

open OMA.X_mo_392521 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _ Qd
  refine ⟨e N H, fun g => rfl, e_smul N H, ?_⟩
  letI : MeasurableSpace ((G ⧸ N) ⧸ Q N H) := borel _
  letI : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel _
  haveI : BorelSpace ((G ⧸ N) ⧸ Q N H) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  have hmeas : Measurable (e N H) := (e N H).continuous.measurable
  refine ⟨μ.map (e N H), ⟨fun g s hs => ?_⟩, ⟨hmeas, rfl⟩, ?_⟩
  · have hsm : Measurable (fun x : G ⧸ (H ⊔ N : Subgroup G) => g • x) :=
      (continuous_const_smul g).measurable
    rw [Measure.map_apply hmeas (hsm hs), Measure.map_apply hmeas hs]
    have : (e N H) ⁻¹' ((fun x => g • x) ⁻¹' s) =
        (fun x => QuotientGroup.mk' N g • x) ⁻¹' ((e N H) ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, e_smul]
    rw [this]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N g) (hmeas hs)
  · rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
