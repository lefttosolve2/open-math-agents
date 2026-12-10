-- Upstream: statements/mo-390804.lean (declaration OMA.S_mo_390804.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_390804
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib

namespace OMA.S_mo_390804

def incl (m : Nat) : FreeGroup (Fin 2) →* FreeGroup (Fin (2 + m)) :=
  FreeGroup.map (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin (2 + m)))

theorem hom_incl {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (w : FreeGroup (Fin 2)) :
    mikhailovaHom R (incl m w) = (w, w) := by
  have e : (mikhailovaHom R).comp (incl m) = MonoidHom.prod (MonoidHom.id _) (MonoidHom.id _) := by
    refine FreeGroup.ext_hom _ _ (fun a => ?_)
    simp [incl, mikhailovaHom, mikhailovaGen, a.isLt]
  exact congrArg (fun f => f w) e

theorem hom_gen {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (i : Fin m) :
    mikhailovaHom R (FreeGroup.of ⟨i.val + 2, by omega⟩) = (1, R i) := by
  simp [mikhailovaHom, mikhailovaGen]

theorem image_iff {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (u v : FreeGroup (Fin 2)) :
    (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
        u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
  set N := Subgroup.normalClosure (Set.range R)
  constructor
  · rintro ⟨g, hg⟩
    let π := QuotientGroup.mk' N
    have e : π.comp ((MonoidHom.fst _ _).comp (mikhailovaHom R)) =
        π.comp ((MonoidHom.snd _ _).comp (mikhailovaHom R)) := by
      refine FreeGroup.ext_hom _ _ (fun a => ?_)
      by_cases h : a.val < 2
      · simp [mikhailovaHom, mikhailovaGen, h]
      · simp only [MonoidHom.comp_apply, mikhailovaHom, FreeGroup.lift_apply_of, mikhailovaGen, h,
          dite_false, MonoidHom.coe_fst, MonoidHom.coe_snd]
        rw [eq_comm, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.mk_one, QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨_, rfl⟩
    have := congrArg (fun f => f g) e
    simp only [MonoidHom.comp_apply, hg, MonoidHom.coe_fst, MonoidHom.coe_snd] at this
    exact (QuotientGroup.eq).mp this
  · intro hn
    let S : Subgroup (FreeGroup (Fin 2)) :=
      (mikhailovaHom R).range.comap (MonoidHom.inr (FreeGroup (Fin 2)) (FreeGroup (Fin 2)))
    have hS : S.Normal := by
      refine ⟨fun n hn' c => ?_⟩
      obtain ⟨x, hx⟩ := hn'
      refine ⟨incl m c * x * (incl m c)⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hom_incl, hx]
      simp
    have hle : N ≤ S := Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      exact ⟨FreeGroup.of ⟨i.val + 2, by omega⟩, by rw [hom_gen]; rfl⟩)
    obtain ⟨x, hx⟩ := hle hn
    refine ⟨incl m u * x, ?_⟩
    rw [map_mul, hom_incl]
    simp only [MonoidHom.inr_apply] at hx
    rw [hx]
    simp


theorem part3 (m : Nat) (R : Fin m → FreeGroup (Fin 2)) :
      (∀ w : FreeGroup (Fin 2),
        (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w)) ↔
          w ∈ Subgroup.normalClosure (Set.range R)) ∧
      (∀ u v : FreeGroup (Fin 2),
        (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
          (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, u⁻¹ * v))) ∧
      ((∃ dec : FreeGroup (Fin 2) × FreeGroup (Fin 2) → Bool,
          ∀ h, dec h = true ↔ ∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = h) ↔
       (∃ decW : FreeGroup (Fin 2) → Bool,
          ∀ w, decW w = true ↔ w ∈ Subgroup.normalClosure (Set.range R))) := by
  have h1 : ∀ w : FreeGroup (Fin 2),
      (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w)) ↔
        w ∈ Subgroup.normalClosure (Set.range R) := by
    intro w; rw [image_iff]; simp
  refine ⟨h1, fun u v => by rw [image_iff, h1], ⟨fun ⟨dec, hd⟩ => ⟨fun w => dec (1, w), fun w => ?_⟩,
    fun ⟨decW, hd⟩ => ⟨fun p => decW (p.1⁻¹ * p.2), fun p => ?_⟩⟩⟩
  · rw [hd, h1]
  · rw [hd, ← image_iff]

theorem part4 :
    (∃ g : FreeGroup (Fin 3),
        mikhailovaHom commRelator g =
          (1, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) ∧
     (∃ g : FreeGroup (Fin 3),
        mikhailovaHom commRelator g =
          (FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) ∧
     ¬ (∃ g : FreeGroup (Fin 3), mikhailovaHom commRelator g = (1, FreeGroup.of 0)) := by
  refine ⟨⟨FreeGroup.of ⟨0 + 2, by omega⟩, hom_gen commRelator 0⟩, ⟨(FreeGroup.of ⟨0 + 2, by omega⟩)⁻¹ * FreeGroup.of 0, ?_⟩, ?_⟩
  · have e2 : mikhailovaHom commRelator (FreeGroup.of (⟨0 + 2, by omega⟩ : Fin (2 + 1))) = (1, commRelator 0) :=
      hom_gen commRelator 0
    rw [map_mul, map_inv, e2]
    have e0 : mikhailovaHom commRelator (FreeGroup.of (0 : Fin (2 + 1))) = (FreeGroup.of 0, FreeGroup.of 0) := by
      simp [mikhailovaHom, mikhailovaGen]
    rw [e0]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_mul, Prod.snd_inv, commRelator]
      group
  · rintro ⟨g, hg⟩
    have hn := (image_iff commRelator 1 (FreeGroup.of 0)).mp ⟨g, hg⟩
    rw [inv_one, one_mul] at hn
    let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
    have hle : Subgroup.normalClosure (Set.range commRelator) ≤ φ.ker :=
      Subgroup.normalClosure_le_normal (by
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp [φ, commRelator])
    have := hle hn
    rw [MonoidHom.mem_ker] at this
    simp [φ] at this

end OMA.S_mo_390804

open OMA.S_mo_390804 in
theorem OMA.solution : type_of% @OMA.S_mo_390804.main :=
  ⟨fun _ => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩, fun _ R u v => image_iff R u v, part3, part4⟩
