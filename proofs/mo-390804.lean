import OMAStatements.S_mo_390804
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux390804
open OMA.S_mo_390804

abbrev F2 := FreeGroup (Fin 2)

lemma fwd {m : ℕ} (R : Fin m → F2) (g : FreeGroup (Fin (2 + m))) :
    (mikhailovaHom R g).1⁻¹ * (mikhailovaHom R g).2 ∈ Subgroup.normalClosure (Set.range R) := by
  have hN : (Subgroup.normalClosure (Set.range R)).Normal := Subgroup.normalClosure_normal
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    simp only [mikhailovaHom, FreeGroup.lift_apply_of, mikhailovaGen]
    split_ifs with h
    · simp
    · simp only [inv_one, one_mul]
      exact Subgroup.subset_normalClosure ⟨_, rfl⟩
  | inv_of i ih =>
    rw [map_inv, Prod.fst_inv, Prod.snd_inv]
    set p := mikhailovaHom R (FreeGroup.of i)
    have := hN.conj_mem _ (Subgroup.inv_mem _ ih) p.1
    convert this using 1
    group
  | mul x y hx hy =>
    rw [map_mul, Prod.fst_mul, Prod.snd_mul]
    set p := mikhailovaHom R x
    set q := mikhailovaHom R y
    have := Subgroup.mul_mem _ (hN.conj_mem _ hx q.1⁻¹) hy
    convert this using 1
    group

noncomputable def diag (m : ℕ) : F2 →* FreeGroup (Fin (2 + m)) :=
  FreeGroup.lift (fun i => FreeGroup.of ⟨i.val, by omega⟩)

lemma diag_spec {m : ℕ} (R : Fin m → F2) (u : F2) :
    mikhailovaHom R (diag m u) = (u, u) := by
  have : (mikhailovaHom R).comp (diag m) = (MonoidHom.id F2).prod (MonoidHom.id F2) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, diag, FreeGroup.lift_apply_of, mikhailovaHom, mikhailovaGen,
      MonoidHom.prod_apply, MonoidHom.id_apply]
    rw [dif_pos a.isLt]
  have h2 := congrArg (fun f => f u) this
  simpa using h2

lemma back {m : ℕ} (R : Fin m → F2) (w : F2) (hw : w ∈ Subgroup.normalClosure (Set.range R)) :
    ∃ g, mikhailovaHom R g = (1, w) := by
  let T : Subgroup F2 := (mikhailovaHom R).range.comap (MonoidHom.inr F2 F2)
  have hT : T.Normal := by
    refine ⟨fun n hn b => ?_⟩
    obtain ⟨g, hg⟩ := hn
    refine ⟨diag m b * g * (diag m b)⁻¹, ?_⟩
    simp only [map_mul, map_inv, diag_spec, hg, MonoidHom.inr_apply]
    ext <;> simp
  have hsub : Set.range R ⊆ T := by
    rintro _ ⟨j, rfl⟩
    refine ⟨FreeGroup.of ⟨j.val + 2, by omega⟩, ?_⟩
    simp only [mikhailovaHom, FreeGroup.lift_apply_of, mikhailovaGen, MonoidHom.inr_apply]
    rw [dif_neg (by simp)]
    congr 2
  have := Subgroup.normalClosure_le_normal (N := T) hsub hw
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by simpa using hg⟩

lemma part2 {m : ℕ} (R : Fin m → F2) (u v : F2) :
    (∃ g, mikhailovaHom R g = (u, v)) ↔ u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
  constructor
  · rintro ⟨g, hg⟩
    have := fwd R g
    rw [hg] at this
    exact this
  · intro h
    obtain ⟨g, hg⟩ := back R _ h
    refine ⟨diag m u * g, ?_⟩
    rw [map_mul, diag_spec, hg]
    ext <;> simp

end OMA.Aux390804

open OMA.S_mo_390804 OMA.Aux390804 in
/-- The image of the Mikhailova map is exactly {(u,v) | u⁻¹v ∈ ⟪R⟫}: one inclusion by induction on words, the other by the diagonal section and normality of the fiber over 1; the commutator example uses the abelianization map to ℤ. -/
theorem OMA.solution : type_of% @OMA.S_mo_390804.main := by
  have p3a : ∀ (m : ℕ) (R : Fin m → FreeGroup (Fin 2)) (w : FreeGroup (Fin 2)),
      (∃ g, mikhailovaHom R g = (1, w)) ↔ w ∈ Subgroup.normalClosure (Set.range R) := by
    intro m R w
    rw [part2]; simp
  refine ⟨fun m => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩, fun m R u v => part2 R u v,
    fun m R => ⟨p3a m R, fun u v => by rw [part2, part2]; simp, ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro _
      exact ⟨fun w => @decide _ (Classical.propDecidable _), fun w => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
    · intro _
      exact ⟨fun h => @decide _ (Classical.propDecidable _), fun h => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  · refine (p3a 1 commRelator _).mpr ?_
    exact Subgroup.subset_normalClosure ⟨0, rfl⟩
  · refine (part2 (m := 1) commRelator _ _).mpr ?_
    have hN : (Subgroup.normalClosure (Set.range commRelator)).Normal :=
      Subgroup.normalClosure_normal
    have hc : commRelator 0 ∈ Subgroup.normalClosure (Set.range commRelator) :=
      Subgroup.subset_normalClosure ⟨0, rfl⟩
    have := hN.conj_mem _ (Subgroup.inv_mem _ hc) (FreeGroup.of 0)⁻¹
    convert this using 1
    simp only [commRelator]
    group
  · intro h0
    have h := (p3a 1 commRelator _).mp h0
    let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
    have hcomm : ∀ x y : Multiplicative ℤ, x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by
      rw [mul_comm x y]; group
    have hsub : Set.range commRelator ⊆ ψ.ker := by
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [commRelator, map_mul, map_inv]
      exact hcomm _ _
    have := Subgroup.normalClosure_le_normal (N := ψ.ker) hsub h
    rw [MonoidHom.mem_ker] at this
    simp [ψ, FreeGroup.lift_apply_of] at this
