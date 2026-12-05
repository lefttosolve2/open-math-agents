import OMAStatements.S_mo_343394

open OMA.S_mo_343394
open scoped IsMulCommutative Matrix.Norms.Elementwise

namespace OMA.Mo343394

private theorem generated_const (M : Mat 2) :
    generated (fun _ : Fin 2 => M) = Algebra.adjoin ℝ {M} := by
  unfold generated
  rw [Set.range_const]

private theorem generated_zero_semisimple :
    IsSemisimpleRing (generated (0 : Tuple 2)) := by
  change IsSemisimpleRing (generated (fun _ : Fin 2 => (0 : Mat 2)))
  rw [generated_const, Algebra.adjoin_singleton_zero]
  let e := (Algebra.botEquiv ℝ (Mat 2)).symm
  exact e.toRingHom.isSemisimpleRing_of_surjective e.surjective

private theorem exists_admissible_zero : ∃ E, admissible (0 : Tuple 2) E := by
  let M : Mat 2 := Matrix.single 0 1 1
  refine ⟨fun _ => M, ?_⟩
  unfold admissible
  rw [zero_add, generated_const]
  intro h
  let S := Algebra.adjoin ℝ ({M} : Set (Mat 2))
  let _ : IsSemisimpleRing S := h
  let x : S := ⟨M, Algebra.self_mem_adjoin_singleton ℝ M⟩
  have hx : x ^ 2 = 0 := by
    apply Subtype.ext
    change M ^ 2 = 0
    simp [pow_two, M]
  have he : x = 0 := (show IsNilpotent x from ⟨2, hx⟩).eq_zero
  have hentry : M 0 1 = 0 := congrArg (fun m : S => (m : Mat 2) 0 1) he
  simp [M] at hentry

private theorem generated_smul {n : ℕ} (E : Tuple n) {c : ℝ} (hc : c ≠ 0) :
    generated (c • E) = generated E := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact (generated E).smul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) c
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have hi : (c • E) i ∈ generated (c • E) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h := (generated (c • E)).smul_mem hi c⁻¹
    change c⁻¹ • (c • E i) ∈ generated (c • E) at h
    simpa [smul_smul, hc] using h

end OMA.Mo343394

open OMA.Mo343394

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  let p := normSeminorm ℝ (Tuple 2)
  obtain ⟨E, hE, hmin⟩ :=
    h 2 0 (by intro i j; exact Commute.refl 0) generated_zero_semisimple
      p (fun _ hv => norm_eq_zero.mp hv) exists_admissible_zero
  have hgen : ¬IsSemisimpleRing (generated E) := by
    unfold admissible at hE
    rwa [zero_add] at hE
  have hhalf : admissible 0 ((1 / 2 : ℝ) • E) := by
    unfold admissible
    rw [zero_add, generated_smul E (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact hgen
  have hle := hmin _ hhalf
  change ‖E‖ ≤ ‖(1 / 2 : ℝ) • E‖ at hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have hzero : ‖E‖ = 0 := by linarith [norm_nonneg E]
  rw [norm_eq_zero.mp hzero] at hgen
  exact hgen generated_zero_semisimple
