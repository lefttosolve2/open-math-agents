import OMAStatements.S_mo_343394

-- Problem: Closest generators for matrix algebra which is not semisimple
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA.S_mo_343394

noncomputable def p0 : Seminorm ℝ (Tuple 2) :=
  (normSeminorm ℝ (Fin 2 → Fin 2 → Fin 2 → ℝ)).comp
    (LinearMap.id : (Fin 2 → Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] _)

lemma p0_sep (v : Tuple 2) (h : p0 v = 0) : v = 0 := by
  have h' : ‖(show Fin 2 → Fin 2 → Fin 2 → ℝ from v)‖ = 0 := h
  exact norm_eq_zero.mp h'

def Nm : Mat 2 := !![0, 1; 0, 0]

lemma gen_smul {n : ℕ} (c : ℝ) (hc : c ≠ 0) (E : Tuple n) :
    generated (c • E) = generated E := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have h1 : E i ∈ generated E := Algebra.subset_adjoin ⟨i, rfl⟩
    simpa using Subalgebra.smul_mem _ h1 c
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have h1 : (c • E) i ∈ generated (c • E) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h2 := Subalgebra.smul_mem _ h1 c⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hc] using h2

lemma gen_zero_semisimple : IsSemisimpleRing (generated (0 : Tuple 2)) := by
  have h : generated (0 : Tuple 2) = ⊥ := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact Subalgebra.zero_mem _
    · exact bot_le
  rw [h]
  exact RingEquiv.isSemisimpleRing (Algebra.botEquiv ℝ (Mat 2)).toRingEquiv.symm

lemma gen_N_not_semisimple : ¬ IsSemisimpleRing (generated (fun _ : Fin 2 => Nm)) := by
  intro hs
  letI : CommRing (generated (fun _ : Fin 2 => Nm)) :=
    Algebra.adjoinCommRingOfComm ℝ (by rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩; rfl)
  have : IsReduced (generated (fun _ : Fin 2 => Nm)) := @instIsReducedOfIsSemisimpleRing _ _ hs
  let x : generated (fun _ : Fin 2 => Nm) := ⟨Nm, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  have hx : IsNilpotent x := by
    refine ⟨2, Subtype.ext ?_⟩
    show Nm ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nm, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := IsReduced.eq_zero x hx
  have h1 : Nm = 0 := congrArg Subtype.val h0
  have h2 := congrFun (congrFun h1 0) 1
  simp [Nm] at h2

end OMA.S_mo_343394

open OMA.S_mo_343394 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  have hadm : admissible (0 : Tuple 2) (fun _ => Nm) := by
    unfold admissible
    rw [zero_add]
    exact gen_N_not_semisimple
  obtain ⟨E, hE, hmin⟩ := h 2 0 (fun _ _ => Commute.zero_left _) gen_zero_semisimple p0 p0_sep
    ⟨_, hadm⟩
  have hE0 : E ≠ 0 := by
    rintro rfl
    unfold admissible at hE
    rw [add_zero] at hE
    exact hE gen_zero_semisimple
  have hpos : 0 < p0 E := by
    rcases (apply_nonneg p0 E).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (p0_sep E h1.symm) hE0
  have hadm2 : admissible (0 : Tuple 2) ((1 / 2 : ℝ) • E) := by
    unfold admissible at hE ⊢
    rw [zero_add] at hE ⊢
    rw [gen_smul _ (by norm_num) E]
    exact hE
  have hle := hmin _ hadm2
  rw [map_smul_eq_mul] at hle
  norm_num at hle
  linarith
