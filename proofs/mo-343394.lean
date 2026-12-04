import OMAStatements.S_mo_343394

open OMA.S_mo_343394
open scoped Matrix Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  classical
  intro h
  have botGen : generated (0 : Tuple 2) = ⊥ := by
    apply le_bot_iff.mp
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (⊥ : Subalgebra ℝ (Mat 2)).zero_mem
  have hzero : IsSemisimpleRing (generated (0 : Tuple 2)) := by
    rw [botGen]
    exact (Algebra.botEquiv ℝ (Mat 2)).toRingEquiv.isSemisimpleRing_iff.mpr inferInstance
  let N : Mat 2 := !![0,1;0,0]
  let D : Tuple 2 := fun _ => N
  have nil : ¬ IsSemisimpleRing (generated D) := by
    intro hd
    letI : CommRing (generated D) := Algebra.adjoinCommRingOfComm ℝ (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rfl)
    letI : IsSemisimpleRing (generated D) := hd
    let X : generated D := ⟨N, Algebra.subset_adjoin ⟨(0 : Fin 2),rfl⟩⟩
    have hx : IsNilpotent X := by
      refine ⟨2,Subtype.ext ?_⟩
      change N^2 = 0
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [N,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
    have red (R : Type) [CommRing R] [IsSemisimpleRing R] : IsReduced R := inferInstance
    have rD := @red (generated D) (inferInstance : CommRing (generated D)) hd
    have hx0 : X = 0 := @IsReduced.eq_zero _ _ _ rD _ hx
    have entry := congrArg (fun x : generated D => x.1 0 1) hx0
    norm_num [X,N] at entry
  have scale (E : Tuple 2) : generated ((1/2:ℝ) • E) = generated E := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact (generated E).smul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) _
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      let B := generated ((1/2:ℝ) • E)
      have hi : ((1/2:ℝ) • E) i ∈ B := Algebra.subset_adjoin ⟨i,rfl⟩
      have hj := B.smul_mem hi (2:ℝ)
      change E i ∈ B
      simpa only [Pi.smul_apply,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hj
  have adm (T : Tuple 2) : admissible 0 T ↔ ¬ IsSemisimpleRing (generated T) := by
    unfold admissible
    rw [show (0 : Tuple 2) + T = T from zero_add T]
  obtain ⟨E,he,hm⟩ := h 2 0 (by simp [Commute]) hzero (normSeminorm ℝ (Tuple 2))
    (fun v hv => by change ‖v‖ = 0 at hv; exact norm_eq_zero.mp hv) ⟨D,(adm D).mpr nil⟩
  have he' : ¬ IsSemisimpleRing (generated E) := (adm E).mp he
  have smaller : admissible 0 ((1/2:ℝ) • E) := (adm _).mpr (by rw [scale]; exact he')
  have hh := hm _ smaller
  change ‖E‖ ≤ ‖(1/2:ℝ) • E‖ at hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ))] at hh
  have he0 : E = 0 := norm_eq_zero.mp (by linarith [norm_nonneg E])
  subst E
  exact he' hzero
