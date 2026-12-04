import OMAStatements.S_mo_293113
import Mathlib
open OMA.S_mo_293113 Matrix Complex


theorem OMA.E_sum : E 0 + E 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single]

theorem OMA.sum_ops (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g : Matrix (Fin 2) (Fin 2) ℂ) +
    (g : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, OMA.E_sum, Matrix.mul_one]
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  exact Matrix.mem_unitaryGroup_iff.mp h

theorem OMA.part1 : ∀ N : ℕ, N ≤ 2 → ∀ g : Fin N → SU2,
    Module.finrank ℂ (Submodule.span ℂ (ops g)) < 4 := by
  intro N hN g
  interval_cases N
  · have := finrank_range_le_card (R := ℂ) (fun p : Fin 2 × Fin 0 => (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) * E p.1 * star (g p.2 : Matrix (Fin 2) (Fin 2) ℂ))
    simp only [Fintype.card_prod, Fintype.card_fin, Set.finrank] at this
    unfold ops; omega
  · have := finrank_range_le_card (R := ℂ) (fun p : Fin 2 × Fin 1 => (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) * E p.1 * star (g p.2 : Matrix (Fin 2) (Fin 2) ℂ))
    simp only [Fintype.card_prod, Fintype.card_fin, Set.finrank] at this
    unfold ops; omega
  · set f := fun p : Fin 2 × Fin 2 => (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) * E p.1 * star (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) with hf
    have hle : Submodule.span ℂ (ops g) ≤ Submodule.span ℂ (Set.range ![f (0,0), f (1,0), f (0,1)]) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, a⟩, rfl⟩
      fin_cases i <;> fin_cases a
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have h0 := OMA.sum_ops (g 0)
        have h1 := OMA.sum_ops (g 1)
        have : f (1,1) = f (0,0) + f (1,0) - f (0,1) := by
          rw [eq_sub_iff_add_eq, add_comm (f (1,1))]; exact h1.trans h0.symm
        show f (1,1) ∈ _
        rw [this]
        refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_range_le_card (R := ℂ) ![f (0,0), f (1,0), f (0,1)]
    simp only [Fintype.card_fin, Set.finrank] at h2
    omega


theorem OMA.E0 : E 0 = !![(1:ℂ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]

theorem OMA.E1 : E 1 = !![(0:ℂ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]

theorem OMA.g2mem : !![(3/5 : ℂ), -4/5; 4/5, 3/5] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I] <;> norm_num
  · simp [Matrix.det_fin_two]; norm_num

theorem OMA.g3mem : !![(3/5 : ℂ), 4/5 * I; 4/5 * I, 3/5] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I, Complex.ext_iff] <;> norm_num
  · simp [Matrix.det_fin_two, Complex.ext_iff]; norm_num

theorem OMA.part2 : ∃ g : Fin 3 → SU2, Module.finrank ℂ (Submodule.span ℂ (ops g)) = 4 := by
  refine ⟨![1, ⟨_, OMA.g2mem⟩, ⟨_, OMA.g3mem⟩], ?_⟩
  have htop : Submodule.span ℂ (ops ![1, ⟨_, OMA.g2mem⟩, ⟨_, OMA.g3mem⟩]) = ⊤ := by
    rw [eq_top_iff]
    intro M _
    set S := Submodule.span ℂ (ops ![1, ⟨_, OMA.g2mem⟩, ⟨_, OMA.g3mem⟩])
    have m00 : !![(1:ℂ), 0; 0, 0] ∈ S := by
      apply Submodule.subset_span
      refine ⟨(0, 0), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.E0, OMA.E1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I]
    have m11 : !![(0:ℂ), 0; 0, 1] ∈ S := by
      apply Submodule.subset_span
      refine ⟨(1, 0), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.E0, OMA.E1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I]
    have m2 : !![(9/25:ℂ), 12/25; 12/25, 16/25] ∈ S := by
      apply Submodule.subset_span
      refine ⟨(0, 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.E0, OMA.E1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I] <;> norm_num
    have m3 : !![(9/25:ℂ), -12/25 * I; 12/25 * I, 16/25] ∈ S := by
      apply Submodule.subset_span
      refine ⟨(0, 2), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.E0, OMA.E1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat, Complex.conj_I, Complex.ext_iff] <;> norm_num
    have key : M = (M 0 0 - 9/25 * (25 * (M 0 1 + M 1 0) / 24 + 25 * I * (M 0 1 - M 1 0) / 24)) • !![(1:ℂ), 0; 0, 0]
        + (M 1 1 - 16/25 * (25 * (M 0 1 + M 1 0) / 24 + 25 * I * (M 0 1 - M 1 0) / 24)) • !![(0:ℂ), 0; 0, 1]
        + (25 * (M 0 1 + M 1 0) / 24) • !![(9/25:ℂ), 12/25; 12/25, 16/25]
        + (25 * I * (M 0 1 - M 1 0) / 24) • !![(9/25:ℂ), -12/25 * I; 12/25 * I, 16/25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · ring
      · linear_combination ((1:ℂ)/2 * (M 0 1 - M 1 0)) * Complex.I_sq
      · linear_combination (-(1:ℂ)/2 * (M 0 1 - M 1 0)) * Complex.I_sq
      · ring
    rw [key]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ m00) (S.smul_mem _ m11)) (S.smul_mem _ m2)) (S.smul_mem _ m3)
  rw [htop, finrank_top, Module.finrank_matrix]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_293113.main := ⟨OMA.part1, OMA.part2⟩
