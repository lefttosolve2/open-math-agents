import OMAStatements.S_mo_315757
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

open Matrix

private theorem central_square_two (g : GL (Fin 2) ℚ)
    (hc : g ∈ Subgroup.center (GL (Fin 2) ℚ))
    (hs : g * g = 1) (hn : g ≠ 1) :
    g.val = Matrix.scalar (Fin 2) (-1 : ℚ) := by
  obtain ⟨r, hr⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hc
  have h : Matrix.scalar (Fin 2) (r * r) = Matrix.scalar (Fin 2) (1 : ℚ) := by
    rw [map_mul, hr, map_one]
    exact congrArg Units.val hs
  have hh : r * r = 1 := Matrix.scalar_inj.mp h
  rcases mul_self_eq_one_iff.mp hh with he | he
  · exfalso
    apply hn
    apply Units.ext
    rw [← hr, he, map_one]
    rfl
  · rw [← hr, he]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315757.main) := by
  intro h
  obtain ⟨e⟩ := h 2 (by decide)
  let s : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
    ⟨Matrix.scalar (Fin 2) (-1 : ℚ), by
      norm_num [Matrix.scalar_apply, Matrix.det_diagonal]⟩
  have sc : s ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℚ) := by
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    exact ⟨-1, by norm_num, rfl⟩
  have ss : s * s = 1 := by
    apply Subtype.ext
    change Matrix.scalar (Fin 2) (-1 : ℚ) * Matrix.scalar (Fin 2) (-1 : ℚ) = 1
    rw [← map_mul]
    norm_num
  have sn : s ≠ 1 := by
    intro he
    have hh := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℚ => x 0 0) he
    change Matrix.scalar (Fin 2) (-1 : ℚ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 at hh
    norm_num [Matrix.scalar_apply] at hh
  let a : Matrix.SpecialLinearGroup (Fin 2) ℚ × ℚˣ := (s, 1)
  let b : Matrix.SpecialLinearGroup (Fin 2) ℚ × ℚˣ := (1, -1)
  have ac : a ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Prod.ext
    · exact Subgroup.mem_center_iff.mp sc x.1
    · simp [a]
  have bc : b ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Prod.ext
    · simp [b]
    · exact mul_comm _ _
  have an : a ≠ 1 := fun ha => sn (congrArg Prod.fst ha)
  have bn : b ≠ 1 := by
    intro hb
    have hh := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℚ × ℚˣ => (x.2 : ℚ)) hb
    norm_num [b] at hh
  have ab : a ≠ b := fun hab => sn (congrArg Prod.fst hab)
  have squareA : a * a = 1 := by
    apply Prod.ext
    · exact ss
    · simp [a]
  have squareB : b * b = 1 := by
    apply Prod.ext
    · simp [b]
    · apply Units.ext
      norm_num [b]
  have pre (x : Matrix.SpecialLinearGroup (Fin 2) ℚ × ℚˣ)
      (hc : x ∈ Subgroup.center _) (hs : x * x = 1) (hn : x ≠ 1) :
      (e.symm x).val = Matrix.scalar (Fin 2) (-1 : ℚ) := by
    apply central_square_two
    · apply Subgroup.mem_center_iff.mpr
      intro y
      apply e.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using Subgroup.mem_center_iff.mp hc (e y)
    · rw [← map_mul, hs, map_one]
    · intro hh
      apply hn
      simpa using congrArg e hh
  apply ab
  apply e.symm.injective
  apply Units.ext
  exact (pre a ac squareA an).trans (pre b bc squareB bn).symm
