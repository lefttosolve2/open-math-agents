import OMAStatements.S_mo_443809
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  let d : Fin 2 → ℂ := ![1,-1]
  let A := diagonal d
  have hu : IsUnit A := by
    have he : A*A=1 := by
      rw [show A = diagonal d from rfl, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp [d]
    exact isUnit_iff_exists_inv.mpr ⟨A,he⟩
  obtain ⟨c,hc⟩ := h 2 A hu
  have he : 1-c • A = diagonal (fun i => (1:ℂ)-c*d i) := by
    ext i j
    by_cases h : i=j <;> simp [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, h, smul_eq_mul]
  have h₁ : ‖(1:ℂ)-c‖<1 := by
    apply hc
    rw [he,spectrum_diagonal]
    exact ⟨0,by simp [d]⟩
  have h₂ : ‖(1:ℂ)+c‖<1 := by
    apply hc
    rw [he,spectrum_diagonal]
    exact ⟨1,by simp [d]⟩
  have hle := norm_add_le ((1:ℂ)-c) (1+c)
  rw [show ((1:ℂ)-c)+(1+c)=2 by ring] at hle
  norm_num at hle
  linarith
