import OMAStatements.S_mo_38992
import Mathlib

namespace OMA.S_mo_38992

theorem total_append (l₁ l₂ : List (ℕ × ℕ)) : total (l₁ ++ l₂) = total l₁ + total l₂ := by
  simp [total, List.map_append, List.sum_append]

theorem total_fork (a : ℕ) : total (fork a) = 1 := by
  rcases a with _ | k
  · simp [fork, total]; norm_num
  · have h : (2 * ((k + 1 + 2) - 1) : ℕ) = 2 * (k + 2) := by omega
    simp only [fork, total, h]
    simp
    field_simp
    ring

theorem earm_all : ∀ (t arm : Fin 3) (pos : Fin 6), eligible (.Earm t arm pos) →
    total (parts (.Earm t arm pos)) = selectedLabel (.Earm t arm pos) := by
  unfold eligible
  decide +kernel

end OMA.S_mo_38992

theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  intro x hx
  cases x with
  | Binter a b =>
    simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel, OMA.S_mo_38992.total_append,
      OMA.S_mo_38992.total_fork]
    have hb : ((b : ℚ) + 1) ≠ 0 := by positivity
    simp [OMA.S_mo_38992.total]
    field_simp
    norm_num
  | Bend a =>
    simp [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel, OMA.S_mo_38992.total_fork]
  | Cinter a b =>
    have ha : ((a : ℚ) + 1) ≠ 0 := by positivity
    have hb : ((b : ℚ) + 1) ≠ 0 := by positivity
    simp [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel, OMA.S_mo_38992.total]
    field_simp
    ring
  | Dinter a b =>
    simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel, OMA.S_mo_38992.total_append,
      OMA.S_mo_38992.total_fork]
    norm_num
  | Ecentre t =>
    clear hx
    revert t
    decide +kernel
  | Earm t arm pos => exact OMA.S_mo_38992.earm_all t arm pos hx
  | F pos =>
    clear hx
    revert pos
    decide +kernel
  | G pos =>
    clear hx
    revert pos
    decide +kernel
