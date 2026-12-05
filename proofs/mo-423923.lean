import OMAStatements.S_mo_423923
import Mathlib

open OMA.S_mo_423923

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  have hbd0 : BD (fun _ => (0:ℝ)) := fun n => ⟨0, fun p => by
    rcases n with _ | n
    · simp
    · simp⟩
  have hbd1 : BD (fun _ => (1:ℝ)) := fun n => ⟨1, fun p => by
    rcases n with _ | n
    · simp
    · simp [iteratedFDeriv_const_of_ne]⟩
  have hu1 : ∀ t y : ℝ, dx (fun q : ℝ × ℝ => (1:ℝ) ^ 2 * q.2) t y = 1 := by
    intro t y; simp [dx]
  have hv1 : ∀ t y : ℝ, dx (fun q : ℝ × ℝ => q.2 ^ 2 + q.1) t y = 2 * y := by
    intro t y; simp [dx]
  have key := h (fun _ => 0) (fun _ => 1) (fun p => p.2) (fun p => p.2 ^ 2 + p.1)
    (fun x => x) (fun x => x ^ 2) contDiff_const contDiff_const hbd0 hbd1
    ⟨1, one_pos, fun _ => le_rfl⟩ contDiff_snd
    ((contDiff_snd.pow 2).add contDiff_fst) (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl)
    (by
      intro t x _ _
      simp only [hu1]
      simp [dt, dx])
    (by
      intro t x _
      simp only [hv1]
      simp [dt, dx])
    1 1 one_pos one_pos
  simp only [hu1, hv1] at key
  simp [dt, dx] at key
  have e : (fun y : ℝ => (y ^ 2 + 1) / 2 - y * (2 * y) / 2) = fun y => 1 / 2 - y ^ 2 / 2 := by
    funext y; ring
  rw [e] at key
  simp at key
