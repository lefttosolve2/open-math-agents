import OMAStatements.S_mo_75127
import Mathlib

open OMA.S_mo_75127

theorem OMA.inv75127 : ∀ M : Mat, M ∈ Submonoid.closure elementary →
    (5 : ℤ) ∣ M 1 0 ∧ (M 0 0 % 5 = 1 ∨ M 0 0 % 5 = 4) := by
  intro M hM
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    simp only [elementary, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> simp <;> norm_num
  | one =>
    constructor <;> simp
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx0⟩ := hx
    obtain ⟨hy1, hy0⟩ := hy
    constructor
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (Dvd.dvd.mul_right hx1 _) (Dvd.dvd.mul_left hy1 _)
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨k, hk⟩ := hy1
      rw [hk]
      have h3 : (x 0 1 * (5 * k)) % 5 = 0 :=
        Int.emod_eq_zero_of_dvd (Dvd.intro (x 0 1 * k) (by ring))
      have key : (x 0 0 * y 0 0 + x 0 1 * (5 * k)) % 5 = ((x 0 0 % 5) * (y 0 0 % 5)) % 5 := by
        rw [Int.add_emod, h3, add_zero, Int.emod_emod_of_dvd _ (dvd_refl 5), Int.mul_emod]
      rw [key]
      rcases hx0 with h1 | h1 <;> rcases hy0 with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have hP : (!![2, -1; 5, -2] : Mat) ∈ Submonoid.closure elementary := by
    apply h !![2, -1; 5, -2] !![-2, 5; -1, 2]
    · rw [Matrix.det_fin_two]
      simp
    · rw [Matrix.det_fin_two]
      simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [smithForm, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 := (OMA.inv75127 _ hP).2
  simp at h2
