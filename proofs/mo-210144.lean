import OMAStatements.S_mo_210144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  ext q
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    rw [hlcm] at hd
    have hbound : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> simp_all [Finset.mem_insert, Finset.mem_singleton] <;> norm_num at hq
  · intro h
    change q ∈ ({2, 3, 5, 7, 13} : Finset ℕ) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num [hlcm], by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num [hlcm], by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num [hlcm], by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num [hlcm], by norm_num⟩
    · exact ⟨by norm_num, 12, by norm_num [hlcm], by norm_num⟩
