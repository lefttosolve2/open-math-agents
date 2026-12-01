import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1: each listed class mod 16384 descends; the iterates are linear in n / 16384.

theorem OMA.E1135o6H1x286339.c2075 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 2075) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 2075 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 2075) = 16384 * q + 2075 := rfl
  have e1 : T^[1] (16384 * q + 2075) = 24576 * q + 3113 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 2075) = 36864 * q + 4670 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 2075) = 18432 * q + 2335 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 2075) = 27648 * q + 3503 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 2075) = 41472 * q + 5255 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 2075) = 62208 * q + 7883 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 2075) = 93312 * q + 11825 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 2075) = 139968 * q + 17738 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 2075) = 69984 * q + 8869 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 2075) = 104976 * q + 13304 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 2075) = 52488 * q + 6652 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 2075) = 26244 * q + 3326 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 2075) = 13122 * q + 1663 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H1x286339.c10267 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 10267) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 10267 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 10267) = 16384 * q + 10267 := rfl
  have e1 : T^[1] (16384 * q + 10267) = 24576 * q + 15401 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 10267) = 36864 * q + 23102 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 10267) = 18432 * q + 11551 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 10267) = 27648 * q + 17327 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 10267) = 41472 * q + 25991 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 10267) = 62208 * q + 38987 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 10267) = 93312 * q + 58481 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 10267) = 139968 * q + 87722 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 10267) = 69984 * q + 43861 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 10267) = 104976 * q + 65792 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 10267) = 52488 * q + 32896 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 10267) = 26244 * q + 16448 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 10267) = 13122 * q + 8224 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hn hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr
  · exact OMA.E1135o6H1x286339.c2075 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H1x286339.c10267 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
