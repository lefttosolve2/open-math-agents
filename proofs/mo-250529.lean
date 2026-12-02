import OMAStatements.S_mo_250529
import Mathlib
open OMA.S_mo_250529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  have := h 4 2 2 (fun n => if n = 4 then 1 else 0) 0 (by norm_num) (by norm_num) (by norm_num)
  have h1 : natsIn 4 (2*4) = {4,5,6,7,8} := by
    ext n; simp only [natsIn, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(2*4:ℝ)⌋₊ = 8 := by norm_num [Nat.floor_eq_iff]
    rw [this]
    constructor
    · rintro ⟨h2, h3⟩
      have : (4:ℝ) ≤ n := h3
      have : 4 ≤ n := by exact_mod_cast this
      omega
    · intro h; refine ⟨by omega, ?_⟩
      have : 4 ≤ n := by omega
      exact_mod_cast this
  have h2 : primesIn 2 2 = {2} := by
    ext n; simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have : ⌊(2:ℝ)⌋₊ = 2 := by norm_num
    rw [this]
    constructor
    · rintro ⟨h2, h3, h4⟩
      have : (2:ℝ) ≤ n := h4
      have : 2 ≤ n := by exact_mod_cast this
      omega
    · rintro rfl; exact ⟨by omega, Nat.prime_two, by norm_num⟩
  have h3 : natsIn (4 / ((2:ℕ):ℝ)) (2*4 / ((2:ℕ):ℝ)) = {2,3,4} := by
    ext n; simp only [natsIn, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(2*4 / ((2:ℕ):ℝ))⌋₊ = 4 := by norm_num [Nat.floor_eq_iff]
    rw [this]
    constructor
    · rintro ⟨h2, h3⟩
      have h5 : (4:ℝ) / 2 ≤ n := by simpa using h3
      have : (2:ℝ) ≤ n := by linarith
      have : 2 ≤ n := by exact_mod_cast this
      omega
    · intro h; refine ⟨by omega, ?_⟩
      have : 2 ≤ n := by omega
      have : (2:ℝ) ≤ n := by exact_mod_cast this
      have h6 : (2:ℝ) ≤ n := by exact_mod_cast this
      norm_num
      first | omega | linarith
  rw [h1, h2] at this
  simp only [Finset.sum_singleton] at this
  rw [h3] at this
  simp [Finset.sum_insert, Finset.filter_singleton, Finset.prod_singleton] at this
  norm_num [Nat.coprime_comm] at this
