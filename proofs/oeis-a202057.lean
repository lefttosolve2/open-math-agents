import OMAStatements.S_oeis_a202057
import Mathlib

open OMA.S_oeis_a202057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro hmain
  have hns : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
    rintro ⟨t, ht⟩
    have ht_le : t ≤ 1 := by
      by_contra hle
      have h2 : 2 ≤ t := by omega
      have ht' : (t : ℤ) ^ 2 = 3 := by exact_mod_cast ht
      have h2' : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h2
      nlinarith [sq_nonneg ((t : ℤ) - 2)]
    interval_cases t <;> norm_num at ht
  have hm : mordellExtension 3 := by
    let y : QuadraticAlgebra ℚ (3 : ℚ) 0 := ⟨0, 1⟩
    have hy : y ^ 2 = (3 : QuadraticAlgebra ℚ (3 : ℚ) 0) := by
      ext <;> simp [y, pow_two] <;> norm_num <;> rfl
    refine ⟨-3, by norm_num, 0, y, ?_, ?_⟩
    · simp [hy]
    · right
      simp [y]
  have hnot : ¬ listed 3 := by
    intro hl
    unfold listed at hl
    rcases hl with ⟨_, hforall⟩
    have hmod := hforall 3 (by norm_num) (by norm_num)
    norm_num at hmod
  exact hnot ((hmain 3 (by norm_num) hns).mp hm)
