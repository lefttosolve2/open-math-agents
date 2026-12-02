import OMAStatements.S_mo_185349
import Mathlib

namespace OMA.S_mo_185349

private theorem w_disproof :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop ∧
      ∀ x y z : ℤ, x ^ 4 + y ^ 4 - z ^ 4 ≠ 0 →
        c * g (H x y z) ≤ |((x ^ 4 + y ^ 4 - z ^ 4 : ℤ) : ℝ)|) := by
  rintro ⟨c, hc, g, htend, hbound⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / c + 1 ≤ g n :=
    Filter.tendsto_atTop.mp htend (1 / c + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hgn : 1 / c + 1 ≤ g n := hN n (le_max_left N 1)
  have hH : H (n : ℤ) 1 (n : ℤ) = n := by
    unfold H
    simp [Int.natAbs_natCast, hn1]
  have hbd := hbound (n : ℤ) 1 (n : ℤ) (by norm_num)
  rw [hH] at hbd
  have hval : |(((n : ℤ) ^ 4 + 1 ^ 4 - (n : ℤ) ^ 4 : ℤ) : ℝ)| = 1 := by
    norm_num
  rw [hval] at hbd
  have hmul : c * (1 / c + 1) ≤ c * g n := mul_le_mul_of_nonneg_left hgn hc.le
  have hsimp : c * (1 / c + 1) = 1 + c := by field_simp [hc.ne']
  linarith

end OMA.S_mo_185349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := OMA.S_mo_185349.w_disproof
