import OMAStatements.S_mo_185349
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.P_mo_185349

open OMA.S_mo_185349 Filter

theorem disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, hbound⟩
  have hev : ∀ᶠ n : ℕ in atTop, 1 / c < g n :=
    hg.eventually (Filter.eventually_gt_atTop (1 / c))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hgt : 1 / c < g n := hN n hnN
  have hF : ((n : ℤ) ^ 4 + 1 ^ 4 - (n : ℤ) ^ 4) = 1 := by ring
  have hne : ((n : ℤ) ^ 4 + 1 ^ 4 - (n : ℤ) ^ 4) ≠ 0 := by rw [hF]; norm_num
  have hH : H (n : ℤ) 1 (n : ℤ) = n := by
    unfold H
    have h1 : (n : ℤ).natAbs = n := Int.natAbs_natCast n
    have h2 : (1 : ℤ).natAbs = 1 := rfl
    rw [h1, h2]
    omega
  have hb := hbound (n : ℤ) 1 (n : ℤ) hne
  rw [hH, hF] at hb
  simp only [Int.cast_one, abs_one] at hb
  have hcg : 1 < c * g n := by
    have := mul_lt_mul_of_pos_left hgt hc
    rwa [mul_one_div_cancel hc.ne'] at this
  linarith

end OMA.P_mo_185349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) :=
  OMA.P_mo_185349.disproof
