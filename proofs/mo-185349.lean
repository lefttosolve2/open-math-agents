import OMAStatements.S_mo_185349
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

-- Problem: effective Mordell for x^4 + y^4 - z^4 (MathOverflow 185349)
-- Upstream: statements/mo-185349.lean (declaration OMA.S_mo_185349.main)
-- At (n, 1, n) the form equals 1 while the height n tends to infinity.

open OMA.S_mo_185349 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, hb⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg.eventually_gt_atTop (2 / c))
  have hF : ((N + 1 : ℕ) : ℤ) ^ 4 + 1 ^ 4 - ((N + 1 : ℕ) : ℤ) ^ 4 = 1 := by ring
  have h1 := hb ((N + 1 : ℕ) : ℤ) 1 ((N + 1 : ℕ) : ℤ) (by rw [hF]; norm_num)
  rw [hF] at h1
  have hH : H ((N + 1 : ℕ) : ℤ) 1 ((N + 1 : ℕ) : ℤ) = N + 1 := by
    simp only [H, Int.natAbs_natCast, Int.natAbs_one]
    omega
  rw [hH] at h1
  have h2 := hN (N + 1) (by omega)
  have h3 : c * (2 / c) = 2 := by field_simp
  have h4 : c * (2 / c) < c * g (N + 1) := mul_lt_mul_of_pos_left h2 hc
  norm_num at h1
  linarith
