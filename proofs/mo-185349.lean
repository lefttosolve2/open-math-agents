import OMAStatements.S_mo_185349
import Mathlib

/-!
Voloch's counterexample: at `(x, y, z) = (k, 1, k)` the form equals `1` while the height is `k`,
so `c * g k ≤ 1` for every `k ≥ 1`, contradicting `g → ∞`. Joint work of MELBKIMT and Claude.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, h⟩
  have hbound : ∀ k : ℕ, 1 ≤ k → c * g k ≤ 1 := by
    intro k hk
    have e : ((k : ℤ) ^ 4 + 1 ^ 4 - (k : ℤ) ^ 4 : ℤ) = 1 := by ring
    have h0 := h (k : ℤ) 1 (k : ℤ) (by rw [e]; norm_num)
    have hH : OMA.S_mo_185349.H (k : ℤ) 1 (k : ℤ) = k := by
      simp only [OMA.S_mo_185349.H, Int.natAbs_cast, Int.natAbs_one]
      omega
    rw [hH, e] at h0
    simpa using h0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg.eventually_gt_atTop (1 / c))
  have h1 := hN (max N 1) (le_max_left _ _)
  have h2 := hbound (max N 1) (le_max_right _ _)
  rw [div_lt_iff₀ hc] at h1
  linarith
