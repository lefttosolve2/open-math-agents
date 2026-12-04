import OMAStatements.S_arxiv_2609_31910
import Mathlib

open Polynomial

theorem val_eval {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X])
    (hc : ∀ i, v (G.coeff i) ≤ 1) (hl : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have htop : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow]
    have : G.coeff G.natDegree = G.leadingCoeff := rfl
    rw [this, hl, one_mul]
  have hpos : (0 : Γ) < v f := lt_trans zero_lt_one hf
  have hlow : v (∑ i ∈ Finset.range G.natDegree, G.coeff i * f ^ i) < v f ^ G.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hpos.ne')
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le'
      _ = v f ^ i := one_mul _
      _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi
  rw [← htop] at hlow
  rw [Valuation.map_add_eq_of_lt_right _ hlow, htop]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hpos : (0 : Γ) < v f := lt_trans zero_lt_one hf
  refine ⟨?_, ?_⟩
  · intro G H hG hH hGl hHl
    rw [map_div₀, val_eval v f hf G hG hGl, val_eval v f hf H hH hHl]
    have hne : v f ≠ 0 := hpos.ne'
    rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  · intro k _ G hdeg hmem
    set φ := algebraMap k F with hφ
    have hinj : Function.Injective φ := (algebraMap k F).injective
    have hcoeff : ∀ i, v ((G.map φ).coeff i) ≤ 1 := by
      intro i
      rw [coeff_map]
      by_cases h : G.coeff i = 0
      · rw [h, map_zero, map_zero]; exact zero_le'
      · rw [Valuation.IsTrivialOn.eq_one _ h]
    have hlead : v (G.map φ).leadingCoeff = 1 := by
      rw [leadingCoeff_map_of_injective hinj]
      exact Valuation.IsTrivialOn.eq_one _ (leadingCoeff_ne_zero.mpr
        (by rintro rfl; simp at hdeg))
    have hv := val_eval v f hf (G.map φ) hcoeff hlead
    rw [natDegree_map_eq_of_injective hinj] at hv
    have heval : G.aeval f = (G.map φ).eval f := by
      rw [aeval_def, eval₂_eq_eval_map]
    have hgt : 1 < v (G.aeval f) := by
      rw [heval, hv]
      exact one_lt_pow₀ hf hdeg.ne'
    have hle : v (G.aeval f) ≤ 1 := by
      have : G.aeval f = φ ⟨G.aeval f, hmem⟩ := rfl
      rw [this]
      by_cases h : (⟨G.aeval f, hmem⟩ : k) = 0
      · rw [h, map_zero, map_zero]; exact zero_le'
      · rw [Valuation.IsTrivialOn.eq_one _ h]
    exact absurd hgt (not_lt.mpr hle)
