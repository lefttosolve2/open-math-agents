import OMAStatements.S_arxiv_2609_31910
import Mathlib

namespace OMA.P_arxiv_2609_31910

open Polynomial

lemma vEvalAux {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X]) (hc : ∀ i, v (G.coeff i) ≤ 1)
    (hl : v G.leadingCoeff = 1) : v (G.eval f) = v f ^ G.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlead : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow]
    rw [Polynomial.leadingCoeff] at hl
    rw [hl, one_mul]
  rw [Valuation.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  have hpos : v f ^ G.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  refine Valuation.map_sum_lt v hpos fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := by gcongr; exact hc i
    _ = v f ^ i := one_mul _
    _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi

end OMA.P_arxiv_2609_31910

open Polynomial OMA.P_arxiv_2609_31910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hv0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  constructor
  · intro G H hG hH hGl hHl
    rw [map_div₀, vEvalAux v f hf G hG hGl, vEvalAux v f hf H hH hHl, zpow_sub₀ hv0,
      zpow_natCast, zpow_natCast]
  · intro k _ G hG hmem
    obtain ⟨c, hc⟩ : ∃ c : k, (c : F) = G.aeval f := ⟨⟨_, hmem⟩, rfl⟩
    set G' : F[X] := G.map (algebraMap k F) with hG'
    have hdeg : G'.natDegree = G.natDegree := natDegree_map _
    have hcoeff : ∀ i, v (G'.coeff i) ≤ 1 := by
      intro i
      rw [hG', coeff_map]
      by_cases h0 : G.coeff i = 0
      · rw [h0, map_zero, map_zero]; exact zero_le'
      · rw [Valuation.IsTrivialOn.eq_one _ h0]
    have hlead : v G'.leadingCoeff = 1 := by
      rw [hG', leadingCoeff_map]
      apply Valuation.IsTrivialOn.eq_one
      intro h
      rw [leadingCoeff_eq_zero] at h
      rw [h, natDegree_zero] at hG
      exact lt_irrefl 0 hG
    have hval := vEvalAux v f hf G' hcoeff hlead
    rw [hdeg] at hval
    have haev : G.aeval f = G'.eval f := by rw [hG', eval_map_algebraMap]
    rw [← haev, ← hc] at hval
    have hgt : 1 < v f ^ G.natDegree := one_lt_pow₀ hf (by omega)
    have hle : v (c : F) ≤ 1 := by
      by_cases h0 : c = 0
      · rw [h0]; simp
      · have := Valuation.IsTrivialOn.eq_one (v := v) c h0
        exact le_of_eq this
    rw [hval] at hle
    exact absurd hle (not_le.2 hgt)
