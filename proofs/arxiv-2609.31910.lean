import OMAStatements.S_arxiv_2609_31910
import Mathlib

namespace OMA.P_arxiv_2609_31910

open Polynomial

theorem val_eval {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X])
    (hc : ∀ i, v (G.coeff i) ≤ 1) (hl : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  have key : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow, ← Polynomial.leadingCoeff, hl, one_mul]
  rw [eval_eq_sum_range, ← key]
  apply Valuation.map_sum_eq_of_lt _ (by simp)
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_add_one_iff, Finset.mem_singleton,
    ← lt_iff_le_and_ne] at hi
  rw [key, map_mul, map_pow]
  exact (mul_le_of_le_one_left zero_le (hc i)).trans_lt (pow_lt_pow_right₀ hf hi)

end OMA.P_arxiv_2609_31910

open Polynomial OMA.P_arxiv_2609_31910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  constructor
  · intro G H hG hH hGl hHl
    rw [map_div₀, val_eval v f hf G hG hGl, val_eval v f hf H hH hHl, zpow_sub₀ hf0,
      zpow_natCast, zpow_natCast]
  · intro k _ G hG hmem
    let c : k := ⟨G.aeval f, hmem⟩
    let p := G - C c
    have hd : p.natDegree = G.natDegree := natDegree_sub_C
    have hp : p ≠ 0 := by
      intro h
      simp [h] at hd
      omega
    have he : p.aeval f = 0 := by
      rw [show p = G - C c from rfl, map_sub, aeval_C]
      exact sub_self _
    have hv := Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      (v := v) f hf hp
    rw [he, map_zero] at hv
    exact pow_ne_zero _ hf0 hv.symm
