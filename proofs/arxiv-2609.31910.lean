import OMAStatements.S_arxiv_2609_31910
import Mathlib

theorem OMA.key_aux {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : Polynomial F)
    (hG : ∀ i, v (G.coeff i) ≤ 1) (hlead : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have htop : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hlead, one_mul]
  have hlow : v (∑ i ∈ Finset.range G.natDegree, G.coeff i * f ^ i) < v f ^ G.natDegree := by
    apply Valuation.map_sum_lt v (pow_ne_zero _ hf0)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul' (hG i) le_rfl
      _ = v f ^ i := one_mul _
      _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi
  rw [Valuation.map_add_eq_of_lt_right v (by rw [htop]; exact hlow), htop]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  refine ⟨?_, ?_⟩
  · intro G H hG hH hGl hHl
    rw [map_div₀, OMA.key_aux v f hf G hG hGl, OMA.key_aux v f hf H hH hHl,
      zpow_sub₀ hf0, zpow_natCast, zpow_natCast]
  · intro k _ G hG hmem
    have heval : Polynomial.aeval f G = (G.map (algebraMap k F)).eval f := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hdeg : (G.map (algebraMap k F)).natDegree = G.natDegree := Polynomial.natDegree_map _
    have hcoeff : ∀ i, v ((G.map (algebraMap k F)).coeff i) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_map]
      exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v _
    have hlead : v (G.map (algebraMap k F)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map]
      apply Valuation.IsTrivialOn.eq_one
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h
      rw [h] at hG
      simp at hG
    have hkey := OMA.key_aux v f hf (G.map (algebraMap k F)) hcoeff hlead
    rw [hdeg] at hkey
    have hgt : 1 < v (Polynomial.aeval f G) := by
      rw [heval, hkey]
      exact one_lt_pow₀ hf (Nat.pos_iff_ne_zero.mp hG)
    have hle : v (Polynomial.aeval f G) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := k) v ⟨_, hmem⟩
    exact absurd hgt (not_lt.mpr hle)
