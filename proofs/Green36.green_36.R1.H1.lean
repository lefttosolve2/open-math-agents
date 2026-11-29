import OMAReductions.R_Green36_green_36_R1
open Filter
open scoped Pointwise Classical

theorem OMA.solution : OMA.R_Green36_green_36_R1.H1 := by
  intro hcore ε hε
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 1 ≤ d ∧ (1 : ℝ) / d < ε := by
    obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
    refine ⟨d + 1, by omega, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 (lt_trans hd (by norm_cast; omega : (d : ℝ) < (d + 1 : ℕ)))
    linarith [mul_comm ε ((d + 1 : ℕ) : ℝ)]
  obtain ⟨hd1, hdε⟩ := hd
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hN, hn1, H, _, _, A, B, hcard, hprod, hprop⟩ := hcore d N hd1
  haveI : Fintype H := Fintype.ofFinite H
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlo : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - (1 : ℝ) / d) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hhi : (n : ℝ) ^ (2 + (1 : ℝ) / d) ≤ (n : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  refine ⟨n, hN, H, inferInstance, inferInstance, A, B, ?_, hcard.trans hhi, fun i => hlo.trans (hprod i), hprop⟩
  have i0 : Fin n := ⟨0, by omega⟩
  have hsum : ((A i0 + B i0).card : ℝ) = ((A i0).card : ℝ) * ((B i0).card : ℝ) := by
    exact_mod_cast hprop.1 i0
  have hle : ((A i0 + B i0).card : ℝ) ≤ (Nat.card H : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Finset.card_le_univ _
  calc (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - (1 : ℝ) / d) := hlo
    _ ≤ ((A i0).card : ℝ) * ((B i0).card : ℝ) := hprod i0
    _ = ((A i0 + B i0).card : ℝ) := hsum.symm
    _ ≤ (Nat.card H : ℝ) := hle
