import OMAStatements.S_arxiv_1811_04524
import Mathlib

open OMA.S_arxiv_1811_04524 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have hH : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have havg : ∀ v : V, φ (average ρ H v) = φ v := by
    intro v
    simp only [average, map_smul, map_sum, hφ, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, nsmul_eq_mul]
    field_simp
  have hdual : ∀ (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K] (v : V),
      (∀ g : K, ρ g.1 v = v) → dualAverage ρ K φ v = φ v := by
    intro K _ v hv
    have hK : (Fintype.card K : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have h1 : ∀ g : K, φ (ρ (g.1⁻¹) v) = φ v := by
      intro g
      have := hv g⁻¹
      rw [show ((g⁻¹ : K) : Equiv.Perm (Fin d)) = (g.1)⁻¹ from rfl] at this
      rw [this]
    simp only [dualAverage, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have ha : ((da : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero da
  have hb : ((db : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero db
  constructor
  · intro _ v hv
    rw [hdual Hup v hv, map_smul, havg, smul_eq_mul]
    field_simp
  · intro _ v hv
    rw [hdual Hdown v hv, map_smul, havg, smul_eq_mul]
    field_simp
