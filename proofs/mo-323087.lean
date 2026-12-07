import OMAStatements.S_mo_323087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323087.main := by
  intro σ _ I hI p hp
  have h : p ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := hp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at h
  exact h
