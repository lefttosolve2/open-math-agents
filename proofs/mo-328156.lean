-- Upstream: statements/mo-328156.lean (declaration OMA.S_mo_328156.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_328156
import Mathlib

open OMA.S_mo_328156

theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro K _ f ⟨h0, hx⟩
    exact ⟨h0, Or.inr (Or.inr hx)⟩
  · intro K _ _
    simp [jet1IsRegular, jet1IsEtale, eisensteinJet, branchJet]
  · intro A _ _ f hf _ g
    refine ⟨(g %ₘ f, g /ₘ f),
      ⟨(Polynomial.modByMonic_add_div g f).symm, Polynomial.degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨h1, h2⟩
    obtain ⟨hq, hr⟩ := Polynomial.div_modByMonic_unique q r hf ⟨h1.symm, h2⟩
    exact Prod.ext hr.symm hq.symm
  · intro R _ n hn p nInv pInv hn' hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Polynomial.C (pInv * nInv) * Polynomial.X, -Polynomial.C pInv, ?_⟩
    have h1 : (Polynomial.C nInv : Polynomial R) * Polynomial.C ((m + 1 : ℕ) : R) = 1 := by
      rw [← Polynomial.C_mul, hn', Polynomial.C_1]
    have h2 : (Polynomial.C pInv : Polynomial R) * Polynomial.C p = 1 := by
      rw [← Polynomial.C_mul, hp, Polynomial.C_1]
    simp only [eisensteinDerivPoly, eisensteinPoly, Nat.add_sub_cancel, Polynomial.C_mul]
    linear_combination (Polynomial.C pInv * Polynomial.X ^ (m + 1)) * h1 + h2
  · intro K _ n hn
    refine ⟨fun x => Or.inl ?_, ?_, fun h x => ?_⟩
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · show (n : K) * 0 ^ (n - 1) = 0
      rw [zero_pow (by omega), mul_zero]
    · show (n : K) * x ^ (n - 1) = 0
      rw [h, zero_mul]
