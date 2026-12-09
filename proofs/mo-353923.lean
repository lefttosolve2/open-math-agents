import OMAStatements.S_mo_353923
import Mathlib

-- Problem: mo-353923
-- Upstream: https://mathoverflow.net/questions/353923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux353923

open OMA.S_mo_353923

theorem finprod_shift {M : Type*} [CommMonoid M] (g : ℕ → M) (h0 : g 0 = 1) :
    ∏ᶠ j, g j = ∏ᶠ j, g (j + 1) := by
  have h := finprod_mem_range (f := g) Nat.succ_injective
  rw [← finprod_mem_univ g]
  refine Eq.trans ?_ h
  apply finprod_mem_inter_mulSupport_eq
  ext i
  cases i with
  | zero => simp [h0]
  | succ n => simp

theorem coeff_zero (p : ℕ) [Fact p.Prime] : artinHasseCoeff p 0 = 1 := by
  have hc : PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
    have hp : (p : ℕ) ^ 0 ≠ 0 := by simp
    simp [artinHasseLog]
  have hs : PowerSeries.HasSubst (artinHasseLog p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hc
  have h1 : PowerSeries.coeff 0 ((PowerSeries.exp ℚ).subst (artinHasseLog p)) = 1 := by
    rw [PowerSeries.coeff_subst' hs, finsum_eq_single _ 0]
    · simp
    · intro n hn
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hc, zero_pow hn, smul_zero]
  simp [artinHasseCoeff, h1]

theorem value_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    artinHasseValue p (0 : R) = 1 := by
  unfold artinHasseValue
  rw [finsum_eq_single _ 0]
  · simp [coeff_zero]
  · intro n hn
    simp [hn]

end OMA.Aux353923

theorem OMA.solution : type_of% @OMA.S_mo_353923.main := by
  intro p _ R _ _ x y _ _
  unfold OMA.S_mo_353923.cartierPairing
  have key : x * WittVector.verschiebung y
      = WittVector.verschiebung (WittVector.frobenius x * y) := by
    rw [mul_comm, mul_comm (WittVector.frobenius x), WittVector.verschiebung_mul_frobenius]
  rw [key]
  symm
  rw [OMA.Aux353923.finprod_shift _ (by
    rw [WittVector.verschiebung_coeff_zero]; exact OMA.Aux353923.value_zero p)]
  simp only [WittVector.verschiebung_coeff_succ]
