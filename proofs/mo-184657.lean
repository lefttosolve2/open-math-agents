import OMAStatements.S_mo_184657
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_184657

open Filter Topology LaurentPolynomial
open scoped NNReal

private theorem gauss_T {p : ℕ} [Fact p.Prime] (ρ : ℝ≥0) (i : ℤ) :
    gauss ρ (T i : LaurentPolynomial ℤ_[p]) = ((ρ ^ i : ℝ≥0) : ℝ) := by
  unfold gauss
  have hs : (Finsupp.single i (1 : ℤ_[p])).support = {i} :=
    Finsupp.support_single i one_ne_zero
  rw [T, AddMonoidAlgebra.coeff_single, hs, Finset.sup_singleton]
  simp

private theorem gauss_power {p : ℕ} [Fact p.Prime] (ρ : ℝ≥0) (n : ℕ) :
    gauss ρ ((T 1 : LaurentPolynomial ℤ_[p]) ^ n) = (ρ : ℝ) ^ n := by
  rw [T_pow, mul_one, gauss_T, zpow_natCast]
  norm_cast

end OMA.S_mo_184657

open Filter Topology LaurentPolynomial OMA.S_mo_184657

theorem OMA.solution : type_of% @OMA.S_mo_184657.main := by
  intro p _
  have hvan : vanishingPowers (T 1 : LaurentPolynomial ℤ_[p]) := by
    refine ⟨0, zero_lt_one, fun ρ _ hρ => ?_⟩
    simp_rw [gauss_power]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ρ.coe_nonneg hρ
  have hunit : (T (1 : ℤ) * T (-1) : LaurentPolynomial ℤ_[p]) = 1 := by
    rw [← T_add]
    norm_num [T_zero]
  have hnot : ¬ vanishingPowers (1 : LaurentPolynomial ℤ_[p]) := by
    rintro ⟨r, hr, h⟩
    obtain ⟨ρ, hrρ, hρ⟩ := exists_between hr
    have h1 : gauss ρ (1 : LaurentPolynomial ℤ_[p]) = 1 := by
      rw [← T_zero, gauss_T]
      norm_num
    have hz : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_pow, h1] using h ρ hrρ hρ
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  refine ⟨hvan, hunit, hnot, ?_, ?_⟩
  · rintro ⟨I, hI⟩
    have ht : (T 1 : LaurentPolynomial ℤ_[p]) ∈ I := (hI _).mpr hvan
    have hh := I.mul_mem_left (T (-1)) ht
    rw [mul_comm, hunit] at hh
    exact hnot ((hI _).mp hh)
  · intro n
    rw [gauss_power]
    simp
