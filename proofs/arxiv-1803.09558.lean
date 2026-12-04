import OMAStatements.S_arxiv_1803_09558
import Mathlib.RingTheory.MvPowerSeries.Expand

namespace OMA.X_arxiv_1803_09558

private theorem pow_coeff_zero {k : Type*} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (g : LaurentSeries k) (i : ℤ) (hi : ¬ (p : ℤ) ∣ i) : (g ^ p).coeff i = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart g]
  rw [mul_pow, HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul,
    ← PowerSeries.coe_pow, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · let j := i - p • g.order
    have hj : ¬ p ∣ j.natAbs := by
      intro hd
      have hdiv : (p : ℤ) ∣ j := by
        rw [← Int.natAbs_of_nonneg (show 0 ≤ j from le_of_not_gt h)]
        exact_mod_cast hd
      have hs : (p : ℤ) ∣ p • g.order := ⟨g.order, by simp [nsmul_eq_mul]⟩
      exact hi (by simpa [j] using dvd_add hdiv hs)
    change MvPowerSeries.coeff (Finsupp.single () j.natAbs) (g.powerSeriesPart ^ p) = 0
    rw [← MvPowerSeries.map_frobenius_expand p hp.ne_zero, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ (i := ()) (by simpa using hj),
      map_zero]

end OMA.X_arxiv_1803_09558

open OMA.X_arxiv_1803_09558 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hs
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro g hg
    apply hf
    apply HahnSeries.coeff_injective
    funext i
    rw [HahnSeries.coeff_zero]
    by_cases hi : (p : ℤ) ∣ i
    · exact hs i hi
    · rw [← hg]
      exact pow_coeff_zero hp g i hi
  letI : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := ⟨hirr⟩
  exact Field.toIsField _
