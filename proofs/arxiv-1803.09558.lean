import OMAStatements.S_arxiv_1803_09558
import Mathlib.RingTheory.PowerSeries.Derivative

open PowerSeries in
lemma OMA.ps_pow_coeff {k : Type*} [Field k] (p : ℕ) [CharP k p] (P : PowerSeries k) (n : ℕ)
    (hn : ¬ p ∣ n) : PowerSeries.coeff n (P ^ p) = 0 := by
  have hd : PowerSeries.derivative k (P ^ p) = 0 := by
    rw [Derivation.leibniz_pow]
    rw [nsmul_eq_mul]
    have : ((p : ℕ) : k⟦X⟧) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := k)), CharP.cast_eq_zero, map_zero]
    rw [this, zero_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (dvd_zero p) hn
    · exact ⟨m, rfl⟩
  have h := congrArg (PowerSeries.coeff m) hd
  rw [coeff_derivative, map_zero] at h
  have hne : ((m : k) + 1) ≠ 0 := by
    have : ((m + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]; exact hn
    exact_mod_cast this
  exact (mul_eq_zero.mp h).resolve_right hne

lemma OMA.laurent_pow_coeff {k : Type*} [Field k] (p : ℕ) [CharP k p] (g : LaurentSeries k) (i : ℤ)
    (hi : ¬ (p : ℤ) ∣ i) : (g ^ p).coeff i = 0 := by
  have hg : g = HahnSeries.single g.order 1 * HahnSeries.ofPowerSeries ℤ k g.powerSeriesPart := by
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart g]
  rw [hg, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow, HahnSeries.coeff_single_mul, one_mul]
  set n := i - p • g.order with hn
  rcases lt_or_ge n 0 with h | h
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [hm, HahnSeries.ofPowerSeries_apply_coeff]
    apply OMA.ps_pow_coeff
    intro hd
    apply hi
    have : i = n + p • g.order := by omega
    rw [this, hm, nsmul_eq_mul]
    exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := ⟨by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    apply hf
    ext i
    by_cases hi : (p : ℤ) ∣ i
    · simpa using hsupport i hi
    · rw [← hb, OMA.laurent_pow_coeff p b i hi]; simp⟩
  exact (AdjoinRoot.instField).toIsField
