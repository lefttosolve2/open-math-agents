import OMAStatements.S_mo_458150
import Mathlib

theorem OMA.adic_eq_imp_pow_le_aux {R : Type*} [CommRing R] (I J : Ideal R)
    (h : I.adicTopology = J.adicTopology) : ∃ n : ℕ, J ^ n ≤ I := by
  have hI : (I : Set R) ∈ @nhds R I.adicTopology 0 := by
    have := (Ideal.hasBasis_nhds_zero_adic I).mem_of_mem (i := 1) trivial
    simpa using this
  rw [h] at hI
  obtain ⟨n, -, hn⟩ := (Ideal.hasBasis_nhds_zero_adic J).mem_iff.mp hI
  exact ⟨n, hn⟩

theorem OMA.Xpow_not_mem_aux (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ n ∉
      Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])} := by
  intro hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have hc := congrArg (PowerSeries.coeff n) ha
  rw [PowerSeries.coeff_X_pow_self, ← map_natCast (PowerSeries.C (R := ℤ_[p])),
    PowerSeries.coeff_mul_C] at hc
  have hu : IsUnit ((p : ℕ) : ℤ_[p]) := isUnit_iff_exists_inv.mpr ⟨PowerSeries.coeff n a, by rw [mul_comm]; exact hc⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_p] at hu
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  linarith

theorem OMA.ppow_not_mem_aux (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((p : ℕ) : PowerSeries ℤ_[p]) ^ n ∉
      Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} := by
  intro hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) ha
  simp only [map_mul, PowerSeries.constantCoeff_X, mul_zero, map_pow, map_natCast] at hc
  have hp : ((p : ℕ) : ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero n hp hc.symm

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := OMA.adic_eq_imp_pow_le_aux _ _ h
    exact OMA.Xpow_not_mem_aux p n (hn (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n))
  · intro h
    obtain ⟨n, hn⟩ := OMA.adic_eq_imp_pow_le_aux _ _ h
    apply OMA.Xpow_not_mem_aux p n
    apply hn
    apply Ideal.pow_mem_pow
    exact Ideal.subset_span (by simp)
  · intro h
    obtain ⟨n, hn⟩ := OMA.adic_eq_imp_pow_le_aux _ _ h
    apply OMA.ppow_not_mem_aux p n
    apply hn
    apply Ideal.pow_mem_pow
    exact Ideal.subset_span (by simp)
