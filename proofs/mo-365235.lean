import OMAStatements.S_mo_365235
import Mathlib

/-- Twisted invariance of coefficients is preserved by Cauchy products. -/
theorem OMA.core365235 {k : Type*} {ι : Type*} [Field k] [DecidableEq ι]
    (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (F G : (ι →₀ ℕ) → k)
    (hF : ∀ a, c (Multiplicative.ofAdd a) * F a = c (Multiplicative.ofAdd (e a)) * F (e a))
    (hG : ∀ a, c (Multiplicative.ofAdd a) * G a = c (Multiplicative.ofAdd (e a)) * G (e a)) (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal a, F x.1 * G x.2
      = c (Multiplicative.ofAdd (e a)) * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (e a), F x.1 * G x.2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun x => (e x.1, e x.2)) (fun x => (e.symm x.1, e.symm x.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    show e x.1 + e x.2 = e a
    rw [← map_add, hx]
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    show e.symm x.1 + e.symm x.2 = a
    rw [← map_add, hx, AddEquiv.symm_apply_apply]
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : c (Multiplicative.ofAdd a) = c (Multiplicative.ofAdd x.1) * c (Multiplicative.ofAdd x.2) := by
      rw [← hx, ofAdd_add, map_mul]
    have h2 : c (Multiplicative.ofAdd (e a)) = c (Multiplicative.ofAdd (e x.1)) * c (Multiplicative.ofAdd (e x.2)) := by
      rw [← hx, map_add, ofAdd_add, map_mul]
    show c (Multiplicative.ofAdd a) * (F x.1 * G x.2) = c (Multiplicative.ofAdd (e a)) * (F (e x.1) * G (e x.2))
    rw [h1, h2]
    linear_combination (c (Multiplicative.ofAdd x.2) * G x.2) * hF x.1
      + (c (Multiplicative.ofAdd (e x.1)) * F (e x.1)) * hG x.2

theorem OMA.const365235 {k : Type*} {ι : Type*} [Field k]
    (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (r : k) (a : ι →₀ ℕ)
    [Decidable (a = 0)] [Decidable (e a = 0)] :
    c (Multiplicative.ofAdd a) * (if a = 0 then r else 0) = c (Multiplicative.ofAdd (e a)) * (if e a = 0 then r else 0) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hea : e a ≠ 0 := fun h => ha ((AddEquiv.map_eq_zero_iff e).1 h)
    rw [if_neg ha, if_neg hea, mul_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k _ ι c E
  classical
  constructor
  · have halg : ∀ r : k, ∀ e ∈ E, ∀ a : ι →₀ ℕ,
        c (Multiplicative.ofAdd a) * MvPolynomial.coeff a (algebraMap k (MvPolynomial ι k) r)
          = c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) (algebraMap k (MvPolynomial ι k) r) := by
      intro r e _ a
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      have h := OMA.const365235 c e r a
      simpa [eq_comm] using h
    refine ⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ,
                c (Multiplicative.ofAdd a) * MvPolynomial.coeff a f
                  = c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) f}
              mul_mem' := ?_
              one_mem' := ?_
              add_mem' := ?_
              zero_mem' := ?_
              algebraMap_mem' := halg }, fun f => Iff.rfl⟩
    · intro f g hf hg e he a
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      exact OMA.core365235 c e _ _ (hf e he) (hg e he) a
    · have h := halg 1
      rwa [map_one] at h
    · intro f g hf hg e he a
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_add, mul_add, hf e he a, hg e he a]
    · intro e _ a
      simp
  · have halg : ∀ r : k, ∀ e ∈ E, ∀ a : ι →₀ ℕ,
        c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a (algebraMap k (MvPowerSeries ι k) r)
          = c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) (algebraMap k (MvPowerSeries ι k) r) := by
      intro r e _ a
      rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
      exact OMA.const365235 c e r a
    refine ⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ,
                c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a f
                  = c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) f}
              mul_mem' := ?_
              one_mem' := ?_
              add_mem' := ?_
              zero_mem' := ?_
              algebraMap_mem' := halg }, fun f => Iff.rfl⟩
    · intro f g hf hg e he a
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      exact OMA.core365235 c e _ _ (hf e he) (hg e he) a
    · have h := halg 1
      rwa [map_one] at h
    · intro f g hf hg e he a
      rw [map_add, map_add, mul_add, mul_add, hf e he a, hg e he a]
    · intro e _ a
      simp
