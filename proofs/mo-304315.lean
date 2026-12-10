import OMAStatements.S_mo_304315

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  intro k σ _ q₁ q₂ h₁ h₂ hP a b u v hu hv hu0 hv0 heq
  classical
  have key : ∀ f ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)),
      ∀ d : σ →₀ ℕ, Finsupp.weight (1 : σ → ℕ) d < 2 → coeff d f = 0 := by
    intro f hf d hd
    obtain ⟨r₁, r₂, rfl⟩ := Ideal.mem_span_pair.mp hf
    have aux : ∀ (r q : MvPolynomial σ k), q.IsHomogeneous 2 → coeff d (r * q) = 0 := by
      intro r q hq
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hc : coeff x.2 q = 0
      · simp [hc]
      · exfalso
        have h4 : Finsupp.weight (1 : σ → ℕ) x.2 = 2 := hq hc
        have h3 : Finsupp.weight (1 : σ → ℕ) d = Finsupp.weight (1 : σ → ℕ) x.1 + Finsupp.weight (1 : σ → ℕ) x.2 := by
          rw [← hx, map_add]
        omega
    rw [coeff_add, aux _ _ h₁, aux _ _ h₂, add_zero]
  have hmem : u * v ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) := by
    rw [← heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have lin : ∀ w : MvPolynomial σ k, w.IsHomogeneous 1 → w ≠ 0 →
      w ∉ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) := by
    intro w hw hw0 hwI
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hw0
    have h5 : Finsupp.weight (1 : σ → ℕ) d = 1 := hw hd
    exact hd (key w hwI d (by omega))
  rcases hP.mem_or_mem hmem with h | h
  · exact lin u hu hu0 h
  · exact lin v hv hv0 h
