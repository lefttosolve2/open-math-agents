import OMAStatements.S_mo_304315

open MvPolynomial

private theorem linearCoeffZero {k σ : Type} [Field k]
    (p q : MvPolynomial σ k) (hq : q.IsHomogeneous 2) (d : σ →₀ ℕ) (hd : d.degree = 1) :
    coeff d (p * q) = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  suffices coeff e.2 q = 0 by rw [this, mul_zero]
  by_contra hn
  have h₂ : e.2.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq hn
  have hadd := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp he)
  rw [map_add, h₂, hd] at hadd
  omega

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  intro k σ _ q₁ q₂ h₁ h₂ hp a b u v hu hv hnu hnv h
  let I := Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k))
  have vanish (f : MvPolynomial σ k) (hf : f ∈ I) (hhom : f.IsHomogeneous 1) : f = 0 := by
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hf
    ext d
    rw [coeff_zero]
    by_contra hn
    have hd : d.degree = 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom hn
    rw [coeff_add, linearCoeffZero p q₁ h₁ d hd, linearCoeffZero q q₂ h₂ d hd, add_zero] at hn
    exact hn rfl
  have hmem : u * v ∈ I := Ideal.mem_span_pair.mpr ⟨C a, C b, h⟩
  rcases hp.mem_or_mem hmem with hm | hm
  · exact hnu (vanish _ hm hu)
  · exact hnv (vanish _ hm hv)
