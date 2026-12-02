import OMAStatements.S_mo_304315

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  classical
  intro k σ _ q₁ q₂ h₁ h₂ hp a b u v hu hv hnu hnv he
  have hc (p q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
      (d : σ →₀ ℕ) (hd : Finsupp.degree d = 1) : coeff d (p * q) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hde : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hsum := congrArg (fun f : σ →₀ ℕ => Finsupp.degree f) hde
    rw [map_add, hd] at hsum
    rw [hq.coeff_eq_zero (by omega), mul_zero]
  have hnot (x : MvPolynomial σ k) (hx : x.IsHomogeneous 1) (hn : x ≠ 0) :
      x ∉ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) := by
    intro hm
    obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hm
    apply hn
    ext d
    by_cases hd : Finsupp.degree d = 1
    · rw [← hpq, coeff_add, hc p q₁ h₁ d hd, hc q q₂ h₂ d hd]
      simp
    · simp [hx.coeff_eq_zero hd]
  have hmem : u * v ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) :=
    Ideal.mem_span_pair.mpr ⟨C a, C b, he⟩
  rcases hp.mem_or_mem hmem with hx | hx
  · exact hnot u hu hnu hx
  · exact hnot v hv hnv hx
