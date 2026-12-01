import OMAStatements.S_mo_273693

/-!
Disproof. Take `k = ℚ`, `n = 1` and `I` the kernel of the ring map
`k[[t]][y] → k((t))`, `t ↦ t`, `y ↦ t⁻¹`; it is prime because `k((t))` is a field, and it
contains `t y - 1`. A prime containing `I` and `t^N` contains `t`, hence `t y`, hence `1`; so the
set in question is empty for every `N`, and the empty set is not irreducible.
-/

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  set φ : MvPolynomial (Fin 1) (PowerSeries ℚ) →+* LaurentSeries ℚ :=
    MvPolynomial.eval₂Hom (HahnSeries.ofPowerSeries ℤ ℚ)
      (fun _ => (HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X)⁻¹)
  have hX : HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ≠ 0 := by
    intro h0
    apply PowerSeries.X_ne_zero (R := ℚ)
    exact HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨N, -, hirr⟩ := h ℚ 1 (RingHom.ker φ) hprime
  obtain ⟨p, hIp, hNp⟩ := hirr.nonempty
  have ht : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) ∈ p.asIdeal :=
    p.isPrime.mem_of_pow_mem N hNp
  have hker : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) * X 0 - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker]
    simp [φ, hX]
  have h1 := hIp hker
  have h2 : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) * X 0 ∈ p.asIdeal :=
    p.asIdeal.mul_mem_right _ ht
  have h3 : (1 : MvPolynomial (Fin 1) (PowerSeries ℚ)) ∈ p.asIdeal := by
    have := p.asIdeal.sub_mem h2 h1
    simpa using this
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)
