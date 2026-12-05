import OMAStatements.S_mo_202621

open MvPolynomial OMA.S_mo_202621

private theorem synd {A : Type*} [CommRing A] [IsDomain A] [DecompositionMonoid A]
    {X Y : A} (hY : Y ≠ 0) (hrel : IsRelPrime X Y) (p q : A) :
    p * X + q * Y = 0 ↔ ∃ r, p = r * Y ∧ q = -(r * X) := by
  constructor
  · intro h
    have e : p * X = -(q * Y) := eq_neg_of_add_eq_zero_left h
    have e' : q * Y = -(p * X) := eq_neg_of_add_eq_zero_right h
    have hd : Y ∣ p := hrel.symm.dvd_of_dvd_mul_right (by
      refine ⟨-q, ?_⟩
      rw [e]
      ring)
    obtain ⟨r, hr⟩ := hd
    refine ⟨r, by rw [hr, mul_comm], ?_⟩
    apply mul_right_cancel₀ hY
    rw [e', hr]
    ring
  · rintro ⟨r, rfl, rfl⟩
    ring

private theorem cop : IsRelPrime x y :=
  (X_prime (R := ℚ) (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
    (by rw [X_dvd_X]; decide)

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have hx : x ≠ 0 := X_ne_zero _
  have hy : y ≠ 0 := X_ne_zero _
  have hlin (p q : R) :
      p * x^2 + q * (x*y) = 0 ↔
        ∃ r : R, p = r*y ∧ q = -(r*x) := by
    rw [show p * x^2 + q * (x*y) = x * (p*x + q*y) by ring,
      mul_eq_zero, or_iff_right hx]
    exact synd hy cop p q
  have hquad (p q : R) :
      p * x^2 + q * y^2 = 0 ↔
        ∃ r : R, p = r*y^2 ∧ q = -(r*x^2) :=
    synd (pow_ne_zero _ hy) ((cop.pow_left).pow_right) p q
  refine ⟨hlin, hquad, ⟨y, -x, hy, ?_, ?_, by ring⟩, ?_⟩
  · exact totalDegree_X _
  · rw [totalDegree_neg]
    exact totalDegree_X _
  · intro p q hp h
    obtain ⟨r, rfl, _⟩ := (hquad p q).mp h
    have hr : r ≠ 0 := by intro hz; simp [hz] at hp
    rw [totalDegree_mul_of_isDomain hr (pow_ne_zero _ hy), totalDegree_X_pow]
    omega
