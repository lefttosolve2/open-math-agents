import OMAStatements.S_mo_72679

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Disproof_mo_72679

open MvPolynomial

private abbrev R := PowerSeries ℚ

private lemma isUnit_two_R : IsUnit (2 : R) := by
  have h : (2 : R) = PowerSeries.C (2 : ℚ) := (map_ofNat PowerSeries.C 2).symm
  rw [h]
  exact (show IsUnit (2 : ℚ) by norm_num).map PowerSeries.C

private lemma value_le_of_dvd {r s : R} (h : s ∣ r) :
    OMA.S_mo_72679.value r ≤ OMA.S_mo_72679.value s := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c, ?_⟩
  rw [Algebra.smul_def, ← map_mul, mul_comm]

private lemma dvd_of_value_le {r s : R}
    (h : OMA.S_mo_72679.value r ≤ OMA.S_mo_72679.value s) : s ∣ r := by
  obtain ⟨c, hc⟩ := h
  rw [Algebra.smul_def, ← map_mul] at hc
  refine ⟨c, ?_⟩
  rw [mul_comm]
  exact (IsFractionRing.injective R (FractionRing R) hc).symm

private lemma value_pow (r : R) (n : ℕ) :
    OMA.S_mo_72679.value (r ^ n) = OMA.S_mo_72679.value r ^ n := by
  simp [OMA.S_mo_72679.value]

private lemma le_of_sq_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x y : G} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  have hxy : y < x := lt_of_not_ge hxy
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by norm_num)] at h
    have hx0 : x ^ 2 = 0 := le_antisymm h zero_le
    have hx : x = 0 := by
      rw [sq] at hx0
      exact mul_self_eq_zero.mp hx0
    exact (ne_of_gt hxy) hx
  · have hypos : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hy)
    have hxpos : 0 < x := lt_trans hypos hxy
    have h1 : y * y < y * x := mul_lt_mul_of_pos_left hxy hypos
    have h2 : y * x < x * x := by
      rw [mul_comm y x]
      exact mul_lt_mul_of_pos_left hxy hxpos
    have h3 : y ^ 2 < x ^ 2 := by
      rw [sq, sq]
      exact lt_trans h1 h2
    exact not_lt_of_ge h h3

private lemma X_cube_dvd_of_value_sq_le {r : R}
    (h : OMA.S_mo_72679.value r ^ 2 ≤ OMA.S_mo_72679.value (PowerSeries.X ^ 6)) :
    (PowerSeries.X : R) ^ 3 ∣ r := by
  apply dvd_of_value_le
  apply le_of_sq_le
  rw [show OMA.S_mo_72679.value (PowerSeries.X ^ 3) ^ 2 =
      OMA.S_mo_72679.value (PowerSeries.X ^ 6) by
    rw [← value_pow, ← pow_mul]]
  exact h

private noncomputable def evalPhi :
    MvPolynomial (Fin 2) R →+* PowerSeries (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (PowerSeries.map Polynomial.C) ![PowerSeries.C Polynomial.X, 1]

private lemma X_cube_dvd_evalPhi {p : MvPolynomial (Fin 2) R}
    (hp : ∀ m, (PowerSeries.X : R) ^ 3 ∣ p.coeff m) :
    (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ 3 ∣ evalPhi p := by
  rw [evalPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.dvd_sum fun m _ => ?_
  apply dvd_mul_of_dvd_left
  obtain ⟨q, hq⟩ := hp m
  rw [hq, map_mul, map_pow, PowerSeries.map_X]
  exact dvd_mul_right _ _

private lemma coeff_evalPhi_eq_zero {p : MvPolynomial (Fin 2) R}
    (hp : ∀ m, (PowerSeries.X : R) ^ 3 ∣ p.coeff m) {k : ℕ} (hk : k < 3) :
    PowerSeries.coeff k (evalPhi p) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (X_cube_dvd_evalPhi hp) k hk

private lemma coeff_zero_mul {A : Type*} [CommSemiring A] (p q : PowerSeries A) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  simp [PowerSeries.coeff_mul]

private lemma coeff_one_mul {A : Type*} [CommSemiring A] (p q : PowerSeries A) :
    PowerSeries.coeff 1 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma coeff_two_mul {A : Type*} [CommSemiring A] (p q : PowerSeries A) :
    PowerSeries.coeff 2 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 2 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 2 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [add_assoc, add_comm, add_left_comm]

end OMA.Disproof_mo_72679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72679.main) := by
  intro hmain
  open OMA.Disproof_mo_72679 in
  let u : R := PowerSeries.X
  let s : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let t : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  let a : MvPolynomial (Fin 2) R := s ^ 2 + MvPolynomial.C (u ^ 2) * t ^ 2
  let b : MvPolynomial (Fin 2) R := MvPolynomial.C (2 * u ^ 2) * s * t
  let c : MvPolynomial (Fin 2) R := MvPolynomial.C (u ^ 4) * t ^ 2
  have ha : a.IsHomogeneous 2 := by
    have hs2 : (s ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow 2
    have ht2 : (t ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow 2
    exact hs2.add (ht2.C_mul (u ^ 2))
  have hb : b.IsHomogeneous 2 := by
    have hst : (s * t).IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
    have hbeq : b = MvPolynomial.C (2 * u ^ 2) * (s * t) := by
      simp only [b, mul_assoc]
    rw [hbeq]
    exact hst.C_mul (2 * u ^ 2)
  have hc : c.IsHomogeneous 2 := by
    have ht2 : (t ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow 2
    exact ht2.C_mul (u ^ 4)
  have hdisc_eq : b ^ 2 - 4 * a * c = MvPolynomial.monomial (Finsupp.single 1 4) (-4 * u ^ 6) := by
    have h1 : b ^ 2 - 4 * a * c = MvPolynomial.C (-4 * u ^ 6) * t ^ 4 := by
      simp only [a, b, c, map_mul, map_neg, map_ofNat, map_pow]
      ring
    rw [h1]
    have ht4 : t ^ 4 = MvPolynomial.monomial (Finsupp.single 1 4) (1 : R) := by
      simp [t, MvPolynomial.X, MvPolynomial.monomial_pow]
    rw [ht4, MvPolynomial.C_mul_monomial, mul_one]
  have hdisc : ∀ m, OMA.S_mo_72679.value ((b ^ 2 - 4 * a * c).coeff m) ≤
      OMA.S_mo_72679.value (u ^ 6) := by
    intro m
    rw [hdisc_eq, MvPolynomial.coeff_monomial]
    split_ifs
    · exact value_le_of_dvd ⟨-4, by ring⟩
    · exact value_le_of_dvd (dvd_zero _)
  obtain ⟨d, e, f, a', b', c', ha_eq, hb_eq, hc_eq, ha', hb', hc'⟩ :=
    hmain R isUnit_two_R a b c 2 2 2 ha hb hc rfl (OMA.S_mo_72679.value (u ^ 6)) hdisc
  have ha'_dvd : ∀ m, u ^ 3 ∣ a'.coeff m := fun m => X_cube_dvd_of_value_sq_le (ha' m)
  have hb'_dvd : ∀ m, u ^ 3 ∣ b'.coeff m := fun m => X_cube_dvd_of_value_sq_le (hb' m)
  have hc'_dvd : ∀ m, u ^ 3 ∣ c'.coeff m := fun m => X_cube_dvd_of_value_sq_le (hc' m)
  let D := evalPhi d
  let E := evalPhi e
  let F := evalPhi f
  let A' := evalPhi a'
  let B' := evalPhi b'
  let C' := evalPhi c'
  have hPhi_a : PowerSeries.C (Polynomial.X ^ 2) + PowerSeries.X ^ 2 = D * E ^ 2 + A' := by
    have h := congr_arg evalPhi ha_eq
    have hL : evalPhi a = PowerSeries.C (Polynomial.X ^ 2) + PowerSeries.X ^ 2 := by
      simp [a, s, t, u, evalPhi, map_add, map_mul, map_pow, PowerSeries.map_X]
    have hR : evalPhi (d * e ^ 2 + a') = D * E ^ 2 + A' := by
      simp [D, E, A', map_add, map_mul, map_pow]
    exact hL.symm.trans (h.trans hR)
  have hPhi_b : PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 2 = 2 * D * E * F + B' := by
    have h := congr_arg evalPhi hb_eq
    have hL : evalPhi b = PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 2 := by
      simp [b, s, t, u, evalPhi, map_mul, map_pow, map_ofNat, PowerSeries.map_X]
      ring
    have hR : evalPhi (2 * d * e * f + b') = 2 * D * E * F + B' := by
      simp [D, E, F, B', map_add, map_mul, map_ofNat]
    exact hL.symm.trans (h.trans hR)
  have hPhi_c : (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ 4 = D * F ^ 2 + C' := by
    have h := congr_arg evalPhi hc_eq
    have hL : evalPhi c = (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ 4 := by
      simp [c, t, u, evalPhi, map_mul, map_pow, PowerSeries.map_X]
    have hR : evalPhi (d * f ^ 2 + c') = D * F ^ 2 + C' := by
      simp [D, F, C', map_add, map_mul, map_pow]
    exact hL.symm.trans (h.trans hR)
  have hA'0 : PowerSeries.coeff 0 A' = 0 := coeff_evalPhi_eq_zero ha'_dvd (by omega)
  have hA'1 : PowerSeries.coeff 1 A' = 0 := coeff_evalPhi_eq_zero ha'_dvd (by omega)
  have hA'2 : PowerSeries.coeff 2 A' = 0 := coeff_evalPhi_eq_zero ha'_dvd (by omega)
  have hB'2 : PowerSeries.coeff 2 B' = 0 := coeff_evalPhi_eq_zero hb'_dvd (by omega)
  have hC'0 : PowerSeries.coeff 0 C' = 0 := coeff_evalPhi_eq_zero hc'_dvd (by omega)
  have hC'2 : PowerSeries.coeff 2 C' = 0 := coeff_evalPhi_eq_zero hc'_dvd (by omega)
  set d₀ : Polynomial ℚ := PowerSeries.coeff 0 D
  set d₁ : Polynomial ℚ := PowerSeries.coeff 1 D
  set d₂ : Polynomial ℚ := PowerSeries.coeff 2 D
  set e₀ : Polynomial ℚ := PowerSeries.coeff 0 E
  set e₁ : Polynomial ℚ := PowerSeries.coeff 1 E
  set e₂ : Polynomial ℚ := PowerSeries.coeff 2 E
  set f₀ : Polynomial ℚ := PowerSeries.coeff 0 F
  set f₁ : Polynomial ℚ := PowerSeries.coeff 1 F
  set f₂ : Polynomial ℚ := PowerSeries.coeff 2 F
  have hA0 : d₀ * e₀ ^ 2 = Polynomial.X ^ 2 := by
    have h := congr_arg (PowerSeries.coeff 0) hPhi_a
    rw [show D * E ^ 2 = D * (E * E) by ring] at h
    simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_X_pow,
      show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero, hA'0, coeff_zero_mul] at h
    dsimp only [d₀, e₀]
    linear_combination -h
  have hA1 : d₁ * e₀ ^ 2 + 2 * d₀ * e₀ * e₁ = 0 := by
    have h := congr_arg (PowerSeries.coeff 1) hPhi_a
    rw [show D * E ^ 2 = D * (E * E) by ring] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow,
      show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero, hA'1,
      coeff_one_mul, coeff_zero_mul] at h
    dsimp only [d₀, d₁, e₀, e₁]
    linear_combination -h
  have hA2 : d₂ * e₀ ^ 2 + 2 * d₁ * e₀ * e₁ + d₀ * (e₁ ^ 2 + 2 * e₀ * e₂) = 1 := by
    have h := congr_arg (PowerSeries.coeff 2) hPhi_a
    rw [show D * E ^ 2 = D * (E * E) by ring] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow,
      show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, add_zero, hA'2,
      coeff_two_mul, coeff_one_mul, coeff_zero_mul] at h
    dsimp only [d₀, d₁, d₂, e₀, e₁, e₂]
    linear_combination -h
  have hB2 : 2 * (d₂ * e₀ * f₀ + d₁ * e₁ * f₀ + d₁ * e₀ * f₁ +
      d₀ * e₂ * f₀ + d₀ * e₁ * f₁ + d₀ * e₀ * f₂) = 2 * Polynomial.X := by
    have h := congr_arg (PowerSeries.coeff 2) hPhi_b
    have h2D : (2 * D) = PowerSeries.C (2 : Polynomial ℚ) * D := by rw [map_ofNat]
    rw [h2D] at h
    simp only [map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, ↓reduceIte, mul_one, add_zero, hB'2,
      coeff_two_mul, coeff_one_mul, coeff_zero_mul] at h
    dsimp only [d₀, d₁, d₂, e₀, e₁, e₂, f₀, f₁, f₂]
    linear_combination -h
  have hC0 : d₀ * f₀ ^ 2 = 0 := by
    have h := congr_arg (PowerSeries.coeff 0) hPhi_c
    rw [show D * F ^ 2 = D * (F * F) by ring] at h
    simp only [map_add, PowerSeries.coeff_X_pow, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte,
      add_zero, hC'0, coeff_zero_mul] at h
    dsimp only [d₀, f₀]
    linear_combination -h
  have hC2 : d₂ * f₀ ^ 2 + 2 * d₁ * f₀ * f₁ + d₀ * (f₁ ^ 2 + 2 * f₀ * f₂) = 0 := by
    have h := congr_arg (PowerSeries.coeff 2) hPhi_c
    rw [show D * F ^ 2 = D * (F * F) by ring] at h
    simp only [map_add, PowerSeries.coeff_X_pow, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte,
      add_zero, hC'2, coeff_two_mul, coeff_one_mul, coeff_zero_mul] at h
    dsimp only [d₀, d₁, d₂, f₀, f₁, f₂]
    linear_combination -h
  have hd0 : d₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hA0
    exact pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)) hA0.symm
  have hf0 : f₀ = 0 := by
    have hsq : f₀ ^ 2 = 0 := (mul_eq_zero.mp hC0).resolve_left hd0
    rw [sq] at hsq
    exact mul_self_eq_zero.mp hsq
  have hf1 : f₁ = 0 := by
    rw [hf0] at hC2
    have hmul : d₀ * f₁ ^ 2 = 0 := by linear_combination hC2
    have hsq : f₁ ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hd0
    rw [sq] at hsq
    exact mul_self_eq_zero.mp hsq
  have hdef : d₀ * e₀ * f₂ = Polynomial.X := by
    rw [hf0, hf1] at hB2
    have h2 : (2 : Polynomial ℚ) * (d₀ * e₀ * f₂ - Polynomial.X) = 0 := by linear_combination hB2
    have h2ne : (2 : Polynomial ℚ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  have he0 : e₀ = Polynomial.X * f₂ := by
    have hmul : Polynomial.X * (e₀ - Polynomial.X * f₂) = 0 := by
      linear_combination f₂ * hA0 - e₀ * hdef
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Polynomial.X_ne_zero (R := ℚ)))
  have hdf2 : d₀ * f₂ ^ 2 = 1 := by
    have hmul : Polynomial.X * (d₀ * f₂ ^ 2 - 1) = 0 := by
      linear_combination hdef - d₀ * f₂ * he0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Polynomial.X_ne_zero (R := ℚ)))
  have hdf2_eval : d₀.eval 0 * (f₂.eval 0) ^ 2 = 1 := by
    have h := congr_arg (Polynomial.eval 0) hdf2
    simpa using h
  have hd0_eval : d₀.eval 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdf2_eval; norm_num at hdf2_eval
  have hf2_eval : f₂.eval 0 ≠ 0 := by
    intro h0; rw [h0] at hdf2_eval; norm_num at hdf2_eval
  have hA1_div : d₁ * Polynomial.X * f₂ ^ 2 + 2 * d₀ * f₂ * e₁ = 0 := by
    have hmul : Polynomial.X * (d₁ * Polynomial.X * f₂ ^ 2 + 2 * d₀ * f₂ * e₁) = 0 := by
      linear_combination hA1 - (d₁ * e₀ + d₁ * Polynomial.X * f₂ + 2 * d₀ * e₁) * he0
    exact (mul_eq_zero.mp hmul).resolve_left (Polynomial.X_ne_zero (R := ℚ))
  have he1_eval : e₁.eval 0 = 0 := by
    have h := congr_arg (Polynomial.eval 0) hA1_div
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_zero, mul_zero, zero_mul,
      zero_add] at h
    have hprod : (2 : ℚ) * d₀.eval 0 * f₂.eval 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd0_eval) hf2_eval
    exact (mul_eq_zero.mp h).resolve_left hprod
  have he0_eval : e₀.eval 0 = 0 := by
    rw [he0]; simp
  have hA2_eval := congr_arg (Polynomial.eval 0) hA2
  simp [he0_eval, he1_eval] at hA2_eval
