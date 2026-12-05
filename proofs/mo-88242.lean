import OMAStatements.S_mo_88242
import Mathlib

open Polynomial in
theorem OMA.irr_aux (p : ℕ) (hp : p.Prime) : Irreducible (X ^ p - C (p : ℚ) : ℚ[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  apply X_pow_sub_C_irreducible_of_prime hp
  intro b hb
  have h1 := congrArg (padicValRat p) hb
  rw [padicValRat.pow, padicValRat.self hp.one_lt] at h1
  have h2 : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one _ h1
  have h3 := hp.two_le
  rcases Int.isUnit_iff.1 h2 with h | h <;> omega

open Polynomial in
theorem OMA.minpoly_aux {M : Type*} [Field M] [Algebra ℚ M] (p : ℕ) (hp : p.Prime) (y : M)
    (hy : y ^ p = (p : M)) : minpoly ℚ y = X ^ p - C (p : ℚ) ∧ IsIntegral ℚ y := by
  have hmonic : (X ^ p - C (p : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hroot : aeval y (X ^ p - C (p : ℚ) : ℚ[X]) = 0 := by
    simp [hy]
  refine ⟨(minpoly.eq_of_irreducible_of_monic (OMA.irr_aux p hp) hroot hmonic).symm,
    ⟨_, hmonic, ?_⟩⟩
  rw [← aeval_def]
  exact hroot

open Polynomial IntermediateField in
theorem OMA.no_root {L : Type*} [Field L] [Algebra ℚ L] [IsAbelianGalois ℚ L] (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (x : L) (hx : x ^ p = (p : L)) : False := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hminL, hintL⟩ := OMA.minpoly_aux p hp x hx
  have hfin : Module.finrank ℚ ℚ⟮x⟯ = p := by
    rw [adjoin.finrank hintL, hminL, natDegree_X_pow_sub_C]
  obtain ⟨xF, hxF⟩ : ∃ xF : ℚ⟮x⟯, xF ^ p = (p : ℚ⟮x⟯) :=
    ⟨⟨x, mem_adjoin_simple_self ℚ x⟩, Subtype.ext (by push_cast; exact hx)⟩
  obtain ⟨hminF, hintF⟩ := OMA.minpoly_aux p hp xF hxF
  have hab : IsAbelianGalois ℚ ℚ⟮x⟯ := IsAbelianGalois.tower_bot ℚ ℚ⟮x⟯ L
  have hgal : IsGalois ℚ ℚ⟮x⟯ := hab.toIsGalois
  have hnorm : Normal ℚ ℚ⟮x⟯ := hgal.to_normal
  have hsplit := hnorm.splits xF
  rw [hminF] at hsplit
  have hsep : ((X ^ p - C (p : ℚ) : ℚ[X]).map (algebraMap ℚ ℚ⟮x⟯)).Separable :=
    (OMA.irr_aux p hp).separable.map
  have hcard : ((X ^ p - C (p : ℚ) : ℚ[X]).map (algebraMap ℚ ℚ⟮x⟯)).roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), splits_iff_card_roots.1 hsplit,
      natDegree_map, natDegree_X_pow_sub_C]
  have hroot : ∀ a : ℚ⟮x⟯,
      a ∈ ((X ^ p - C (p : ℚ) : ℚ[X]).map (algebraMap ℚ ℚ⟮x⟯)).roots.toFinset →
        a ^ p = (p : ℚ⟮x⟯) := by
    intro a ha
    have h := (mem_roots'.1 (Multiset.mem_toFinset.1 ha)).2
    simpa [sub_eq_zero] using h
  have h3 : 1 < p := hp.one_lt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hcard ▸ h3)
  have hpne : (p : ℚ⟮x⟯) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := hroot 0 hb
    rw [zero_pow hp.ne_zero] at this
    exact hpne this.symm
  have hw1 : (a / b) ^ p = 1 := by
    rw [div_pow, hroot a ha, hroot b hb, div_self hpne]
  have hwne : a / b ≠ 1 := fun h => hab ((div_eq_one_iff_eq hb0).1 h)
  have hprim : IsPrimitiveRoot (a / b) p := by
    have h := IsPrimitiveRoot.orderOf (a / b)
    rwa [orderOf_eq_prime hw1 hwne] at h
  have hcyc := cyclotomic_eq_minpoly_rat hprim hp.pos
  have hdvd := minpoly.degree_dvd (K := ℚ) (Algebra.IsIntegral.isIntegral (a / b))
  rw [← hcyc, natDegree_cyclotomic, Nat.totient_prime hp] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hpc : p = (p - 1) * c := by
    rw [← hc, ← hfin]
    congr 1
    exact Subsingleton.elim _ _
  have hdvd2 : p - 1 ∣ p := ⟨c, hpc⟩
  have h2 := hp.two_le
  rcases (Nat.dvd_prime hp).1 hdvd2 with h | h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by
  constructor
  · rintro p hp hp2 ⟨x, hx, hxp⟩
    have hK : OMA.S_mo_88242.K p = IntermediateField.adjoin ℚ
        {b : ℂ | ∃ n ∈ {n : ℕ | ∃ k : ℕ, n = p ^ k}, n ≠ 0 ∧ b ^ n = 1} := by
      unfold OMA.S_mo_88242.K
      congr 1
      ext z
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨p ^ k, ⟨k, rfl⟩, pow_ne_zero _ hp.ne_zero, hk⟩
      · rintro ⟨n, ⟨k, rfl⟩, -, hk⟩
        exact ⟨k, hk⟩
    have hcyc : IsCyclotomicExtension {n : ℕ | ∃ k : ℕ, n = p ^ k} ℚ (OMA.S_mo_88242.K p) := by
      rw [hK]
      exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot _ ℚ ℂ
        (fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩)
    have : IsAbelianGalois ℚ (OMA.S_mo_88242.K p) :=
      IsCyclotomicExtension.isAbelianGalois {n : ℕ | ∃ k : ℕ, n = p ^ k} ℚ _
    exact OMA.no_root p hp hp2 (⟨x, hx⟩ : OMA.S_mo_88242.K p)
      (Subtype.ext (by push_cast; exact hxp))
  · refine ⟨Complex.exp (Real.pi * Complex.I / 4) - Complex.exp (Real.pi * Complex.I / 4) ^ 3,
      ?_, ?_⟩
    · have hz : Complex.exp (Real.pi * Complex.I / 4) ∈ OMA.S_mo_88242.K 2 := by
        apply IntermediateField.subset_adjoin
        refine ⟨3, ?_⟩
        rw [← Complex.exp_nat_mul]
        have h8 : ((2 ^ 3 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [h8, Complex.exp_two_pi_mul_I]
      exact sub_mem hz (pow_mem hz 3)
    · have h4 : Complex.exp (Real.pi * Complex.I / 4) ^ 4 = -1 := by
        rw [← Complex.exp_nat_mul]
        have h8 : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by
          push_cast
          ring
        rw [h8, Complex.exp_pi_mul_I]
      linear_combination (Complex.exp (Real.pi * Complex.I / 4) ^ 2 - 2) * h4
