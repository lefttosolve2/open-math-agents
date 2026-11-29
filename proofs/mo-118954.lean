import OMAStatements.S_mo_118954

open Matrix Polynomial UniqueFactorizationMonoid OMA.S_mo_118954

private lemma eval_determinantPoly {n : ℕ} (A B D : Mat n) (z : ℂ) :
    (determinantPoly A B D).eval z = (A + z • B + z ^ 2 • D).det := by
  unfold determinantPoly
  have hmap : (Polynomial.evalRingHom z) ((Matrix.of (fun i j =>
      C (A i j) + X * C (B i j) + X ^ 2 * C (D i j))).det) =
      ((Polynomial.evalRingHom z).mapMatrix (Matrix.of (fun i j =>
        C (A i j) + X * C (B i j) + X ^ 2 * C (D i j)))).det :=
    RingHom.map_det (Polynomial.evalRingHom z) _
  change (Polynomial.evalRingHom z) _ = _
  rw [hmap]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_C]

private lemma multiset_prod_X_sub_C_dvd_pow {S : Finset ℂ} (s : Multiset ℂ)
    (hs : ∀ r ∈ s, r ∈ S) :
    (s.map (fun r => (X : ℂ[X]) - C r)).prod ∣ (∏ r ∈ S, ((X : ℂ[X]) - C r)) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a ∈ S := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, r ∈ S := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun r => (X : ℂ[X]) - C r) ha) (ih ht)

private lemma radical_natDegree_eq_roots_card {P : ℂ[X]} (hP : P ≠ 0) :
    (radical P).natDegree = P.roots.toFinset.card := by
  let Q : ℂ[X] := ∏ r ∈ P.roots.toFinset, (X - C r)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)
  have hQ_deg : Q.natDegree = P.roots.toFinset.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)]
    simp
  have hdvd1 : radical P ∣ Q := by
    rw [← exists_dvd_pow_iff_radical_dvd hP]
    refine ⟨P.roots.card, ?_⟩
    have hsplit : P = C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod :=
      (IsAlgClosed.splits P).eq_prod_roots
    have hprod_dvd : (P.roots.map (fun r => X - C r)).prod ∣ Q ^ P.roots.card :=
      multiset_prod_X_sub_C_dvd_pow P.roots (fun r hr => Multiset.mem_toFinset.mpr hr)
    rcases hprod_dvd with ⟨k, hk⟩
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hinv : C P.leadingCoeff * C P.leadingCoeff⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hlc, C_1]
    refine ⟨C P.leadingCoeff⁻¹ * k, ?_⟩
    calc Q ^ P.roots.card
        = (P.roots.map (fun r => X - C r)).prod * k := hk
      _ = (C P.leadingCoeff * C P.leadingCoeff⁻¹) *
            ((P.roots.map (fun r => X - C r)).prod * k) := by rw [hinv, one_mul]
      _ = (C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod) *
            (C P.leadingCoeff⁻¹ * k) := by ring
      _ = P * (C P.leadingCoeff⁻¹ * k) := by rw [← hsplit]
  have hdvd2 : Q ∣ radical P := by
    apply Finset.prod_dvd_of_coprime
    · intro r₁ _ r₂ _ hne
      have hsub : C (r₂ - r₁) = (X - C r₁) - (X - C r₂) := by simp [map_sub]
      refine ⟨C (r₂ - r₁)⁻¹, -C (r₂ - r₁)⁻¹, ?_⟩
      have hne' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      calc C (r₂ - r₁)⁻¹ * (X - C r₁) + -C (r₂ - r₁)⁻¹ * (X - C r₂)
          = C (r₂ - r₁)⁻¹ * ((X - C r₁) - (X - C r₂)) := by ring
        _ = C (r₂ - r₁)⁻¹ * C (r₂ - r₁) := by rw [hsub]
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hne', C_1]
    · intro r hr
      have hroot : P.IsRoot r := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hr)
      have hXr_dvd_P : (X - C r) ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases exists_dvd_radical_self_pow hP with ⟨m, hm⟩
      have hXr_dvd_pow : (X - C r) ∣ radical P ^ m := dvd_trans hXr_dvd_P hm
      exact (Polynomial.prime_X_sub_C r).dvd_of_dvd_pow hXr_dvd_pow
  rcases associated_of_dvd_dvd hdvd1 hdvd2 with ⟨u, hu⟩
  have hrad_ne : radical P ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu
    exact hQ_monic.ne_zero hu.symm
  have hu_deg : (u : ℂ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hdeg : (radical P).natDegree = Q.natDegree := by
    rw [← hu, Polynomial.natDegree_mul hrad_ne u.ne_zero, hu_deg, add_zero]
  rw [hdeg, hQ_deg]

theorem OMA.solution : type_of% @OMA.S_mo_118954.main := by
  intro n k A B D
  set P := determinantPoly A B D
  have hchar : ∀ z : ℂ,
      (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A + z • B + z ^ 2 • D) *ᵥ x = 0) ↔ P.eval z = 0 := by
    intro z
    rw [eval_determinantPoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨s, hscard, hs⟩
    have hPne : P ≠ 0 := by
      intro hP0
      have hall : ∀ z : ℂ, z ∈ s := fun z => (hs z).mpr ((hchar z).mpr (by simp [hP0]))
      have hfin : Set.Finite (Set.univ : Set ℂ) := by
        have : (Set.univ : Set ℂ) = (s : Set ℂ) := Set.ext fun z => by simp [hall z]
        rw [this]
        exact s.finite_toSet
      exact Set.infinite_univ hfin
    refine ⟨hPne, ?_⟩
    rw [radical_natDegree_eq_roots_card hPne, ← hscard]
    congr 1
    ext z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, ← hchar z, ← hs z]
  · rintro ⟨hPne, hdeg⟩
    refine ⟨P.roots.toFinset, ?_, ?_⟩
    · rw [← radical_natDegree_eq_roots_card hPne, hdeg]
    · intro z
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, ← hchar z]
