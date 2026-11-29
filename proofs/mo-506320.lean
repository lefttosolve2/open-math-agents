import OMAStatements.S_mo_506320

open Polynomial OMA.S_mo_506320

private noncomputable def fam (j : ℕ) (z : ℂ) : ℂ := (1-j-z) * Complex.exp z
private def ratCoeff (n : ℕ) : ℚ := (1-(n:ℚ))/(n.factorial:ℚ)

private theorem familyDeriv (j : ℕ) (z : ℂ) : HasDerivAt (fam j) (fam (j+1) z) z := by
  have H := (((hasDerivAt_const z (1-(j:ℂ))).sub (hasDerivAt_id z)).mul (Complex.hasDerivAt_exp z))
  convert H using 1 <;> try dsimp [fam]
  all_goals first | rfl | (push_cast; ring) | ring

private theorem familyIter (n : ℕ) : iteratedDeriv n (fam 0) = fam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (familyDeriv n z).deriv

private theorem familyNorm : normalized (fam 0) := by
  refine ⟨0, Or.inl ⟨[(1,1)], ?_, ?_⟩⟩
  · simp
  · intro z
    simp [fam,primary]

private noncomputable def scaled (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k ((1-(k:ℤ))*(n.factorial / k.factorial : ℕ))

private theorem scalCoeff (n k : ℕ) :
    (scaled n).coeff k = if k ≤ n then (1-(k:ℤ))*(n.factorial/k.factorial : ℕ) else 0 := by
  classical
  simp [scaled, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Nat.lt_succ_iff]

private theorem degreeScaled {p : ℕ} (hp : p.Prime) :
    (scaled p).natDegree = p := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; simp [scalCoeff, not_le.mpr hk]
  · simp [scalCoeff, Nat.factorial_ne_zero, sub_ne_zero.mpr (show (1:ℤ) ≠ p by exact_mod_cast hp.ne_one.symm)]

private theorem irreducScaled {p : ℕ} (hp : p.Prime) : Irreducible (scaled p) := by
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have pz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have fac {k : ℕ} (hk : k < p) : p ∣ p.factorial / k.factorial := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
    exact dvd_mul_right _ _
  have high : (scaled p).coeff p = 1-(p:ℤ) := by simp [scalCoeff, Nat.factorial_ne_zero]
  apply irreducible_of_eisenstein_criterion (P := P) ((Ideal.span_singleton_prime pz.ne_zero).mpr pz)
  · rw [leadingCoeff, degreeScaled hp, high, Ideal.mem_span_singleton]
    intro hd
    have := dvd_add hd (dvd_refl (p:ℤ))
    rw [sub_add_cancel] at this
    exact pz.not_unit (isUnit_of_dvd_one this)
  · intro k hk
    have fnz : scaled p ≠ 0 := by
      intro hh; have h := degreeScaled hp; rw [hh, natDegree_zero] at h
      exact hp.ne_zero h.symm
    rw [degree_eq_natDegree fnz, degreeScaled hp] at hk
    have hkd : k < p := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton, scalCoeff, if_pos hkd.le]
    exact dvd_mul_of_dvd_right (by exact_mod_cast fac hkd) _
  · rw [← natDegree_pos_iff_degree_pos, degreeScaled hp]; exact hp.pos
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, scalCoeff]
    simp only [zero_le, if_true,Nat.cast_zero,sub_zero,Nat.factorial_zero,Nat.div_one,one_mul]
    intro hdiv
    have hnat : p^2 ∣ p.factorial := by exact_mod_cast hdiv
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hd : p ∣ k.factorial := by
      rw [hk, Nat.factorial_succ, pow_two] at hnat
      rw [hk]
      exact (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < k+1)) hnat
    exact (hp.dvd_factorial.mp hd).not_gt (by omega)
  · apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c hc
    have hcoeff := (C_dvd_iff_dvd_coeff _ _).mp hc
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hlow : (scaled p).coeff k = (1-(k:ℤ))*(p:ℤ) := by
      rw [scalCoeff, if_pos (by omega), hk, Nat.factorial_succ,
        Nat.mul_div_cancel _ (Nat.factorial_pos _)]
    have h1 := hcoeff p
    have h2 := hcoeff k
    rw [high] at h1
    rw [hlow] at h2
    apply isUnit_of_dvd_one
    have comb := dvd_add h2 (dvd_mul_of_dvd_left h1 (1-(k:ℤ) - 1))
    convert comb using 1 <;> rw [hk] <;> push_cast <;> ring

private noncomputable def ratPoly (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (n+1), monomial j (ratCoeff j)

private theorem ratPolyCoeff (n k : ℕ) :
    (ratPoly n).coeff k = if k ≤ n then ratCoeff k else 0 := by
  classical
  simp [ratPoly, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Nat.lt_succ_iff]

private theorem scaledMap (n : ℕ) :
    (scaled n).map (Int.castRingHom ℚ) = C (n.factorial:ℚ) * ratPoly n := by
  ext k
  rw [coeff_map, coeff_C_mul, scalCoeff, ratPolyCoeff]
  by_cases hk : k ≤ n
  · simp only [hk, if_true, map_mul, map_sub, map_one, map_natCast]
    rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial hk)]
    unfold ratCoeff
    ring
  · simp [hk]

private theorem unboundedGroup {p : ℕ} (hp : p.Prime) : p ≤ Nat.card (ratPoly p).Gal := by
  have hi := irreducScaled hp
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hi.isPrimitive ((degreeScaled hp).trans_ne hp.ne_zero))).mp hi
  rw [scaledMap] at hq
  have unit : IsUnit (C (p.factorial:ℚ)) := (isUnit_iff_ne_zero.mpr (by positivity)).map C
  have hir := (irreducible_isUnit_mul unit).mp hq
  have deg : (ratPoly p).natDegree = p := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ratPolyCoeff, not_le.mpr hk])
    · rw [ratPolyCoeff, if_pos le_rfl]
      exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp.ne_one.symm)) (by positivity)
  have dv := Polynomial.Gal.prime_degree_dvd_card hir (by rwa [deg])
  rw [deg] at dv
  exact Nat.le_of_dvd Nat.card_pos dv

private noncomputable def coeffC (n : ℕ) : ℂ := ratCoeff n

private theorem coeffBot (S : Set ℕ) :
    Subfield.closure (coeffC '' S) = (⊥ : Subfield ℂ) := by
  apply eq_bot_iff.mpr
  apply Subfield.closure_le.mpr
  rintro z ⟨i,_,rfl⟩
  exact SubfieldClass.ratCast_mem _ _

private theorem finiteWitness : finiteZeroExtension (fam 0) coeffC := by
  have hz : Subfield.closure {z : ℂ | z ≠ 0 ∧ fam 0 z = 0} = (⊥ : Subfield ℂ) := by
    apply eq_bot_iff.mpr (Subfield.closure_le.mpr ?_)
    intro z hz
    have eqn := hz.2
    simp only [fam, Nat.cast_zero, sub_zero] at eqn
    have hz1 : z = 1 := by
      rcases mul_eq_zero.mp eqn with hh | hh
      · exact (sub_eq_zero.mp hh).symm
      · exact (Complex.exp_ne_zero z hh).elim
    simp [hz1]
  have hc : Subfield.closure (Set.range coeffC) = (⊥ : Subfield ℂ) := by
    simpa using coeffBot Set.univ
  simp only [finiteZeroExtension, hc, hz, le_refl, true_and]
  refine ⟨1,fun _ => 1, fun _ => one_mem _, fun z hz => ⟨fun _ => z,fun _ => hz, ?_⟩⟩
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506320.main) := by
  intro h
  have fn : ∀ m : ℕ, ∃ n ≥ m, iteratedDeriv n (fam 0) 0 ≠ 0 := by
    intro m
    refine ⟨m+2, by omega, ?_⟩
    rw [familyIter]
    simp only [fam, sub_zero, Complex.exp_zero, mul_one]
    apply sub_ne_zero.mpr
    exact_mod_cast (show (1:ℕ) ≠ m+2 by omega)
  have hc (n : ℕ) : coeffC n = iteratedDeriv n (fam 0) 0 / n.factorial := by
    rw [familyIter]
    simp [coeffC,ratCoeff,fam]
  have st := (h (fam 0) (fun _ => 0) (fam 0) (fun z => (familyDeriv 0 z).differentiableAt)
    (differentiable_const _) fn familyNorm (by simp) coeffC hc).mpr finiteWitness
  obtain ⟨H, instG, instF, n, _, all⟩ := st
  obtain ⟨p,pl,hp⟩ := Nat.exists_infinite_primes (n + Nat.card H + 1)
  have model : presents (algebraMap ℚ ℂ) (ratPoly p) coeffC p := by
    refine ⟨(Subfield.bot_eq_of_charZero).symm.trans (coeffBot _).symm, ?_⟩
    simp [ratPoly, coeffC, Polynomial.map_sum]
  obtain ⟨eqv⟩ := all p (by omega) ℚ (algebraMap ℚ ℂ) (ratPoly p) model
  have lb := unboundedGroup hp
  rw [Nat.card_congr eqv.toEquiv] at lb
  omega
