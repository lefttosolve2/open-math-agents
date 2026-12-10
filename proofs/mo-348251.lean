import OMAStatements.S_mo_348251

open OMA.S_mo_348251 Polynomial

lemma dickson_eval_add (a : ℚ) (z w : ℂ) (h : z * w = (a : ℂ)) :
    ∀ n : ℕ, aeval (z + w) (dickson 1 a n) = z ^ n + w ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    have h3 : (3 - 1 : ℚ[X]) = 2 := by norm_num
    rw [dickson_zero, Nat.cast_one, h3, map_ofNat]; norm_num
  | one => simp [dickson_one]
  | more n ih1 ih2 =>
    rw [dickson_add_two]
    simp only [map_sub, map_mul, aeval_X, aeval_C, ih1, ih2]
    have : (algebraMap ℚ ℂ) a = z * w := by simp [h]
    rw [this]
    ring

lemma closed_dickson (a : ℚ) :
    IsGenRadClosed (fun i : ℕ => dickson 1 a i) (solvableByRad ℚ ℂ).toSubfield := by
  intro i hi α hα x hx
  have hα' : α ∈ solvableByRad ℚ ℂ := hα
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (x ^ 2 - 4 * (a : ℂ))
  set z : ℂ := (x + s) / 2 with hz
  set w : ℂ := (x - s) / 2 with hw
  have hzw : z * w = (a : ℂ) := by
    rw [hz, hw]; linear_combination (1 / 4 : ℂ) * hs
  have hxs : z + w = x := by rw [hz, hw]; ring
  have hαv : α = z ^ i + w ^ i := by
    have hx' : aeval x (dickson 1 a i) = α := hx
    rw [← hx', ← hxs]
    exact dickson_eval_add a z w hzw i
  have hi0 : i ≠ 0 := by omega
  have ha : (a : ℂ) ^ i ∈ solvableByRad ℚ ℂ := by
    exact pow_mem (SubfieldClass.ratCast_mem _ a) i
  have ht : (z ^ i - w ^ i) ^ 2 ∈ solvableByRad ℚ ℂ := by
    have : (z ^ i - w ^ i) ^ 2 = α ^ 2 - 4 * (a : ℂ) ^ i := by
      rw [hαv, ← hzw]; ring
    rw [this]
    exact sub_mem (pow_mem hα' 2) (mul_mem (by simp) ha)
  have ht' : z ^ i - w ^ i ∈ solvableByRad ℚ ℂ := solvableByRad.rad_mem (n := 2) (by norm_num) ht
  have hu : z ^ i ∈ solvableByRad ℚ ℂ := by
    have : z ^ i = (α + (z ^ i - w ^ i)) / 2 := by rw [hαv]; ring
    rw [this]
    exact div_mem (add_mem hα' ht') (by simp)
  have hv : w ^ i ∈ solvableByRad ℚ ℂ := by
    have : w ^ i = α - z ^ i := by rw [hαv]; ring
    rw [this]
    exact sub_mem hα' hu
  have hz' : z ∈ solvableByRad ℚ ℂ := solvableByRad.rad_mem hi0 hu
  have hw' : w ∈ solvableByRad ℚ ℂ := solvableByRad.rad_mem hi0 hv
  show x ∈ solvableByRad ℚ ℂ
  rw [← hxs]
  exact add_mem hz' hw'

lemma closed_cheb :
    IsGenRadClosed (fun i : ℕ => Chebyshev.T ℚ (i : ℤ)) (solvableByRad ℚ ℂ).toSubfield := by
  intro i hi α hα x hx
  have hα' : α ∈ solvableByRad ℚ ℂ := hα
  have hx' : aeval x (Chebyshev.T ℚ (i : ℤ)) = α := hx
  rw [chebyshev_T_eq_dickson_one_one] at hx'
  simp only [map_mul, aeval_C, aeval_comp, map_ofNat, aeval_X] at hx'
  have h2 : aeval (2 * x) (dickson 1 (1 : ℚ) i) = 2 * α := by
    rw [← hx']
    simp
  have h2a : 2 * α ∈ (solvableByRad ℚ ℂ).toSubfield :=
    mul_mem (by simp) hα
  have := closed_dickson 1 i hi (2 * α) h2a (2 * x) h2
  have h3 : 2 * x ∈ solvableByRad ℚ ℂ := this
  have h4 : x = (2 * x) / 2 := by ring
  show x ∈ solvableByRad ℚ ℂ
  rw [h4]
  exact div_mem h3 (by simp)

lemma phiZ_monic : (X ^ 5 - C 4 * X + C 2 : ℤ[X]).Monic := by
  monicity!

lemma phiZ_natDegree : (X ^ 5 - C 4 * X + C 2 : ℤ[X]).natDegree = 5 := by
  compute_degree!

lemma phi_irred : Irreducible (X ^ 5 - C 4 * X + C 2 : ℚ[X]) := by
  have hmap : (X ^ 5 - C 4 * X + C 2 : ℤ[X]).map (Int.castRingHom ℚ)
      = (X ^ 5 - C 4 * X + C 2 : ℚ[X]) := by
    simp [C_ofNat]
  rw [← hmap]
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast phiZ_monic.isPrimitive]
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  refine IsEisensteinAt.irreducible ?_ hP phiZ_monic.isPrimitive (by rw [phiZ_natDegree]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [phiZ_monic.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [phiZ_natDegree] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X, coeff_X_pow]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_X, coeff_X_pow]

lemma phi_natDegree : (X ^ 5 - C 4 * X + C 2 : ℚ[X]).natDegree = 5 := by
  compute_degree!

lemma phi_card_complex :
    Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℂ) = 5 := by
  have hsep : (X ^ 5 - C 4 * X + C 2 : ℚ[X]).Separable := phi_irred.separable
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map,
    phi_natDegree]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr hsep)

lemma phi_real_root_neg : ∃ r : ℝ, r ≤ -1 ∧ r ^ 5 - 4 * r + 2 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 5 - 4 * r + 2) (Set.Icc (-2) (-1)) := by fun_prop
  have := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hc
  obtain ⟨r, hr, hr0⟩ := this (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  exact ⟨r, hr.2, hr0⟩

lemma phi_real_root_pos : ∃ r : ℝ, 0 ≤ r ∧ r ^ 5 - 4 * r + 2 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 5 - 4 * r + 2) (Set.Icc 0 1) := by fun_prop
  have := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
  obtain ⟨r, hr, hr0⟩ := this (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  exact ⟨r, hr.1, hr0⟩

lemma phi_card_real_ge :
    2 ≤ Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ) := by
  obtain ⟨r, hr, hr0⟩ := phi_real_root_neg
  obtain ⟨s, hs, hs0⟩ := phi_real_root_pos
  have hmem : ∀ t : ℝ, t ^ 5 - 4 * t + 2 = 0 →
      t ∈ (X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ := by
    intro t ht
    rw [mem_rootSet]
    refine ⟨phi_irred.ne_zero, ?_⟩
    simp [ht]
  have : 1 < Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ) := by
    rw [Fintype.one_lt_card_iff]
    refine ⟨⟨r, hmem r hr0⟩, ⟨s, hmem s hs0⟩, ?_⟩
    intro h
    have := congrArg Subtype.val h
    simp only at this
    linarith
  omega

lemma phi_card_real_le :
    Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ) ≤ 3 := by
  have h1 := card_rootSet_le_derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X])
  have hder : derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = C 5 * X ^ 4 - C 4 := by
    simp [C_ofNat]
    norm_num
  set c : ℝ := Real.sqrt (Real.sqrt (4 / 5)) with hc
  have hsub : (derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X])).rootSet ℝ ⊆
      (({c, -c} : Finset ℝ) : Set ℝ) := by
    intro x hx
    rw [mem_rootSet, hder] at hx
    have hx0 : 5 * x ^ 4 - 4 = 0 := by simpa using hx.2
    have hx2 : (x ^ 2) ^ 2 = 4 / 5 := by linarith
    have h3 : x ^ 2 = Real.sqrt (4 / 5) := by
      rw [← hx2, Real.sqrt_sq (sq_nonneg x)]
    have h4 : x ^ 2 = c ^ 2 := by
      rw [h3, hc, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
    · simp [h]
    · simp [h]
  have h2 : Fintype.card ((derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X])).rootSet ℝ) ≤ 2 := by
    calc Fintype.card ((derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X])).rootSet ℝ)
        = (Set.toFinset ((derivative (X ^ 5 - C 4 * X + C 2 : ℚ[X])).rootSet ℝ)).card :=
          (Set.toFinset_card _).symm
      _ ≤ ({c, -c} : Finset ℝ).card := by
          apply Finset.card_le_card
          intro x hx
          exact_mod_cast hsub (by simpa using hx)
      _ ≤ 2 := Finset.card_le_two
  omega

lemma phi_gal_not_solvable :
    ¬ Group.IsSolvable (X ^ 5 - C 4 * X + C 2 : ℚ[X]).Gal := by
  intro hsolv
  have : Fact (((X ^ 5 - C 4 * X + C 2 : ℚ[X]).map (algebraMap ℚ ℂ)).Splits) :=
    Gal.splits_ℚ_ℂ
  have hbij : Function.Bijective (Gal.galActionHom (X ^ 5 - C 4 * X + C 2 : ℚ[X]) ℂ) :=
    Gal.galActionHom_bijective_of_prime_degree' phi_irred (by rw [phi_natDegree]; norm_num)
      (by rw [phi_card_complex]; have := phi_card_real_le; omega)
      (by rw [phi_card_complex]; have := phi_card_real_ge; omega)
  have hperm : Group.IsSolvable (Equiv.Perm ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℂ)) :=
    Group.isSolvable_of_surjective hbij.2
  refine Equiv.Perm.not_isSolvable _ ?_ hperm
  rw [Cardinal.mk_fintype, phi_card_complex]
  norm_num

lemma not_solvable_quintic (x : ℂ) (hx : aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0) :
    x ∉ solvableByRad ℚ ℂ := fun hmem =>
  phi_gal_not_solvable (isSolvable_gal_of_irreducible hmem phi_irred hx)

theorem OMA.solution : type_of% @OMA.S_mo_348251.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Chebyshev.natDegree_T]; simp
  · intro x hx hexp
    exact not_solvable_quintic x hx (hexp _ closed_cheb)
  · intro a x hx hexp
    exact not_solvable_quintic x hx (hexp _ (closed_dickson a))
