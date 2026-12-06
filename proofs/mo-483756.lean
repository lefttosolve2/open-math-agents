import OMAStatements.S_mo_483756

-- Problem: When is the set of inert primes of a number field described by congruence relations? (mo-483756)
-- Upstream: statements/mo-483756.lean (declaration OMA.S_mo_483756.main)
-- Credit: @eoin-or

open Polynomial

namespace Mo483756Proof

private noncomputable def fZ : Polynomial ℤ := X ^ 4 - C 2

private noncomputable def fQ : Polynomial ℚ := X ^ 4 - C 2

private lemma fZ_monic : fZ.Monic := by
  unfold fZ
  exact (monic_X_pow 4).sub_of_left (by rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide))

private lemma fQ_monic : fQ.Monic := by
  unfold fQ
  exact (monic_X_pow 4).sub_of_left (by rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide))

private lemma fZ_natDegree : fZ.natDegree = 4 := by
  unfold fZ
  have hlt : (C (2 : ℤ)).natDegree < (X ^ 4 : Polynomial ℤ).natDegree := by simp
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma fQ_natDegree : fQ.natDegree = 4 := by
  unfold fQ
  have hlt : (C (2 : ℚ)).natDegree < (X ^ 4 : Polynomial ℚ).natDegree := by simp
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma fQ_ne_zero : fQ ≠ 0 := fQ_monic.ne_zero

private lemma fZ_map_eq_fQ : fZ.map (algebraMap ℤ ℚ) = fQ := by
  unfold fZ fQ
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp

private lemma fZ_irreducible : Irreducible fZ := by
  have hP : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span ({(2 : ℤ)} : Set ℤ)) hP
  · rw [fZ_monic.leadingCoeff]
    intro h1
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · intro n hn
    have hdeg : fZ.degree = (4 : ℕ) := by
      rw [degree_eq_natDegree fZ_monic.ne_zero, fZ_natDegree]
    rw [hdeg] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    unfold fZ
    interval_cases n
    · simp
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
  · rw [degree_eq_natDegree fZ_monic.ne_zero, fZ_natDegree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    unfold fZ
    simp
  · exact fZ_monic.isPrimitive

private lemma fQ_irreducible : Irreducible fQ := by
  rw [← fZ_map_eq_fQ]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map fZ_monic.isPrimitive).mp
    fZ_irreducible

private abbrev K4 : Type := AdjoinRoot fQ

private instance : Fact (Irreducible fQ) := ⟨fQ_irreducible⟩

private noncomputable def pbK4 : PowerBasis ℚ K4 := AdjoinRoot.powerBasis fQ_ne_zero

private instance : NumberField K4 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K4).injective
  to_finiteDimensional := Module.Finite.of_basis pbK4.basis

private noncomputable def α : K4 := AdjoinRoot.root fQ

private lemma α_pow_four : α ^ 4 = 2 := by
  have h : Polynomial.eval₂ (algebraMap ℚ K4) α fQ = 0 := AdjoinRoot.eval₂_root fQ
  simp only [fQ, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [map_ofNat] at h
  exact sub_eq_zero.mp h

private lemma α_isIntegral : IsIntegral ℤ α := by
  refine ⟨fZ, fZ_monic, ?_⟩
  unfold fZ
  simp [α_pow_four]

private noncomputable def αO : NumberField.RingOfIntegers K4 := ⟨α, α_isIntegral⟩

private lemma αO_val : (αO : K4) = α := rfl

private lemma αO_pow_four : αO ^ 4 = 2 := by
  apply Subtype.ext
  change α ^ 4 = 2
  exact α_pow_four

/-! ### Part 1: `K4` is not Galois over `ℚ` -/

private lemma not_isGalois_K4 : ¬ IsGalois ℚ K4 := by
  intro hG
  have hsplitsK : ((minpoly ℚ α).map (algebraMap ℚ K4)).Splits := Normal.splits hG.to_normal α
  have hmin : minpoly ℚ α = fQ := by
    have h1 := AdjoinRoot.minpoly_root fQ_ne_zero
    rw [fQ_monic.leadingCoeff, inv_one, map_one, mul_one] at h1
    exact h1
  rw [hmin] at hsplitsK
  let r : ℝ := Real.sqrt (Real.sqrt 2)
  have hr2 : r ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have hr4 : r ^ 4 = 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt 2) ^ 2 := by rw [hr2]
      _ = 2 := Real.sq_sqrt (by norm_num)
  let emb : K4 →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
    unfold fQ
    simp [hr4])
  have hemb_comp : emb.comp (algebraMap ℚ K4) = algebraMap ℚ ℝ := by
    ext q
    simp [emb]
  have hsplitsR : (fQ.map (algebraMap ℚ ℝ)).Splits := by
    have hm := hsplitsK.map emb
    rwa [Polynomial.map_map, hemb_comp] at hm
  let qR : Polynomial ℝ := X ^ 2 + C (Real.sqrt 2)
  have hdvd : qR ∣ fQ.map (algebraMap ℚ ℝ) := by
    refine ⟨X ^ 2 - C (Real.sqrt 2), ?_⟩
    have hsq : C (Real.sqrt 2) * C (Real.sqrt 2) = C (2 : ℝ) := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
    have hmap : fQ.map (algebraMap ℚ ℝ) = X ^ 4 - C (2 : ℝ) := by
      unfold fQ
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      simp
    rw [hmap]
    dsimp [qR]
    calc X ^ 4 - C (2 : ℝ) = X ^ 4 - C (Real.sqrt 2) * C (Real.sqrt 2) := by rw [hsq]
      _ = (X ^ 2 + C (Real.sqrt 2)) * (X ^ 2 - C (Real.sqrt 2)) := by ring
  have hfR_ne : fQ.map (algebraMap ℚ ℝ) ≠ 0 := (fQ_monic.map (algebraMap ℚ ℝ)).ne_zero
  have hq_splits : qR.Splits := hsplitsR.of_dvd hfR_ne hdvd
  have hq_deg : qR.degree ≠ 0 := by
    have hnd : qR.natDegree = 2 := by
      unfold qR
      have hlt : (C (Real.sqrt 2)).natDegree < (X ^ 2 : Polynomial ℝ).natDegree := by simp
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]
    decide
  obtain ⟨s, hs⟩ := hq_splits.exists_eval_eq_zero hq_deg
  simp only [qR, eval_add, eval_pow, eval_X, eval_C] at hs
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [sq_nonneg s]

/-! ### Part 2: `2` is not inert in `𝓞 K4` -/

private lemma not_inert_two :
    ¬ (Ideal.span ({(2 : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4))).IsPrime := by
  intro hP
  have hmem4 : αO ^ 4 ∈ Ideal.span ({(2 : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4)) := by
    rw [αO_pow_four]
    exact Ideal.subset_span rfl
  have hmem : αO ∈ Ideal.span ({(2 : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4)) := hP.mem_of_pow_mem 4 hmem4
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨β, hβ⟩ := hmem
  have h2eq : (2 : NumberField.RingOfIntegers K4) = 2 * (8 * β ^ 4) := by
    calc (2 : NumberField.RingOfIntegers K4) = αO ^ 4 := αO_pow_four.symm
      _ = (2 * β) ^ 4 := by rw [hβ]
      _ = 2 * (8 * β ^ 4) := by ring
  have h2ne : (2 : NumberField.RingOfIntegers K4) ≠ 0 := by norm_num
  have h1eq : (1 : NumberField.RingOfIntegers K4) = 8 * β ^ 4 := by
    apply mul_left_cancel₀ h2ne
    simpa [mul_one] using h2eq
  have h1mem : (1 : NumberField.RingOfIntegers K4) ∈ Ideal.span
      ({(2 : NumberField.RingOfIntegers K4)} : Set (NumberField.RingOfIntegers K4)) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨4 * β ^ 4, by rw [h1eq]; ring⟩
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)

/-! ### Part 3: Trace calculation and `8 • 𝓞 K4 ⊆ ℤ[α]` -/

private noncomputable def b4 : Module.Basis (Fin 4) ℚ K4 :=
  pbK4.basis.reindex (finCongr fQ_natDegree)

private lemma b4_apply (i : Fin 4) : b4 i = α ^ (i : ℕ) := by
  simp only [b4, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change (AdjoinRoot.powerBasis fQ_ne_zero).gen ^ (i : ℕ) = α ^ (i : ℕ)
  rw [AdjoinRoot.powerBasis_gen]
  rfl

private lemma b4_repr_self (i j : Fin 4) : b4.repr (b4 i) j = if i = j then 1 else 0 := by
  rw [b4.repr_self, Finsupp.single_apply]

private lemma fin4_val_3 : ((3 : Fin 4) : ℕ) = 3 := rfl

private lemma trace_b4_0 : Algebra.trace ℚ K4 (1 : K4) = 4 := by
  rw [Algebra.trace_eq_matrix_trace b4, Matrix.trace]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, one_mul, b4_repr_self,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma trace_b4_1 : Algebra.trace ℚ K4 α = 0 := by
  rw [Algebra.trace_eq_matrix_trace b4, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h0 : α * b4 0 = b4 1 := by simp [b4_apply]
  have h1 : α * b4 1 = b4 2 := by simp [b4_apply, sq]
  have h2 : α * b4 2 = b4 3 := by simp [b4_apply]; ring
  have h3 : α * b4 3 = (2 : ℚ) • b4 0 := by
    simp only [b4_apply, fin4_val_3, Fin.val_zero, pow_zero]
    calc α * α ^ 3 = α ^ 4 := by ring
      _ = 2 := α_pow_four
      _ = (2 : ℚ) • (1 : K4) := by simp [Algebra.smul_def]
  rw [h0, h1, h2, h3, map_smul]
  simp

private lemma trace_b4_2 : Algebra.trace ℚ K4 (α ^ 2) = 0 := by
  rw [Algebra.trace_eq_matrix_trace b4, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h0 : α ^ 2 * b4 0 = b4 2 := by simp [b4_apply]
  have h1 : α ^ 2 * b4 1 = b4 3 := by simp [b4_apply]; ring
  have h2 : α ^ 2 * b4 2 = (2 : ℚ) • b4 0 := by
    simp only [b4_apply, Fin.val_two, Fin.val_zero, pow_zero]
    calc α ^ 2 * α ^ 2 = α ^ 4 := by ring
      _ = 2 := α_pow_four
      _ = (2 : ℚ) • (1 : K4) := by simp [Algebra.smul_def]
  have h3 : α ^ 2 * b4 3 = (2 : ℚ) • b4 1 := by
    simp only [b4_apply, fin4_val_3, Fin.val_one, pow_one]
    calc α ^ 2 * α ^ 3 = α ^ 4 * α := by ring
      _ = 2 * α := by rw [α_pow_four]
      _ = (2 : ℚ) • α := by simp [Algebra.smul_def]
  rw [h0, h1, h2, h3, map_smul, map_smul]
  simp

private lemma trace_b4_3 : Algebra.trace ℚ K4 (α ^ 3) = 0 := by
  rw [Algebra.trace_eq_matrix_trace b4, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h0 : α ^ 3 * b4 0 = b4 3 := by simp [b4_apply]
  have h1 : α ^ 3 * b4 1 = (2 : ℚ) • b4 0 := by
    simp only [b4_apply, Fin.val_one, Fin.val_zero, pow_zero, pow_one]
    calc α ^ 3 * α = α ^ 4 := by ring
      _ = 2 := α_pow_four
      _ = (2 : ℚ) • (1 : K4) := by simp [Algebra.smul_def]
  have h2 : α ^ 3 * b4 2 = (2 : ℚ) • b4 1 := by
    simp only [b4_apply, Fin.val_two, Fin.val_one, pow_one]
    calc α ^ 3 * α ^ 2 = α ^ 4 * α := by ring
      _ = 2 * α := by rw [α_pow_four]
      _ = (2 : ℚ) • α := by simp [Algebra.smul_def]
  have h3 : α ^ 3 * b4 3 = (2 : ℚ) • b4 2 := by
    simp only [b4_apply, fin4_val_3, Fin.val_two]
    calc α ^ 3 * α ^ 3 = α ^ 4 * α ^ 2 := by ring
      _ = 2 * α ^ 2 := by rw [α_pow_four]
      _ = (2 : ℚ) • α ^ 2 := by simp [Algebra.smul_def]
  rw [h0, h1, h2, h3, map_smul, map_smul, map_smul]
  simp

private lemma rat_isIntegral_int {q : ℚ} (hq : IsIntegral ℤ q) : ∃ z : ℤ, (z : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.mp hq

private lemma eight_mul_mem_adjoin (x : NumberField.RingOfIntegers K4) :
    ∃ a : Fin 4 → ℤ, (8 : NumberField.RingOfIntegers K4) * x =
      ∑ i : Fin 4, (a i : NumberField.RingOfIntegers K4) * αO ^ (i : ℕ) := by
  let c : Fin 4 → ℚ := fun i => b4.repr (x : K4) i
  have hx : (x : K4) = c 0 • (1 : K4) + c 1 • α + c 2 • α ^ 2 + c 3 • α ^ 3 := by
    have hsum := (b4.sum_repr (x : K4)).symm
    rw [Fin.sum_univ_four] at hsum
    simpa only [c, b4_apply, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_3,
      pow_zero, pow_one] using hsum
  have htr0 : Algebra.trace ℚ K4 (x : K4) = 4 * c 0 := by
    rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      trace_b4_0, trace_b4_1, trace_b4_2, trace_b4_3]
    simp only [smul_eq_mul]
    ring
  have htr1 : Algebra.trace ℚ K4 (α ^ 3 * (x : K4)) = 8 * c 1 := by
    have hmul : α ^ 3 * (x : K4) =
        (2 * c 1) • (1 : K4) + (2 * c 2) • α + (2 * c 3) • α ^ 2 + c 0 • α ^ 3 := by
      rw [hx]
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      calc α ^ 3 * (algebraMap ℚ K4 (c 0) * 1 + algebraMap ℚ K4 (c 1) * α +
            algebraMap ℚ K4 (c 2) * α ^ 2 + algebraMap ℚ K4 (c 3) * α ^ 3)
          = algebraMap ℚ K4 (c 0) * α ^ 3 + algebraMap ℚ K4 (c 1) * α ^ 4 +
            algebraMap ℚ K4 (c 2) * (α ^ 4 * α) + algebraMap ℚ K4 (c 3) * (α ^ 4 * α ^ 2) := by
              ring
        _ = 2 * algebraMap ℚ K4 (c 1) * 1 + 2 * algebraMap ℚ K4 (c 2) * α +
            2 * algebraMap ℚ K4 (c 3) * α ^ 2 + algebraMap ℚ K4 (c 0) * α ^ 3 := by
              rw [α_pow_four]; ring
    rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      trace_b4_0, trace_b4_1, trace_b4_2, trace_b4_3]
    simp only [smul_eq_mul]
    ring
  have htr2 : Algebra.trace ℚ K4 (α ^ 2 * (x : K4)) = 8 * c 2 := by
    have hmul : α ^ 2 * (x : K4) =
        (2 * c 2) • (1 : K4) + (2 * c 3) • α + c 0 • α ^ 2 + c 1 • α ^ 3 := by
      rw [hx]
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      calc α ^ 2 * (algebraMap ℚ K4 (c 0) * 1 + algebraMap ℚ K4 (c 1) * α +
            algebraMap ℚ K4 (c 2) * α ^ 2 + algebraMap ℚ K4 (c 3) * α ^ 3)
          = algebraMap ℚ K4 (c 0) * α ^ 2 + algebraMap ℚ K4 (c 1) * α ^ 3 +
            algebraMap ℚ K4 (c 2) * α ^ 4 + algebraMap ℚ K4 (c 3) * (α ^ 4 * α) := by ring
        _ = 2 * algebraMap ℚ K4 (c 2) * 1 + 2 * algebraMap ℚ K4 (c 3) * α +
            algebraMap ℚ K4 (c 0) * α ^ 2 + algebraMap ℚ K4 (c 1) * α ^ 3 := by
              rw [α_pow_four]; ring
    rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      trace_b4_0, trace_b4_1, trace_b4_2, trace_b4_3]
    simp only [smul_eq_mul]
    ring
  have htr3 : Algebra.trace ℚ K4 (α * (x : K4)) = 8 * c 3 := by
    have hmul : α * (x : K4) =
        (2 * c 3) • (1 : K4) + c 0 • α + c 1 • α ^ 2 + c 2 • α ^ 3 := by
      rw [hx]
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      calc α * (algebraMap ℚ K4 (c 0) * 1 + algebraMap ℚ K4 (c 1) * α +
            algebraMap ℚ K4 (c 2) * α ^ 2 + algebraMap ℚ K4 (c 3) * α ^ 3)
          = algebraMap ℚ K4 (c 0) * α + algebraMap ℚ K4 (c 1) * α ^ 2 +
            algebraMap ℚ K4 (c 2) * α ^ 3 + algebraMap ℚ K4 (c 3) * α ^ 4 := by ring
        _ = 2 * algebraMap ℚ K4 (c 3) * 1 + algebraMap ℚ K4 (c 0) * α +
            algebraMap ℚ K4 (c 1) * α ^ 2 + algebraMap ℚ K4 (c 2) * α ^ 3 := by
              rw [α_pow_four]; ring
    rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      trace_b4_0, trace_b4_1, trace_b4_2, trace_b4_3]
    simp only [smul_eq_mul]
    ring
  obtain ⟨z0, hz0⟩ := rat_isIntegral_int (Algebra.isIntegral_trace x.isIntegral_coe)
  obtain ⟨a1, ha1⟩ := rat_isIntegral_int
    (Algebra.isIntegral_trace ((αO ^ 3 * x).isIntegral_coe))
  obtain ⟨a2, ha2⟩ := rat_isIntegral_int
    (Algebra.isIntegral_trace ((αO ^ 2 * x).isIntegral_coe))
  obtain ⟨a3, ha3⟩ := rat_isIntegral_int
    (Algebra.isIntegral_trace ((αO * x).isIntegral_coe))
  change (z0 : ℚ) = Algebra.trace ℚ K4 (x : K4) at hz0
  change (a1 : ℚ) = Algebra.trace ℚ K4 (α ^ 3 * (x : K4)) at ha1
  change (a2 : ℚ) = Algebra.trace ℚ K4 (α ^ 2 * (x : K4)) at ha2
  change (a3 : ℚ) = Algebra.trace ℚ K4 (α * (x : K4)) at ha3
  have ha0 : ((2 * z0 : ℤ) : ℚ) = 8 * c 0 := by
    rw [htr0] at hz0
    push_cast
    linarith
  rw [htr1] at ha1
  rw [htr2] at ha2
  rw [htr3] at ha3
  refine ⟨![2 * z0, a1, a2, a3], ?_⟩
  apply Subtype.ext
  change (8 : K4) * (x : K4) = ∑ i : Fin 4, ((![2 * z0, a1, a2, a3] i : ℤ) : K4) * α ^ (i : ℕ)
  rw [Fin.sum_univ_four, hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_3, pow_zero, pow_one, mul_one,
    Algebra.smul_def]
  have hcast : ∀ (z : ℤ), (z : K4) = algebraMap ℚ K4 (z : ℚ) := fun z => by simp
  rw [hcast, hcast, hcast, hcast, ha0, ha1, ha2, ha3]
  simp only [map_mul, map_ofNat]
  rw [mul_add, mul_add, mul_add]
  ac_rfl

/-! ### Part 4: Quotient isomorphism for odd prime `p` -/

private noncomputable def zmodToQuot (p : ℕ) [Fact p.Prime] :
    ZMod p →+* NumberField.RingOfIntegers K4 ⧸
      Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4)) where
  toFun a := ((a.val : ℕ) : NumberField.RingOfIntegers K4 ⧸
      Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4)))
  map_one' := by
    rw [ZMod.val_one p]
    simp
  map_zero' := by simp
  map_add' a b := by
    have hp0 : (p : NumberField.RingOfIntegers K4 ⧸
        Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
          Set (NumberField.RingOfIntegers K4))) = 0 := by
      change Ideal.Quotient.mk _ (p : NumberField.RingOfIntegers K4) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [ZMod.val_add]
    have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (Nat.div_add_mod _ p).symm
    have hc := congrArg (fun n : ℕ => (n : NumberField.RingOfIntegers K4 ⧸
        Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
          Set (NumberField.RingOfIntegers K4)))) hdiv
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hp0, zero_mul, zero_add] at hc
    exact hc.symm
  map_mul' a b := by
    have hp0 : (p : NumberField.RingOfIntegers K4 ⧸
        Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
          Set (NumberField.RingOfIntegers K4))) = 0 := by
      change Ideal.Quotient.mk _ (p : NumberField.RingOfIntegers K4) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [ZMod.val_mul]
    have hdiv : a.val * b.val = p * ((a.val * b.val) / p) + (a.val * b.val) % p :=
      (Nat.div_add_mod _ p).symm
    have hc := congrArg (fun n : ℕ => (n : NumberField.RingOfIntegers K4 ⧸
        Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
          Set (NumberField.RingOfIntegers K4)))) hdiv
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hp0, zero_mul, zero_add] at hc
    exact hc.symm

private lemma zmodToQuot_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) :
    zmodToQuot p (z : ZMod p) = (z : NumberField.RingOfIntegers K4 ⧸
      Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4))) :=
  map_intCast (zmodToQuot p) z

private noncomputable def phiMod (p : ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) →+* NumberField.RingOfIntegers K4 ⧸
      Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4)) :=
  Polynomial.eval₂RingHom (zmodToQuot p) (Ideal.Quotient.mk _ αO)

private lemma eight_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (8 : ZMod p) ≠ 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hge := hp.out.two_le
    omega
  have h8 : (8 : ZMod p) = (2 : ZMod p) ^ 3 := by norm_num
  rw [h8]
  exact pow_ne_zero 3 h2ne

private lemma phiMod_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (phiMod p) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := eight_mul_mem_adjoin x
  let u : ZMod p := (8 : ZMod p)⁻¹
  let q : Polynomial (ZMod p) := C u * ∑ i : Fin 4, C (a i : ZMod p) * X ^ (i : ℕ)
  refine ⟨q, ?_⟩
  have hq : phiMod p q = zmodToQuot p u *
      Ideal.Quotient.mk _ (∑ i : Fin 4, (a i : NumberField.RingOfIntegers K4) * αO ^ (i : ℕ)) := by
    simp only [q, phiMod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      map_sum, map_mul, map_intCast, map_pow]
  rw [hq, ← ha, map_mul, map_ofNat]
  have hu8 : zmodToQuot p u * (8 : NumberField.RingOfIntegers K4 ⧸ _) = 1 := by
    have h8eq : (8 : NumberField.RingOfIntegers K4 ⧸ _) = zmodToQuot p (8 : ZMod p) :=
      (map_ofNat (zmodToQuot p) 8).symm
    rw [h8eq, ← map_mul]
    simp [u, inv_mul_cancel₀ (eight_ne_zero_zmod hp2)]
  rw [← mul_assoc, hu8, one_mul]

private lemma phiMod_ker {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    RingHom.ker (phiMod p) = Ideal.span ({X ^ 4 - C (2 : ZMod p)} : Set (Polynomial (ZMod p))) := by
  let g : Polynomial (ZMod p) := X ^ 4 - C (2 : ZMod p)
  have hg_monic : g.Monic :=
    (monic_X_pow 4).sub_of_left (by rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide))
  have hg_deg : g.natDegree = 4 := by
    unfold g
    have hlt : (C (2 : ZMod p)).natDegree < (X ^ 4 : Polynomial (ZMod p)).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hphi_g : phiMod p g = 0 := by
    simp only [g, phiMod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [← map_pow, αO_pow_four, map_ofNat, map_ofNat, sub_self]
  apply le_antisymm
  · intro q hq
    rw [RingHom.mem_ker] at hq
    rw [Ideal.mem_span_singleton]
    have hdiv := Polynomial.modByMonic_add_div q g
    let r := q %ₘ g
    have hr_ker : phiMod p r = 0 := by
      have h1 : phiMod p r + phiMod p g * phiMod p (q /ₘ g) = 0 := by
        rw [← map_mul, ← map_add, hdiv, hq]
      rw [hphi_g, zero_mul, add_zero] at h1
      exact h1
    suffices hr0 : r = 0 by
      refine ⟨q /ₘ g, ?_⟩
      calc q = r + g * (q /ₘ g) := hdiv.symm
        _ = g * (q /ₘ g) := by rw [hr0, zero_add]
    by_contra hrne
    have hg_ne1 : g ≠ 1 := by
      intro h1
      have hd := congrArg natDegree h1
      simp [hg_deg] at hd
    have hrdeg : r.natDegree < 4 := by
      rw [← hg_deg]
      exact Polynomial.natDegree_modByMonic_lt q hg_monic hg_ne1
    have hr_sum : r = ∑ i : Fin 4, C (r.coeff (i : ℕ)) * X ^ (i : ℕ) := by
      ext n
      rw [finsetSum_coeff]
      by_cases hn : n < 4
      · simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro b _ hb
          have hne : n ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    let z : Fin 4 → ℤ := fun i => (r.coeff (i : ℕ)).val
    let y : NumberField.RingOfIntegers K4 :=
      ∑ i : Fin 4, (z i : NumberField.RingOfIntegers K4) * αO ^ (i : ℕ)
    let Ip : Ideal (NumberField.RingOfIntegers K4) :=
      Ideal.span ({(p : NumberField.RingOfIntegers K4)} : Set (NumberField.RingOfIntegers K4))
    have hy_mod : Ideal.Quotient.mk Ip y = 0 := by
      have hpy : Ideal.Quotient.mk Ip y = phiMod p r := by
        conv_rhs => rw [hr_sum]
        simp only [y, Ip, phiMod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, map_sum, map_mul, map_intCast, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
      rw [hpy, hr_ker]
    rw [Ideal.Quotient.eq_zero_iff_mem] at hy_mod
    change y ∈ Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4)) at hy_mod
    rw [Ideal.mem_span_singleton] at hy_mod
    obtain ⟨x, hx⟩ := hy_mod
    obtain ⟨a, ha⟩ := eight_mul_mem_adjoin x
    have h8y : (8 : NumberField.RingOfIntegers K4) * y =
        (p : NumberField.RingOfIntegers K4) *
          (∑ i : Fin 4, (a i : NumberField.RingOfIntegers K4) * αO ^ (i : ℕ)) := by
      rw [← ha, hx]; ring
    have h8yK : ∑ i : Fin 4, (8 * z i : ℚ) • b4 i = ∑ i : Fin 4, ((p : ℤ) * a i : ℚ) • b4 i := by
      have hK := congrArg (fun t : NumberField.RingOfIntegers K4 => (t : K4)) h8y
      simp only [y, Finset.mul_sum] at hK
      have hL : ∑ i : Fin 4, (8 * z i : ℚ) • b4 i =
          ∑ i : Fin 4, (8 : K4) * ((z i : K4) * α ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [b4_apply, Algebra.smul_def]
        simp [mul_assoc]
      have hR : ∑ i : Fin 4, ((p : ℤ) * a i : ℚ) • b4 i =
          ∑ i : Fin 4, (p : K4) * ((a i : K4) * α ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [b4_apply, Algebra.smul_def]
        simp [mul_assoc]
      rw [hL, hR]
      simpa [αO_val, map_ofNat] using hK
    have hcoeff_zero : ∀ i : Fin 4, r.coeff (i : ℕ) = 0 := by
      intro i
      have hcoord := congrArg (fun v => b4.repr v i) h8yK
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, b4_repr_self, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
      have hint : (8 : ℤ) * z i = (p : ℤ) * a i := by exact_mod_cast hcoord
      have hmod : (((8 : ℤ) * z i : ℤ) : ZMod p) = (((p : ℤ) * a i : ℤ) : ZMod p) :=
        congrArg Int.cast hint
      have hzero : (8 : ZMod p) * r.coeff (i : ℕ) = 0 := by
        simpa [z] using hmod
      exact (mul_eq_zero.mp hzero).resolve_left (eight_ne_zero_zmod hp2)
    apply hrne
    rw [hr_sum]
    simp [hcoeff_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hphi_g

private lemma inert_iff_irreducible_mod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4))).IsPrime ↔
      Irreducible (X ^ 4 - C (2 : ZMod p) : Polynomial (ZMod p)) := by
  let g : Polynomial (ZMod p) := X ^ 4 - C (2 : ZMod p)
  have hg_ne : g ≠ 0 :=
    ((monic_X_pow 4).sub_of_left (by rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide))).ne_zero
  let e1 := RingHom.quotientKerEquivOfSurjective (phiMod_surjective (p := p) hp2)
  let e2 := Ideal.quotEquivOfEq (phiMod_ker (p := p) hp2)
  let e : (Polynomial (ZMod p) ⧸ Ideal.span ({g} : Set (Polynomial (ZMod p)))) ≃+*
      (NumberField.RingOfIntegers K4 ⧸ Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4))) := e2.symm.trans e1
  rw [← Ideal.Quotient.isDomain_iff_prime, ← e.toMulEquiv.isDomain_iff,
    Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hg_ne,
    ← UniqueFactorizationMonoid.irreducible_iff_prime]

/-! ### Part 5: Irreducibility of `X^4 - 2` over `𝔽_p` iff `p ≡ 5 (mod 8)` -/

private lemma irred_X4_sub_2_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Irreducible (X ^ 4 - C (2 : ZMod p) : Polynomial (ZMod p)) ↔ (p : ZMod 8) = 5 := by
  let g : Polynomial (ZMod p) := X ^ 4 - C (2 : ZMod p)
  have hg_monic : g.Monic :=
    (monic_X_pow 4).sub_of_left (by rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide))
  have hg_deg : g.natDegree = 4 := by
    unfold g
    have hlt : (C (2 : ZMod p)).natDegree < (X ^ 4 : Polynomial (ZMod p)).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hp_odd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hmod8_iff : (p : ZMod 8) = 5 ↔ p % 8 = 5 := by
    constructor
    · intro h
      have h1 : (p : ZMod 8).val = (5 : ZMod 8).val := congrArg ZMod.val h
      have h5 : (5 : ZMod 8).val = 5 := by decide
      rw [ZMod.val_natCast, h5] at h1
      exact h1
    · intro h
      rw [← Nat.mod_add_div p 8, h]
      push_cast
      have h8 : (8 : ZMod 8) = 0 := by decide
      simp [h8]
  rw [hmod8_iff]
  have h2sq : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := ZMod.exists_sq_eq_two_iff hp2
  have hm1sq : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff
  have hleg_sq : ∀ a : ℤ, (a : ZMod p) ≠ 0 →
      (IsSquare (a : ZMod p) ↔ legendreSym p a = 1) := fun a ha => by
    rw [legendreSym.eq_one_iff p ha]
  have hleg_nsq : ∀ a : ℤ, (a : ZMod p) ≠ 0 →
      (¬ IsSquare (a : ZMod p) ↔ legendreSym p a = -1) := fun a ha => by
    rw [legendreSym.eq_neg_one_iff p]
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.out.two_le
    omega
  have hm1ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have hm2ne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    apply h2ne
    have hneg : ((2 : ℤ) : ZMod p) = -((-2 : ℤ) : ZMod p) := by push_cast; ring
    rw [hneg, h, neg_zero]
  constructor
  · intro hirr
    by_contra hne5
    have hcases : p % 8 = 1 ∨ p % 8 = 7 ∨ p % 8 = 3 := by omega
    have hreducible_of_sq2 : IsSquare (2 : ZMod p) → False := by
      intro hsq
      obtain ⟨b, hb⟩ := hsq
      have hfac : g = (X ^ 2 - C b) * (X ^ 2 + C b) := by
        unfold g
        have hbb : C b * C b = C (2 : ZMod p) := by rw [← map_mul, ← hb]
        linear_combination hbb
      have hu1 : ¬ IsUnit (X ^ 2 - C b : Polynomial (ZMod p)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2d : (X ^ 2 - C b : Polynomial (ZMod p)).natDegree = 2 := by
          have hlt : (C b).natDegree < (X ^ 2 : Polynomial (ZMod p)).natDegree := by simp
          rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        omega
      have hu2 : ¬ IsUnit (X ^ 2 + C b : Polynomial (ZMod p)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2d : (X ^ 2 + C b : Polynomial (ZMod p)).natDegree = 2 := by
          have hlt : (C b).natDegree < (X ^ 2 : Polynomial (ZMod p)).natDegree := by simp
          rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        omega
      rcases hirr.isUnit_or_isUnit hfac with h | h
      · exact hu1 h
      · exact hu2 h
    rcases hcases with h1 | h7 | h3
    · exact hreducible_of_sq2 (h2sq.mpr (Or.inl h1))
    · exact hreducible_of_sq2 (h2sq.mpr (Or.inr h7))
    · have h2nsq : ¬ IsSquare (2 : ZMod p) := by rw [h2sq]; omega
      have hm1nsq : ¬ IsSquare (-1 : ZMod p) := by rw [hm1sq]; omega
      have hleg2 : legendreSym p 2 = -1 := (hleg_nsq 2 h2ne).mp (by simpa using h2nsq)
      have hlegm1 : legendreSym p (-1) = -1 := (hleg_nsq (-1) hm1ne).mp (by simpa using hm1nsq)
      have hlegm2 : legendreSym p (-2) = 1 := by
        rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul, hlegm1, hleg2]
        norm_num
      obtain ⟨d0, hd0⟩ := (hleg_sq (-2) hm2ne).mpr hlegm2
      have hd0_sq : d0 * d0 = (-2 : ZMod p) := by simpa using hd0.symm
      have hd0_ne : d0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hd0_sq
        exact hm2ne (by simpa using hd0_sq.symm)
      have h2d_ne : (2 : ZMod p) * d0 ≠ 0 := mul_ne_zero (by simpa using h2ne) hd0_ne
      have hex_d : ∃ d c : ZMod p, d * d = -2 ∧ c * c = 2 * d := by
        by_cases hsq : IsSquare ((2 : ZMod p) * d0)
        · obtain ⟨c, hc⟩ := hsq
          exact ⟨d0, c, hd0_sq, hc.symm⟩
        · have hneg_sq : IsSquare ((2 : ZMod p) * (-d0)) := by
            let m : ℤ := ((2 : ZMod p) * d0).val
            have hm_cast : (m : ZMod p) = (2 : ZMod p) * d0 := by simp [m]
            have hm_ne : (m : ZMod p) ≠ 0 := by rw [hm_cast]; exact h2d_ne
            have hlegm : legendreSym p m = -1 := (hleg_nsq m hm_ne).mp (by rw [hm_cast]; exact hsq)
            have hleg_neg : legendreSym p (-m) = 1 := by
              rw [show (-m : ℤ) = (-1) * m by ring, legendreSym.mul, hlegm1, hlegm]
              norm_num
            have hnm_ne : ((-m : ℤ) : ZMod p) ≠ 0 := by
              rw [Int.cast_neg, hm_cast, neg_ne_zero]; exact h2d_ne
            have h := (hleg_sq (-m) hnm_ne).mpr hleg_neg
            have hcast : ((-m : ℤ) : ZMod p) = (2 : ZMod p) * (-d0) := by
              rw [Int.cast_neg, hm_cast]; ring
            rwa [hcast] at h
          obtain ⟨c, hc⟩ := hneg_sq
          exact ⟨-d0, c, by rw [neg_mul_neg, hd0_sq], hc.symm⟩
      obtain ⟨d, c, hdd, hcc⟩ := hex_d
      have hfac : g = (X ^ 2 + C c * X + C d) * (X ^ 2 - C c * X + C d) := by
        unfold g
        have h1 : C d * C d = -C (2 : ZMod p) := by rw [← map_mul, hdd, map_neg]
        have h2 : C c * C c = 2 * C d := by
          rw [← map_mul, hcc, map_mul, map_ofNat]
        linear_combination -h1 + X ^ 2 * h2
      have hu1 : ¬ IsUnit (X ^ 2 + C c * X + C d : Polynomial (ZMod p)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2d : (X ^ 2 + C c * X + C d : Polynomial (ZMod p)).natDegree = 2 := by
          have hlt1 : (C c * X).natDegree < (X ^ 2 : Polynomial (ZMod p)).natDegree := by
            calc (C c * X).natDegree ≤ (C c).natDegree + X.natDegree := natDegree_mul_le
              _ = 0 + 1 := by simp
              _ < 2 := by norm_num
              _ = (X ^ 2 : Polynomial (ZMod p)).natDegree := by simp
          have h12 : (X ^ 2 + C c * X : Polynomial (ZMod p)).natDegree = 2 := by
            rw [natDegree_add_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
          have hlt2 : (C d).natDegree < (X ^ 2 + C c * X : Polynomial (ZMod p)).natDegree := by
            rw [h12]; simp
          rw [natDegree_add_eq_left_of_natDegree_lt hlt2, h12]
        omega
      have hu2 : ¬ IsUnit (X ^ 2 - C c * X + C d : Polynomial (ZMod p)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2d : (X ^ 2 - C c * X + C d : Polynomial (ZMod p)).natDegree = 2 := by
          have hlt1 : (C c * X).natDegree < (X ^ 2 : Polynomial (ZMod p)).natDegree := by
            calc (C c * X).natDegree ≤ (C c).natDegree + X.natDegree := natDegree_mul_le
              _ = 0 + 1 := by simp
              _ < 2 := by norm_num
              _ = (X ^ 2 : Polynomial (ZMod p)).natDegree := by simp
          have h12 : (X ^ 2 - C c * X : Polynomial (ZMod p)).natDegree = 2 := by
            rw [natDegree_sub_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
          have hlt2 : (C d).natDegree < (X ^ 2 - C c * X : Polynomial (ZMod p)).natDegree := by
            rw [h12]; simp
          rw [natDegree_add_eq_left_of_natDegree_lt hlt2, h12]
        omega
      rcases hirr.isUnit_or_isUnit hfac with h | h
      · exact hu1 h
      · exact hu2 h
  · intro hp5
    have h2nsq : ¬ IsSquare (2 : ZMod p) := by rw [h2sq]; omega
    have hm1sq' : IsSquare (-1 : ZMod p) := by rw [hm1sq]; omega
    have hleg2 : legendreSym p 2 = -1 := (hleg_nsq 2 h2ne).mp (by simpa using h2nsq)
    have hlegm1 : legendreSym p (-1) = 1 := (hleg_sq (-1) hm1ne).mp (by simpa using hm1sq')
    have hlegm2 : legendreSym p (-2) = -1 := by
      rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul, hlegm1, hleg2]
      norm_num
    have hm2nsq : ¬ IsSquare (-2 : ZMod p) := by
      have h := (hleg_nsq (-2) hm2ne).mpr hlegm2
      simpa using h
    have hno_root : ∀ r : ZMod p, g.eval r ≠ 0 := by
      intro r hr
      simp only [g, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
      apply h2nsq
      exact ⟨r ^ 2, by rw [← hr]; ring⟩
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hg_deg] at h0
      norm_num at h0
    · intro u v huv
      by_contra hnot
      have hu_nu : ¬ IsUnit u := fun h => hnot (Or.inl h)
      have hv_nu : ¬ IsUnit v := fun h => hnot (Or.inr h)
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at huv; exact hg_monic.ne_zero huv
      have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at huv; exact hg_monic.ne_zero huv
      have hsum_deg : u.natDegree + v.natDegree = 4 := by
        rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hg_deg]
      have hu_pos : 1 ≤ u.natDegree := by
        by_contra h0
        have hdeg0 : u.natDegree = 0 := by omega
        have huc : u = C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : u.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at huc; exact hu_ne huc
        exact hu_nu (huc ▸ isUnit_C.mpr (Ne.isUnit hc0))
      have hv_pos : 1 ≤ v.natDegree := by
        by_contra h0
        have hdeg0 : v.natDegree = 0 := by omega
        have hvc : v = C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : v.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hvc; exact hv_ne hvc
        exact hv_nu (hvc ▸ isUnit_C.mpr (Ne.isUnit hc0))
      have hno_deg1 : ∀ w : Polynomial (ZMod p), w ∣ g → w.natDegree ≠ 1 := by
        intro w hwd hdeg1
        have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hdeg1; simp at hdeg1
        have hlc : w.coeff 1 ≠ 0 := by
          rw [← hdeg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hw_ne
        let r : ZMod p := -(w.coeff 0) * (w.coeff 1)⁻¹
        have hwr : w.eval r = 0 := by
          have hw_eq : w = C (w.coeff 1) * X + C (w.coeff 0) := by
            ext n
            cases n with
            | zero => simp
            | succ n =>
              cases n with
              | zero => simp
              | succ m =>
                rw [coeff_eq_zero_of_natDegree_lt (by omega)]
                simp
          rw [hw_eq]
          simp [r, mul_comm (w.coeff 1), mul_assoc, inv_mul_cancel₀ hlc]
        obtain ⟨k, hk⟩ := hwd
        apply hno_root r
        rw [hk, eval_mul, hwr, zero_mul]
      have hu_deg2 : u.natDegree = 2 := by
        have h1 : u.natDegree ≠ 1 := hno_deg1 u ⟨v, huv⟩
        have h2 : v.natDegree ≠ 1 := hno_deg1 v ⟨u, by rw [mul_comm]; exact huv⟩
        omega
      have hv_deg2 : v.natDegree = 2 := by omega
      let u' : Polynomial (ZMod p) := C u.leadingCoeff⁻¹ * u
      let v' : Polynomial (ZMod p) := C v.leadingCoeff⁻¹ * v
      have hlc_prod : u.leadingCoeff * v.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← huv, hg_monic.leadingCoeff]
      have huv' : u' * v' = g := by
        dsimp [u', v']
        have h1 : C u.leadingCoeff⁻¹ * C v.leadingCoeff⁻¹ = (1 : Polynomial (ZMod p)) := by
          rw [← map_mul, ← mul_inv, hlc_prod, inv_one, map_one]
        calc C u.leadingCoeff⁻¹ * u * (C v.leadingCoeff⁻¹ * v)
            = (C u.leadingCoeff⁻¹ * C v.leadingCoeff⁻¹) * (u * v) := by ring
          _ = 1 * g := by rw [h1, ← huv]
          _ = g := one_mul g
      have hu'_monic : u'.Monic := by
        show (C u.leadingCoeff⁻¹ * u).Monic
        rw [mul_comm]
        exact Polynomial.monic_mul_leadingCoeff_inv hu_ne
      have hv'_monic : v'.Monic := by
        show (C v.leadingCoeff⁻¹ * v).Monic
        rw [mul_comm]
        exact Polynomial.monic_mul_leadingCoeff_inv hv_ne
      have hu'_deg : u'.natDegree = 2 := by
        dsimp [u']
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu_ne)),
          hu_deg2]
      have hv'_deg : v'.natDegree = 2 := by
        dsimp [v']
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv_ne)),
          hv_deg2]
      have hexpand : ∀ w : Polynomial (ZMod p), w.Monic → w.natDegree = 2 →
          w = X ^ 2 + C (w.coeff 1) * X + C (w.coeff 0) := by
        intro w hwm hwd
        ext n
        rcases n with _ | _ | _ | m
        · simp
        · simp
        · have hlc2 : w.coeff 2 = 1 := by rw [← hwd]; exact hwm.leadingCoeff
          simp [hlc2]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
      let a := u'.coeff 1
      let b := u'.coeff 0
      let c := v'.coeff 1
      let d := v'.coeff 0
      have hu'_eq : u' = X ^ 2 + C a * X + C b := hexpand u' hu'_monic hu'_deg
      have hv'_eq : v' = X ^ 2 + C c * X + C d := hexpand v' hv'_monic hv'_deg
      rw [hu'_eq, hv'_eq] at huv'
      have hprod_eq : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
          X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 +
            C (a * d + b * c) * X + C (b * d) := by
        simp only [map_add, map_mul]
        ring
      rw [hprod_eq] at huv'
      have hc3 : a + c = 0 := by
        have h := congrArg (fun q => q.coeff 3) huv'
        simp only [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
          show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
        exact h
      have hc2 : b + d + a * c = 0 := by
        have h := congrArg (fun q => q.coeff 2) huv'
        simp only [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide,
          show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
        exact h
      have hc1 : a * d + b * c = 0 := by
        have h := congrArg (fun q => q.coeff 1) huv'
        simp only [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
        exact h
      have hc0 : b * d = -2 := by
        have h := congrArg (fun q => q.coeff 0) huv'
        simp only [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, add_zero, zero_add, zero_sub] at h
        exact h
      have hceq : c = -a := eq_neg_of_add_eq_zero_right hc3
      rw [hceq] at hc1 hc2
      have hfact : a * (d - b) = 0 := by linear_combination hc1
      rcases mul_eq_zero.mp hfact with ha0 | hdb
      · rw [ha0] at hc2
        have hdeq : d = -b := by linear_combination hc2
        rw [hdeq] at hc0
        apply h2nsq
        exact ⟨b, by linear_combination hc0⟩
      · have hdeq : d = b := sub_eq_zero.mp hdb
        rw [hdeq] at hc0
        apply hm2nsq
        exact ⟨b, by linear_combination hc0.symm⟩

/-! ### Part 6: Putting everything together -/

theorem main_proof :
    ¬ (∀ (K : Type) [Field K] [NumberField K],
      let inert := fun p : ℕ =>
        (Ideal.span ({(p : NumberField.RingOfIntegers K)} :
          Set (NumberField.RingOfIntegers K))).IsPrime
      (∃ p : ℕ, p.Prime ∧ inert p) →
      (∃ m : ℕ, 0 < m ∧ ∃ C : Set (ZMod m),
        ∀ p : ℕ, p.Prime → (inert p ↔ (p : ZMod m) ∈ C)) →
      IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K)) := by
  intro h
  have hK := h K4
  have hiff : ∀ p : ℕ, p.Prime →
      ((Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
        Set (NumberField.RingOfIntegers K4))).IsPrime ↔ (p : ZMod 8) ∈ ({5} : Set (ZMod 8))) := by
    intro p hp
    simp only [Set.mem_singleton_iff]
    by_cases hp2 : p = 2
    · subst hp2
      constructor
      · intro h2; exact absurd h2 not_inert_two
      · intro h25; exact absurd h25 (by decide)
    · have : Fact p.Prime := ⟨hp⟩
      rw [inert_iff_irreducible_mod hp2, irred_X4_sub_2_iff hp2]
  have h5p : Nat.Prime 5 := by decide
  have hex : ∃ p : ℕ, p.Prime ∧ (Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
      Set (NumberField.RingOfIntegers K4))).IsPrime := by
    refine ⟨5, h5p, ?_⟩
    rw [hiff 5 h5p]
    simp
  have hcong : ∃ m : ℕ, 0 < m ∧ ∃ C : Set (ZMod m),
      ∀ p : ℕ, p.Prime →
        ((Ideal.span ({(p : NumberField.RingOfIntegers K4)} :
          Set (NumberField.RingOfIntegers K4))).IsPrime ↔ (p : ZMod m) ∈ C) :=
    ⟨8, by norm_num, {5}, hiff⟩
  exact not_isGalois_K4 (hK hex hcong).1

end Mo483756Proof

theorem OMA.solution : type_of% @OMA.S_mo_483756.main := Mo483756Proof.main_proof
