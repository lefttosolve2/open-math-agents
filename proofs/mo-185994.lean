import OMAStatements.S_mo_185994

open OMA.S_mo_185994 NumberField IsDedekindDomain Polynomial

namespace OMA.P_mo_185994

private noncomputable def P : ℚ[X] := X ^ 3 + C 4 * X - 1

private lemma P_natDegree : P.natDegree = 3 := by
  unfold P
  compute_degree!

private lemma P_ne_zero : P ≠ 0 := by
  intro h
  have := P_natDegree
  rw [h, natDegree_zero] at this
  omega

private lemma P_irred : Irreducible P := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [P_natDegree]
    decide
  · intro r hr
    rw [IsRoot.def] at hr
    have hev : r ^ 3 + 4 * r - 1 = 0 := by
      simpa [P] using hr
    have hnum_den : (r.num : ℚ) ^ 3 + 4 * (r.num : ℚ) * (r.den : ℚ) ^ 2 - (r.den : ℚ) ^ 3 = 0 := by
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr_eq] at hev
      field_simp at hev
      linarith
    have hint : r.num ^ 3 + 4 * r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 = 0 := by
      exact_mod_cast hnum_den
    have hdvd_num : r.num ∣ (r.den : ℤ) ^ 3 := ⟨r.num ^ 2 + 4 * (r.den : ℤ) ^ 2, by linarith⟩
    have hdvd_den : (r.den : ℤ) ∣ r.num ^ 3 := ⟨(r.den : ℤ) ^ 2 - 4 * r.num * (r.den : ℤ), by linarith⟩
    have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
    have hnum_unit : IsUnit r.num := by
      obtain ⟨a, b, hab⟩ := hcop.pow_right (n := 3)
      obtain ⟨k, hk⟩ := hdvd_num
      exact ⟨⟨r.num, a + b * k, by linear_combination hab - b * hk, by linear_combination hab - b * hk⟩, rfl⟩
    have hden_unit : IsUnit (r.den : ℤ) := by
      obtain ⟨a, b, hab⟩ := hcop.symm.pow_right (n := 3)
      obtain ⟨k, hk⟩ := hdvd_den
      exact ⟨⟨(r.den : ℤ), a + b * k, by linear_combination hab - b * hk, by linear_combination hab - b * hk⟩, rfl⟩
    have hden_one : r.den = 1 := by
      rcases Int.isUnit_iff.mp hden_unit with h | h <;> omega
    rcases Int.isUnit_iff.mp hnum_unit with h | h
    · have : r = 1 := by rw [← Rat.num_div_den r, h, hden_one]; norm_num
      rw [this] at hev; norm_num at hev
    · have : r = -1 := by rw [← Rat.num_div_den r, h, hden_one]; norm_num
      rw [this] at hev; norm_num at hev

private abbrev E := AdjoinRoot P

private local instance : Fact (Irreducible P) := ⟨P_irred⟩

private noncomputable def α : E := AdjoinRoot.root P

private lemma α_eq : α ^ 3 + 4 * α - 1 = 0 := by
  have h : eval₂ (AdjoinRoot.of P) α (X ^ 3 + C 4 * X - 1) = 0 := AdjoinRoot.eval₂_root P
  rw [eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_one] at h
  have h4 : (AdjoinRoot.of P) 4 = 4 := map_ofNat _ 4
  rw [h4] at h
  exact h

private lemma α_cube : α ^ 3 = 1 - 4 * α := by
  linear_combination α_eq

private lemma E_finrank : Module.finrank ℚ E = 3 := by
  rw [(AdjoinRoot.powerBasis P_ne_zero).finrank, AdjoinRoot.powerBasis_dim, P_natDegree]

private noncomputable local instance : NumberField E where
  to_charZero := charZero_of_inj_zero fun n hn => by
    have h1 : algebraMap ℚ E (n : ℚ) = 0 := by simpa using hn
    have h2 : (n : ℚ) = 0 := (algebraMap ℚ E).injective (by simpa using h1)
    exact Nat.cast_eq_zero.mp h2
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [E_finrank]; omega)

private lemma α_isIntegral : IsIntegral ℤ α := by
  refine ⟨X ^ 3 + C 4 * X - 1, ?_, ?_⟩
  · monicity!
  · simp [eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, α_eq]

private noncomputable def α₀ : 𝓞 E := ⟨α, α_isIntegral⟩

private lemma α₀_eq : α₀ ^ 3 + 4 * α₀ - 1 = 0 := by
  ext
  push_cast
  exact α_eq

private lemma α₀_cube : α₀ ^ 3 = 1 - 4 * α₀ := by
  linear_combination α₀_eq

private noncomputable def p₂ : Ideal (𝓞 E) := Ideal.span {(2 : 𝓞 E), α₀ + 1}

private lemma p₂_ne_bot : p₂ ≠ ⊥ := by
  intro h
  have h2 : (2 : 𝓞 E) ∈ p₂ := Ideal.subset_span (Set.mem_insert _ _)
  rw [h, Ideal.mem_bot] at h2
  exact (by norm_num : (2 : 𝓞 E) ≠ 0) h2

private lemma p₂_sq : p₂ ^ 2 = Ideal.span {α₀ - 1} := by
  apply le_antisymm
  · rw [sq, Ideal.mul_le]
    intro x hx y hy
    rw [p₂, Ideal.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, b₁, rfl⟩
    rcases hy with ⟨a₂, b₂, rfl⟩
    have h4 : (2 : 𝓞 E) * 2 ∈ Ideal.span {α₀ - 1} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨-α₀ ^ 2 - α₀ - 5, ?_⟩
      linear_combination α₀_cube
    have h2a : (2 : 𝓞 E) * (α₀ + 1) ∈ Ideal.span {α₀ - 1} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨-α₀ ^ 2 - α₀ - 3, ?_⟩
      linear_combination α₀_cube
    have haa : (α₀ + 1) * (α₀ + 1) ∈ Ideal.span {α₀ - 1} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨-α₀ ^ 2 - 2, ?_⟩
      linear_combination α₀_cube
    have hadd : (a₁ * 2 + b₁ * (α₀ + 1)) * (a₂ * 2 + b₂ * (α₀ + 1)) =
        (a₁ * a₂) * (2 * 2) + (a₁ * b₂ + b₁ * a₂) * (2 * (α₀ + 1)) +
          (b₁ * b₂) * ((α₀ + 1) * (α₀ + 1)) := by ring
    rw [hadd]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4)
      (Ideal.mul_mem_left _ _ h2a)) (Ideal.mul_mem_left _ _ haa)
  · rw [Ideal.span_singleton_le_iff_mem, sq]
    have h2 : (2 : 𝓞 E) ∈ p₂ := Ideal.subset_span (Set.mem_insert _ _)
    have ha : α₀ + 1 ∈ p₂ := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h4 : (2 : 𝓞 E) * 2 ∈ p₂ * p₂ := Ideal.mul_mem_mul h2 h2
    have h2a : (2 : 𝓞 E) * (α₀ + 1) ∈ p₂ * p₂ := Ideal.mul_mem_mul h2 ha
    have haa : (α₀ + 1) * (α₀ + 1) ∈ p₂ * p₂ := Ideal.mul_mem_mul ha ha
    have hid : α₀ - 1 = (-α₀) * (2 * 2) + α₀ * (2 * (α₀ + 1)) + (-α₀) * ((α₀ + 1) * (α₀ + 1)) := by
      linear_combination α₀_cube
    rw [hid]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4)
      (Ideal.mul_mem_left _ _ h2a)) (Ideal.mul_mem_left _ _ haa)

private lemma exists_real_embedding : ∃ σ : E →+* ℝ, 0 < σ α ∧ σ α < 1 := by
  let Pℝ : ℝ[X] := X ^ 3 + C 4 * X - 1
  have h0 : Pℝ.eval 0 ≤ 0 := by simp [Pℝ]
  have h1 : 0 ≤ Pℝ.eval 1 := by simp [Pℝ]
  have hcont : ContinuousOn Pℝ.eval (Set.Icc 0 1) := Pℝ.continuous.continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  have hr_eq' : r ^ 3 + 4 * r - 1 = 0 := by simpa [Pℝ] using hr_eq
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    intro h
    rw [← h] at hr_eq'
    norm_num at hr_eq'
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr_mem.2 ?_
    intro h
    rw [h] at hr_eq'
    norm_num at hr_eq'
  refine ⟨AdjoinRoot.lift (algebraMap ℚ ℝ) r ?_, ?_⟩
  · simp [P, hr_eq']
  · simp [α, hr_pos, hr_lt]

private lemma nrRealPlaces_eq_one : InfinitePlace.nrRealPlaces E = 1 := by
  have hsub : Subsingleton { w : InfinitePlace E // w.IsReal } := by
    refine ⟨fun w₁ w₂ => ?_⟩
    have hr1 : ComplexEmbedding.IsReal w₁.1.embedding := InfinitePlace.isReal_iff.mp w₁.2
    have hr2 : ComplexEmbedding.IsReal w₂.1.embedding := InfinitePlace.isReal_iff.mp w₂.2
    have him1 : (w₁.1.embedding α).im = 0 := by
      have hconj := congrArg (fun f : E →+* ℂ => f α) hr1
      exact Complex.conj_eq_iff_im.mp (by simpa using hconj)
    have him2 : (w₂.1.embedding α).im = 0 := by
      have hconj := congrArg (fun f : E →+* ℂ => f α) hr2
      exact Complex.conj_eq_iff_im.mp (by simpa using hconj)
    let r₁ : ℝ := (w₁.1.embedding α).re
    let r₂ : ℝ := (w₂.1.embedding α).re
    have he1 : w₁.1.embedding α = r₁ := Complex.ext rfl him1
    have he2 : w₂.1.embedding α = r₂ := Complex.ext rfl him2
    have hp1 : r₁ ^ 3 + 4 * r₁ - 1 = 0 := by
      have h := congrArg Complex.re (map_sub (w₁.1.embedding) (α ^ 3 + 4 * α) 1)
      have h0 : w₁.1.embedding (α ^ 3 + 4 * α - 1) = 0 := by rw [α_eq, map_zero]
      rw [h0] at h
      simp only [Complex.zero_re, map_add, map_mul, map_pow, map_ofNat, map_one, he1] at h
      exact_mod_cast h.symm
    have hp2 : r₂ ^ 3 + 4 * r₂ - 1 = 0 := by
      have h := congrArg Complex.re (map_sub (w₂.1.embedding) (α ^ 3 + 4 * α) 1)
      have h0 : w₂.1.embedding (α ^ 3 + 4 * α - 1) = 0 := by rw [α_eq, map_zero]
      rw [h0] at h
      simp only [Complex.zero_re, map_add, map_mul, map_pow, map_ofNat, map_one, he2] at h
      exact_mod_cast h.symm
    have hdiff : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + 4) = 0 := by linarith
    have hpos : 0 < r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + 4 := by
      nlinarith [sq_nonneg (r₁ + r₂ / 2), sq_nonneg r₂]
    have hreq : r₁ = r₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
    have hem_eq : w₁.1.embedding α = w₂.1.embedding α := by rw [he1, he2, hreq]
    have hring : w₁.1.embedding = w₂.1.embedding := by
      apply AdjoinRoot.ringHom_ext
      · ext q
        simp
      · exact hem_eq
    exact Subtype.ext (by rw [← InfinitePlace.mk_embedding w₁.1, ← InfinitePlace.mk_embedding w₂.1, hring])
  classical
  have hle : InfinitePlace.nrRealPlaces E ≤ 1 := by
    rw [InfinitePlace.nrRealPlaces]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hrel := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [E_finrank] at hrel
  omega

private lemma units_rank_eq_one : Units.rank E = 1 := by
  have hrel := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [E_finrank, nrRealPlaces_eq_one] at hrel
  have hcplx : InfinitePlace.nrComplexPlaces E = 1 := by omega
  classical
  have hcard : Fintype.card (InfinitePlace E) = 2 := by
    have hsplit : Fintype.card {w : InfinitePlace E // ¬w.IsReal} =
        Fintype.card (InfinitePlace E) - Fintype.card {w : InfinitePlace E // w.IsReal} :=
      Fintype.card_subtype_compl (fun w : InfinitePlace E => w.IsReal)
    have hcompl : Fintype.card {w : InfinitePlace E // ¬w.IsReal} = InfinitePlace.nrComplexPlaces E := by
      rw [InfinitePlace.nrComplexPlaces]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex)
    have hreal : Fintype.card {w : InfinitePlace E // w.IsReal} = InfinitePlace.nrRealPlaces E := rfl
    have hpos : 1 ≤ Fintype.card (InfinitePlace E) := by
      have h1 : Fintype.card {w : InfinitePlace E // w.IsReal} = 1 := nrRealPlaces_eq_one
      have h2 : Fintype.card {w : InfinitePlace E // w.IsReal} ≤ Fintype.card (InfinitePlace E) :=
        Fintype.card_subtype_le _
      omega
    have h1 := nrRealPlaces_eq_one
    rw [hcompl, hcplx, hreal, h1] at hsplit
    omega
  rw [Units.rank, hcard]

private lemma mul_283_mem_adjoin (y : 𝓞 E) :
    ∃ a b c : ℤ, (283 : 𝓞 E) * y = a + b * α₀ + c * α₀ ^ 2 := by
  let pb := AdjoinRoot.powerBasis P_ne_zero
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, P_natDegree]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  let i2 : Fin pb.dim := ⟨2, by omega⟩
  have hb0 : pb.basis i0 = 1 := by simp [pb, i0, AdjoinRoot.powerBasis_gen]
  have hb1 : pb.basis i1 = α := by simp [pb, i1, α, AdjoinRoot.powerBasis_gen]
  have hb2 : pb.basis i2 = α ^ 2 := by simp [pb, i2, α, AdjoinRoot.powerBasis_gen]
  let q := pb.basis.repr (y : E)
  have hy_eq : (y : E) = q i0 • 1 + q i1 • α + q i2 • α ^ 2 := by
    have hs := (pb.basis.sum_repr (y : E)).symm
    have hfin : ∀ f : Fin pb.dim → E, ∑ i : Fin pb.dim, f i = f i0 + f i1 + f i2 := by
      intro f
      have : Finset.univ = ({i0, i1, i2} : Finset (Fin pb.dim)) := by
        ext ⟨k, hk⟩
        simp [i0, i1, i2]
        omega
      rw [this, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [i1, i2, Fin.ext_iff]
      · simp [i0, i1, i2, Fin.ext_iff]
    rw [hs, hfin, hb0, hb1, hb2]
  have htr_formula : ∀ x : AdjoinRoot P,
      Algebra.trace ℚ E x = ∑ i : Fin pb.dim, pb.basis.repr (x * pb.basis i) i := by
    intro x
    erw [Algebra.trace_eq_matrix_trace pb.basis]
    simp only [Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have htr1 : Algebra.trace ℚ E (1 : E) = 3 := by
    rw [htr_formula]
    simp only [one_mul, pb.basis.repr_self, Finsupp.single_eq_same, Finset.sum_const,
      Finset.card_fin, hdim]
    norm_num
  have htr_α : Algebra.trace ℚ E α = 0 := by
    rw [htr_formula]
    have hfin : ∑ i : Fin pb.dim, pb.basis.repr (α * pb.basis i) i =
        pb.basis.repr (α * pb.basis i0) i0 + pb.basis.repr (α * pb.basis i1) i1 +
          pb.basis.repr (α * pb.basis i2) i2 := by
      have : Finset.univ = ({i0, i1, i2} : Finset (Fin pb.dim)) := by
        ext ⟨k, hk⟩; simp [i0, i1, i2]; omega
      rw [this, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [i1, i2, Fin.ext_iff]
      · simp [i0, i1, i2, Fin.ext_iff]
    rw [hfin, hb0, hb1, hb2, mul_one]
    have ht0 : pb.basis.repr α i0 = 0 := by
      rw [← hb1, pb.basis.repr_self]; simp [i0, i1, Fin.ext_iff]
    have ht1 : pb.basis.repr (α * α) i1 = 0 := by
      rw [← pow_two, ← hb2, pb.basis.repr_self]; simp [i1, i2, Fin.ext_iff]
    have ht2 : pb.basis.repr (α * α ^ 2) i2 = 0 := by
      have ha2 : α * α ^ 2 = (1 : ℚ) • pb.basis i0 + (-4 : ℚ) • pb.basis i1 := by
        rw [hb0, hb1]; simp only [Algebra.smul_def, map_one, map_neg, map_ofNat, mul_one]
        linear_combination α_cube
      rw [ha2, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
      simp [i0, i1, i2, Fin.ext_iff]
    rw [ht0, ht1, ht2]
    norm_num
  have htr_α2 : Algebra.trace ℚ E (α ^ 2) = -8 := by
    rw [htr_formula]
    have hfin : ∑ i : Fin pb.dim, pb.basis.repr (α ^ 2 * pb.basis i) i =
        pb.basis.repr (α ^ 2 * pb.basis i0) i0 + pb.basis.repr (α ^ 2 * pb.basis i1) i1 +
          pb.basis.repr (α ^ 2 * pb.basis i2) i2 := by
      have : Finset.univ = ({i0, i1, i2} : Finset (Fin pb.dim)) := by
        ext ⟨k, hk⟩; simp [i0, i1, i2]; omega
      rw [this, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [i1, i2, Fin.ext_iff]
      · simp [i0, i1, i2, Fin.ext_iff]
    rw [hfin, hb0, hb1, hb2, mul_one]
    have ht0 : pb.basis.repr (α ^ 2) i0 = 0 := by
      rw [← hb2, pb.basis.repr_self]; simp [i0, i2, Fin.ext_iff]
    have ht1 : pb.basis.repr (α ^ 2 * α) i1 = -4 := by
      have hb_1 : α ^ 2 * α = (1 : ℚ) • pb.basis i0 + (-4 : ℚ) • pb.basis i1 := by
        rw [hb0, hb1]; simp only [Algebra.smul_def, map_one, map_neg, map_ofNat, mul_one]
        linear_combination α_cube
      rw [hb_1, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
      simp [i0, i1, Fin.ext_iff]
    have ht2 : pb.basis.repr (α ^ 2 * α ^ 2) i2 = -4 := by
      have hb_2 : α ^ 2 * α ^ 2 = (1 : ℚ) • pb.basis i1 + (-4 : ℚ) • pb.basis i2 := by
        rw [hb1, hb2]; simp only [Algebra.smul_def, map_one, map_neg, map_ofNat, mul_one]
        linear_combination α * α_cube
      rw [hb_2, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
      simp [i1, i2, Fin.ext_iff]
    rw [ht0, ht1, ht2]
    norm_num
  have htr_α3 : Algebra.trace ℚ E (α ^ 3) = 3 := by
    have h4 : (4 : E) * α = (4 : ℚ) • α := by simp [Algebra.smul_def]
    rw [α_cube, map_sub, h4, map_smul, htr1, htr_α]; norm_num
  have htr_α4 : Algebra.trace ℚ E (α ^ 4) = 32 := by
    have h4 : α ^ 4 = α - 4 * α ^ 2 := by linear_combination α * α_cube
    have h4' : (4 : E) * α ^ 2 = (4 : ℚ) • α ^ 2 := by simp [Algebra.smul_def]
    rw [h4, map_sub, h4', map_smul, htr_α, htr_α2]; norm_num
  have hint_tr : ∀ j : ℕ, ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ E ((y : E) * α ^ j) := by
    intro j
    have hint : IsIntegral ℤ ((y * α₀ ^ j : 𝓞 E) : E) := (y * α₀ ^ j).2
    have htr_int : IsIntegral ℤ (Algebra.trace ℚ E ((y * α₀ ^ j : 𝓞 E) : E)) :=
      Algebra.isIntegral_trace hint
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int
    have hcoe : ((y * α₀ ^ j : 𝓞 E) : E) = (y : E) * α ^ j := by
      push_cast; rfl
    exact ⟨t, by rw [← hcoe]; exact ht⟩
  obtain ⟨t0, ht0⟩ := hint_tr 0
  obtain ⟨t1, ht1⟩ := hint_tr 1
  obtain ⟨t2, ht2⟩ := hint_tr 2
  have eq0 : (t0 : ℚ) = 3 * q i0 - 8 * q i2 := by
    rw [ht0, pow_zero, mul_one, hy_eq, map_add, map_add, map_smul, map_smul, map_smul,
      htr1, htr_α, htr_α2]; ring
  have eq1 : (t1 : ℚ) = -8 * q i1 + 3 * q i2 := by
    rw [ht1, pow_one, hy_eq, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, ← sq, ← pow_succ, map_add, map_add, map_smul, map_smul, map_smul,
      htr_α, htr_α2, htr_α3]; ring
  have eq2 : (t2 : ℚ) = -8 * q i0 + 3 * q i1 + 32 * q i2 := by
    rw [ht2, hy_eq, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, show α * α ^ 2 = α ^ 3 by ring, show α ^ 2 * α ^ 2 = α ^ 4 by ring,
      map_add, map_add, map_smul, map_smul, map_smul, htr_α2, htr_α3, htr_α4]; ring
  refine ⟨265 * t0 + 24 * t1 + 64 * t2, 24 * t0 - 32 * t1 + 9 * t2, 64 * t0 + 9 * t1 + 24 * t2, ?_⟩
  apply Subtype.val_injective
  change algebraMap (𝓞 E) E ((283 : 𝓞 E) * y) =
    algebraMap (𝓞 E) E (↑(265 * t0 + 24 * t1 + 64 * t2) +
      ↑(24 * t0 - 32 * t1 + 9 * t2) * α₀ + ↑(64 * t0 + 9 * t1 + 24 * t2) * α₀ ^ 2)
  have hq0 : (283 : ℚ) * q i0 = (265 * t0 + 24 * t1 + 64 * t2 : ℤ) := by push_cast; linarith
  have hq1 : (283 : ℚ) * q i1 = (24 * t0 - 32 * t1 + 9 * t2 : ℤ) := by push_cast; linarith
  have hq2 : (283 : ℚ) * q i2 = (64 * t0 + 9 * t1 + 24 * t2 : ℤ) := by push_cast; linarith
  have hy_eq' : (y : E) = algebraMap ℚ E (q i0) + algebraMap ℚ E (q i1) * α +
      algebraMap ℚ E (q i2) * α ^ 2 := by
    simpa [Algebra.smul_def] using hy_eq
  have hLHS : algebraMap (𝓞 E) E ((283 : 𝓞 E) * y) = algebraMap ℚ E (283 * q i0) +
      algebraMap ℚ E (283 * q i1) * α + algebraMap ℚ E (283 * q i2) * α ^ 2 := by
    change (283 : E) * (y : E) = _
    rw [hy_eq']
    simp only [map_mul, map_ofNat]
    ring
  rw [hLHS, hq0, hq1, hq2]
  simp only [map_add, map_mul, map_pow, map_intCast]
  change ((265 * t0 + 24 * t1 + 64 * t2 : ℤ) : E) +
      ((24 * t0 - 32 * t1 + 9 * t2 : ℤ) : E) * α +
      ((64 * t0 + 9 * t1 + 24 * t2 : ℤ) : E) * α ^ 2 =
    ((265 * t0 + 24 * t1 + 64 * t2 : ℤ) : E) +
      ((24 * t0 - 32 * t1 + 9 * t2 : ℤ) : E) * α +
      ((64 * t0 + 9 * t1 + 24 * t2 : ℤ) : E) * α ^ 2
  rfl

private lemma lin_indep_adjoin (d0 d1 d2 : ℤ)
    (h : (d0 : 𝓞 E) + (d1 : 𝓞 E) * α₀ + (d2 : 𝓞 E) * α₀ ^ 2 = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  let pb := AdjoinRoot.powerBasis P_ne_zero
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, P_natDegree]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  let i2 : Fin pb.dim := ⟨2, by omega⟩
  have hb0 : pb.basis i0 = 1 := by simp [pb, i0, AdjoinRoot.powerBasis_gen]
  have hb1 : pb.basis i1 = α := by simp [pb, i1, α, AdjoinRoot.powerBasis_gen]
  have hb2 : pb.basis i2 = α ^ 2 := by simp [pb, i2, α, AdjoinRoot.powerBasis_gen]
  have hE : algebraMap ℚ E d0 * pb.basis i0 + algebraMap ℚ E d1 * pb.basis i1 +
      algebraMap ℚ E d2 * pb.basis i2 = 0 := by
    rw [hb0, hb1, hb2]
    have h' := congrArg (algebraMap (𝓞 E) E) h
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h'
    change (d0 : E) + (d1 : E) * α + (d2 : E) * α ^ 2 = 0 at h'
    simpa [map_intCast] using h'
  have hrepr : pb.basis.repr ((d0 : ℚ) • pb.basis i0 + (d1 : ℚ) • pb.basis i1 +
      (d2 : ℚ) • pb.basis i2) = 0 := by
    have hz : (d0 : ℚ) • pb.basis i0 + (d1 : ℚ) • pb.basis i1 + (d2 : ℚ) • pb.basis i2 = 0 := by
      simpa [Algebra.smul_def, map_intCast] using hE
    rw [hz, map_zero]
  simp only [map_add, map_smul, pb.basis.repr_self] at hrepr
  have hq0 := congrArg (fun f => f i0) hrepr
  have hq1 := congrArg (fun f => f i1) hrepr
  have hq2 := congrArg (fun f => f i2) hrepr
  simp [i0, i1, i2] at hq0 hq1 hq2
  exact ⟨hq0, hq1, hq2⟩

private lemma sq_adjoin_mod15 (r0 r1 r2 : ℤ) (v : 𝓞 E)
    (hv : v ^ 2 = (r0 : 𝓞 E) + (r1 : 𝓞 E) * α₀ + (r2 : 𝓞 E) * α₀ ^ 2) :
    ∃ s k : ℤ, s ^ 2 = 283 ^ 2 * (r0 + 2 * r1 + 4 * r2) + 15 * k := by
  obtain ⟨a, b, c, habc⟩ := mul_283_mem_adjoin v
  have hsq : ((a : 𝓞 E) + (b : 𝓞 E) * α₀ + (c : 𝓞 E) * α₀ ^ 2) ^ 2 =
      ((283 : 𝓞 E) ^ 2) * ((r0 : 𝓞 E) + (r1 : 𝓞 E) * α₀ + (r2 : 𝓞 E) * α₀ ^ 2) := by
    rw [← habc, mul_pow, hv]
  let d0 : ℤ := a ^ 2 + 2 * b * c - 283 ^ 2 * r0
  let d1 : ℤ := 2 * a * b - 8 * b * c + c ^ 2 - 283 ^ 2 * r1
  let d2 : ℤ := b ^ 2 + 2 * a * c - 4 * c ^ 2 - 283 ^ 2 * r2
  have hlin : (d0 : 𝓞 E) + (d1 : 𝓞 E) * α₀ + (d2 : 𝓞 E) * α₀ ^ 2 = 0 := by
    have h4 : α₀ ^ 4 = α₀ - 4 * α₀ ^ 2 := by
      calc α₀ ^ 4 = α₀ * α₀ ^ 3 := by ring
      _ = α₀ * (1 - 4 * α₀) := by rw [α₀_cube]
      _ = α₀ - 4 * α₀ ^ 2 := by ring
    dsimp [d0, d1, d2]
    push_cast
    linear_combination hsq - (2 * b * c) * α₀_cube - c ^ 2 * h4
  obtain ⟨hd0, hd1, hd2⟩ := lin_indep_adjoin d0 d1 d2 hlin
  refine ⟨a + 2 * b + 4 * c, 2 * b * c + 2 * c ^ 2, ?_⟩
  have hcomb : d0 + 2 * d1 + 4 * d2 = 0 := by rw [hd0, hd1, hd2]; ring
  dsimp [d0, d1, d2] at hcomb
  linarith

private lemma not_sq_one_sub_α₀ (v : 𝓞 E) : v ^ 2 ≠ 1 - α₀ := by
  intro hv
  have hv' : v ^ 2 = ((1 : ℤ) : 𝓞 E) + ((-1 : ℤ) : 𝓞 E) * α₀ + ((0 : ℤ) : 𝓞 E) * α₀ ^ 2 := by
    rw [hv]; push_cast; ring
  obtain ⟨s, k, hs⟩ := sq_adjoin_mod15 1 (-1) 0 v hv'
  have hz : (s : ZMod 3) ^ 2 = 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hs
    push_cast at h
    rw [show (15 : ZMod 3) = 0 by decide, zero_mul, add_zero,
      show (-80089 : ZMod 3) = 2 by decide] at h
    exact h
  have hno : ∀ z : ZMod 3, z ^ 2 ≠ 2 := by decide
  exact hno _ hz

private lemma not_sq_α₀_mul_one_sub_α₀ (v : 𝓞 E) : v ^ 2 ≠ α₀ * (1 - α₀) := by
  intro hv
  have hv' : v ^ 2 = ((0 : ℤ) : 𝓞 E) + ((1 : ℤ) : 𝓞 E) * α₀ + ((-1 : ℤ) : 𝓞 E) * α₀ ^ 2 := by
    rw [hv]; push_cast; ring
  obtain ⟨s, k, hs⟩ := sq_adjoin_mod15 0 1 (-1) v hv'
  have hz : (s : ZMod 5) ^ 2 = 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod 5) hs
    push_cast at h
    rw [show (15 : ZMod 5) = 0 by decide, zero_mul, add_zero,
      show (-160178 : ZMod 5) = 2 by decide] at h
    exact h
  have hno : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide
  exact hno _ hz

private lemma not_sq_α₀ (v : 𝓞 E) : v ^ 2 ≠ α₀ := by
  intro hv
  have hv' : v ^ 2 = ((0 : ℤ) : 𝓞 E) + ((1 : ℤ) : 𝓞 E) * α₀ + ((0 : ℤ) : 𝓞 E) * α₀ ^ 2 := by
    rw [hv]; push_cast; ring
  obtain ⟨s, k, hs⟩ := sq_adjoin_mod15 0 1 0 v hv'
  have hz : (s : ZMod 5) ^ 2 = 3 := by
    have h := congrArg (Int.cast : ℤ → ZMod 5) hs
    push_cast at h
    rw [show (15 : ZMod 5) = 0 by decide, zero_mul, add_zero,
      show (160178 : ZMod 5) = 3 by decide] at h
    exact h
  have hno : ∀ z : ZMod 5, z ^ 2 ≠ 3 := by decide
  exact hno _ hz

private lemma torsion_eq_one_of_pos (σ : E →+* ℝ) (ζ : Units.torsion E)
    (hpos : 0 < σ ((ζ : (𝓞 E)ˣ) : E)) : (ζ : (𝓞 E)ˣ) = 1 := by
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp ζ.2
  have hr : (σ ((ζ : (𝓞 E)ˣ) : E)) ^ m = 1 := by
    have h := congrArg (fun x : (𝓞 E)ˣ => σ (x : E)) hm_pow
    simpa using h
  have hlt : ∀ {n : ℕ} {x : ℝ}, 0 < n → 0 < x → x < 1 → x ^ n < 1 := by
    intro n x hn hx0 hx1
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simpa using hx1
      · rw [pow_succ]; nlinarith [ih hnpos]
  have hgt : ∀ {n : ℕ} {x : ℝ}, 0 < n → 1 < x → 1 < x ^ n := by
    intro n x hn hx1
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simpa using hx1
      · rw [pow_succ]; nlinarith [ih hnpos]
  have hr1 : σ ((ζ : (𝓞 E)ˣ) : E) = 1 := by
    rcases lt_trichotomy (σ ((ζ : (𝓞 E)ˣ) : E)) 1 with h | h | h
    · exact absurd hr (hlt hm_pos hpos h).ne
    · exact h
    · exact absurd hr (hgt hm_pos h).ne'
  have h1 : (((ζ : (𝓞 E)ˣ) : 𝓞 E) : E) = 1 := by
    apply σ.injective
    rw [map_one]
    exact hr1
  exact Units.ext (Subtype.val_injective h1)

private lemma real_embed_unit_sq_pos (σ : E →+* ℝ) (u : (𝓞 E)ˣ) :
    0 < σ ((u ^ 2 : (𝓞 E)ˣ) : E) := by
  have hne : σ ((u : (𝓞 E)ˣ) : E) ≠ 0 := by
    intro hz
    have h0 : ((u : (𝓞 E)ˣ) : E) = 0 := σ.injective (by rw [hz, map_zero])
    exact Units.ne_zero u (Subtype.val_injective h0)
  have hsq : σ ((u ^ 2 : (𝓞 E)ˣ) : E) = (σ ((u : (𝓞 E)ˣ) : E)) ^ 2 := by
    change σ (((u : 𝓞 E) ^ 2 : 𝓞 E) : E) = _
    push_cast
    exact map_pow σ ((u : 𝓞 E) : E) 2
  rw [hsq]
  exact sq_pos_of_ne_zero hne

private lemma p₂_not_principal : ¬ Submodule.IsPrincipal p₂ := by
  intro hpr
  obtain ⟨π, hπ⟩ := hpr
  have hp2_sq : Ideal.span {π ^ 2} = Ideal.span {α₀ - 1} := by
    have h1 : p₂ ^ 2 = Ideal.span {π ^ 2} := by
      rw [hπ, Ideal.span_singleton_pow]
    rw [← h1, p₂_sq]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hp2_sq
  have hu' : (π : 𝓞 E) ^ 2 * (u : 𝓞 E) = α₀ - 1 := hu
  obtain ⟨σ, hσ_pos, hσ_lt⟩ := exists_real_embedding
  let uα : (𝓞 E)ˣ := ⟨α₀, α₀ ^ 2 + 4, by linear_combination α₀_eq, by linear_combination α₀_eq⟩
  have huα_val : (uα : 𝓞 E) = α₀ := rfl
  let i0 : Fin (Units.rank E) := ⟨0, by rw [units_rank_eq_one]; omega⟩
  have hfin_prod : ∀ f : Fin (Units.rank E) → ℤ,
      (∏ i : Fin (Units.rank E), Units.fundSystem E i ^ f i) =
        Units.fundSystem E i0 ^ f i0 := by
    intro f
    have huniv : (Finset.univ : Finset (Fin (Units.rank E))) = {i0} := by
      ext ⟨k, hk⟩
      simp [i0, Fin.ext_iff]
      rw [units_rank_eq_one] at hk
      omega
    rw [huniv, Finset.prod_singleton]
  obtain ⟨⟨ζα, eα⟩, hα_eq, -⟩ := Units.exist_unique_eq_mul_prod E uα
  rw [hfin_prod] at hα_eq
  let k : ℤ := eα i0
  have hk_odd : ¬ Even k := by
    intro ⟨m, hm⟩
    have hm2 : k = 2 * m := by omega
    have hα_sq : uα = ζα * (Units.fundSystem E i0 ^ m) ^ 2 := by
      rw [hα_eq]
      change (ζα : (𝓞 E)ˣ) * Units.fundSystem E i0 ^ k =
        (ζα : (𝓞 E)ˣ) * (Units.fundSystem E i0 ^ m) ^ 2
      rw [hm2, mul_comm 2 m, zpow_mul, zpow_ofNat]
    have hσ_uα : 0 < σ ((uα : (𝓞 E)ˣ) : E) := by
      change 0 < σ α
      exact hσ_pos
    have hσ_sq : 0 < σ (((Units.fundSystem E i0 ^ m : (𝓞 E)ˣ) ^ 2 : (𝓞 E)ˣ) : E) :=
      real_embed_unit_sq_pos σ (Units.fundSystem E i0 ^ m)
    have hζ_pos : 0 < σ ((ζα : (𝓞 E)ˣ) : E) := by
      have hmul : σ ((uα : (𝓞 E)ˣ) : E) =
          σ ((ζα : (𝓞 E)ˣ) : E) *
            σ (((Units.fundSystem E i0 ^ m : (𝓞 E)ˣ) ^ 2 : (𝓞 E)ˣ) : E) := by
        have h1 := congrArg (fun x : (𝓞 E)ˣ => σ (x : E)) hα_sq
        simpa [map_mul] using h1
      nlinarith
    have hζ1 : (ζα : (𝓞 E)ˣ) = 1 := torsion_eq_one_of_pos σ ζα hζ_pos
    rw [hζ1, one_mul] at hα_sq
    have hval : ((Units.fundSystem E i0 ^ m : (𝓞 E)ˣ) : 𝓞 E) ^ 2 = α₀ := by
      have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) hα_sq
      simpa [huα_val] using h1.symm
    exact not_sq_α₀ _ hval
  let vunit : (𝓞 E)ˣ := (-u)⁻¹
  have hvunit_eq : (vunit : 𝓞 E) * (1 - α₀) = π ^ 2 := by
    have hv1 : (vunit : 𝓞 E) * (- (u : 𝓞 E)) = 1 := by
      have : (vunit * (-u) : (𝓞 E)ˣ) = 1 := inv_mul_cancel (-u)
      have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) this
      simpa using h1
    calc (vunit : 𝓞 E) * (1 - α₀)
        = (vunit : 𝓞 E) * (-(α₀ - 1)) := by ring
      _ = (vunit : 𝓞 E) * (- (π ^ 2 * (u : 𝓞 E))) := by rw [← hu']
      _ = ((vunit : 𝓞 E) * (-(u : 𝓞 E))) * π ^ 2 := by ring
      _ = 1 * π ^ 2 := by rw [hv1]
      _ = π ^ 2 := one_mul _
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hbot : p₂ = ⊥ := by
      rw [hπ, h0, Ideal.span_singleton_eq_bot]
    exact p₂_ne_bot hbot
  have hσ_π2 : 0 < σ ((algebraMap (𝓞 E) E) π) ^ 2 := by
    refine sq_pos_of_ne_zero ?_
    intro hz
    apply hπ_ne
    apply Subtype.val_injective
    apply σ.injective
    change σ ((algebraMap (𝓞 E) E) π) = σ 0
    rw [map_zero]
    exact hz
  have hσ_1α : 0 < σ ((algebraMap (𝓞 E) E) (1 - α₀)) := by
    have h1 : (algebraMap (𝓞 E) E) (1 - α₀) = 1 - α := rfl
    rw [h1, map_sub, map_one]
    linarith
  have hσ_vunit : 0 < σ ((vunit : (𝓞 E)ˣ) : E) := by
    have hmul : σ ((vunit : (𝓞 E)ˣ) : E) * σ ((algebraMap (𝓞 E) E) (1 - α₀)) =
        σ ((algebraMap (𝓞 E) E) π) ^ 2 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) hvunit_eq
      have h2 := congrArg σ h1
      simp only [map_mul, map_pow] at h2
      exact h2
    nlinarith
  obtain ⟨⟨ζv, ev⟩, hv_eq, -⟩ := Units.exist_unique_eq_mul_prod E vunit
  rw [hfin_prod] at hv_eq
  let n : ℤ := ev i0
  rcases Int.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq2 : n = 2 * q := by omega
    have hv_sq : vunit = ζv * (Units.fundSystem E i0 ^ q) ^ 2 := by
      rw [hv_eq]
      change (ζv : (𝓞 E)ˣ) * Units.fundSystem E i0 ^ n =
        (ζv : (𝓞 E)ˣ) * (Units.fundSystem E i0 ^ q) ^ 2
      rw [hq2, mul_comm 2 q, zpow_mul, zpow_ofNat]
    have hσ_sq : 0 < σ (((Units.fundSystem E i0 ^ q : (𝓞 E)ˣ) ^ 2 : (𝓞 E)ˣ) : E) :=
      real_embed_unit_sq_pos σ (Units.fundSystem E i0 ^ q)
    have hζ_pos : 0 < σ ((ζv : (𝓞 E)ˣ) : E) := by
      have hmul : σ ((vunit : (𝓞 E)ˣ) : E) =
          σ ((ζv : (𝓞 E)ˣ) : E) *
            σ (((Units.fundSystem E i0 ^ q : (𝓞 E)ˣ) ^ 2 : (𝓞 E)ˣ) : E) := by
        have h1 := congrArg (fun x : (𝓞 E)ˣ => σ (x : E)) hv_sq
        simpa [map_mul] using h1
      nlinarith
    have hζ1 : (ζv : (𝓞 E)ˣ) = 1 := torsion_eq_one_of_pos σ ζv hζ_pos
    rw [hζ1, one_mul] at hv_sq
    let εq : (𝓞 E)ˣ := Units.fundSystem E i0 ^ q
    have hv_val : (vunit : 𝓞 E) = (εq : 𝓞 E) ^ 2 := by
      have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) hv_sq
      simpa [εq] using h1
    have hsq_eq : (((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * π) ^ 2 = 1 - α₀ := by
      have hinv : ((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * (εq : 𝓞 E) = 1 := by
        have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) (inv_mul_cancel εq)
        simpa using h1
      calc (((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * π) ^ 2
          = ((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * π ^ 2 := by ring
        _ = ((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * ((vunit : 𝓞 E) * (1 - α₀)) := by rw [hvunit_eq]
        _ = ((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * ((εq : 𝓞 E) ^ 2 * (1 - α₀)) := by rw [hv_val]
        _ = (((εq⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * (εq : 𝓞 E)) ^ 2 * (1 - α₀) := by ring
        _ = 1 ^ 2 * (1 - α₀) := by rw [hinv]
        _ = 1 - α₀ := by ring
    exact not_sq_one_sub_α₀ _ hsq_eq
  · obtain ⟨m, hm⟩ := (Int.even_or_odd k).resolve_left hk_odd
    have hnk : n - k = 2 * (q - m) := by omega
    let εqm : (𝓞 E)ˣ := Units.fundSystem E i0 ^ (q - m)
    let ζprod : Units.torsion E := ζα⁻¹ * ζv
    have hquot : uα⁻¹ * vunit = ζprod * εqm ^ 2 := by
      have h1 : uα⁻¹ = (ζα : (𝓞 E)ˣ)⁻¹ * Units.fundSystem E i0 ^ (-k) := by
        rw [hα_eq, mul_inv_rev, zpow_neg, mul_comm]
      rw [h1, hv_eq]
      have hmid : (ζα : (𝓞 E)ˣ)⁻¹ * Units.fundSystem E i0 ^ (-k) *
          ((ζv : (𝓞 E)ˣ) * Units.fundSystem E i0 ^ n) =
          (ζprod : (𝓞 E)ˣ) * (Units.fundSystem E i0 ^ (-k) * Units.fundSystem E i0 ^ n) := by
        simp only [ζprod, Subgroup.coe_mul, Subgroup.coe_inv]
        ac_rfl
      rw [hmid, ← zpow_add, show -k + n = 2 * (q - m) by omega, mul_comm 2 (q - m), zpow_mul,
        zpow_ofNat]
    have hσ_uα_pos : 0 < σ ((uα : (𝓞 E)ˣ) : E) := by change 0 < σ α; exact hσ_pos
    have hσ_uα_inv : 0 < σ ((uα⁻¹ : (𝓞 E)ˣ) : E) := by
      have h1 : σ ((uα⁻¹ : (𝓞 E)ˣ) : E) * σ ((uα : (𝓞 E)ˣ) : E) = 1 := by
        have h := congrArg (fun x : (𝓞 E)ˣ => σ (x : E)) (inv_mul_cancel uα)
        simp only [Units.val_mul, Units.val_one, map_mul, map_one] at h
        exact h
      nlinarith
    have hσ_quot : 0 < σ ((uα⁻¹ * vunit : (𝓞 E)ˣ) : E) := by
      have h1 : σ ((uα⁻¹ * vunit : (𝓞 E)ˣ) : E) =
          σ ((uα⁻¹ : (𝓞 E)ˣ) : E) * σ ((vunit : (𝓞 E)ˣ) : E) := by
        push_cast; simp
      rw [h1]
      exact mul_pos hσ_uα_inv hσ_vunit
    have hσ_sq : 0 < σ ((εqm ^ 2 : (𝓞 E)ˣ) : E) := real_embed_unit_sq_pos σ εqm
    have hζ_pos : 0 < σ ((ζprod : (𝓞 E)ˣ) : E) := by
      have hmul : σ ((uα⁻¹ * vunit : (𝓞 E)ˣ) : E) =
          σ ((ζprod : (𝓞 E)ˣ) : E) * σ ((εqm ^ 2 : (𝓞 E)ˣ) : E) := by
        have h1 := congrArg (fun x : (𝓞 E)ˣ => σ (x : E)) hquot
        simpa [map_mul] using h1
      nlinarith
    have hζ1 : (ζprod : (𝓞 E)ˣ) = 1 := torsion_eq_one_of_pos σ ζprod hζ_pos
    rw [hζ1, one_mul] at hquot
    have hv_val : (vunit : 𝓞 E) = α₀ * (εqm : 𝓞 E) ^ 2 := by
      have hv_unit : vunit = uα * εqm ^ 2 := by
        calc vunit = uα * (uα⁻¹ * vunit) := (mul_inv_cancel_left uα vunit).symm
        _ = uα * εqm ^ 2 := by rw [hquot]
      have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) hv_unit
      simpa [huα_val] using h1
    have hsq_eq : (((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * π) ^ 2 = α₀ * (1 - α₀) := by
      have hinv : ((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * (εqm : 𝓞 E) = 1 := by
        have h1 := congrArg (fun x : (𝓞 E)ˣ => (x : 𝓞 E)) (inv_mul_cancel εqm)
        simpa using h1
      calc (((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * π) ^ 2
          = ((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * π ^ 2 := by ring
        _ = ((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * ((vunit : 𝓞 E) * (1 - α₀)) := by rw [hvunit_eq]
        _ = ((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * (α₀ * (εqm : 𝓞 E) ^ 2 * (1 - α₀)) := by rw [hv_val]
        _ = (((εqm⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * (εqm : 𝓞 E)) ^ 2 * (α₀ * (1 - α₀)) := by ring
        _ = 1 ^ 2 * (α₀ * (1 - α₀)) := by rw [hinv]
        _ = α₀ * (1 - α₀) := by ring
    exact not_sq_α₀_mul_one_sub_α₀ _ hsq_eq

private lemma exists_quad_char_of_torsion2 :
    ∀ (n : ℕ) (Q : Type) [CommGroup Q] [Finite Q],
      Nat.card Q = n → (∀ q : Q, q ^ 2 = 1) → Nontrivial Q →
      ∃ ψ : Q →* ℂˣ, ∃ q : Q, ψ q ≠ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hcard hsq hnontriv
    classical
    obtain ⟨q₀, hq₀⟩ := exists_ne (1 : Q)
    have hq₀_mul : q₀ * q₀ = 1 := by simpa [sq] using hsq q₀
    let H : Subgroup Q := Subgroup.zpowers q₀
    have hH_mem : ∀ x ∈ H, x = 1 ∨ x = q₀ := by
      intro x hx
      rw [Subgroup.mem_zpowers_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      have h2 : q₀ ^ (2 : ℤ) = 1 := by simpa using hsq q₀
      have hk_pow : q₀ ^ k = q₀ ^ (k % 2) := by
        have hk : k = 2 * (k / 2) + k % 2 := by omega
        conv_lhs => rw [hk]
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul]
      rw [hk_pow]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with hm | hm <;> simp [hm]
    by_cases hHtop : H = ⊤
    · have hQ : ∀ x : Q, x = 1 ∨ x = q₀ := fun x => hH_mem x (hHtop ▸ Subgroup.mem_top x)
      refine ⟨{
        toFun := fun x => if x = 1 then 1 else (-1 : ℂˣ)
        map_one' := if_pos rfl
        map_mul' := fun x y => by
          rcases hQ x with hx | hx <;> rcases hQ y with hy | hy
          · simp [hx, hy]
          · simp [hx, hy, hq₀]
          · simp [hx, hy, hq₀]
          · simp [hx, hy, hq₀, hq₀_mul]
      }, q₀, ?_⟩
      simp [hq₀, Units.ext_iff]
      norm_num
    · have hQ'_nontriv : Nontrivial (Q ⧸ H) := QuotientGroup.nontrivial_iff.mpr hHtop
      have hQ'_sq : ∀ y : Q ⧸ H, y ^ 2 = 1 := by
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        change (QuotientGroup.mk' H x) ^ 2 = 1
        rw [← map_pow, hsq x, map_one]
      have hcardH : 2 ≤ Nat.card H := by
        letI := Fintype.ofFinite H
        rw [Nat.card_eq_fintype_card]
        have h1 : (⟨1, H.one_mem⟩ : H) ≠ ⟨q₀, Subgroup.mem_zpowers q₀⟩ := by
          intro h; exact hq₀ (congrArg Subtype.val h).symm
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, h1⟩
      have hmul := Subgroup.card_mul_index H
      have hidx : H.index = Nat.card (Q ⧸ H) := Subgroup.index_eq_card H
      have hpos : 0 < Nat.card (Q ⧸ H) := Nat.card_pos
      have hlt : Nat.card (Q ⧸ H) < n := by
        rw [← hcard, ← hmul, hidx]
        nlinarith
      obtain ⟨ψ', y, hy⟩ := ih (Nat.card (Q ⧸ H)) hlt (Q ⧸ H) rfl hQ'_sq hQ'_nontriv
      refine ⟨ψ'.comp (QuotientGroup.mk' H), ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨x, hy⟩

private lemma exists_classGroup_char :
    ∃ χ : ClassGroup (𝓞 E) →* ℂˣ, (∀ c, χ c ^ 2 = 1) ∧ ∃ c, χ c ≠ 1 := by
  classical
  let G := ClassGroup (𝓞 E)
  let sqHom : G →* G := {
    toFun := fun g => g ^ 2
    map_one' := one_pow 2
    map_mul' := fun x y => mul_pow x y 2
  }
  let p₂₀ : nonZeroDivisors (Ideal (𝓞 E)) := ⟨p₂, mem_nonZeroDivisors_iff_ne_zero.mpr p₂_ne_bot⟩
  let c₂ : G := ClassGroup.mk0 p₂₀
  have hc₂_ne : c₂ ≠ 1 := by
    rw [ne_eq, ClassGroup.mk0_eq_one_iff]
    exact p₂_not_principal
  have hc₂_sq : c₂ ^ 2 = 1 := by
    change ClassGroup.mk0 p₂₀ ^ 2 = 1
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    change Submodule.IsPrincipal (p₂ ^ 2)
    rw [p₂_sq]
    exact ⟨⟨α₀ - 1, rfl⟩⟩
  have hnontriv : Nontrivial (G ⧸ sqHom.range) := by
    rw [QuotientGroup.nontrivial_iff]
    intro htop
    have hsurj : Function.Surjective sqHom := by
      intro y
      have hy : y ∈ sqHom.range := htop ▸ Subgroup.mem_top y
      exact hy
    have hinj : Function.Injective sqHom := Finite.injective_iff_surjective.mpr hsurj
    apply hc₂_ne
    apply hinj
    change c₂ ^ 2 = (1 : G) ^ 2
    rw [hc₂_sq, one_pow]
  have hsqQ : ∀ q : G ⧸ sqHom.range, q ^ 2 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk' sqHom.range g) ^ 2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
  obtain ⟨ψ, q, hq⟩ :=
    exists_quad_char_of_torsion2 (Nat.card (G ⧸ sqHom.range)) (G ⧸ sqHom.range)
      rfl hsqQ hnontriv
  refine ⟨ψ.comp (QuotientGroup.mk' sqHom.range), ?_, ?_⟩
  · intro c
    have h2 := hsqQ (QuotientGroup.mk' sqHom.range c)
    calc ψ (QuotientGroup.mk' sqHom.range c) ^ 2
        = ψ ((QuotientGroup.mk' sqHom.range c) ^ 2) := (map_pow ψ _ 2).symm
      _ = ψ 1 := by rw [h2]
      _ = 1 := map_one ψ
  · obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨c, hq⟩

private noncomputable def valComp {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    v.adicCompletion K :=
  (x : AdeleRing (𝓞 K) K).2 v

private lemma valComp_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : valComp (1 : (AdeleRing (𝓞 K) K)ˣ) v = 1 := rfl

private lemma valComp_mul {K : Type} [Field K] [NumberField K]
    (x y : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    valComp (x * y) v = valComp x v * valComp y v := rfl

private lemma valComp_val_ne_zero {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (valComp x v) ≠ 0 := by
  intro hz
  have h1 : Valued.v (valComp x v) * Valued.v (valComp x⁻¹ v) = 1 := by
    rw [← map_mul, ← valComp_mul, mul_inv_cancel, valComp_one, map_one]
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

private noncomputable def ideleExp {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  - WithZero.log (Valued.v (valComp x v))

private lemma ideleExp_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ideleExp (1 : (AdeleRing (𝓞 K) K)ˣ) v = 0 := by
  simp [ideleExp, valComp_one, WithZero.log_one]

private lemma ideleExp_mul {K : Type} [Field K] [NumberField K]
    (x y : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ideleExp (x * y) v = ideleExp x v + ideleExp y v := by
  have hmul : Valued.v (valComp (x * y) v) = Valued.v (valComp x v) * Valued.v (valComp y v) := by
    rw [valComp_mul, map_mul]
  rw [ideleExp, hmul, WithZero.log_mul (valComp_val_ne_zero x v) (valComp_val_ne_zero y v)]
  simp only [ideleExp]
  omega

private lemma ideleExp_inv {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ideleExp x⁻¹ v = - ideleExp x v := by
  have h := ideleExp_mul x x⁻¹ v
  rw [mul_inv_cancel, ideleExp_one] at h
  omega

private lemma ideleExp_eq_zero_of_mem {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K))
    (hx : valComp x v ∈ v.adicCompletionIntegers K)
    (hx_inv : valComp x⁻¹ v ∈ v.adicCompletionIntegers K) :
    ideleExp x v = 0 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hx hx_inv
  have hmul : Valued.v (valComp x v) * Valued.v (valComp x⁻¹ v) = 1 := by
    rw [← map_mul, ← valComp_mul, mul_inv_cancel, valComp_one, map_one]
  have hle : 1 ≤ Valued.v (valComp x v) := by
    calc (1 : WithZero (Multiplicative ℤ))
        = Valued.v (valComp x v) * Valued.v (valComp x⁻¹ v) := hmul.symm
      _ ≤ Valued.v (valComp x v) * 1 := mul_le_mul_of_nonneg_left hx_inv zero_le
      _ = Valued.v (valComp x v) := mul_one _
  have heq : Valued.v (valComp x v) = 1 := le_antisymm hx hle
  simp [ideleExp, heq, WithZero.log_one]

private lemma ideleExp_finite_support {K : Type} [Field K] [NumberField K]
    (x : (AdeleRing (𝓞 K) K)ˣ) :
    {v : HeightOneSpectrum (𝓞 K) | ideleExp x v ≠ 0}.Finite := by
  have hx1 : ∀ᶠ v in Filter.cofinite, valComp x v ∈ v.adicCompletionIntegers K :=
    ((x : AdeleRing (𝓞 K) K).2).2
  have hx2 : ∀ᶠ v in Filter.cofinite, valComp x⁻¹ v ∈ v.adicCompletionIntegers K :=
    (((x⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2).2
  have hboth := Filter.mem_cofinite.mp (hx1.and hx2)
  refine hboth.subset fun v hv => ?_
  intro ⟨h1, h2⟩
  exact hv (ideleExp_eq_zero_of_mem x v h1 h2)

private noncomputable def primeClass {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩

private noncomputable def ideleToClass {K : Type} [Field K] [NumberField K] :
    (AdeleRing (𝓞 K) K)ˣ →* ClassGroup (𝓞 K) where
  toFun x := ∏ᶠ v : HeightOneSpectrum (𝓞 K), primeClass v ^ ideleExp x v
  map_one' := by simp [ideleExp_one]
  map_mul' x y := by
    simp only [ideleExp_mul, zpow_add]
    refine finprod_mul_distrib ?_ ?_
    · exact (ideleExp_finite_support x).subset fun v hv => by
        intro h0; apply hv; simp [h0]
    · exact (ideleExp_finite_support y).subset fun v hv => by
        intro h0; apply hv; simp [h0]

private lemma heightOneSpectrum_mk_associates_inj {K : Type} [Field K] [NumberField K] :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => Associates.mk v.asIdeal) := by
  intro v w h
  rw [Associates.mk_eq_mk_iff_associated] at h
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : Ideal (𝓞 K)) = 1 := by
    have hmul : (u : Ideal (𝓞 K)) * ((u⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) = ⊤ := by
      rw [← Ideal.one_eq_top]
      exact congrArg Units.val (mul_inv_cancel u)
    have h1mem : (1 : 𝓞 K) ∈ (u : Ideal (𝓞 K)) := by
      have hle : (u : Ideal (𝓞 K)) * ((u⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) ≤
          (u : Ideal (𝓞 K)) := Ideal.mul_le_left
      rw [hmul] at hle
      exact hle Submodule.mem_top
    rw [Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr h1mem
  rw [hu1, mul_one] at hu
  exact HeightOneSpectrum.ext hu

private lemma ideal_count_finite_support {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) |
      (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0}.Finite := by
  by_cases htop : I = ⊤
  · subst htop
    have h0 : ∀ v : HeightOneSpectrum (𝓞 K),
        (Associates.mk v.asIdeal).count (Associates.mk (⊤ : Ideal (𝓞 K))).factors = 0 := by
      intro v
      rw [← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one, Associates.count_zero]
      exact Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    simp only [h0, ne_eq, not_true_eq_false, Set.ofPred_false, Set.finite_empty]
  · have hprod := Ideal.finprod_heightOneSpectrum_factorization hI
    have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing I).Finite := by
      by_contra hinf
      rw [finprod_of_infinite_mulSupport hinf, Ideal.one_eq_top] at hprod
      exact htop hprod.symm
    refine hfin.subset fun v hv => ?_
    intro h1
    apply hv
    change v.asIdeal ^ ((Associates.mk v.asIdeal).count (Associates.mk I).factors) =
      (1 : Ideal (𝓞 K)) at h1
    rw [Ideal.one_eq_top] at h1
    by_contra hc
    have hle : (⊤ : Ideal (𝓞 K)) ≤ v.asIdeal := by
      rw [← h1]
      exact Ideal.pow_le_self hc
    exact v.isPrime.ne_top (top_le_iff.mp hle)

private lemma classGroup_mk0_eq_finprod {K : Type} [Field K] [NumberField K]
    (I : nonZeroDivisors (Ideal (𝓞 K))) :
    ClassGroup.mk0 I = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      primeClass v ^ ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors : ℤ) := by
  classical
  have hI_ne : I.1 ≠ 0 := nonZeroDivisors.ne_zero I.2
  let cnt : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => (Associates.mk v.asIdeal).count (Associates.mk I.1).factors
  have hfin_set : {v : HeightOneSpectrum (𝓞 K) | cnt v ≠ 0}.Finite :=
    ideal_count_finite_support I.1 hI_ne
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin_set.toFinset
  let J : HeightOneSpectrum (𝓞 K) → nonZeroDivisors (Ideal (𝓞 K)) :=
    fun v => ⟨v.maxPowDividing I.1,
      mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ v.ne_bot)⟩
  have hI_prod : (∏ v ∈ S, J v) = I := by
    apply Subtype.ext
    have hval : (∏ v ∈ S, J v).1 = ∏ v ∈ S, v.maxPowDividing I.1 := by
      change (SubmonoidClass.subtype (nonZeroDivisors (Ideal (𝓞 K)))) (∏ v ∈ S, J v) = _
      exact map_prod _ J S
    rw [hval]
    have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing I.1) ⊆
        (S : Set (HeightOneSpectrum (𝓞 K))) := by
      intro v hv
      rw [Finset.mem_coe, hfin_set.mem_toFinset]
      intro hc
      apply hv
      change v.asIdeal ^ cnt v = 1
      rw [hc, pow_zero]
    rw [← finprod_eq_prod_of_mulSupport_subset _ hsub]
    exact Ideal.finprod_heightOneSpectrum_factorization hI_ne
  have hmk : ClassGroup.mk0 I = ∏ v ∈ S, primeClass v ^ (cnt v : ℤ) := by
    conv_lhs => rw [← hI_prod]
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hJv : J v = ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩ ^ cnt v := by
      apply Subtype.ext
      change v.maxPowDividing I.1 = (SubmonoidClass.subtype (nonZeroDivisors (Ideal (𝓞 K))))
        (⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩ ^ cnt v)
      rw [map_pow]
      rfl
    rw [hJv, map_pow, zpow_natCast]
    rfl
  rw [hmk]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).symm
  rw [Finset.mem_coe, hfin_set.mem_toFinset]
  intro hc
  apply hv
  simp [hc]

private lemma valued_algebraMap_ringOfIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r)) = v.intValuation r := by
  have h1 : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r) =
      { toCompletion := ↑((WithVal.equiv (v.valuation K)).symm (algebraMap (𝓞 K) K r)) } := rfl
  rw [h1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap]

private lemma ideleToClass_principal_int {K : Type} [Field K] [NumberField K]
    (r : 𝓞 K) (hr : r ≠ 0) :
    ideleToClass (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K r)
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hr)))) = 1 := by
  let ur : Kˣ := Units.mk0 (algebraMap (𝓞 K) K r)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr))
  let ιr : (AdeleRing (𝓞 K) K)ˣ :=
    Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom ur
  have hexp : ∀ v : HeightOneSpectrum (𝓞 K),
      ideleExp ιr v =
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
    intro v
    have hval : valComp ιr v = algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r) := rfl
    rw [ideleExp, hval, valued_algebraMap_ringOfIntegers,
      HeightOneSpectrum.intValuation_if_neg v hr, WithZero.log_exp]
    ring
  change (∏ᶠ v : HeightOneSpectrum (𝓞 K), primeClass v ^ ideleExp ιr v) = 1
  simp_rw [hexp]
  let I : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨Ideal.span {r}, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hr)⟩
  rw [← classGroup_mk0_eq_finprod I, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨r, rfl⟩⟩

private lemma ideleToClass_principal {K : Type} [Field K] [NumberField K] (a : Kˣ) :
    ideleToClass (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom a) = 1 := by
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, map_zero, zero_div] at hrs
    exact a.ne_zero hrs.symm
  let ur : Kˣ := Units.mk0 (algebraMap (𝓞 K) K r)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr_ne))
  let us : Kˣ := Units.mk0 (algebraMap (𝓞 K) K s)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)
  have ha : a = ur * us⁻¹ := by
    apply Units.ext
    push_cast [ur, us]
    rw [div_eq_mul_inv] at hrs
    exact hrs.symm
  rw [ha, map_mul, map_inv, map_mul, map_inv, ideleToClass_principal_int r hr_ne,
    ideleToClass_principal_int s hs_ne, inv_one, mul_one]

private lemma ideleToClass_exists_of_class {K : Type} [Field K] [NumberField K]
    (c : ClassGroup (𝓞 K)) : ∃ x : (AdeleRing (𝓞 K) K)ˣ, ideleToClass x = c := by
  classical
  have hex_prime : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ x : (AdeleRing (𝓞 K) K)ˣ, ideleToClass x = primeClass v := by
    intro v
    obtain ⟨π, hπ⟩ := HeightOneSpectrum.intValuation_exists_uniformizer v
    have hπ_ne : π ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπ
      exact absurd hπ.symm WithZero.coe_ne_zero
    let πK : K := algebraMap (𝓞 K) K π
    have hπK_ne : πK ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ_ne)
    let z : v.adicCompletion K := algebraMap K (v.adicCompletion K) πK
    let zinv : v.adicCompletion K := algebraMap K (v.adicCompletion K) πK⁻¹
    have hzz : z * zinv = 1 := by
      dsimp [z, zinv]
      rw [← map_mul, mul_inv_cancel₀ hπK_ne, map_one]
    have hzinvz : zinv * z = 1 := by
      dsimp [z, zinv]
      rw [← map_mul, inv_mul_cancel₀ hπK_ne, map_one]
    let f : FiniteAdeleRing (𝓞 K) K :=
      ⟨Pi.mulSingle v z, Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset fun w hw => by
        by_contra hne
        exact hw (by change Pi.mulSingle v z w ∈ _; rw [Pi.mulSingle_eq_of_ne hne]; exact OneMemClass.one_mem _))⟩
    let finv : FiniteAdeleRing (𝓞 K) K :=
      ⟨Pi.mulSingle v zinv, Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset fun w hw => by
        by_contra hne
        exact hw (by change Pi.mulSingle v zinv w ∈ _; rw [Pi.mulSingle_eq_of_ne hne]; exact OneMemClass.one_mem _))⟩
    have hff : f * finv = 1 := by
      apply RestrictedProduct.ext
      intro w
      erw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply]
      change Pi.mulSingle v z w * Pi.mulSingle v zinv w = 1
      by_cases hwv : w = v
      · subst hwv; simp [hzz]
      · simp [Pi.mulSingle_eq_of_ne hwv]
    have hfinvf : finv * f = 1 := by
      apply RestrictedProduct.ext
      intro w
      erw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply]
      change Pi.mulSingle v zinv w * Pi.mulSingle v z w = 1
      by_cases hwv : w = v
      · subst hwv; simp [hzinvz]
      · simp [Pi.mulSingle_eq_of_ne hwv]
    let xv : (AdeleRing (𝓞 K) K)ˣ :=
      ⟨(1, f), (1, finv), by apply Prod.ext; exact one_mul 1; exact hff,
        by apply Prod.ext; exact one_mul 1; exact hfinvf⟩
    refine ⟨xv, ?_⟩
    have hexp_w : ∀ w : HeightOneSpectrum (𝓞 K), ideleExp xv w = if w = v then 1 else 0 := by
      intro w
      by_cases hwv : w = v
      · subst hwv
        have hvw : valComp xv w = algebraMap K (w.adicCompletion K) πK := by
          change Pi.mulSingle w z w = z
          simp
        rw [if_pos rfl, ideleExp, hvw]
        dsimp [πK]
        rw [valued_algebraMap_ringOfIntegers, hπ, WithZero.log_exp]
        ring
      · have hvw : valComp xv w = 1 := by
          change Pi.mulSingle v z w = 1
          exact Pi.mulSingle_eq_of_ne hwv z
        rw [if_neg hwv, ideleExp, hvw, map_one, WithZero.log_one, neg_zero]
    change (∏ᶠ w : HeightOneSpectrum (𝓞 K), primeClass w ^ ideleExp xv w) = primeClass v
    simp_rw [hexp_w]
    rw [finprod_eq_single _ v (fun w hw => by simp [if_neg hw])]
    simp
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [classGroup_mk0_eq_finprod I]
  have hI_ne : I.1 ≠ 0 := nonZeroDivisors.ne_zero I.2
  let cnt : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => (Associates.mk v.asIdeal).count (Associates.mk I.1).factors
  have hfin_set : {v : HeightOneSpectrum (𝓞 K) | cnt v ≠ 0}.Finite :=
    ideal_count_finite_support I.1 hI_ne
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin_set.toFinset
  choose xof hxof using hex_prime
  refine ⟨∏ v ∈ S, xof v ^ (cnt v : ℤ), ?_⟩
  rw [map_prod]
  have hleft : (∏ v ∈ S, ideleToClass (xof v ^ (cnt v : ℤ))) =
      ∏ v ∈ S, primeClass v ^ (cnt v : ℤ) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_zpow, hxof v]
  rw [hleft]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).symm
  rw [Finset.mem_coe, hfin_set.mem_toFinset]
  intro hc
  apply hv
  simp [hc]

private noncomputable def openUnitNbhd : Set (AdeleRing (𝓞 E) E)ˣ :=
  { u | (∀ v : HeightOneSpectrum (𝓞 E), valComp u v ∈ v.adicCompletionIntegers E) ∧
        (∀ v : HeightOneSpectrum (𝓞 E), valComp u⁻¹ v ∈ v.adicCompletionIntegers E) }

private lemma one_mem_openUnitNbhd : (1 : (AdeleRing (𝓞 E) E)ˣ) ∈ openUnitNbhd := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [valComp_one]; exact OneMemClass.one_mem _
  · rw [inv_one, valComp_one]; exact OneMemClass.one_mem _

private lemma ideleToClass_eq_one_of_mem_nbhd {u : (AdeleRing (𝓞 E) E)ˣ}
    (hu : u ∈ openUnitNbhd) : ideleToClass u = 1 := by
  change (∏ᶠ v : HeightOneSpectrum (𝓞 E), primeClass v ^ ideleExp u v) = 1
  have hexp0 : ∀ v, ideleExp u v = 0 := fun v => ideleExp_eq_zero_of_mem u v (hu.1 v) (hu.2 v)
  simp [hexp0]

private lemma isOpen_openUnitNbhd : IsOpen openUnitNbhd := by
  let Ofin : Set (FiniteAdeleRing (𝓞 E) E) :=
    { f | ∀ v : HeightOneSpectrum (𝓞 E), f v ∈ (v.adicCompletionIntegers E : Set _) }
  have hOfin : IsOpen Ofin :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have hval_cont : Continuous (Units.val : (AdeleRing (𝓞 E) E)ˣ → AdeleRing (𝓞 E) E) :=
    Units.continuous_val
  have hinv_cont : Continuous (fun u : (AdeleRing (𝓞 E) E)ˣ =>
      ((u⁻¹ : (AdeleRing (𝓞 E) E)ˣ) : AdeleRing (𝓞 E) E)) :=
    (Units.continuous_iff.mp (continuous_id :
      Continuous (id : (AdeleRing (𝓞 E) E)ˣ → (AdeleRing (𝓞 E) E)ˣ))).2
  have h1 : Continuous (fun u : (AdeleRing (𝓞 E) E)ˣ => (u : AdeleRing (𝓞 E) E).2) :=
    continuous_snd.comp hval_cont
  have h2 : Continuous (fun u : (AdeleRing (𝓞 E) E)ˣ =>
      ((u⁻¹ : (AdeleRing (𝓞 E) E)ˣ) : AdeleRing (𝓞 E) E).2) :=
    continuous_snd.comp hinv_cont
  exact (hOfin.preimage h1).inter (hOfin.preimage h2)

private lemma finiteAdeleMap_apply (f : FiniteAdeleRing (𝓞 ℚ) ℚ) (w : HeightOneSpectrum (𝓞 E)) :
    (finiteAdeleMap ℚ E f) w = (adicCompletionMapWithBound w).1 (f (w.under (𝓞 ℚ))) := by
  unfold finiteAdeleMap
  exact RestrictedProduct.mapAlongRingHom_apply _ _ (HeightOneSpectrum.under (𝓞 ℚ)) _
    (fun w => (adicCompletionMapWithBound w).1) _ f w

private lemma ideleToClass_ideleMap (x : (AdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ideleToClass (ideleMap ℚ E x) = 1 := by
  classical
  have hpir : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm
      Rat.ringOfIntegersEquiv.symm.surjective
  let p : HeightOneSpectrum (𝓞 ℚ) → 𝓞 ℚ :=
    fun v => Submodule.IsPrincipal.generator v.asIdeal
  have hp_span : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {p v} :=
    fun v => (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hp_ne : ∀ v : HeightOneSpectrum (𝓞 ℚ), p v ≠ 0 := by
    intro v h0
    apply v.ne_bot
    rw [hp_span v, h0, Ideal.span_singleton_eq_bot]
  let up : HeightOneSpectrum (𝓞 ℚ) → ℚˣ :=
    fun v => Units.mk0 (algebraMap (𝓞 ℚ) ℚ (p v))
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hp_ne v)))
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := (ideleExp_finite_support x).toFinset
  let q : ℚˣ := ∏ v ∈ S, up v ^ ideleExp x v
  have hval_q : ∀ v' : HeightOneSpectrum (𝓞 ℚ),
      v'.valuation ℚ (q : ℚ) = WithZero.exp (- ideleExp x v') := by
    intro v'
    have hq_coe : (q : ℚ) = ∏ v ∈ S, ((up v : ℚ) ^ ideleExp x v) := by
      dsimp [q]
      rw [← Units.coeHom_apply, map_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_zpow, Units.coeHom_apply]
    rw [hq_coe, map_prod]
    have hsingle : ∀ v ∈ S, v'.valuation ℚ ((up v : ℚ) ^ ideleExp x v) =
        if v = v' then WithZero.exp (- ideleExp x v') else 1 := by
      intro v _
      rw [map_zpow₀]
      have hupv : (up v : ℚ) = algebraMap (𝓞 ℚ) ℚ (p v) := rfl
      rw [hupv, HeightOneSpectrum.valuation_of_algebraMap]
      by_cases hvv' : v = v'
      · subst hvv'
        rw [if_pos rfl, HeightOneSpectrum.intValuation_singleton v (hp_ne v) (hp_span v)]
        have hzpow : ∀ k : ℤ, (WithZero.exp (-1 : ℤ)) ^ k = WithZero.exp (-k) := by
          intro k
          let e1 : WithZero (Multiplicative ℤ) := WithZero.exp (-1 : ℤ)
          have he1 : e1 ≠ 0 := WithZero.coe_ne_zero
          have hne0 : e1 ^ k ≠ 0 := zpow_ne_zero k he1
          change e1 ^ k = WithZero.exp (-k)
          rw [← WithZero.exp_log hne0]
          congr 1
          induction k using Int.induction_on with
          | zero => simp [WithZero.log_one]
          | succ k ih =>
            have hne_k : e1 ^ (k : ℤ) ≠ 0 := zpow_ne_zero (k : ℤ) he1
            rw [zpow_add_one₀ he1, WithZero.log_mul hne_k he1, ih hne_k, WithZero.log_exp]
            omega
          | pred k ih =>
            have hne_nk : e1 ^ (-(k : ℤ)) ≠ 0 := zpow_ne_zero (-(k : ℤ)) he1
            have hne_nkm1 : e1 ^ (-(k : ℤ) - 1) ≠ 0 := zpow_ne_zero (-(k : ℤ) - 1) he1
            have hinv : e1 ^ (-(k : ℤ) - 1) * e1 = e1 ^ (-(k : ℤ)) := by
              rw [← zpow_add_one₀ he1]; ring_nf
            have hlog := congrArg WithZero.log hinv
            rw [WithZero.log_mul hne_nkm1 he1, WithZero.log_exp, ih hne_nk] at hlog
            omega
        exact hzpow _
      · rw [if_neg hvv']
        have hp_not_mem : p v ∉ v'.asIdeal := by
          intro hmem
          have hle : v.asIdeal ≤ v'.asIdeal := by
            rw [hp_span v, Ideal.span_singleton_le_iff_mem]
            exact hmem
          have heq : v.asIdeal = v'.asIdeal :=
            (HeightOneSpectrum.isMaximal v).eq_of_le v'.isPrime.ne_top hle
          exact hvv' (HeightOneSpectrum.ext heq)
        rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hp_not_mem, one_zpow]
    rw [Finset.prod_congr rfl hsingle]
    by_cases hv' : v' ∈ S
    · rw [Finset.prod_eq_single v' (fun v _ hne => if_neg hne) (fun h => absurd hv' h), if_pos rfl]
    · have hexp0 : ideleExp x v' = 0 := by
        by_contra hne
        exact hv' ((ideleExp_finite_support x).mem_toFinset.mpr hne)
      rw [Finset.prod_eq_one (fun v hv => if_neg (fun (h : v = v') => hv' (h ▸ hv))), hexp0, neg_zero]
      rfl
  let ιq : (AdeleRing (𝓞 ℚ) ℚ)ˣ :=
    Units.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q
  let u : (AdeleRing (𝓞 ℚ) ℚ)ˣ := ιq⁻¹ * x
  have hx_eq : x = ιq * u := (mul_inv_cancel_left ιq x).symm
  have hu_mem : ∀ v' : HeightOneSpectrum (𝓞 ℚ),
      valComp u v' ∈ v'.adicCompletionIntegers ℚ ∧
        valComp u⁻¹ v' ∈ v'.adicCompletionIntegers ℚ := by
    intro v'
    have hιq_val : Valued.v (valComp ιq v') = v'.valuation ℚ (q : ℚ) := by
      have h1 : valComp ιq v' = algebraMap ℚ (v'.adicCompletion ℚ) (q : ℚ) := rfl
      have h2 : algebraMap ℚ (v'.adicCompletion ℚ) (q : ℚ) =
          { toCompletion := ↑((WithVal.equiv (v'.valuation ℚ)).symm (q : ℚ)) } := rfl
      rw [h1, h2, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hx_val : Valued.v (valComp x v') = v'.valuation ℚ (q : ℚ) := by
      rw [hval_q v', ideleExp, neg_neg, WithZero.exp_log (valComp_val_ne_zero x v')]
    have hιq_inv_val : Valued.v (valComp ιq⁻¹ v') = (v'.valuation ℚ (q : ℚ))⁻¹ := by
      have h1 : Valued.v (valComp ιq v') * Valued.v (valComp ιq⁻¹ v') = 1 := by
        rw [← map_mul, ← valComp_mul, mul_inv_cancel, valComp_one, map_one]
      rw [hιq_val] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hq_ne : v'.valuation ℚ (q : ℚ) ≠ 0 := by
      rw [← hιq_val]; exact valComp_val_ne_zero ιq v'
    have hu_val : Valued.v (valComp u v') = 1 := by
      change Valued.v (valComp (ιq⁻¹ * x) v') = 1
      rw [valComp_mul, map_mul, hιq_inv_val, hx_val, inv_mul_cancel₀ hq_ne]
    have hu_inv_val : Valued.v (valComp u⁻¹ v') = 1 := by
      have h1 : Valued.v (valComp u v') * Valued.v (valComp u⁻¹ v') = 1 := by
        rw [← map_mul, ← valComp_mul, mul_inv_cancel, valComp_one, map_one]
      rw [hu_val, one_mul] at h1
      exact h1
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers]
    exact ⟨le_of_eq hu_val, le_of_eq hu_inv_val⟩
  have hmap_u : ideleMap ℚ E u ∈ openUnitNbhd := by
    refine ⟨fun w => ?_, fun w => ?_⟩
    · change (finiteAdeleMap ℚ E (u : AdeleRing (𝓞 ℚ) ℚ).2) w ∈ w.adicCompletionIntegers E
      rw [finiteAdeleMap_apply]
      exact (adicCompletionMapWithBound w).2 (hu_mem (w.under (𝓞 ℚ))).1
    · have hinv : (ideleMap ℚ E u)⁻¹ = ideleMap ℚ E u⁻¹ := (map_inv _ u).symm
      change valComp (ideleMap ℚ E u)⁻¹ w ∈ w.adicCompletionIntegers E
      rw [hinv]
      change (finiteAdeleMap ℚ E ((u⁻¹ : (AdeleRing (𝓞 ℚ) ℚ)ˣ) : AdeleRing (𝓞 ℚ) ℚ).2) w ∈
        w.adicCompletionIntegers E
      rw [finiteAdeleMap_apply]
      exact (adicCompletionMapWithBound w).2 (hu_mem (w.under (𝓞 ℚ))).2
  have hmap_ιq : ideleToClass (ideleMap ℚ E ιq) = 1 := by
    let qE : Eˣ := Units.map (algebraMap ℚ E).toMonoidHom q
    let ιqE : (AdeleRing (𝓞 E) E)ˣ :=
      Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom qE
    have hcomp : ∀ w : HeightOneSpectrum (𝓞 E),
        valComp (ideleMap ℚ E ιq) w = valComp ιqE w := by
      intro w
      change (finiteAdeleMap ℚ E (ιq : AdeleRing (𝓞 ℚ) ℚ).2) w =
        algebraMap E (w.adicCompletion E) (algebraMap ℚ E (q : ℚ))
      let evalW : FiniteAdeleRing (𝓞 E) E →+* w.adicCompletion E :=
        { toFun := fun g => g w
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      let toW : ℚ →+* w.adicCompletion E :=
        (evalW.comp (finiteAdeleMap ℚ E)).comp (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ))
      have hL : (finiteAdeleMap ℚ E (ιq : AdeleRing (𝓞 ℚ) ℚ).2) w = toW (q : ℚ) := rfl
      have hrat : (q : ℚ) = ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) := (Rat.num_div_den (q : ℚ)).symm
      rw [hL, hrat]
      simp only [map_div₀, map_intCast, map_natCast]
    have hexp_eq : ∀ w : HeightOneSpectrum (𝓞 E), ideleExp (ideleMap ℚ E ιq) w = ideleExp ιqE w := by
      intro w; simp [ideleExp, hcomp w]
    change (∏ᶠ w : HeightOneSpectrum (𝓞 E), primeClass w ^ ideleExp (ideleMap ℚ E ιq) w) = 1
    simp_rw [hexp_eq]
    exact ideleToClass_principal qE
  rw [hx_eq, map_mul, map_mul, hmap_ιq, ideleToClass_eq_one_of_mem_nbhd hmap_u, mul_one]

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_185994.main) := by
  intro hmain
  obtain ⟨χ, hχ_sq, c, hc⟩ := exists_classGroup_char
  let ν : ContinuousMonoidHom (AdeleRing (𝓞 E) E)ˣ ℂˣ :=
    { toMonoidHom := χ.comp ideleToClass
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro g₀
        let V : Set (AdeleRing (𝓞 E) E)ˣ := (fun g => g₀⁻¹ * g) ⁻¹' openUnitNbhd
        have hVopen : IsOpen V := isOpen_openUnitNbhd.preimage (continuous_const.mul continuous_id)
        have hg₀V : g₀ ∈ V := by
          change g₀⁻¹ * g₀ ∈ openUnitNbhd
          rw [inv_mul_cancel]
          exact one_mem_openUnitNbhd
        have heq : (fun g => χ (ideleToClass g)) =ᶠ[nhds g₀] (fun _ => χ (ideleToClass g₀)) := by
          refine Filter.eventually_of_mem (hVopen.mem_nhds hg₀V) fun g hg => ?_
          have hgg : g = g₀ * (g₀⁻¹ * g) := (mul_inv_cancel_left g₀ g).symm
          calc χ (ideleToClass g)
              = χ (ideleToClass (g₀ * (g₀⁻¹ * g))) := by rw [← hgg]
            _ = χ (ideleToClass g₀) * χ (ideleToClass (g₀⁻¹ * g)) := by rw [map_mul, map_mul]
            _ = χ (ideleToClass g₀) * χ 1 := by rw [ideleToClass_eq_one_of_mem_nbhd hg]
            _ = χ (ideleToClass g₀) := by rw [map_one, mul_one]
        exact continuousAt_const.congr heq.symm }
  have hfinrank : Module.finrank ℚ E = 3 := E_finrank
  have hprin : ∀ a : Eˣ, ν (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a) = 1 := by
    intro a
    change χ (ideleToClass (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a)) = 1
    rw [ideleToClass_principal a, map_one]
  have hquad : ∀ x, ν x ^ 2 = 1 := fun x => hχ_sq (ideleToClass x)
  have hK : ∀ x : (AdeleRing (𝓞 ℚ) ℚ)ˣ, ν (ideleMap ℚ E x) = 1 := by
    intro x
    change χ (ideleToClass (ideleMap ℚ E x)) = 1
    rw [ideleToClass_ideleMap x, map_one]
  have htriv := hmain ℚ E hfinrank ν hprin hquad hK
  obtain ⟨x, hx⟩ := ideleToClass_exists_of_class c
  have hnx : ν x = 1 := htriv x
  apply hc
  change χ (ideleToClass x) = 1 at hnx
  rwa [hx] at hnx

end OMA.P_mo_185994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185994.main) :=
  OMA.P_mo_185994.disproof_aux
