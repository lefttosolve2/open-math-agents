import OMAStatements.S_mo_321146

open MvPolynomial Function
open scoped BigOperators MonomialOrder

private theorem exponentCombination_injective {n d : ℕ} {u v : Fin n →₀ ℕ}
    (hd : 0 < d) (hu : u.degree = d) (hv : v.degree = d) (hne : u ≠ v) :
    Injective (fun p : Fin 2 →₀ ℕ => p 0 • u + p 1 • v) := by
  intro p q he
  have htot := congrArg Finsupp.degree he
  simp only [map_add, map_nsmul, hu, hv, nsmul_eq_mul, Nat.cast_id, ← add_mul] at htot
  have hs : p 0 + p 1 = q 0 + q 1 := mul_right_cancel₀ hd.ne' htot
  have hsome : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hne (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hsome
  have hcoord := congrArg (fun w : Fin n →₀ ℕ => w i) he
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] at hcoord
  have hn : (u i : ℤ) - (v i : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  have hzero : ((p 0 : ℤ) - (q 0 : ℤ)) * ((u i : ℤ) - (v i : ℤ)) = 0 := by
    zify at hs hcoord
    linear_combination hcoord - (v i : ℤ) * hs
  have hpq : p 0 = q 0 := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hn)
  ext j
  fin_cases j
  · exact hpq
  · change p 1 = q 1
    omega

private theorem independent_of_distinct_leading_exponents {K : Type} [Field K]
    {n d : ℕ} {f g : MvPolynomial (Fin n) K}
    (hd : 0 < d) (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hne : MonomialOrder.degLex.degree f ≠ MonomialOrder.degLex.degree g) :
    AlgebraicIndependent K (![f, g] : Fin 2 → MvPolynomial (Fin n) K) := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.degLex
  have hInject :=
    exponentCombination_injective hd
      (hf.degree_eq_sum_deg_support (m.degree_mem_support hf0)).symm
      (hg.degree_eq_sum_deg_support (m.degree_mem_support hg0)).symm hne
  apply algebraicIndependent_iff.mpr
  intro p h
  by_contra hp
  let term (i : Fin 2 →₀ ℕ) := C (coeff i p) * f ^ i 0 * g ^ i 1
  have term_ne (i) (hi : i ∈ p.support) : term i ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mem_support_iff.mp hi))
      (pow_ne_zero _ hf0)) (pow_ne_zero _ hg0)
  have term_degree (i) (hi : i ∈ p.support) :
      m.degree (term i) = i 0 • m.degree f + i 1 • m.degree g := by
    have hC : (C (coeff i p) : MvPolynomial (Fin n) K) ≠ 0 := C_ne_zero.mpr (mem_support_iff.mp hi)
    dsimp only [term]
    rw [m.degree_mul (mul_ne_zero hC (pow_ne_zero _ hf0)) (pow_ne_zero _ hg0),
      m.degree_mul hC (pow_ne_zero _ hf0), m.degree_C, zero_add, m.degree_pow, m.degree_pow]
  have eval_eq : aeval (![f, g] : Fin 2 → MvPolynomial (Fin n) K) p =
      ∑ i ∈ p.support, term i := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [term, mul_assoc, algebraMap_eq]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image p.support
    (fun i => m.toSyn (m.degree (term i))) (support_nonempty.mpr hp)
  have hcoef : coeff (m.degree (term k)) (term k) = 0 := by
    have hc := congrArg (coeff (m.degree (term k))) (eval_eq.symm.trans h)
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single_of_mem k hk] at hc
    · exact hc
    · intro i hi hik
      have hlt : m.toSyn (m.degree (term i)) < m.toSyn (m.degree (term k)) := by
        refine lt_of_le_of_ne (hmax i hi) ?_
        intro heq
        apply hik
        apply hInject
        simpa only [term_degree i hi, term_degree k hk] using m.toSyn.injective heq
      exact notMem_support_iff.mp (m.notMem_support_of_degree_lt hlt)
  exact term_ne k hk (m.coeff_degree_eq_zero_iff.mp hcoef)

private theorem independent_over_field {K : Type} [Field K]
    {n d : ℕ} {f g : MvPolynomial (Fin n) K}
    (hd : 0 < d) (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hf0 : f ≠ 0) (hsep : ∀ c : K, g ≠ C c * f) :
    AlgebraicIndependent K (![f, g] : Fin 2 → MvPolynomial (Fin n) K) := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.degLex
  have hg0 : g ≠ 0 := by simpa using hsep 0
  by_cases he : m.degree f = m.degree g
  · let c := m.leadingCoeff g / m.leadingCoeff f
    let g' := g - C c * f
    have hg'0 : g' ≠ 0 := sub_ne_zero.mpr (hsep c)
    have hhom : g'.IsHomogeneous d := by
      have hf' : f ∈ homogeneousSubmodule (Fin n) K d := hf
      have hg' : g ∈ homogeneousSubmodule (Fin n) K d := hg
      exact (homogeneousSubmodule (Fin n) K d).sub_mem hg'
        (by simpa only [smul_eq_C_mul] using (homogeneousSubmodule (Fin n) K d).smul_mem c hf')
    have hdeg : m.degree f ≠ m.degree g' := by
      intro h'
      have hcoeff : coeff (m.degree g') g' = 0 := by
        rw [← h', show g' = g - C c * f from rfl, coeff_sub, coeff_C_mul]
        have e : coeff (m.degree f) g = m.leadingCoeff g := by rw [he]; rfl
        rw [e]
        change m.leadingCoeff g - c * m.leadingCoeff f = 0
        rw [div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hf0), sub_self]
      exact hg'0 (m.coeff_degree_eq_zero_iff.mp hcoeff)
    have hAI := independent_of_distinct_leading_exponents hd hf hhom hf0 hg'0 hdeg
    let v : Fin 2 → MvPolynomial (Fin n) K := ![f, g']
    let addBack : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1 + C c * X 0]
    let remove : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1 - C c * X 0]
    have forward : (fun i => aeval v (addBack i)) = ![f, g] := by
      funext i
      fin_cases i <;> simp [v, addBack, g', add_comm]
    have inverse : (fun i => aeval remove (addBack i)) = X := by
      funext i
      fin_cases i <;> simp [remove, addBack]
    apply algebraicIndependent_iff.mpr
    intro p hp
    have zero : aeval v (bind₁ addBack p) = 0 := by
      rwa [aeval_bind₁, forward]
    have hz := (algebraicIndependent_iff.mp hAI) _ zero
    have eh := congrArg (aeval remove) hz
    rwa [aeval_bind₁, inverse, aeval_X_left, AlgHom.id_apply, map_zero] at eh
  · exact independent_of_distinct_leading_exponents hd hf hg hf0 hg0 he

theorem OMA.solution : type_of% @OMA.S_mo_321146.main := by
  classical
  intro R _ _ n d f g hd hf hg hlin
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Injective ι := IsFractionRing.injective R K
  let ιa : R →ₐ[R] K := Algebra.ofId R K
  let lift : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) K := mapAlgHom ιa
  have hmap : Injective lift := MvPolynomial.map_injective _ hι
  have hF : lift f ≠ 0 := by
    intro h
    have hf0 : f = 0 := hmap (h.trans (map_zero lift).symm)
    exact one_ne_zero (hlin 1 0 (by simp [hf0])).1
  have hhom (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous d) :
      (lift p).IsHomogeneous d := by
    intro e he
    apply hp
    change coeff e (MvPolynomial.map ι p) ≠ 0 at he
    rw [coeff_map] at he
    intro h
    exact he (by rw [h, map_zero])
  have hsep (c : K) : lift g ≠ C c * lift f := by
    intro he
    obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective R c
    have hB : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hCB : ι b * c = ι a := by
      rw [← hc, mul_div_cancel₀ _ hB]
    have e : lift ((-a) • f + b • g) = 0 := by
      rw [map_add, map_smul, map_smul, he]
      simp only [Algebra.smul_def]
      change C (ι (-a)) * lift f + C (ι b) * (C c * lift f) = 0
      have hcC : C (ι b) * C c = (C (ι a) : MvPolynomial (Fin n) K) := by
        rw [← (C (σ := Fin n)).map_mul, hCB]
      rw [map_neg, map_neg, ← mul_assoc (C (ι b)) (C c), hcC]
      ring
    have h0 := hmap (e.trans (map_zero lift).symm)
    exact hB (by rw [(hlin (-a) b h0).2, map_zero])
  have hAI := independent_over_field hd (hhom f hf) (hhom g hg) hF hsep
  have hA := hAI.restrictScalars hι
  apply AlgebraicIndependent.of_comp lift
  convert hA using 1
  funext i
  fin_cases i <;> rfl
