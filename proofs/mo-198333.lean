import OMAStatements.S_mo_198333

-- Problem: Are all (graded) Artinian complete intersections like this?
-- Upstream: formal-conjectures statements/mo-198333.lean:0 (declaration OMA.S_mo_198333.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)

namespace OMA.S_mo_198333

open MvPolynomial RingTheory.Sequence
noncomputable section

private abbrev P := Poly 2
private abbrev x : P := X 0
private abbrev y : P := X 1

private def weights : Fin 2 → ℕ := ![2, 3]

private def relations : Fin 2 → P := ![x * y, x ^ 3 + y ^ 2]

private def relationsIdeal : Ideal P := Ideal.span (Set.range relations)

private theorem mixed_mem : x * y ∈ relationsIdeal :=
  Ideal.subset_span ⟨0, rfl⟩

private theorem powers_mem : x ^ 3 + y ^ 2 ∈ relationsIdeal :=
  Ideal.subset_span ⟨1, rfl⟩

private theorem mixed_homogeneous : IsWeightedHomogeneous weights (x * y) 5 :=
  (isWeightedHomogeneous_X ℂ weights (0 : Fin 2)).mul
    (isWeightedHomogeneous_X ℂ weights (1 : Fin 2))

private theorem powers_homogeneous : IsWeightedHomogeneous weights (x ^ 3 + y ^ 2) 6 :=
  ((isWeightedHomogeneous_X ℂ weights (0 : Fin 2)).pow 3).add
    ((isWeightedHomogeneous_X ℂ weights (1 : Fin 2)).pow 2)

private theorem regular_pair : IsRegular P [x * y, x ^ 3 + y ^ 2] := by
  constructor
  · rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    constructor
    · apply IsSMulRegular.of_right_eq_zero_of_smul
      intro p hp
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    · rw [isSMulRegular_on_quot_iff_lsmul_comap_le]
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
      intro p hp
      change (x ^ 3 + y ^ 2) * p ∈ Ideal.span {x * y} at hp
      change p ∈ Ideal.span {x * y}
      rw [Ideal.mem_span_singleton] at hp ⊢
      have hx : Prime x := X_prime
      have hy : Prime y := X_prime
      have hxy : ¬ x ∣ y := by simp [x, y]
      have hyx : ¬ y ∣ x := by simp [x, y]
      have hxsum : ¬ x ∣ x ^ 3 + y ^ 2 := by
        intro h
        exact hxy (hx.dvd_of_dvd_pow ((dvd_add_right (dvd_pow_self x (by decide : 3 ≠ 0))).mp h))
      have hysum : ¬ y ∣ x ^ 3 + y ^ 2 := by
        intro h
        exact hyx (hy.dvd_of_dvd_pow ((dvd_add_left (dvd_pow_self y (by decide : 2 ≠ 0))).mp h))
      have hxp : x ∣ p := (hx.dvd_or_dvd (dvd_trans ⟨y, rfl⟩ hp)).resolve_left hxsum
      have hyp : y ∣ p := (hy.dvd_or_dvd (dvd_trans ⟨x, mul_comm x y⟩ hp)).resolve_left hysum
      obtain ⟨q, rfl⟩ := hxp
      obtain ⟨z, hz⟩ := (hy.dvd_or_dvd hyp).resolve_left hyx
      exact ⟨z, by rw [hz, mul_assoc]⟩
  · change (⊤ : Ideal P) ≠ Ideal.ofList [x * y, x ^ 3 + y ^ 2] • (⊤ : Ideal P)
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    intro heq
    have hle : Ideal.ofList [x * y, x ^ 3 + y ^ 2] ≤ RingHom.ker (constantCoeff : P →+* ℂ) := by
      apply Ideal.span_le.mpr
      intro p hp
      change p ∈ [x * y, x ^ 3 + y ^ 2] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [RingHom.mem_ker, x, y]
    have hone : (1 : P) ∈ RingHom.ker (constantCoeff : P →+* ℂ) := hle (heq ▸ (show (1 : P) ∈ (⊤ : Ideal P) from trivial))
    simp [RingHom.mem_ker] at hone

private theorem relations_artinian : IsArtinianRing (P ⧸ relationsIdeal) := by
  let q := Ideal.Quotient.mkₐ ℂ relationsIdeal
  have hxy : q x * q y = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr mixed_mem
  have hsum : q x ^ 3 + q y ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr powers_mem
  have hx : q x ^ 4 = 0 := by
    calc
      q x ^ 4 = q x * (q x ^ 3 + q y ^ 2) - (q x * q y) * q y := by ring
      _ = 0 := by simp [hsum, hxy]
  have hy : q y ^ 3 = 0 := by
    calc
      q y ^ 3 = q y * (q x ^ 3 + q y ^ 2) - (q x * q y) * q x ^ 2 := by ring
      _ = 0 := by simp [hsum, hxy]
  let z : Fin 2 → (P ⧸ relationsIdeal) := q ∘ X
  have integral_of_power (u : P ⧸ relationsIdeal) (k : ℕ) (h : u ^ k = 0) :
      IsIntegral ℂ u :=
    ⟨Polynomial.X ^ k, Polynomial.monic_X.pow k, by simpa only [Polynomial.eval₂_X_pow] using h⟩
  have hintegral : ∀ u ∈ Set.range z, IsIntegral ℂ u := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact integral_of_power _ 4 hx
    · exact integral_of_power _ 3 hy
  have htop : Algebra.adjoin ℂ (Set.range z) = ⊤ := by
    rw [← aeval_range, ← aeval_unique q]
    exact (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mkₐ_surjective ℂ relationsIdeal)
  have hfinite := fg_adjoin_of_finite (Set.finite_range z) hintegral
  rw [htop] at hfinite
  letI : Module.Finite ℂ (P ⧸ relationsIdeal) := ⟨hfinite⟩
  exact IsArtinianRing.of_finite ℂ _

-- Polynomials whose coefficients below a given weight all vanish form an ideal.
private def degreeAtLeast (m : ℕ) : Ideal P where
  carrier := {p | ∀ a, Finsupp.weight weights a < m → coeff a p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    rw [coeff_add, hp a ha, hq a ha, add_zero]
  smul_mem' := by
    intro r p hp a ha
    change coeff a (r * p) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have hab : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    have hw := congrArg (Finsupp.weight weights) hab
    rw [map_add] at hw
    rw [hp b.2 (by omega), mul_zero]

private theorem homogeneous_mem_degreeAtLeast {p : P} {d m : ℕ}
    (h : IsWeightedHomogeneous weights p d) (hm : m ≤ d) : p ∈ degreeAtLeast m :=
  fun a ha => h.coeff_eq_zero a (by omega)

private theorem relations_le : relationsIdeal ≤ degreeAtLeast 5 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact homogeneous_mem_degreeAtLeast mixed_homogeneous (by decide)
  · exact homogeneous_mem_degreeAtLeast powers_homogeneous (by decide)

private theorem variable_weight {i : Fin 2} {p : P}
    (h : IsWeightedHomogeneous weights p (weights i)) :
    p = C (coeff (Finsupp.single i 1) p) * X i := by
  simp only [X, C_mul_monomial, mul_one]
  apply h.eq_monomial_of_unique_weight
  intro a ha
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at ha
  apply Finsupp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [weights] at ha ⊢ <;> omega

private def scaleVariables (c : Fin 2 → ℂ) : P →ₐ[ℂ] P :=
  aeval fun i => C (c i) * X i

private theorem coeff_scale (c : Fin 2 → ℂ) (a : Fin 2 →₀ ℕ) (p : P) :
    coeff a (scaleVariables c p) = coeff a p * (c 0 ^ a 0 * c 1 ^ a 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial b u =>
    have h : scaleVariables c (monomial b u) =
        monomial b (u * (c 0 ^ b 0 * c 1 ^ b 1)) := by
      simp only [monomial_fin_two, scaleVariables, map_mul, map_pow, aeval_C, aeval_X,
        MvPolynomial.algebraMap_eq, mul_pow]
      ring
    rw [h]
    by_cases hab : b = a
    · subst b
      simp
    · simp [hab]
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq, add_mul]

private theorem no_presentation : ¬ Presentation weights relationsIdeal := by
  rintro ⟨φ, g, hsurj, himages, hker, hgenerators⟩
  choose p hp hφ using himages
  let c (j : Fin 2) := coeff (Finsupp.single j 1) (p j)
  have hvar (j : Fin 2) : p j = C (c j) * X j := variable_weight (hp j)
  have hφscale : φ = (Ideal.Quotient.mkₐ ℂ relationsIdeal).comp (scaleVariables c) := by
    rw [scaleVariables, comp_aeval, aeval_unique φ]
    congr 1
    funext j
    simpa only [Function.comp_apply, hvar j, Ideal.Quotient.mkₐ_eq_mk] using hφ j
  have happly (u : P) : φ u = Ideal.Quotient.mk relationsIdeal (scaleVariables c u) :=
    DFunLike.congr_fun hφscale u
  have hc (j : Fin 2) : c j ≠ 0 := by
    intro hz
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk relationsIdeal (X j))
    rw [happly] at hq
    have hlt : Finsupp.weight weights (Finsupp.single j 1) < 5 := by
      fin_cases j <;> simp [Finsupp.weight_single, weights]
    have h := relations_le (Ideal.Quotient.eq.mp hq) (Finsupp.single j 1) hlt
    have hcoeff : coeff (Finsupp.single j 1) (X j : P) = 1 := by simp [X]
    rw [coeff_sub, coeff_scale, hcoeff] at h
    fin_cases j
    · change c 0 = 0 at hz
      simp [hz] at h
    · change c 1 = 0 at hz
      simp [hz] at h
  have hle : Ideal.span (Set.range g) ≤ degreeAtLeast 6 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hmem : scaleVariables c (g i) ∈ relationsIdeal := by
      have hgker : g i ∈ RingHom.ker φ.toRingHom := hker.symm ▸ Ideal.subset_span ⟨i, rfl⟩
      have hgzero : φ (g i) = 0 := hgker
      rw [happly] at hgzero
      exact Ideal.Quotient.eq_zero_iff_mem.mp hgzero
    obtain ⟨⟨d, hhom⟩, j, k, r, hgr, hr⟩ := hgenerators i
    have hcoeff : coeff (Finsupp.single j k) (g i) = 1 := by
      have hr0 : coeff (Finsupp.single j k) r = 0 := by
        by_contra hn
        have hk := hr _ (mem_support_iff.mpr hn)
        simp at hk
      rw [hgr, coeff_add, X_pow_eq_monomial, coeff_monomial, if_pos rfl, hr0, add_zero]
    have hw : Finsupp.weight weights (Finsupp.single j k) = d :=
      hhom (by rw [hcoeff]; exact one_ne_zero)
    have hdne : d ≠ 5 := by
      intro h5
      rw [Finsupp.weight_single, nsmul_eq_mul, h5] at hw
      fin_cases j <;> simp [weights] at hw <;> omega
    apply homogeneous_mem_degreeAtLeast hhom
    by_contra! hlt
    have hz := relations_le hmem (Finsupp.single j k) (by omega)
    rw [coeff_scale, hcoeff, one_mul] at hz
    exact mul_ne_zero (pow_ne_zero _ (hc 0)) (pow_ne_zero _ (hc 1)) hz
  have hxyker : x * y ∈ RingHom.ker φ.toRingHom := by
    change φ (x * y) = 0
    have hscaled : scaleVariables c (x * y) = (C (c 0) * C (c 1)) * (x * y) := by
      simp only [x, y, scaleVariables, map_mul, aeval_X]
      ring
    rw [happly, hscaled]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (relationsIdeal.mul_mem_left _ mixed_mem)
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have ha : Finsupp.weight weights a < 6 := by
    simp [a, Finsupp.weight_single, weights]
  have h := hle (hker ▸ hxyker) a ha
  have hcoeff : coeff a (x * y) = 1 := by
    simp [a, x, y, X, monomial_mul]
  rw [hcoeff] at h
  exact one_ne_zero h

end

end OMA.S_mo_198333

open OMA.S_mo_198333 in
theorem OMA.solution : type_of% @OMA.S_mo_198333.main := by
  intro h
  apply no_presentation
  apply h 2 weights relations
  · intro j
    fin_cases j <;> decide
  · intro i
    fin_cases i
    · exact ⟨5, mixed_homogeneous⟩
    · exact ⟨6, powers_homogeneous⟩
  · have hlist : List.ofFn relations = [x * y, x ^ 3 + y ^ 2] := by
      simp [List.ofFn_succ, relations]
    rw [hlist]
    exact regular_pair
  · exact relations_artinian
