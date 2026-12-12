import OMAReductions.R_oeis_a275454_R1
import Mathlib

/-! Lifting uniformly parametrized modular diagonal witnesses via Zariski’s lemma, finite-extension denominator norms and coefficientwise linear projection. -/
-- Credit: @para1lel


/-! Universal equations for finite prefixes of rational diagonals, over the integers. -/
namespace DiagUniversal
noncomputable section
variable {σ ι R K : Type*} [CommRing R] [Field K]

abbrev index (d n : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

def series (P Q : MvPolynomial σ R) : MvPowerSeries σ R :=
  (P : MvPowerSeries σ R) * MvPowerSeries.invOfUnit (Q : MvPowerSeries σ R) 1

private theorem map_coe (f : R →+* K) (P : MvPolynomial σ R) :
    MvPowerSeries.map f (P : MvPowerSeries σ R) = (MvPolynomial.map f P : MvPolynomial σ K) := by
  ext m
  simp [MvPowerSeries.coeff_map,MvPolynomial.coeff_coe,MvPolynomial.coeff_map]

private theorem cc_coe (P : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (P : MvPowerSeries σ R) = MvPolynomial.constantCoeff P := rfl

theorem map_series (f : R →+* K) (P Q : MvPolynomial σ R) (hQ : MvPolynomial.constantCoeff Q = 1) :
    MvPowerSeries.map f (series P Q) =
      (MvPolynomial.map f P : MvPowerSeries σ K) * (MvPolynomial.map f Q : MvPowerSeries σ K)⁻¹ := by
  have hC : MvPowerSeries.constantCoeff (MvPolynomial.map f Q : MvPowerSeries σ K) = 1 := by
    rw [cc_coe, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq, hQ, map_one]
  apply (MvPowerSeries.eq_mul_inv_iff_mul_eq (hC.trans_ne one_ne_zero)).2
  rw [← map_coe, ← map_coe, ← map_mul]
  congr 1
  unfold series
  rw [mul_assoc, MvPowerSeries.invOfUnit_mul _ 1 (by simpa only [cc_coe,Units.val_one] using hQ),mul_one]

def equation {d : ℕ} (P Q : MvPolynomial (Fin d) (MvPolynomial ι ℤ)) (a : ℕ → ℚ) (n : ℕ) : MvPolynomial ι ℤ :=
  (a n).den • MvPowerSeries.coeff (index d n) (series P Q) - (a n).num

theorem equation_eval {d : ℕ} (f : MvPolynomial ι ℤ →+* K)
    (P Q : MvPolynomial (Fin d) (MvPolynomial ι ℤ)) (hQ : MvPolynomial.constantCoeff Q = 1)
    (a : ℕ → ℚ) (n : ℕ) :
    f (equation P Q a n) = (a n).den * MvPowerSeries.coeff (index d n)
      ((MvPolynomial.map f P : MvPowerSeries (Fin d) K) * (MvPolynomial.map f Q : MvPowerSeries (Fin d) K)⁻¹) - (a n).num := by
  unfold equation
  rw [map_sub, map_nsmul, nsmul_eq_mul, map_intCast, ← MvPowerSeries.coeff_map, map_series f P Q hQ]

end
end DiagUniversal

namespace DiagPrimeCompact

open MvPolynomial

universe u v

variable {ι : Type u} {σ : Type v} (F : ι → MvPolynomial σ ℤ)

/-- Primes at which the subsystem indexed by `s` has a solution. -/
def solublePrimes (s : Finset ι) : Set ℕ :=
  {p | p.Prime ∧ ∃ x : σ → ZMod p, ∀ i ∈ s, aeval x (F i) = 0}

/-- Infinitely many good primes for each finite subsystem force the rational ideal to be proper. -/
theorem rational_span_ne_top
    (h : ∀ s : Finset ι, (solublePrimes F s).Infinite) :
    Ideal.span (Set.range fun i => map (algebraMap ℤ ℚ) (F i)) ≠ ⊤ := by
  classical
  let _ : Algebra (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) := MvPolynomial.algebraMvPolynomial
  let I : Ideal (MvPolynomial σ ℤ) := Ideal.span (Set.range F)
  let M := (nonZeroDivisors ℤ).map (C (σ := σ))
  have hmap : Ideal.map (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) I =
      Ideal.span (Set.range fun i => map (algebraMap ℤ ℚ) (F i)) := by
    change Ideal.map (algebraMap _ _) (Ideal.span (Set.range F)) = _
    rw [Ideal.map_span, MvPolynomial.algebraMap_def, ← Set.range_comp]
    rfl
  rw [← hmap, IsLocalization.map_algebraMap_ne_top_iff_disjoint M, Set.disjoint_left]
  intro f hf hfI
  obtain ⟨a, ha, rfl⟩ := Submonoid.mem_map.mp hf
  have ha₀ : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  obtain ⟨t, ht, hat⟩ := Submodule.mem_span_finite_of_mem_span hfI
  choose index hindex using fun q : t => ht q.property
  let s := t.attach.image index
  obtain ⟨p, hp, hlarge⟩ := (h s).exists_gt a.natAbs
  obtain ⟨_, x, hx⟩ := hp
  have hker : Ideal.span (↑t : Set (MvPolynomial σ ℤ)) ≤ RingHom.ker (aeval x) := by
    apply Ideal.span_le.mpr
    intro q hq
    change q ∈ RingHom.ker (aeval x)
    rw [RingHom.mem_ker]
    have hi : index ⟨q, hq⟩ ∈ s := Finset.mem_image_of_mem index (Finset.mem_attach _ _)
    simpa only [hindex] using hx _ hi
  have haz : (a : ZMod p) = 0 := by
    have hcast : algebraMap ℤ (ZMod p) a = (a : ZMod p) := by norm_cast
    simpa only [RingHom.mem_ker, MvPolynomial.aeval_C, hcast] using hker hat
  have hd : p ∣ a.natAbs := by
    simpa only [Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp haz)
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha₀) hd)

private theorem aeval_rat_map {K : Type*} [Field K] [Algebra ℚ K] (x : σ → K)
    (f : MvPolynomial σ ℤ) : aeval x (map (algebraMap ℤ ℚ) f) = aeval x f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    RingHom.ext_int ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]

/-- A maximal ideal containing the rational equations gives a solution in a finite extension. -/
theorem exists_finite_extension_solution [Finite σ]
    (h : ∀ s : Finset ι, (solublePrimes F s).Infinite) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (x : σ → K),
      ∀ i, aeval x (F i) = 0 := by
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ (rational_span_ne_top F h)
  let K := MvPolynomial σ ℚ ⧸ J
  let _ : Field K := Ideal.Quotient.field J
  have hdim : FiniteDimensional ℚ K := by
    apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
    refine ⟨?_, inferInstance⟩
    rw [← algebraMap_isIntegral_iff]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  refine ⟨K, inferInstance, inferInstance, hdim, Ideal.Quotient.mkₐ ℚ J ∘ X, fun i => ?_⟩
  rw [← aeval_rat_map, ← MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℚ J)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨i, rfl⟩))

/-- If every finite subsystem is soluble modulo infinitely many primes, all equations have a
common zero over the algebraic closure of the rationals. -/
theorem exists_solution [Finite σ]
    (h : ∀ s : Finset ι, (solublePrimes F s).Infinite) :
    ∃ x : σ → AlgebraicClosure ℚ, ∀ i, aeval x (F i) = 0 := by
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ (rational_span_ne_top F h)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hJ
  refine ⟨x, fun i => ?_⟩
  have hm : map (algebraMap ℤ ℚ) (F i) ∈ J := hle (Ideal.subset_span ⟨i, rfl⟩)
  rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
  exact aeval_rat_map x (F i) ▸ hm

/-- The local hypothesis may equivalently be given using an arbitrary lower bound on the prime. -/
theorem exists_solution_of_unbounded_primes [Finite σ]
    (h : ∀ (s : Finset ι) (N : ℕ), ∃ p : ℕ, N < p ∧ p.Prime ∧
      ∃ x : σ → ZMod p, ∀ i ∈ s, aeval x (F i) = 0) :
    ∃ x : σ → AlgebraicClosure ℚ, ∀ i, aeval x (F i) = 0 := by
  apply exists_solution F
  intro s
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hp, hprime, x, hx⟩ := h s N
  exact ⟨p, ⟨hprime, x, hx⟩, hp⟩

/-- For a sequence of equations, it is enough to have modular solutions for every prefix at
arbitrarily large primes. A specialization homomorphism gives the values of the variables. -/
theorem exists_finite_extension_solution_of_prefixes [Finite σ]
    (F : ℕ → MvPolynomial σ ℤ)
    (h : ∀ N B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      ∃ φ : MvPolynomial σ ℤ →+* ZMod p, ∀ n < N, φ (F n) = 0) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (x : σ → K),
      ∀ n, aeval x (F n) = 0 := by
  apply exists_finite_extension_solution F
  intro s
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨N, hN⟩ := s.exists_le
  obtain ⟨p, hp, hpprime, φ, hφ⟩ := h (N + 1) B
  refine ⟨p, ⟨hpprime, φ ∘ X, fun i hi => ?_⟩, hp⟩
  have hEval : aeval (φ ∘ X) (F i) = φ (F i) := by
    apply MvPolynomial.hom_eq_hom
    · exact RingHom.ext_int _ _
    · intro j
      simp
  exact hEval.trans (hφ i (Nat.lt_succ_of_le (hN i hi)))

end DiagPrimeCompact

namespace OMA.DiagFieldDescent

open MvPolynomial

noncomputable section

variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]



/-- A denominator with nonzero constant coefficient divides the image of a denominator
with nonzero constant coefficient over the base field. -/
theorem exists_base_denominator [Module.Finite F K] (Q : MvPolynomial σ K)
    (hQ : constantCoeff Q ≠ 0) :
    ∃ (D : MvPolynomial σ F) (H : MvPolynomial σ K),
      constantCoeff D ≠ 0 ∧ MvPolynomial.map (algebraMap F K) D = Q * H := by
  classical
  let A := MvPolynomial σ F
  let S := MvPolynomial σ K
  let b := Module.finBasis F K
  let : Algebra A S := MvPolynomial.algebraMvPolynomial
  let bc := (inferInstance : Algebra.IsPushout F A K S).out
  let B := bc.basis b
  let : Module.Free A S := Module.Free.of_basis B
  let : Module.Finite A S := Module.Finite.of_basis B
  have hB (i : Fin (Module.finrank F K)) : B i = C (b i) := by
    rw [← MvPolynomial.algebraMap_eq]
    exact bc.basis_apply b i
  have hrepr (x : S) (i : Fin (Module.finrank F K)) :
      constantCoeff (B.repr x i) = b.repr (constantCoeff x) i := by
    have hsmul (r : A) (p : S) :
        constantCoeff (r • p) = constantCoeff r • constantCoeff p := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_mul, constantCoeff_map,
        Algebra.smul_def]
    have hx := congrArg (fun p : S => b.coord i (constantCoeff p)) (B.sum_repr x)
    simp only [map_sum, hsmul, hB, constantCoeff_C, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hx
    simpa using hx
  have hmatrix : constantCoeff.mapMatrix (Algebra.leftMulMatrix B Q) =
      Algebra.leftMulMatrix b (constantCoeff Q) := by
    ext i j
    simp [Algebra.leftMulMatrix_eq_repr_mul, hrepr, hB]
  let χ := (Algebra.lmul A S (-Q)).charpoly
  have hχ₀ : χ.coeff 0 = Algebra.norm A Q := by
    rw [Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub,
      ← map_neg, neg_neg]
    rfl
  refine ⟨χ.coeff 0, Polynomial.aeval (-Q) χ.divX, ?_, ?_⟩
  · rw [hχ₀, Algebra.norm_eq_matrix_det B, RingHom.map_det, hmatrix, ← Algebra.norm_eq_matrix_det b]
    exact Algebra.norm_ne_zero_iff.mpr hQ
  · have hχ : Polynomial.aeval (-Q) χ = 0 := Algebra.aeval_self_charpoly_lmul (R := A) (-Q)
    have h := congrArg (Polynomial.aeval (-Q) : Polynomial A →ₐ[A] S) χ.divX_mul_X_add
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hχ] at h
    change algebraMap A S (χ.coeff 0) = _
    linear_combination h

/-- The denominator descent only needs the finitely many coefficients of the denominator
to be integral over the base field. -/
theorem exists_base_denominator_of_integral_coefficients (Q : MvPolynomial σ K)
    (hQ : constantCoeff Q ≠ 0) (hcoeff : ∀ c ∈ Q.coeffs, IsIntegral F c) :
    ∃ (D : MvPolynomial σ F) (H : MvPolynomial σ K),
      constantCoeff D ≠ 0 ∧ MvPolynomial.map (algebraMap F K) D = Q * H := by
  classical
  let L := IntermediateField.adjoin F (Q.coeffs : Set K)
  let : Module.Finite F L := IntermediateField.finiteDimensional_adjoin hcoeff
  obtain ⟨Q', hQ'⟩ := (mem_range_map_iff_coeffs_subset (f := L.val.toRingHom) (x := Q)).2
    (fun c hc => ⟨⟨c, IntermediateField.subset_adjoin F _ hc⟩, rfl⟩)
  have hQ'₀ : constantCoeff Q' ≠ 0 := by
    intro h
    apply hQ
    rw [← hQ', constantCoeff_map, h, map_zero]
  obtain ⟨D, H, hD, hmul⟩ := exists_base_denominator (F := F) Q' hQ'₀
  refine ⟨D, MvPolynomial.map L.val.toRingHom H, hD, ?_⟩
  have heq := congrArg (MvPolynomial.map L.val.toRingHom) hmul
  rw [map_mul, hQ', MvPolynomial.map_map] at heq
  rw [show L.val.toRingHom.comp (algebraMap F L) = algebraMap F K from
    RingHom.ext L.val.commutes] at heq
  exact heq

private def projectSeries (ℓ : K →ₗ[F] F) (s : MvPowerSeries σ K) : MvPowerSeries σ F :=
  fun m => ℓ (MvPowerSeries.coeff m s)

@[simp] private theorem coeff_projectSeries (ℓ : K →ₗ[F] F) (s : MvPowerSeries σ K)
    (m : σ →₀ ℕ) : MvPowerSeries.coeff m (projectSeries ℓ s) = ℓ (MvPowerSeries.coeff m s) := rfl

private def projectPolynomial (ℓ : K →ₗ[F] F) (p : MvPolynomial σ K) : MvPolynomial σ F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange ℓ (map_zero ℓ) (AddMonoidAlgebra.coeff p))

private theorem projectSeries_coe (ℓ : K →ₗ[F] F) (p : MvPolynomial σ K) :
    projectSeries ℓ (p : MvPowerSeries σ K) =
      (projectPolynomial ℓ p : MvPowerSeries σ F) := by
  ext m
  simp only [coeff_projectSeries, MvPolynomial.coeff_coe]
  rfl

private theorem projectSeries_mul_map (ℓ : K →ₗ[F] F) (s : MvPowerSeries σ K)
    (t : MvPowerSeries σ F) :
    projectSeries ℓ (s * MvPowerSeries.map (algebraMap F K) t) = projectSeries ℓ s * t := by
  classical
  ext m
  simp only [coeff_projectSeries, MvPowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro ij _
  rw [mul_comm (MvPowerSeries.coeff ij.1 s), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A rational diagonal over an algebraic extension descends to the base field whenever
its diagonal coefficients belong to the base field. The number of variables is preserved. -/
theorem rational_diagonal_descends [Algebra.IsAlgebraic F K] {d : ℕ}
    (P Q : MvPolynomial (Fin d) K) (hQ : constantCoeff Q ≠ 0) (a : ℕ → F)
    (ha : ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) K) * (Q : MvPowerSeries (Fin d) K)⁻¹) = algebraMap F K (a n)) :
    ∃ (P₀ Q₀ : MvPolynomial (Fin d) F), constantCoeff Q₀ ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P₀ : MvPowerSeries (Fin d) F) * (Q₀ : MvPowerSeries (Fin d) F)⁻¹) = a n := by
  obtain ⟨D, H, hD, hmul⟩ := exists_base_denominator_of_integral_coefficients (F := F) Q hQ
    (fun c _ => Algebra.IsIntegral.isIntegral c)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  have hfix (c : F) : ℓ (algebraMap F K c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  let φ := MvPowerSeries.map (σ := Fin d) (algebraMap F K)
  have hmapD : φ (D : MvPowerSeries (Fin d) F) = ((Q * H : MvPolynomial (Fin d) K) :
      MvPowerSeries (Fin d) K) := by
    rw [← hmul]
    ext m
    simp [φ, MvPolynomial.coeff_map]
  have hQinv : (Q : MvPowerSeries (Fin d) K) * (Q : MvPowerSeries (Fin d) K)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by
      simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq] using hQ)
  have hDinv : (D : MvPowerSeries (Fin d) F) * (D : MvPowerSeries (Fin d) F)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by
      simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq] using hD)
  have hseries : (P : MvPowerSeries (Fin d) K) * (Q : MvPowerSeries (Fin d) K)⁻¹ =
      (↑(P * H) : MvPowerSeries (Fin d) K) * φ ((D : MvPowerSeries (Fin d) F)⁻¹) := by
    calc
      _ = _ * (φ (D : MvPowerSeries (Fin d) F) * φ ((D : MvPowerSeries (Fin d) F)⁻¹)) := by
        rw [← map_mul, hDinv, map_one, mul_one]
      _ = _ := by
        simp only [hmapD, MvPolynomial.coe_mul]
        rw [show (P : MvPowerSeries (Fin d) K) * (Q : MvPowerSeries (Fin d) K)⁻¹ *
            ((Q * (H : MvPowerSeries (Fin d) K)) * φ ((D : MvPowerSeries (Fin d) F)⁻¹)) =
            (P * H * φ ((D : MvPowerSeries (Fin d) F)⁻¹)) *
              (Q * (Q : MvPowerSeries (Fin d) K)⁻¹) by ac_rfl, hQinv, mul_one]
  refine ⟨projectPolynomial ℓ (P * H), D, hD, fun n => ?_⟩
  rw [← projectSeries_coe, ← projectSeries_mul_map, ← hseries, coeff_projectSeries, ha, hfix]

end

end OMA.DiagFieldDescent

namespace DiagUniversal
/-- Uniform templates lift from arbitrarily long modular prefixes, preserving dimension. -/
theorem lift_prefixes (a : ℕ → ℚ) (d k : ℕ) (P Q : MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ))
    (hQ : MvPolynomial.constantCoeff Q = 1) (h : ∀ N B : ℕ, ∃ p > B, ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ∃ f : MvPolynomial (Fin k) ℤ →+* ZMod p, ∀ n < N,
      (a n).den * MvPowerSeries.coeff (index d n)
        ((MvPolynomial.map f P : MvPowerSeries (Fin d) (ZMod p)) * (MvPolynomial.map f Q : MvPowerSeries (Fin d) (ZMod p))⁻¹) = (a n).num) :
    ∃ A D : MvPolynomial (Fin d) ℚ, MvPolynomial.constantCoeff D ≠ 0 ∧
      ∀ n, MvPowerSeries.coeff (index d n)
        ((A : MvPowerSeries (Fin d) ℚ) * (D : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  obtain ⟨K,_,_,_,x,hx⟩ := DiagPrimeCompact.exists_finite_extension_solution_of_prefixes (equation P Q a) (by
    intro N B
    obtain ⟨p,hB,hp,f,hf⟩ := h N B
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨p,hB,hp,f,fun n hn => (equation_eval f P Q hQ a n).trans (sub_eq_zero.mpr (hf n hn))⟩)
  let f := (MvPolynomial.aeval x : MvPolynomial (Fin k) ℤ →ₐ[ℤ] K).toRingHom
  refine OMA.DiagFieldDescent.rational_diagonal_descends (MvPolynomial.map f P) (MvPolynomial.map f Q) ?_ a ?_
  · rw [MvPolynomial.constantCoeff_eq,MvPolynomial.coeff_map,← MvPolynomial.constantCoeff_eq,hQ,map_one]
    exact one_ne_zero
  · intro n
    have he : f (equation P Q a n) = 0 := hx n
    rw [equation_eval f P Q hQ a n,sub_eq_zero, mul_comm] at he
    let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [eq_ratCast (algebraMap ℚ K)]
    rw [Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr (a n).den_ne_zero)]
    exact he
end DiagUniversal
theorem OMA.solution : OMA.R_oeis_a275454_R1.H2 := DiagUniversal.lift_prefixes
