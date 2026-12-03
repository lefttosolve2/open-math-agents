import OMAStatements.S_mo_444881

open scoped BigOperators Matrix MatrixGroups Polynomial
open OMA.S_mo_444881

namespace OMA.S_mo_444881

private theorem one_mem_periods (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private noncomputable def coefficients (N : ℕ) : Forms N →ₗ[ℂ] (ℕ → ℂ) where
  toFun f := coefficient f
  map_add' f g := by
    ext m
    simp [coefficient, ModularForm.qExpansion_add zero_lt_one (one_mem_periods N)]
  map_smul' a f := by
    ext m
    simp [coefficient, ModularForm.qExpansion_smul zero_lt_one (one_mem_periods N)]

private theorem coefficients_apply {N : ℕ} (f : Forms N) (m : ℕ) :
    coefficients N f m = coefficient f m := rfl

private theorem coefficients_injective (N : ℕ) : Function.Injective (coefficients N) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro f hf
  apply (ModularForm.qExpansion_eq_zero_iff zero_lt_one (one_mem_periods N) f).mp
  ext m
  simpa [coefficients_apply, coefficient] using congrFun hf m

/-- A positive-weight form at this level cannot have a nonzero constant q-expansion. -/
private theorem positive_coefficients_injective {N : ℕ} (hN : 0 < N) {f g : Forms N}
    (hfg : ∀ n, 0 < n → coefficient f n = coefficient g n) : f = g := by
  let u := f - g
  have hu : ∀ n, 0 < n → coefficient u n = 0 := by
    intro n hn
    change coefficients N (f - g) n = 0
    rw [map_sub, Pi.sub_apply, coefficients_apply, coefficients_apply, hfg n hn, sub_self]
  let : Fact (IsCusp OnePoint.infty
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one (one_mem_periods N)⟩
  have constant (z : UpperHalfPlane) : u z = coefficient u 0 := by
    have hsum := ModularForm.hasSum_qExpansion u zero_lt_one (one_mem_periods N) z
    have hseq : (fun m => coefficient u m * (Function.Periodic.qParam 1 z) ^ m) =
        fun m => if m = 0 then coefficient u 0 else 0 := by
      funext m
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm, hu m (Nat.pos_of_ne_zero hm)]
    change HasSum (fun m => coefficient u m * (Function.Periodic.qParam 1 z) ^ m) (u z) at hsum
    rw [hseq] at hsum
    exact hsum.unique (hasSum_ite_eq 0 (coefficient u 0))
  let γ : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change ((N : ℤ) : ZMod N) = 0
    simp
  have hslash := SlashInvariantForm.slash_action_eqn_SL'' u hγ UpperHalfPlane.I
  rw [constant, constant] at hslash
  have hfactor : (UpperHalfPlane.denom γ UpperHalfPlane.I : ℂ) ^ (2 : ℤ) ≠ 1 := by
    have h10 : (γ : GL (Fin 2) ℝ).val 1 0 = (N : ℝ) := by
      change ((N : ℤ) : ℝ) = (N : ℝ)
      simp
    have h11 : (γ : GL (Fin 2) ℝ).val 1 1 = 1 := by
      change ((1 : ℤ) : ℝ) = 1
      simp
    have hdenom : UpperHalfPlane.denom γ UpperHalfPlane.I = (N : ℂ) * Complex.I + 1 := by
      simp only [UpperHalfPlane.denom, h10, h11, UpperHalfPlane.coe_I,
        Complex.ofReal_natCast, Complex.ofReal_one]
    intro h
    rw [hdenom] at h
    have him := congrArg Complex.im h
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im,
      Complex.add_re] at him
    exact (Nat.ne_of_gt hN) him
  have hc : coefficient u 0 = 0 := by
    by_contra hn
    apply hfactor
    exact mul_right_cancel₀ hn (hslash.symm.trans (one_mul _).symm)
  apply sub_eq_zero.mp
  apply ModularForm.ext
  intro z
  change u z = 0
  exact (constant z).trans hc

/-- The usual Hecke coefficient formula defines a linear map over any coefficient field. -/
private def hecke {K : Type*} [Field K] (N n : ℕ) : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a m := ∑ d ∈ heckeDivisors N n m, (d : K) * a (n / d * (m / d))
  map_add' a b := by
    ext m
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ac_rfl

private theorem hecke_apply {K : Type*} [Field K] (N n : ℕ) (a : ℕ → K) (m : ℕ) :
    hecke N n a m = ∑ d ∈ heckeDivisors N n m, (d : K) * a (n / d * (m / d)) := rfl

private theorem complex_eigen {N : ℕ} {f : Forms N} (hf : IsNormalizedEigenform f) {n : ℕ}
    (hn : 0 < n) : hecke N n (coefficients N f) = coefficient f n • coefficients N f := by
  ext m
  exact hf.2 n hn m

/-- A normalized simultaneous eigenform belongs to any normalized simultaneous eigenbasis. -/
private theorem eigenform_mem_basis {N r : ℕ} (hN : 0 < N)
    (b : Module.Basis (Fin r) ℂ (Forms N)) (hb : ∀ i, IsNormalizedEigenform (b i))
    {f : Forms N} (hf : IsNormalizedEigenform f) : ∃ i, b i = f := by
  classical
  let a : Fin r → ℂ := fun i => b.repr f i
  have ha : ∑ i, a i • b i = f := b.sum_repr f
  have hfne : f ≠ 0 := by
    intro h
    have h1 := hf.1
    rw [← coefficients_apply, h, map_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    simp [hz] at ha
    exact hfne ha.symm
  have hbq : LinearIndependent ℂ (fun j => coefficients N (b j)) :=
    b.linearIndependent.map' (coefficients N) (LinearMap.ker_eq_bot.mpr (coefficients_injective N))
  have hsum : ∑ j, a j • coefficients N (b j) = coefficients N f := by
    simpa only [map_sum, LinearMap.map_smul] using congrArg (coefficients N) ha
  refine ⟨i, positive_coefficients_injective hN (fun n hn => ?_)⟩
  have hr : ∑ j, ((coefficient (b j) n - coefficient f n) * a j) •
      coefficients N (b j) = 0 := by
    have h := congrArg (hecke N n) hsum
    simp only [map_sum, LinearMap.map_smul, complex_eigen (hb _) hn, complex_eigen hf hn] at h
    rw [← hsum, Finset.smul_sum] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    simpa only [sub_mul, sub_smul, smul_smul, mul_comm (a _) (coefficient (b _) n),
      mul_comm (coefficient f n) (a _)] using h
  have hz := linearIndependent_iff'.mp hbq Finset.univ _ hr i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)

/-- Distinct simultaneous eigenvalue systems give linearly independent nonzero eigenvectors. -/
private theorem independent_of_separating {K M ι τ : Type*} [Field K]
    [AddCommGroup M] [Module K M] (v : ι → M) (T : τ → M →ₗ[K] M) (a : τ → ι → K)
    (hv : ∀ i, v i ≠ 0) (hT : ∀ n i, T n (v i) = a n i • v i)
    (hsep : ∀ i j, i ≠ j → ∃ n, a n i ≠ a n j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    intro c h
    rw [Finset.sum_insert his] at h
    have hz : ∀ j ∈ s, c j = 0 := by
      intro j hj
      obtain ⟨n, hn⟩ := hsep j i (fun hji => his (hji ▸ hj))
      have hsum : ∑ k ∈ s, ((a n k - a n i) * c k) • v k = 0 := by
        have he := congrArg (T n) h
        simp only [map_add, map_sum, LinearMap.map_smul, hT, map_zero] at he
        have hs := congrArg (fun x : M => a n i • x) h
        simp only [smul_add, Finset.smul_sum, smul_zero] at hs
        have hd := sub_eq_zero.mpr (he.trans hs.symm)
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at hd
        simpa only [smul_smul, mul_comm (c _) (a n _), sub_self, zero_add,
          sub_mul, sub_smul] using hd
      exact (mul_eq_zero.mp (ih _ hsum j hj)).resolve_left (sub_ne_zero.mpr hn)
    have hzero : ∑ j ∈ s, c j • v j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hz j hj, zero_smul])
    rw [hzero, add_zero] at h
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (smul_eq_zero.mp h).resolve_right (hv _)
    · exact hz j hj

/-- A nonzero algebraic difference has an integral polynomial with nonzero constant term. -/
private theorem integral_polynomial {x : ℂ} (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∃ P : ℤ[X], P.coeff 0 ≠ 0 ∧ Polynomial.aeval x P = 0 :=
  ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hx).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hne)

/-- A reduction can kill a root of such a polynomial only in a characteristic dividing its
constant term. -/
private theorem reduce_root_ne_zero {R : Subring ℂ} {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (ρ : R →+* K) (z : R) {P : ℤ[X]}
    (hroot : Polynomial.aeval (z : ℂ) P = 0) (hp : ¬ (p : ℤ) ∣ P.coeff 0) :
    ρ z ≠ 0 := by
  intro hz
  have heval : Polynomial.aeval z P = 0 := by
    apply Subtype.val_injective
    change R.subtype (Polynomial.aeval z P) = R.subtype 0
    simpa [Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.eq_intCast'] using hroot
  have hk := congrArg ρ heval
  apply hp
  apply (CharP.intCast_eq_zero_iff K p _).mp
  simpa [Polynomial.aeval_def, Polynomial.hom_eval₂, hz, Polynomial.eval₂_at_zero] using hk

private theorem reduced_eigen {N : ℕ} {R : Subring ℂ} {K : Type*} [Field K]
    (ρ : R →+* K) (f : Forms N) (hf : IsNormalizedEigenform f)
    (hR : ∀ m, coefficient f m ∈ R) {n : ℕ} (hn : 0 < n) :
    hecke N n (fun m => ρ ⟨coefficient f m, hR m⟩) =
      ρ ⟨coefficient f n, hR n⟩ • (fun m => ρ ⟨coefficient f m, hR m⟩) := by
  ext m
  have h :
      (∑ d ∈ heckeDivisors N n m, (d : R) * ⟨coefficient f (n / d * (m / d)), hR _⟩) =
        (⟨coefficient f n, hR n⟩ : R) * ⟨coefficient f m, hR m⟩ := by
    apply R.subtype_injective
    simpa only [map_sum, map_mul, map_natCast, Subring.subtype_apply] using hf.2 n hn m
  simpa only [hecke_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_natCast] using
    congrArg ρ h

end OMA.S_mo_444881

theorem OMA.solution : type_of% @OMA.S_mo_444881.main := by
  classical
  intro N hN
  by_cases hExists : ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ (Forms N)),
      (∀ i, IsNormalizedEigenform (b i)) ∧ ∀ i n, IsAlgebraic ℚ (coefficient (b i) n)
  · obtain ⟨s, basis, hBasis, hAlg⟩ := hExists
    let Pairs := {ij : Fin s × Fin s // ij.1 ≠ ij.2}
    have hsep : ∀ ij : Pairs, ∃ n : ℕ, 0 < n ∧
        coefficient (basis ij.val.1) n ≠ coefficient (basis ij.val.2) n := by
      intro ij
      by_contra! h
      exact ij.prop (basis.injective (positive_coefficients_injective hN h))
    choose n hn hdiff using hsep
    have hpoly (ij : Pairs) : ∃ P : ℤ[X], P.coeff 0 ≠ 0 ∧
        Polynomial.aeval (coefficient (basis ij.val.1) (n ij) -
          coefficient (basis ij.val.2) (n ij)) P = 0 :=
      integral_polynomial ((hAlg _ _).sub (hAlg _ _)) (sub_ne_zero.mpr (hdiff ij))
    choose P hP hroot using hpoly
    let D : ℤ := ∏ ij : Pairs, (P ij).coeff 0
    refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun ij _ => hP ij), ?_⟩
    intro p hp hpD r b hb R hR hbR K hK hfin hchar ρ
    let v : Fin r → ℕ → K := fun i m => ρ ⟨coefficient (b i) m, hbR i m⟩
    have hone (i : Fin r) : v i 1 = 1 := by
      have h : (⟨coefficient (b i) 1, hbR i 1⟩ : R) = 1 := Subtype.ext (hb i).1
      simp [v, h]
    have hli : LinearIndependent K v := by
      apply independent_of_separating v (fun n : {n : ℕ // 0 < n} => hecke N n.val)
        (fun n i => v i n.val)
      · intro i h
        have hh := congrFun h 1
        rw [hone, Pi.zero_apply] at hh
        exact one_ne_zero hh
      · intro n i
        exact reduced_eigen ρ (b i) (hb i) (hbR i) n.prop
      · intro i j hij
        obtain ⟨i', hi'⟩ := eigenform_mem_basis hN basis hBasis (hb i)
        obtain ⟨j', hj'⟩ := eigenform_mem_basis hN basis hBasis (hb j)
        have hij' : i' ≠ j' := by
          intro h
          exact hij (b.injective (hi'.symm.trans ((congrArg basis h).trans hj')))
        let ij : Pairs := ⟨(i', j'), hij'⟩
        refine ⟨⟨n ij, hn ij⟩, ?_⟩
        let z : R := ⟨coefficient (b i) (n ij), hbR i _⟩ -
          ⟨coefficient (b j) (n ij), hbR j _⟩
        have hz : Polynomial.aeval (z : ℂ) (P ij) = 0 := by
          change Polynomial.aeval (coefficient (b i) (n ij) -
            coefficient (b j) (n ij)) (P ij) = 0
          simpa only [← hi', ← hj'] using hroot ij
        have hpd : ¬ (p : ℤ) ∣ (P ij).coeff 0 := fun hd =>
          hpD (hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)))
        simpa only [v, z, map_sub, sub_ne_zero] using reduce_root_ne_zero ρ z hz hpd
    let seriesCoefficients : PowerSeries K →ₗ[K] (ℕ → K) :=
      LinearMap.pi PowerSeries.coeff
    apply LinearIndependent.of_comp seriesCoefficients
    have hcomp : seriesCoefficients ∘ (fun i => reducedExpansion ρ (b i) (hbR i)) = v := by
      funext i m
      change PowerSeries.coeff m (PowerSeries.mk (v i)) = v i m
      exact PowerSeries.coeff_mk m (v i)
    rwa [hcomp]
  · refine ⟨1, one_ne_zero, ?_⟩
    intro p hp hpD r b hb R hR hbR
    exact (hExists ⟨r, b, hb, fun i n => hR ⟨coefficient (b i) n, hbR i n⟩⟩).elim
