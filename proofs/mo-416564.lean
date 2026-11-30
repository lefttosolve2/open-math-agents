import OMAStatements.S_mo_416564

section

open OMA.S_mo_416564 Polynomial

private lemma residually_iff_span_eq_top {K A : Type*} [Field K] [CommRing A] [Algebra K A] :
    Residually K A ↔ ∀ (a : A) (b : K → A),
      Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) = ⊤ := by
  constructor
  · intro hres a b
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    obtain ⟨c, hc⟩ := (hres m hm).2 (Ideal.Quotient.mk m a)
    have hmem : a - algebraMap K A c ∈ m := by
      rw [← Ideal.Quotient.eq]
      exact hc.symm
    have h1 : 1 - (a - algebraMap K A c) * b c ∈ m :=
      hle (Ideal.subset_span ⟨c, rfl⟩)
    have h2 : (a - algebraMap K A c) * b c ∈ m := m.mul_mem_right (b c) hmem
    have hone : (1 : A) ∈ m := by
      simpa using m.add_mem h1 h2
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr hone)
  · intro hspan m hm
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    refine ⟨RingHom.injective (algebraMap K (A ⧸ m)), fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hno
    push Not at hno
    have hinv : ∀ c : K, ∃ r : A, 1 - (a - algebraMap K A c) * r ∈ m := by
      intro c
      have hne : Ideal.Quotient.mk m (a - algebraMap K A c) ≠ 0 := by
        intro hzero
        apply hno c
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero.symm
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m (a - algebraMap K A c))⁻¹
      refine ⟨r, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hr,
        mul_inv_cancel₀ hne, sub_self]
    choose b hb using hinv
    have hle : Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) ≤ m := by
      rw [Ideal.span_le]
      rintro _ ⟨c, rfl⟩
      exact hb c
    rw [hspan a b, top_le_iff] at hle
    exact hm.ne_top hle

private lemma residually_of_finiteType_of_isAlgClosed {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsAlgClosed K] : Residually K A := by
  intro m _
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have : Algebra.IsIntegral K (A ⧸ m) := Algebra.IsIntegral.of_finite K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private lemma residually_of_equiv_fin_pi {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (e : (A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) : Residually K A := by
  intro m _
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have hnil : nilradical A ≤ m := nilradical_le_prime m
  let q : (A ⧸ nilradical A) →ₐ[K] (A ⧸ m) :=
    Ideal.Quotient.liftₐ (nilradical A) (Ideal.Quotient.mkₐ K m) (fun _ hx ↦ by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hnil hx)
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk (nilradical A) a, rfl⟩
  let ψ : (Fin n → K) →ₐ[K] (A ⧸ m) := q.comp e.symm.toAlgHom
  have hψ_surj : Function.Surjective ψ := hq_surj.comp e.symm.surjective
  have hsum : (∑ i : Fin n, ψ (Pi.single i (1 : K))) ≠ 0 := by
    rw [← map_sum]
    have h1 : (∑ i : Fin n, Pi.single i (1 : K)) = (1 : Fin n → K) := by
      ext j
      simp
    rw [h1, map_one]
    exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨RingHom.injective (algebraMap K (A ⧸ m)), fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hψ_surj y
  refine ⟨f i, ?_⟩
  have hprod : (f - algebraMap K (Fin n → K) (f i)) * Pi.single i (1 : K) = 0 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [Pi.single_eq_of_ne hj]
  have hprod' : (ψ f - algebraMap K (A ⧸ m) (f i)) * ψ (Pi.single i (1 : K)) = 0 := by
    calc
      (ψ f - algebraMap K (A ⧸ m) (f i)) * ψ (Pi.single i (1 : K))
          = ψ ((f - algebraMap K (Fin n → K) (f i)) * Pi.single i (1 : K)) := by
            simp [map_mul, map_sub, AlgHom.commutes]
      _ = 0 := by rw [hprod, map_zero]
  exact (sub_eq_zero.mp (mul_eq_zero.mp hprod' |>.resolve_right hi)).symm

private lemma false_of_noether_pos {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (hres : Residually K A) (hnot : ¬ IsAlgClosed K) {s : ℕ}
    (g : MvPolynomial (Fin (s + 1)) K →ₐ[K] A) (hinj : Function.Injective g)
    (hint : g.IsIntegral) : False := by
  have hpoly : ∃ p : K[X], p.Monic ∧ Irreducible p ∧ ∀ c : K, p.eval c ≠ 0 := by
    by_contra! h
    exact hnot (IsAlgClosed.of_exists_root K h)
  obtain ⟨p, -, hp_irred, hp_no_root⟩ := hpoly
  let P : Ideal K[X] := Ideal.span ({p} : Set K[X])
  have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let : Field (K[X] ⧸ P) := Ideal.Quotient.field P
  let ev : MvPolynomial (Fin (s + 1)) K →ₐ[K] (K[X] ⧸ P) :=
    MvPolynomial.aeval (fun i : Fin (s + 1) ↦ if i = 0 then Ideal.Quotient.mk P X else 0)
  have hev_surj : Function.Surjective ev := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Polynomial.aeval (MvPolynomial.X 0) q, ?_⟩
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        AlgHom.commutes, ev, MvPolynomial.aeval_X, if_true]
      rfl
  let M : Ideal (MvPolynomial (Fin (s + 1)) K) := RingHom.ker ev.toRingHom
  have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom hev_surj
  let : Algebra (MvPolynomial (Fin (s + 1)) K) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin (s + 1)) K) A := ⟨hint⟩
  have hker : RingHom.ker (algebraMap (MvPolynomial (Fin (s + 1)) K) A) ≤ M := by
    change RingHom.ker g.toRingHom ≤ M
    rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hinj]
    exact bot_le
  obtain ⟨m, hm, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral M hker
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  obtain ⟨c, hc⟩ := (hres m hm).2 (Ideal.Quotient.mk m (g (MvPolynomial.X 0)))
  have hmemA : g (MvPolynomial.X 0 - MvPolynomial.C c) ∈ m := by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [← Ideal.Quotient.eq]
    exact hc.symm
  have hmemM : MvPolynomial.X 0 - MvPolynomial.C c ∈ M := by
    rw [← hcomap]
    exact hmemA
  have hev0 : ev (MvPolynomial.X 0 - MvPolynomial.C c) = 0 := hmemM
  have hq0 : Ideal.Quotient.mk P (X - C c) = 0 := by
    rw [map_sub]
    change Ideal.Quotient.mk P X - algebraMap K (K[X] ⧸ P) c = 0
    simpa [ev, MvPolynomial.algebraMap_eq] using hev0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq0
  have hassoc : Associated p (X - C c) :=
    Polynomial.associated_of_dvd_of_natDegree_le hq0 (Polynomial.X_sub_C_ne_zero c)
      (by rw [Polynomial.natDegree_X_sub_C]; exact hp_irred.natDegree_pos)
  have hdvd : (X - C c).eval c ∣ p.eval c := Polynomial.eval_dvd hassoc.symm.dvd
  simp only [eval_sub, eval_X, eval_C, sub_self, zero_dvd_iff] at hdvd
  exact hp_no_root c hdvd

private lemma equiv_fin_pi_of_isIntegral {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra.IsIntegral K A] (hres : Residually K A) :
    ∃ n : ℕ, Nonempty ((A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) := by
  have : Module.Finite K A := Algebra.IsIntegral.finite
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let R := A ⧸ nilradical A
  have : IsArtinianRing R := (Ideal.Quotient.mk_surjective (I := nilradical A)).isArtinianRing
  have : IsReduced R := (Ideal.isRadical_iff_quotient_reduced (nilradical A)).mp
    (Ideal.radical_isRadical ⊥)
  let e1 : R ≃ₐ[K] (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) :=
    (IsArtinianRing.equivPi R).restrictScalars K
  let (I : MaximalSpectrum R) : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have hbij : ∀ I : MaximalSpectrum R, Function.Bijective (algebraMap K (R ⧸ I.asIdeal)) := by
    intro I
    let m : Ideal A := I.asIdeal.comap (Ideal.Quotient.mk (nilradical A))
    have hm : m.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (nilradical A))
        Ideal.Quotient.mk_surjective
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    refine ⟨RingHom.injective (algebraMap K (R ⧸ I.asIdeal)), fun y ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨c, hc⟩ := (hres m hm).2 (Ideal.Quotient.mk m a)
    refine ⟨c, ?_⟩
    have hmem : a - algebraMap K A c ∈ m := Ideal.Quotient.eq.mp hc.symm
    have hmem' : Ideal.Quotient.mk (nilradical A) a - algebraMap K R c ∈ I.asIdeal := by
      simpa [m, Ideal.mem_comap] using hmem
    exact (Ideal.Quotient.eq.mpr hmem').symm
  let eI (I : MaximalSpectrum R) : (R ⧸ I.asIdeal) ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ I.asIdeal)) (hbij I)).symm
  let e2 : (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) ≃ₐ[K] (MaximalSpectrum R → K) :=
    AlgEquiv.piCongrRight eI
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  let σ : MaximalSpectrum R ≃ Fin (Fintype.card (MaximalSpectrum R)) :=
    Fintype.equivFin (MaximalSpectrum R)
  let e3 : (MaximalSpectrum R → K) ≃ₐ[K] (Fin (Fintype.card (MaximalSpectrum R)) → K) :=
    AlgEquiv.piCongrLeft' K (fun _ ↦ K) σ
  exact ⟨Fintype.card (MaximalSpectrum R), ⟨(e1.trans e2).trans e3⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_416564.main := by
  intro K A _ _ _
  refine ⟨residually_iff_span_eq_top, fun hft ↦ ⟨fun hres ↦ ?_, ?_⟩⟩
  · by_cases hclosed : IsAlgClosed K
    · exact Or.inl hclosed
    · refine Or.inr ?_
      by_cases hnt : Nontrivial A
      · obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
        cases s with
        | zero =>
          have hcomp : algebraMap K A = g.toRingHom.comp MvPolynomial.C := by
            ext c
            simp
          have hintK : (algebraMap K A).IsIntegral := by
            rw [hcomp]
            exact (RingHom.isIntegral_of_surjective _
              (MvPolynomial.C_surjective (Fin 0))).trans _ _ hint
          have : Algebra.IsIntegral K A := ⟨hintK⟩
          exact equiv_fin_pi_of_isIntegral hres
        | succ s' =>
          exact (false_of_noether_pos hres hclosed g hinj hint).elim
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have : Subsingleton (A ⧸ nilradical A) :=
          Function.Surjective.subsingleton Ideal.Quotient.mk_surjective
        refine ⟨0, ⟨{
          toFun := fun _ _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          commutes' := fun _ ↦ Subsingleton.elim _ _ }⟩⟩
  · rintro (hclosed | ⟨n, ⟨e⟩⟩)
    · exact residually_of_finiteType_of_isAlgClosed
    · exact residually_of_equiv_fin_pi e

end
