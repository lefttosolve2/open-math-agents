import OMAStatements.S_mo_416564

open OMA.S_mo_416564

private theorem span_criterion (K A : Type*) [Field K] [CommRing A] [Algebra K A] :
    Residually K A ↔ ∀ (a : A) (b : K → A),
      Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) = ⊤ := by
  classical
  constructor
  · intro h a b
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    let : m.IsMaximal := hm
    let : _ := Ideal.Quotient.field m
    obtain ⟨c, hc⟩ := (h m hm).2 (Ideal.Quotient.mk m a)
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (Ideal.subset_span (Set.mem_range_self c)))
    simp [map_sub, map_mul, Ideal.Quotient.mk_algebraMap, hc] at hz
  · intro h m hm
    let : m.IsMaximal := hm
    let : _ := Ideal.Quotient.field m
    refine ⟨(algebraMap K (A ⧸ m)).injective, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hn
    have nz (c : K) : Ideal.Quotient.mk m (a - algebraMap K A c) ≠ 0 := by
      simp only [map_sub, Ideal.Quotient.mk_algebraMap, sub_ne_zero]
      exact fun e => hn ⟨c, e.symm⟩
    choose b hb using fun c : K =>
      Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk m (a - algebraMap K A c))⁻¹)
    have hle : Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) ≤ m := by
      rw [Ideal.span_le]
      rintro _ ⟨c, rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_sub, map_one, map_mul, hb]
      rw [← map_sub, mul_inv_cancel₀ (nz c), sub_self]
    exact hm.ne_top (top_le_iff.mp (h a b ▸ hle))

private theorem artinian_of_residual (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (h : Residually K A) (hn : ¬ IsAlgClosed K) :
    IsArtinianRing A := by
  classical
  by_cases ha : Nontrivial A
  · let : _ := ha
    obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg K A
    have hz : n = 0 := by
      by_contra hnpos
      have i : Fin n := ⟨0, Nat.pos_of_ne_zero hnpos⟩
      apply hn
      apply IsAlgClosed.of_exists_root
      intro p hp hi
      let : Fact (Irreducible p) := ⟨hi⟩
      let B := MvPolynomial (Fin n) K
      let : Algebra B A := g.toRingHom.toAlgebra
      let : Module.Finite B A := hfin
      let q : B →ₐ[K] AdjoinRoot p := MvPolynomial.aeval fun _ => AdjoinRoot.root p
      have qX : q (MvPolynomial.X i) = AdjoinRoot.root p :=
        MvPolynomial.aeval_X (R := K) (fun _ : Fin n => AdjoinRoot.root p) i
      have he :
          q.comp (Polynomial.aeval (MvPolynomial.X i : B)) =
            Polynomial.aeval (AdjoinRoot.root p) := by
        ext
        simpa only [AlgHom.comp_apply, Polynomial.aeval_X] using qX
      have hq : Function.Surjective q := by
        intro z
        obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective z
        exact ⟨Polynomial.aeval (MvPolynomial.X i : B) r, by
          rw [← AlgHom.comp_apply, he, AdjoinRoot.aeval_eq]⟩
      let P : Ideal B := RingHom.ker q.toRingHom
      let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective q.toRingHom hq
      have hker : RingHom.ker (algebraMap B A) ≤ P :=
        (RingHom.injective_iff_ker_eq_bot _ |>.mp hg).trans_le bot_le
      obtain ⟨m, hm, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
      obtain ⟨c, hc⟩ := (h m hm).2 (Ideal.Quotient.mk m (g (MvPolynomial.X i)))
      have hx : MvPolynomial.X i - MvPolynomial.C c ∈ P := by
        rw [← hcomap, Ideal.mem_comap]
        change g (MvPolynomial.X i - MvPolynomial.C c) ∈ m
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simp [hc, ← MvPolynomial.algebraMap_eq]
      have hroot : AdjoinRoot.root p = algebraMap K (AdjoinRoot p) c := by
        change q (MvPolynomial.X i - MvPolynomial.C c) = 0 at hx
        have qC : q (MvPolynomial.C c) = algebraMap K (AdjoinRoot p) c := q.commutes c
        rwa [map_sub, qX, qC, sub_eq_zero] at hx
      refine ⟨c, (algebraMap K (AdjoinRoot p)).injective ?_⟩
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ← hroot, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_self]
    subst n
    have he : (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.toRingHom =
        algebraMap K (MvPolynomial (Fin 0) K) := by ext c; simp
    have hcomp : g.toRingHom.comp (algebraMap K (MvPolynomial (Fin 0) K)) =
        algebraMap K A := by ext c; exact g.commutes c
    have hf : (algebraMap K A).Finite :=
      hcomp ▸ RingHom.Finite.comp hfin (he ▸ (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.toRingEquiv.finite)
    let : Module.Finite K A := RingHom.finite_algebraMap.mp hf
    exact IsArtinianRing.of_finite K A
  · let : Subsingleton A := not_nontrivial_iff_subsingleton.mp ha
    exact Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)

private theorem residual_of_product (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    (n : ℕ) (e : (A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) : Residually K A := by
  classical
  intro m hm
  let : m.IsMaximal := hm
  let : _ := Ideal.Quotient.field m
  let q := (Ideal.Quotient.factorₐ K (nilradical_le_prime m)).comp e.symm.toAlgHom
  refine ⟨(algebraMap K (A ⧸ m)).injective, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let y := e (Ideal.Quotient.mk (nilradical A) a)
  have hqy : q y = Ideal.Quotient.mk m a := by simp [q, y]
  have hz : ∏ i : Fin n, (y - algebraMap K (Fin n → K) (y i)) = 0 := by
    ext j
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hqz := congrArg q hz
  simp only [map_zero, map_prod, map_sub, AlgHom.commutes] at hqz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hqz
  exact ⟨y i, (sub_eq_zero.mp hi).symm.trans hqy⟩

theorem OMA.solution : type_of% @OMA.S_mo_416564.main := by
  intro K A _ _ _
  refine ⟨span_criterion K A, fun hft => ?_⟩
  let : Algebra.FiniteType K A := hft
  classical
  constructor
  · intro h
    by_cases ha : IsAlgClosed K
    · exact Or.inl ha
    · right
      let : IsArtinianRing A := artinian_of_residual K A h ha
      let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
      let e := (IsArtinianRing.quotNilradicalEquivPi A).restrictScalars K
      let e' (m : MaximalSpectrum A) : K ≃ₐ[K] (A ⧸ m.asIdeal) :=
        AlgEquiv.ofBijective (Algebra.ofId _ _) (h m.asIdeal m.isMaximal)
      let e'' := AlgEquiv.piCongrRight fun m => (e' m).symm
      refine ⟨Fintype.card (MaximalSpectrum A), ⟨(e.trans e'').trans ?_⟩⟩
      exact AlgEquiv.piCongrLeft' _ _ (Fintype.equivFin (MaximalSpectrum A))
  · rintro (ha | ⟨n, ⟨e⟩⟩)
    · let : IsAlgClosed K := ha
      intro m hm
      let : m.IsMaximal := hm
      let : _ := Ideal.Quotient.field m
      let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
      let g : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
      exact ⟨(algebraMap K (A ⧸ m)).injective, fun x => ⟨g x, g.injective (g.commutes _)⟩⟩
    · exact residual_of_product K A n e
