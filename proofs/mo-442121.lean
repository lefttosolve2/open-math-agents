import OMAStatements.S_mo_442121

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  have hNoeth : IsNoetherianRing A := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let M : Submodule K A := I.restrictScalars K
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian M
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro x hx
      have : x ∈ M := by rw [← hs]; exact Submodule.subset_span hx
      exact this
    · intro x hx
      have hxM : x ∈ Submodule.span K (s : Set A) := by rw [hs]; exact hx
      exact Submodule.span_subset_span K A _ hxM
  have hfinP : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hFinP : Finite (minimalPrimes A) := hfinP.to_subtype
  have hroots_fin : ∀ (f : Polynomial K), f ≠ 0 →
      Finite {a : A | Polynomial.aeval a f = 0} := by
    intro f hf
    let Φ : A → ∀ P : minimalPrimes A, A ⧸ P.1 := fun a P => Ideal.Quotient.mk P.1 a
    have hΦinj : Function.Injective Φ := by
      intro a b hab
      have hmem : ∀ P ∈ minimalPrimes A, a - b ∈ P := by
        intro P hP
        have hEq : Ideal.Quotient.mk P a = Ideal.Quotient.mk P b := congrFun hab ⟨P, hP⟩
        exact Ideal.Quotient.eq.mp hEq
      have hnil : a - b ∈ nilradical A := by
        rw [nilradical, ← Ideal.sInf_minimalPrimes]
        exact Ideal.mem_sInf.mpr hmem
      exact sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
    have hfinQ : ∀ P : minimalPrimes A,
        Finite {y : A ⧸ P.1 | Polynomial.aeval y f = 0} := by
      intro P
      have hP : P.1.IsPrime := P.2.1.1
      have hDom : IsDomain (A ⧸ P.1) := Ideal.Quotient.isDomain P.1
      let g : Polynomial (A ⧸ P.1) := f.map (algebraMap K (A ⧸ P.1))
      have hg : g ≠ 0 := by
        intro h0
        apply hf
        exact (Polynomial.map_eq_zero_iff (RingHom.injective (algebraMap K (A ⧸ P.1)))).mp h0
      classical
      refine Finite.of_injective
        (f := fun y : {y : A ⧸ P.1 | Polynomial.aeval y f = 0} =>
          (⟨y.1, by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hg]
            change g.eval y.1 = 0
            rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
            exact y.2⟩ :
            g.roots.toFinset)) ?_
      intro u v huv
      exact Subtype.ext (congrArg (fun x : g.roots.toFinset => (x : A ⧸ P.1)) huv)
    refine Finite.of_injective
      (f := fun a : {a : A | Polynomial.aeval a f = 0} =>
        fun P : minimalPrimes A =>
          (⟨Ideal.Quotient.mk P.1 a.1, by
            have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K P.1) a.1 f
            have ha : Polynomial.aeval a.1 f = 0 := a.2
            rw [ha, map_zero] at h1
            exact h1⟩ : {y : A ⧸ P.1 | Polynomial.aeval y f = 0})) ?_
    intro u v huv
    apply Subtype.ext
    apply hΦinj
    funext P
    exact congrArg Subtype.val (congrFun huv P)
  let b := Module.finBasis K A
  have hfin_root : ∀ i, Finite {a : A | Polynomial.aeval a (minpoly K (b i)) = 0} := fun i =>
    hroots_fin (minpoly K (b i)) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (b i)))
  refine Finite.of_injective
    (f := fun σ : A ≃ₐ[K] A =>
      fun i => (⟨σ (b i), by
        have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom (b i) (minpoly K (b i))
        rw [minpoly.aeval, map_zero] at h1
        exact h1⟩ : {a : A | Polynomial.aeval a (minpoly K (b i)) = 0})) ?_
  intro σ τ hστ
  ext x
  have hlin : σ.toLinearMap = τ.toLinearMap := b.ext fun i => by
    exact congrArg Subtype.val (congrFun hστ i)
  exact congrArg (fun f => f x) hlin
