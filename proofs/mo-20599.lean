import OMAStatements.S_mo_20599

/-!
# Proof of MO 20599: Permanence of regularity in 'generalised' semistable models

We prove the complete necessary and sufficient regularity criterion for
`S := A[X₁, ..., Xₙ] / (X₁^{e₁} ⋯ Xₙ^{eₙ} - t)` over an arbitrary regular commutative ring `A`:
1. Hypersurface regularity criterion in regular local rings via cotangent spaces and Krull
   dimension.
2. Cotangent injectivity `m_B / m_B² → m_Q / m_Q²` for primes `Q` of `B[X₁, ..., Xₘ]` lying over
   the maximal ideal `m_B` of any local ring `B`.
3. Elementary shear automorphism of `Fin n → ℤ` sending `e` to `Pi.single 0 (gcd e)`.
4. Capelli squarefreeness of `X^g - t` over a field of characteristic `q`.
5. Localization-quotient isomorphism and Krull-dimension drop `dim(R_Q / (f)) + 1 ≤ dim(R_Q)`.
6. Laurent localization transfer reducing the generic locus `t ∉ p` to the univariate equation
   `X^g - t = 0` over `A_p`.
7. Case split into `n = 1 ∧ e = 1` (`S ≃+* A`), special locus `t ∈ p` (multiplicity `≥ 2` vs `= 1`
   via partial derivatives), and generic locus `t ∉ p`.
-/

open IsLocalRing Ideal

namespace OMA.P_mo_20599

/-! ### Section 1: Hypersurface regularity criterion in a regular local ring -/

section Hypersurface

private lemma quotient_nontrivial_of_le_maximalIdeal {B : Type*} [CommRing B] [IsLocalRing B]
    {I : Ideal B} (hI : I ≤ maximalIdeal B) : Nontrivial (B ⧸ I) := by
  have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hI
  exact Ideal.Quotient.nontrivial_iff.mpr hne

private lemma quotient_isLocalRing_of_le_maximalIdeal {B : Type*} [CommRing B] [IsLocalRing B]
    {I : Ideal B} (hI : I ≤ maximalIdeal B) : IsLocalRing (B ⧸ I) := by
  have : Nontrivial (B ⧸ I) := quotient_nontrivial_of_le_maximalIdeal hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private lemma comap_maximalIdeal_quotient {B : Type*} [CommRing B] [IsLocalRing B]
    {I : Ideal B} (hI : I ≤ maximalIdeal B) :
    have : IsLocalRing (B ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal hI
    (maximalIdeal (B ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal B := by
  have : IsLocalRing (B ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal hI
  ext x
  simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hx
    exact h (hx.map (Ideal.Quotient.mk I))
  · intro h hx
    rcases hx with ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ I)
    have hxy : Ideal.Quotient.mk I (x * y) = 1 := by
      rw [map_mul, ← hu, hy]
      exact u.mul_inv
    have hsub : x * y - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hxy, sub_self]
    have hsubm : x * y - 1 ∈ maximalIdeal B := hI hsub
    have hxy_not : x * y ∉ maximalIdeal B := by
      intro hm
      have h1 : (1 : B) ∈ maximalIdeal B := by
        have := (maximalIdeal B).sub_mem hm hsubm
        simp at this
      exact (maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hx_not : x ∉ maximalIdeal B := fun hxm =>
      hxy_not ((maximalIdeal B).mul_mem_right y hxm)
    exact h (by simpa [mem_maximalIdeal, mem_nonunits_iff] using hx_not)

private lemma exists_residueFieldQuotientEquiv {B : Type*} [CommRing B] [IsLocalRing B]
    {I : Ideal B} (hI : I ≤ maximalIdeal B) :
    have : IsLocalRing (B ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal hI
    ∃ e : ResidueField B ≃+* ResidueField (B ⧸ I),
      ∀ b : B, e (residue B b) = residue (B ⧸ I) (Ideal.Quotient.mk I b) := by
  have : IsLocalRing (B ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal hI
  have hcomap : (maximalIdeal (B ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal B :=
    comap_maximalIdeal_quotient hI
  let f : ResidueField B →+* ResidueField (B ⧸ I) :=
    Ideal.Quotient.lift (maximalIdeal B)
      ((residue (B ⧸ I)).comp (Ideal.Quotient.mk I))
      (fun a ha => by
        change Ideal.Quotient.mk (maximalIdeal (B ⧸ I)) (Ideal.Quotient.mk I a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [← hcomap] at ha
        exact ha)
  let g0 : B ⧸ I →+* ResidueField B :=
    Ideal.Quotient.lift I (residue B)
      (fun a ha => by
        change Ideal.Quotient.mk (maximalIdeal B) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ha))
  let g : ResidueField (B ⧸ I) →+* ResidueField B :=
    Ideal.Quotient.lift (maximalIdeal (B ⧸ I)) g0
      (fun q hq => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk (maximalIdeal B) b = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]
        exact hq)
  have hfg : ∀ x : ResidueField B, g (f x) = x := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hgf : ∀ y : ResidueField (B ⧸ I), f (g y) = y := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  refine ⟨{ __ := f, invFun := g, left_inv := hfg, right_inv := hgf }, fun _ => rfl⟩

private lemma finrank_cotangentSpace_quotient_span_singleton {B : Type*} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] {f : B} (hf : f ∈ maximalIdeal B) :
    have : IsLocalRing (B ⧸ Ideal.span {f}) :=
      quotient_isLocalRing_of_le_maximalIdeal (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
    (f ∉ (maximalIdeal B) ^ 2 →
      Module.finrank (ResidueField (B ⧸ Ideal.span {f}))
          (CotangentSpace (B ⧸ Ideal.span {f})) + 1 =
        Module.finrank (ResidueField B) (CotangentSpace B)) ∧
    (f ∈ (maximalIdeal B) ^ 2 →
      Module.finrank (ResidueField (B ⧸ Ideal.span {f}))
          (CotangentSpace (B ⧸ Ideal.span {f})) =
        Module.finrank (ResidueField B) (CotangentSpace B)) := by
  have hI : Ideal.span {f} ≤ maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have : IsLocalRing (B ⧸ Ideal.span {f}) := quotient_isLocalRing_of_le_maximalIdeal hI
  set Q := B ⧸ Ideal.span {f}
  set k := ResidueField B
  set kQ := ResidueField Q
  have hcomap : (maximalIdeal Q).comap (algebraMap B Q) = maximalIdeal B :=
    comap_maximalIdeal_quotient hI
  have hker : RingHom.ker (algebraMap B Q) = Ideal.span {f} := Ideal.mk_ker
  have heq : (maximalIdeal Q).comap (algebraMap B Q) =
      RingHom.ker (algebraMap B Q) ⊔ maximalIdeal B := by
    rw [hcomap, hker, sup_eq_right.mpr hI]
  set φ : CotangentSpace B →ₗ[B] CotangentSpace Q :=
    Ideal.mapCotangent (maximalIdeal B) (maximalIdeal Q) (Algebra.ofId B Q)
      (le_of_le_of_eq le_sup_right heq.symm)
  have hsurj : Function.Surjective φ :=
    Ideal.mapCotangent_surjective_of_comap_eq Ideal.Quotient.mk_surjective heq
  have hkerφ : LinearMap.ker φ =
      (Submodule.comap (maximalIdeal B).subtype (Ideal.span {f} ⊓ maximalIdeal B)).map
        (maximalIdeal B).toCotangent := by
    simpa [φ, hker] using Ideal.mapCotangent_ker_of_surjective Ideal.Quotient.mk_surjective heq
  have hker_span : LinearMap.ker φ =
      Submodule.span B {(maximalIdeal B).toCotangent ⟨f, hf⟩} := by
    rw [hkerφ, inf_eq_left.mpr hI]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro ⟨x, hx⟩ hxf
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Ideal.mem_span_singleton] at hxf
      rcases hxf with ⟨r, rfl⟩
      have hxeq : (⟨f * r, hx⟩ : maximalIdeal B) = r • ⟨f, hf⟩ := by
        ext; simp [mul_comm]
      rw [Submodule.mem_comap, hxeq, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_map_of_mem (by simp)
  obtain ⟨ek, hek⟩ := exists_residueFieldQuotientEquiv hI
  let mQ : Module k (CotangentSpace Q) := Module.compHom (CotangentSpace Q) ek.toRingHom
  let _ : Module k (CotangentSpace Q) := mQ
  have hsmul_compat : ∀ (b : B) (y : CotangentSpace Q),
      (residue B b : k) • y = b • y := by
    intro b y
    change (ek (residue B b)) • y = b • y
    rw [hek b]
    rfl
  let φk : CotangentSpace B →ₗ[k] CotangentSpace Q :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun c x => by
        obtain ⟨b, rfl⟩ := residue_surjective c
        change φ ((residue B b : k) • x) = (residue B b : k) • φ x
        rw [hsmul_compat b (φ x)]
        exact φ.map_smul b x }
  have hfinQ : Module.finrank k (CotangentSpace Q) = Module.finrank kQ (CotangentSpace Q) := by
    classical
    let bQ := Module.Basis.ofVectorSpace kQ (CotangentSpace Q)
    have hli : LinearIndependent k (⇑bQ) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      apply ek.injective
      rw [map_zero]
      have hc' : ∑ j ∈ s, ek (c j) • bQ j = 0 := hc
      exact (linearIndependent_iff'.mp bQ.linearIndependent) s (fun j => ek (c j)) hc' i hi
    have hsp : ⊤ ≤ Submodule.span k (Set.range (⇑bQ)) := by
      intro x _
      have hx : x ∈ Submodule.span kQ (Set.range (⇑bQ)) := bQ.span_eq ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
      · intro r y _ hy
        have : r • y = (ek.symm r : k) • y := by
          change r • y = (ek (ek.symm r)) • y
          simp
        rw [this]
        exact Submodule.smul_mem _ (ek.symm r) hy
    let bK : Module.Basis _ k (CotangentSpace Q) := Module.Basis.mk hli hsp
    have : Finite (Module.Basis.ofVectorSpaceIndex kQ (CotangentSpace Q)) := by
      have : Module.Finite kQ (CotangentSpace Q) := by
        have hfg : (maximalIdeal Q).FG := (maximalIdeal Q).fg_of_isNoetherianRing
        have : Module.Finite Q (CotangentSpace Q) :=
          Module.Finite.of_surjective (maximalIdeal Q).toCotangent
            (maximalIdeal Q).toCotangent_surjective
        exact Module.Finite.of_restrictScalars_finite Q kQ (CotangentSpace Q)
      exact Module.Finite.finite_basis bQ
    let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex kQ (CotangentSpace Q))
    rw [Module.finrank_eq_card_basis bK, Module.finrank_eq_card_basis bQ]
  have hrange : LinearMap.range φk = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_k : LinearMap.ker φk =
      Submodule.span k {(maximalIdeal B).toCotangent ⟨f, hf⟩} := by
    ext x
    have hmem : x ∈ LinearMap.ker φk ↔ x ∈ LinearMap.ker φ := Iff.rfl
    rw [hmem, hker_span, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨residue B b, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := residue_surjective c
      exact ⟨b, rfl⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker φk
  rw [hrange, finrank_top, hfinQ, hker_k] at hrank
  constructor
  · intro hfsq
    have hne : (maximalIdeal B).toCotangent ⟨f, hf⟩ ≠ 0 := by
      intro hz
      exact hfsq ((Ideal.toCotangent_eq_zero (maximalIdeal B) ⟨f, hf⟩).mp hz)
    rw [finrank_span_singleton hne] at hrank
    exact hrank
  · intro hfsq
    have hzero : (maximalIdeal B).toCotangent ⟨f, hf⟩ = 0 :=
      (Ideal.toCotangent_eq_zero (maximalIdeal B) ⟨f, hf⟩).mpr hfsq
    rw [hzero, Submodule.span_zero_singleton, finrank_bot, add_zero] at hrank
    exact hrank

private lemma isRegularLocalRing_quotient_span_singleton_of_not_mem_sq
    {B : Type*} [CommRing B] [IsRegularLocalRing B]
    {f : B} (hf : f ∈ maximalIdeal B) (hfsq : f ∉ (maximalIdeal B) ^ 2) :
    IsRegularLocalRing (B ⧸ Ideal.span {f}) := by
  have hI : Ideal.span {f} ≤ maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have : IsLocalRing (B ⧸ Ideal.span {f}) := quotient_isLocalRing_of_le_maximalIdeal hI
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  have hfr := (finrank_cotangentSpace_quotient_span_singleton hf).1 hfsq
  have hreg : (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) =
      ringKrullDim B := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp ‹_›
  have hdim : ringKrullDim B ≤ ringKrullDim (B ⧸ Ideal.span {f}) + 1 := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hf
  have hle : ((Module.finrank (ResidueField (B ⧸ Ideal.span {f}))
      (CotangentSpace (B ⧸ Ideal.span {f})) : WithBot ℕ∞) + 1) ≤
      ringKrullDim (B ⧸ Ideal.span {f}) + 1 := by
    have : ((Module.finrank (ResidueField (B ⧸ Ideal.span {f}))
        (CotangentSpace (B ⧸ Ideal.span {f})) + 1 : ℕ) : WithBot ℕ∞) =
        (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) := by
      exact_mod_cast hfr
    rw [← hreg, ← this] at hdim
    simpa [Nat.cast_add] using hdim
  have hQne_bot : ringKrullDim (B ⧸ Ideal.span {f}) ≠ ⊥ := ringKrullDim_ne_bot
  cases hd : ringKrullDim (B ⧸ Ideal.span {f}) with
  | bot => exact absurd hd hQne_bot
  | coe a =>
    rw [hd] at hle
    cases a with
    | top => simp
    | coe m =>
      norm_cast at hle ⊢
      omega

private lemma not_isRegularLocalRing_quotient_span_singleton_of_mem_sq
    {B : Type*} [CommRing B] [IsRegularLocalRing B]
    {f : B} (hf : f ∈ maximalIdeal B) (hfsq : f ∈ (maximalIdeal B) ^ 2)
    (hdim : ringKrullDim (B ⧸ Ideal.span {f}) + 1 ≤ ringKrullDim B) :
    ¬ IsRegularLocalRing (B ⧸ Ideal.span {f}) := by
  have hI : Ideal.span {f} ≤ maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have : IsLocalRing (B ⧸ Ideal.span {f}) := quotient_isLocalRing_of_le_maximalIdeal hI
  intro hregQ
  have hfr := (finrank_cotangentSpace_quotient_span_singleton hf).2 hfsq
  have hregB : (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) =
      ringKrullDim B := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp ‹_›
  have hregQ' : (Module.finrank (ResidueField (B ⧸ Ideal.span {f}))
      (CotangentSpace (B ⧸ Ideal.span {f})) : WithBot ℕ∞) =
      ringKrullDim (B ⧸ Ideal.span {f}) :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace (B ⧸ Ideal.span {f})).mp hregQ
  have heq : ringKrullDim (B ⧸ Ideal.span {f}) = ringKrullDim B := by
    rw [← hregQ', ← hregB, hfr]
  rw [heq, ← hregB] at hdim
  norm_cast at hdim
  omega

end Hypersurface

/-! ### Section 2: Injectivity of `m_B / m_B² → m_Q / m_Q²` for polynomial extensions -/

section CotangentInjectivity

private lemma mem_map_C_iff_coeff {R : Type*} [CommRing R] {I : Ideal R} {p : Polynomial R} :
    p ∈ I.map Polynomial.C ↔ ∀ i : ℕ, p.coeff i ∈ I := by
  have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) = I.map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  rw [← hker, RingHom.mem_ker]
  change Polynomial.map (Ideal.Quotient.mk I) p = 0 ↔ ∀ i : ℕ, p.coeff i ∈ I
  rw [Polynomial.ext_iff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]

private lemma mem_maximalIdeal_sq_of_polynomial_map_mem_sq
    {B : Type*} [CommRing B] [IsLocalRing B]
    (Q : Ideal (Polynomial B)) [hQp : Q.IsPrime]
    (hQ : Q.comap Polynomial.C = maximalIdeal B)
    {z : B} (hz : z ∈ maximalIdeal B)
    (hmem : algebraMap B (Localization.AtPrime Q) z ∈ (maximalIdeal (Localization.AtPrime Q)) ^ 2) :
    z ∈ (maximalIdeal B) ^ 2 := by
  classical
  have hmap : (maximalIdeal (Localization.AtPrime Q)) ^ 2 =
      (Q ^ 2).map (algebraMap (Polynomial B) (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
  rw [hmap, IsScalarTower.algebraMap_eq B (Polynomial B) (Localization.AtPrime Q),
    RingHom.comp_apply, Polynomial.algebraMap_eq,
    IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at hmem
  rcases hmem with ⟨⟨⟨g, hg⟩, ⟨s, hs⟩⟩, hgs⟩
  have hgs' : algebraMap (Polynomial B) (Localization.AtPrime Q) g =
      algebraMap (Polynomial B) (Localization.AtPrime Q) (Polynomial.C z * s) := by
    rw [map_mul]; exact hgs.symm
  have hmul_mem : ∃ t : Polynomial B, t ∉ Q ∧ t * Polynomial.C z ∈ Q ^ 2 := by
    rcases (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hgs' with
      ⟨⟨u, hu⟩, hu_eq⟩
    refine ⟨u * s, hQp.mul_notMem hu hs, ?_⟩
    have hmul : u * s * Polynomial.C z = u * g := by
      calc u * s * Polynomial.C z = u * (Polynomial.C z * s) := by ring
        _ = u * g := hu_eq.symm
    rw [hmul]
    exact (Q ^ 2).mul_mem_left u hg
  rcases hmul_mem with ⟨s, hsQ, hsz⟩
  set mB := maximalIdeal B
  by_cases hQeq : Q = mB.map Polynomial.C
  · rw [hQeq, ← Ideal.map_pow] at hsz
    have hs_not : ∃ i : ℕ, s.coeff i ∉ mB := by
      by_contra hall
      push Not at hall
      apply hsQ
      rw [hQeq, mem_map_C_iff_coeff]
      exact hall
    rcases hs_not with ⟨i, hi⟩
    have hcoeff : (s * Polynomial.C z).coeff i ∈ mB ^ 2 :=
      (mem_map_C_iff_coeff.mp hsz) i
    rw [Polynomial.coeff_mul_C] at hcoeff
    have hunit : IsUnit (s.coeff i) := by
      simpa [mB, mem_maximalIdeal, mem_nonunits_iff] using hi
    rcases hunit with ⟨u, hu⟩
    have : z = ↑u⁻¹ * (s.coeff i * z) := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact (mB ^ 2).mul_mem_left (↑u⁻¹) hcoeff
  · have hmax : (Q.comap Polynomial.C).IsMaximal := by
      rw [hQ]; exact maximalIdeal.isMaximal B
    have hne : Q ≠ (Q.comap Polynomial.C).map Polynomial.C := by
      rwa [hQ]
    obtain ⟨y, hy_monic, hy_eq⟩ := Polynomial.exists_monic_span_sup_map_eq B Q hmax hne
    rw [hQ] at hy_eq
    have hQ2 : Q ^ 2 ≤ (mB ^ 2).map Polynomial.C ⊔
        (mB.map Polynomial.C) * Ideal.span {y} ⊔ Ideal.span {y ^ 2} := by
      rw [hy_eq, sq, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← sq, ← Ideal.map_pow,
        mul_comm (Ideal.span {y}) (mB.map Polynomial.C), Ideal.span_singleton_mul_span_singleton,
        ← sq]
      simp only [sup_assoc, sup_le_iff]
      exact ⟨le_sup_left,
        le_trans le_sup_left le_sup_right,
        le_trans le_sup_left le_sup_right,
        le_trans le_sup_right le_sup_right⟩
    have hmem2 := hQ2 hsz
    rcases Submodule.mem_sup.mp hmem2 with ⟨uv, huv, w0, hw0, huvw⟩
    rcases Submodule.mem_sup.mp huv with ⟨u, hu, vy, hvy, huv_eq⟩
    rw [Ideal.mem_span_singleton] at hw0
    rcases hw0 with ⟨w, rfl⟩
    have hvy_ex : ∃ v ∈ mB.map Polynomial.C, vy = v * y := by
      have hle : mB.map Polynomial.C * Ideal.span {y} ≤
          Submodule.map (LinearMap.mulRight (Polynomial B) y) (mB.map Polynomial.C) := by
        rw [Ideal.mul_le]
        intro a ha b hb
        rw [Ideal.mem_span_singleton] at hb
        rcases hb with ⟨r, rfl⟩
        exact ⟨a * r, (mB.map Polynomial.C).mul_mem_right r ha, by
          change a * r * y = a * (y * r); ring⟩
      rcases hle hvy with ⟨v, hv, hv_eq⟩
      exact ⟨v, hv, hv_eq.symm⟩
    rcases hvy_ex with ⟨v, hv, rfl⟩
    set k := ResidueField B
    set π : Polynomial B →+* Polynomial k := Polynomial.mapRingHom (residue B)
    have hπ_ker : ∀ p : Polynomial B, π p = 0 ↔ p ∈ mB.map Polynomial.C := by
      intro p
      have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk mB)) =
          mB.map Polynomial.C := by
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      rw [← hker, RingHom.mem_ker]
      rfl
    have hπ_s : π (s * Polynomial.C z) = 0 := by
      rw [map_mul]
      change π s * Polynomial.map (residue B) (Polynomial.C z) = 0
      rw [Polynomial.map_C]
      have hz0 : residue B z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [hz0, map_zero, mul_zero]
    have hπ_u : π u = 0 := (hπ_ker u).mpr ((Ideal.map_mono (Ideal.pow_le_self (by omega))) hu)
    have hπ_v : π v = 0 := (hπ_ker v).mpr hv
    have hπ_y : π y ≠ 0 := (hy_monic.map (residue B)).ne_zero
    have hπ_w : π w = 0 := by
      have h0 : π (y ^ 2 * w) = 0 := by
        have := congrArg π huvw
        rw [← huv_eq, map_add, map_add, map_mul, hπ_u, hπ_v, zero_mul, zero_add, zero_add,
          hπ_s] at this
        exact this
      rw [map_mul, map_pow] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hπ_y)
    have hw_mem : w ∈ mB.map Polynomial.C := (hπ_ker w).mp hπ_w
    set v' := v + y * w
    have hv'_mem : v' ∈ mB.map Polynomial.C :=
      (mB.map Polynomial.C).add_mem hv ((mB.map Polynomial.C).mul_mem_left y hw_mem)
    have hdiff : s * Polynomial.C z - v' * y ∈ (mB ^ 2).map Polynomial.C := by
      have heq_u : s * Polynomial.C z - v' * y = u := by
        rw [← huvw, ← huv_eq]; dsimp [v']; ring
      rw [heq_u]; exact hu
    by_contra hz_not
    have hz_cot : mB.toCotangent ⟨z, hz⟩ ≠ 0 := fun h0 =>
      hz_not ((Ideal.toCotangent_eq_zero mB ⟨z, hz⟩).mp h0)
    have hex_dual : ∃ lam : CotangentSpace B →ₗ[k] k, lam (mB.toCotangent ⟨z, hz⟩) ≠ 0 := by
      let bV := Module.Basis.ofVectorSpace k (CotangentSpace B)
      have hne_repr : bV.repr (mB.toCotangent ⟨z, hz⟩) ≠ 0 := by
        intro h0
        exact hz_cot (bV.repr.injective (by simp [h0]))
      have hex_i : ∃ i, bV.repr (mB.toCotangent ⟨z, hz⟩) i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne_repr
        ext i; exact hall i
      rcases hex_i with ⟨i, hi⟩
      exact ⟨bV.coord i, hi⟩
    obtain ⟨lam, hlam⟩ := hex_dual
    let lamB : B → k := fun b => if hb : b ∈ mB then lam (mB.toCotangent ⟨b, hb⟩) else 0
    have hlamB_zero : lamB 0 = 0 := by
      simp only [lamB, dif_pos mB.zero_mem]
      change lam (mB.toCotangent 0) = 0
      rw [map_zero, map_zero]
    have hlamB_add : ∀ {a b : B}, a ∈ mB → b ∈ mB → lamB (a + b) = lamB a + lamB b := by
      intro a b ha hb
      simp only [lamB, dif_pos ha, dif_pos hb, dif_pos (mB.add_mem ha hb)]
      have : (⟨a + b, mB.add_mem ha hb⟩ : mB) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [this, map_add, map_add]
    have hlamB_mul : ∀ (r : B) {a : B}, a ∈ mB →
        lamB (r * a) = residue B r * lamB a := by
      intro r a ha
      have hra : r * a ∈ mB := mB.mul_mem_left r ha
      simp only [lamB, dif_pos ha, dif_pos hra]
      have : (⟨r * a, hra⟩ : mB) = r • ⟨a, ha⟩ := rfl
      rw [this, map_smul]
      change lam ((residue B r : k) • mB.toCotangent ⟨a, ha⟩) = _
      rw [map_smul, smul_eq_mul]
    have hlamB_sq : ∀ {a : B}, a ∈ mB ^ 2 → lamB a = 0 := by
      intro a ha
      have ham : a ∈ mB := Ideal.pow_le_self (by omega) ha
      simp only [lamB, dif_pos ham, (Ideal.toCotangent_eq_zero mB ⟨a, ham⟩).mpr ha, map_zero]
    let Λ : Polynomial B → Polynomial k := fun p =>
      ∑ i ∈ p.support, Polynomial.monomial i (lamB (p.coeff i))
    have hΛ_coeff : ∀ (p : Polynomial B) (i : ℕ), (Λ p).coeff i = lamB (p.coeff i) := by
      intro p i
      simp only [Λ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i ∈ p.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hi, hlamB_zero]
        · intro j hj; simp [ne_of_mem_of_not_mem hj hi]
    have hΛ_mul_right : ∀ (p q : Polynomial B), q ∈ mB.map Polynomial.C →
        Λ (p * q) = π p * Λ q := by
      intro p q hq
      have hqc : ∀ j, q.coeff j ∈ mB := mem_map_C_iff_coeff.mp hq
      ext i
      rw [hΛ_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hsum : ∀ (S : Finset (ℕ × ℕ)),
          (∀ x ∈ S, p.coeff x.1 * q.coeff x.2 ∈ mB) →
          lamB (∑ x ∈ S, p.coeff x.1 * q.coeff x.2) =
            ∑ x ∈ S, lamB (p.coeff x.1 * q.coeff x.2) := by
        intro S hS
        induction S using Finset.cons_induction with
        | empty => simp [hlamB_zero]
        | cons a S ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hlamB_add]
          · rw [ih (fun x hx => hS x (Finset.mem_cons_of_mem hx))]
          · exact hS a (Finset.mem_cons_self a S)
          · exact mB.sum_mem (fun x hx => hS x (Finset.mem_cons_of_mem hx))
      rw [hsum _ (fun x _ => mB.mul_mem_left _ (hqc x.2))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hlamB_mul _ (hqc x.2), hΛ_coeff]
      simp [π, Polynomial.coeff_map]
    have hEq : Λ (s * Polynomial.C z) = Λ (y * v') := by
      ext i
      rw [hΛ_coeff, hΛ_coeff]
      have hdi : (s * Polynomial.C z - v' * y).coeff i ∈ mB ^ 2 :=
        (mem_map_C_iff_coeff.mp hdiff) i
      have h2 : (v' * y).coeff i ∈ mB :=
        mem_map_C_iff_coeff.mp ((mB.map Polynomial.C).mul_mem_right y hv'_mem) i
      have hsub_eq : (s * Polynomial.C z).coeff i =
          (s * Polynomial.C z - v' * y).coeff i + (v' * y).coeff i := by
        simp [Polynomial.coeff_sub]
      rw [hsub_eq, hlamB_add (Ideal.pow_le_self (by omega) hdi) h2, hlamB_sq hdi, zero_add,
        mul_comm y v']
    rw [hΛ_mul_right s (Polynomial.C z) (mem_map_C_iff_coeff.mpr fun j => by
          by_cases hj : j = 0
          · subst hj; simpa using hz
          · simp [Polynomial.coeff_C, hj]),
        hΛ_mul_right y v' hv'_mem] at hEq
    have hΛ_Cz : Λ (Polynomial.C z) = Polynomial.C (lamB z) := by
      ext i
      rw [hΛ_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
      split_ifs with hi
      · rfl
      · exact hlamB_zero
    rw [hΛ_Cz] at hEq
    have hlamz_ne : lamB z ≠ 0 := by
      simp only [lamB, dif_pos hz]; exact hlam
    have hdvd : π y ∣ π s := by
      refine ⟨Polynomial.C (lamB z)⁻¹ * Λ v', ?_⟩
      have h1 : π s = π y * Λ v' * Polynomial.C (lamB z)⁻¹ := by
        rw [← hEq, mul_assoc, ← map_mul, mul_inv_cancel₀ hlamz_ne, map_one, mul_one]
      rw [h1]; ring
    rcases hdvd with ⟨q, hq⟩
    obtain ⟨qB, hqB⟩ := Polynomial.map_surjective (residue B) residue_surjective q
    have hsub_mem : s - y * qB ∈ mB.map Polynomial.C := by
      rw [← hπ_ker, map_sub, map_mul, hq]
      change π y * q - π y * Polynomial.map (residue B) qB = 0
      rw [hqB, sub_self]
    have hs_in_Q : s ∈ Q := by
      rw [hy_eq]
      have : s = (s - y * qB) + y * qB := by ring
      rw [this]
      exact Submodule.add_mem _ (Ideal.mem_sup_left hsub_mem)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨qB, rfl⟩))
    exact hsQ hs_in_Q

end CotangentInjectivity


universe u


/-! ### Section 3: Unimodular shear on `Fin n → ℤ` and Laurent localization -/

section UnimodularShear

private lemma exists_addEquiv_single_gcd_aux {n : ℕ} (hn : 0 < n) :
    ∀ (M : ℕ) (v : Fin n → ℤ),
      v ≠ 0 →
      (∑ i : Fin n, (v i).natAbs) = M →
      ∃ φ : (Fin n → ℤ) ≃+ (Fin n → ℤ),
        φ v = Pi.single ⟨0, hn⟩ ((Finset.univ.gcd (fun i => (v i).natAbs) : ℕ) : ℤ) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro v hv hM
    set S : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hv
      ext i
      by_contra hi
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    by_cases hcard : S.card = 1
    · rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀⟩
      have hi₀S : i₀ ∈ S := hi₀.symm ▸ Finset.mem_singleton_self i₀
      have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
      have hv_other : ∀ j : Fin n, j ≠ i₀ → v j = 0 := by
        intro j hj
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hi₀, Finset.mem_singleton] at this
        exact hj this
      have hgcd : Finset.univ.gcd (fun i => (v i).natAbs) = (v i₀).natAbs := by
        apply Nat.dvd_antisymm
        · exact Finset.gcd_dvd (Finset.mem_univ i₀)
        · apply Finset.dvd_gcd
          intro j _
          by_cases hj : j = i₀
          · subst hj; exact dvd_rfl
          · rw [hv_other j hj]; simp
      let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ ⟨0, hn⟩
      let perm : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
        { toFun := fun w j => w (σ j)
          invFun := fun w j => w (σ j)
          left_inv := fun w => by ext j; simp [σ]
          right_inv := fun w => by ext j; simp [σ]
          map_add' := fun _ _ => rfl }
      by_cases hpos : 0 ≤ v i₀
      · refine ⟨perm, ?_⟩
        ext j
        rw [hgcd]
        change v (σ j) = _
        by_cases hj : j = ⟨0, hn⟩
        · subst hj
          simp only [σ, Equiv.swap_apply_right, Pi.single_eq_same]
          exact (Int.natAbs_of_nonneg hpos).symm
        · rw [Pi.single_eq_of_ne hj]
          apply hv_other
          intro hEq
          apply hj
          have := congrArg σ hEq
          simpa [σ] using this
      · push Not at hpos
        let negPerm : (Fin n → ℤ) ≃+ (Fin n → ℤ) := perm.trans (AddEquiv.neg (Fin n → ℤ))
        refine ⟨negPerm, ?_⟩
        ext j
        rw [hgcd]
        change -(v (σ j)) = _
        by_cases hj : j = ⟨0, hn⟩
        · subst hj
          simp only [σ, Equiv.swap_apply_right, Pi.single_eq_same]
          omega
        · rw [Pi.single_eq_of_ne hj]
          have h0 : v (σ j) = 0 := by
            apply hv_other
            intro hEq
            apply hj
            have := congrArg σ hEq
            simpa [σ] using this
          rw [h0, neg_zero]
    · have hcard2 : 1 < S.card := by
        have hpos : 0 < S.card := hS_ne.card_pos
        omega
      obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S (fun i => (v i).natAbs) hS_ne
      obtain ⟨j₀, hj₀S, hji⟩ := Finset.exists_mem_ne hcard2 i₀
      have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
      have hvj₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      have hle : (v i₀).natAbs ≤ (v j₀).natAbs := hmin j₀ hj₀S
      let s : ℤ := if (0 < v i₀ ↔ 0 < v j₀) then -1 else 1
      let ψ : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
        { toFun := fun w k => if k = j₀ then w j₀ + s * w i₀ else w k
          invFun := fun w k => if k = j₀ then w j₀ - s * w i₀ else w k
          left_inv := fun w => by
            ext k
            by_cases hk : k = j₀
            · subst hk; simp [hji.symm]
            · simp [hk]
          right_inv := fun w => by
            ext k
            by_cases hk : k = j₀
            · subst hk; simp [hji.symm]
            · simp [hk]
          map_add' := fun w₁ w₂ => by
            ext k
            by_cases hk : k = j₀
            · subst hk; simp [mul_add]; ring
            · simp [hk] }
      set v' := ψ v
      have hv'_i₀ : v' i₀ = v i₀ := by
        change (if i₀ = j₀ then _ else v i₀) = v i₀
        simp [hji.symm]
      have hv'_ne : v' ≠ 0 := by
        intro h0
        apply hvi₀
        rw [← hv'_i₀, h0]; rfl
      have hlt_j₀ : (v' j₀).natAbs < (v j₀).natAbs := by
        change (if j₀ = j₀ then v j₀ + s * v i₀ else v j₀).natAbs < (v j₀).natAbs
        simp only [ite_true]
        dsimp only [s]
        split_ifs with hs <;> omega
      have hM_lt : (∑ k : Fin n, (v' k).natAbs) < M := by
        rw [← hM]
        apply Finset.sum_lt_sum
        · intro k _
          by_cases hk : k = j₀
          · subst hk; exact le_of_lt hlt_j₀
          · change (if k = j₀ then _ else v k).natAbs ≤ (v k).natAbs
            simp [hk]
        · exact ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
      have hgcd_eq : Finset.univ.gcd (fun k => (v' k).natAbs) =
          Finset.univ.gcd (fun k => (v k).natAbs) := by
        set g' : ℕ := (Finset.univ : Finset (Fin n)).gcd (fun k => (v' k).natAbs)
        set g0 : ℕ := (Finset.univ : Finset (Fin n)).gcd (fun k => (v k).natAbs)
        apply Nat.dvd_antisymm
        · apply Finset.dvd_gcd
          intro k _
          by_cases hk : k = j₀
          · rw [hk]
            have hd1 : (g' : ℤ) ∣ v' j₀ :=
              Int.natCast_dvd.mpr
                (Finset.gcd_dvd (f := fun j => (v' j).natAbs) (Finset.mem_univ j₀))
            have hd2 : (g' : ℤ) ∣ v' i₀ :=
              Int.natCast_dvd.mpr
                (Finset.gcd_dvd (f := fun j => (v' j).natAbs) (Finset.mem_univ i₀))
            have hvj : v j₀ = v' j₀ - s * v' i₀ := by
              have hvj' : v' j₀ = v j₀ + s * v i₀ := by simp [v', ψ]
              rw [hvj', hv'_i₀]; ring
            exact Int.natCast_dvd.mp (hvj ▸ dvd_sub hd1 (dvd_mul_of_dvd_right hd2 s))
          · have hvk : v' k = v k := by
              change (if k = j₀ then _ else v k) = v k
              simp [hk]
            rw [← hvk]
            exact Finset.gcd_dvd (f := fun j => (v' j).natAbs) (Finset.mem_univ k)
        · apply Finset.dvd_gcd
          intro k _
          by_cases hk : k = j₀
          · rw [hk]
            have hd1 : (g0 : ℤ) ∣ v j₀ :=
              Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ j₀))
            have hd2 : (g0 : ℤ) ∣ v i₀ :=
              Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ i₀))
            have hvj' : v' j₀ = v j₀ + s * v i₀ := by simp [v', ψ]
            exact Int.natCast_dvd.mp (hvj' ▸ dvd_add hd1 (dvd_mul_of_dvd_right hd2 s))
          · have hvk : v' k = v k := by
              change (if k = j₀ then _ else v k) = v k
              simp [hk]
            rw [hvk]
            exact Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ k)
      obtain ⟨φ', hφ'⟩ := ih _ hM_lt v' hv'_ne rfl
      refine ⟨ψ.trans φ', ?_⟩
      rw [AddEquiv.trans_apply, hφ', hgcd_eq]

private lemma exists_addEquiv_single_gcd {n : ℕ} (hn : 0 < n) (e : Fin n → ℕ)
    (he : ∀ i, 0 < e i) :
    ∃ φ : (Fin n → ℤ) ≃+ (Fin n → ℤ),
      φ (fun i => (e i : ℤ)) = Pi.single ⟨0, hn⟩ ((Finset.univ.gcd e : ℕ) : ℤ) := by
  have hv : (fun i : Fin n => (e i : ℤ)) ≠ 0 := by
    intro h0
    have h1 : (e ⟨0, hn⟩ : ℤ) = 0 := congrFun h0 ⟨0, hn⟩
    have hpos := he ⟨0, hn⟩
    omega
  obtain ⟨φ, hφ⟩ := exists_addEquiv_single_gcd_aux hn _ (fun i => (e i : ℤ)) hv rfl
  refine ⟨φ, ?_⟩
  simpa only [Int.natAbs_natCast] using hφ

end UnimodularShear

/-! ### Section 4: Capelli squarefreeness of `X ^ g - C t` in characteristic `q` -/

section Capelli

private lemma exists_expand_separable_of_irreducible {k : Type*} [Field k] {q : ℕ}
    [CharP k q] (hq : q.Prime) :
    ∀ (d : ℕ) (h : Polynomial k), h.natDegree ≤ d → Irreducible h →
      ∃ (s : ℕ) (h₀ : Polynomial k),
        Irreducible h₀ ∧ h₀.Separable ∧ h = Polynomial.expand k (q ^ s) h₀ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro h hd hirr
    by_cases hder : h.derivative = 0
    · have hh₁ : Polynomial.expand k q (Polynomial.contract q h) = h :=
        Polynomial.expand_contract q hder hq.ne_zero
      set h₁ := Polynomial.contract q h
      have hh₁_eq : h = Polynomial.expand k q h₁ := hh₁.symm
      have hh₁_irr : Irreducible h₁ := by
        refine ⟨?_, ?_⟩
        · intro hu
          exact hirr.not_isUnit (hh₁_eq ▸ hu.map (Polynomial.expand k q).toRingHom)
        · intro a b hab
          have hab' : h = Polynomial.expand k q a * Polynomial.expand k q b := by
            rw [hh₁_eq, hab, map_mul]
          rcases hirr.isUnit_or_isUnit hab' with ha | hb
          · left
            have hdeg0 : (Polynomial.expand k q a).natDegree = 0 :=
              Polynomial.natDegree_eq_zero_of_isUnit ha
            rw [Polynomial.natDegree_expand] at hdeg0
            have ha0 : a.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right hq.ne_zero
            have hane : a ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hab
              exact hirr.ne_zero (by rw [hh₁_eq, hab, map_zero])
            rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
              intro hc; apply hane
              rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero]))
          · right
            have hdeg0 : (Polynomial.expand k q b).natDegree = 0 :=
              Polynomial.natDegree_eq_zero_of_isUnit hb
            rw [Polynomial.natDegree_expand] at hdeg0
            have hb0 : b.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right hq.ne_zero
            have hbne : b ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hab
              exact hirr.ne_zero (by rw [hh₁_eq, hab, map_zero])
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
              intro hc; apply hbne
              rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero]))
      have hdeg_pos : 0 < h₁.natDegree := hh₁_irr.natDegree_pos
      have hdeg_lt : h₁.natDegree < d := by
        have h1 : h.natDegree = q * h₁.natDegree := by
          rw [hh₁_eq, Polynomial.natDegree_expand, mul_comm]
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      obtain ⟨s, h₀, h₀_irr, h₀_sep, hh₁_s⟩ := ih h₁.natDegree hdeg_lt h₁ le_rfl hh₁_irr
      refine ⟨s + 1, h₀, h₀_irr, h₀_sep, ?_⟩
      rw [hh₁_eq, hh₁_s, ← Polynomial.expand_mul, pow_succ']
    · refine ⟨0, h, hirr, ?_, by simp⟩
      exact (Polynomial.separable_iff_derivative_ne_zero hirr).mpr hder

private lemma not_irreducible_sq_dvd_X_pow_sub_C {k : Type*} [Field k] {q : ℕ}
    [CharP k q] (hq : q.Prime) {g : ℕ} (hg : 0 < g) {t : k} (ht : t ≠ 0)
    (ht_not_pow : ∀ c : k, c ^ q ≠ t)
    {h : Polynomial k} (hirr : Irreducible h) :
    ¬ h ^ 2 ∣ Polynomial.X ^ g - Polynomial.C t := by
  classical
  -- Factor `g = q ^ r * g'` with `¬ q ∣ g'`
  set r := g.factorization q
  set g' := g / q ^ r
  have hqr_dvd : q ^ r ∣ g := Nat.ordProj_dvd g q
  have hg_eq : q ^ r * g' = g := Nat.mul_div_cancel' hqr_dvd
  have hg'_pos : 0 < g' := Nat.div_pos (Nat.le_of_dvd hg hqr_dvd) (pow_pos hq.pos r)
  have hq_not_dvd_g' : ¬ q ∣ g' := by
    have hcop := Nat.coprime_ordCompl hq hg.ne'
    intro hd
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  -- If `r = 0`, then `q ∤ g`, so `X ^ g - C t` is separable!
  by_cases hr0 : r = 0
  · have hq_not_g : ¬ q ∣ g := by
      have : g' = g := by rw [← hg_eq, hr0, pow_zero, one_mul]
      rwa [← this]
    have hsep : (Polynomial.X ^ g - Polynomial.C t : Polynomial k).Separable := by
      rw [Polynomial.separable_def]
      have hder : (Polynomial.X ^ g - Polynomial.C t : Polynomial k).derivative =
          Polynomial.C (g : k) * Polynomial.X ^ (g - 1) := by
        simp [Polynomial.derivative_X_pow]
      rw [hder]
      have hg_ne : (g : k) ≠ 0 := by
        intro h0
        exact hq_not_g ((CharP.cast_eq_zero_iff k q g).mp h0)
      have hcopX : IsCoprime (Polynomial.X ^ g - Polynomial.C t : Polynomial k)
          (Polynomial.X ^ (g - 1)) := by
        apply IsCoprime.pow_right
        refine ⟨-Polynomial.C t⁻¹, Polynomial.C t⁻¹ * Polynomial.X ^ (g - 1), ?_⟩
        have hXg : Polynomial.X ^ (g - 1) * Polynomial.X = (Polynomial.X ^ g : Polynomial k) := by
          rw [← pow_succ, Nat.sub_add_cancel hg]
        calc
          -Polynomial.C t⁻¹ * (Polynomial.X ^ g - Polynomial.C t) +
              Polynomial.C t⁻¹ * Polynomial.X ^ (g - 1) * Polynomial.X
            = -Polynomial.C t⁻¹ * Polynomial.X ^ g + Polynomial.C (t⁻¹ * t) +
              Polynomial.C t⁻¹ * (Polynomial.X ^ (g - 1) * Polynomial.X) := by
                rw [map_mul]; ring
          _ = 1 := by rw [hXg, inv_mul_cancel₀ ht, map_one]; ring
      exact IsCoprime.mul_right
        ⟨0, Polynomial.C (g : k)⁻¹, by
          rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hg_ne, map_one]⟩ hcopX
    intro hsq
    have hsf : Squarefree (Polynomial.X ^ g - Polynomial.C t) := hsep.squarefree
    exact hirr.not_isUnit (hsf h (by simpa [sq] using hsq))
  -- Now `r ≥ 1`. Decompose `h = expand k (q ^ s) h₀` with `h₀` separable irreducible.
  intro hsq
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨s, h₀, h₀_irr, h₀_sep, hh_eq⟩ :=
    exists_expand_separable_of_irreducible hq h.natDegree h le_rfl hirr
  -- Work in `K = AlgebraicClosure k`.
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  have : CharP K q := charP_of_injective_ringHom ι.injective q
  have hF_ne : (Polynomial.X ^ g - Polynomial.C t : Polynomial k) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp [Polynomial.coeff_X_pow, hg.ne'.symm] at this
    exact ht this
  have hF_K_ne : (Polynomial.X ^ g - Polynomial.C t : Polynomial k).map ι ≠ 0 :=
    Polynomial.map_ne_zero hF_ne
  -- Pick a root `β ∈ K` of `h.map ι`.
  have h_deg_pos : 0 < (h.map ι).natDegree := by
    rw [Polynomial.natDegree_map]; exact hirr.natDegree_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (h.map ι) (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hirr.ne_zero)]
    exact_mod_cast h_deg_pos.ne')
  have hβ_F : ((Polynomial.X ^ g - Polynomial.C t : Polynomial k).map ι).IsRoot β := by
    have hdvd : h ∣ Polynomial.X ^ g - Polynomial.C t :=
      dvd_trans (dvd_pow_self h (by norm_num : 2 ≠ 0)) hsq
    rcases hdvd with ⟨w, hw⟩
    rw [Polynomial.IsRoot, hw, Polynomial.map_mul, Polynomial.eval_mul, hβ, zero_mul]
  have hβ_pow : β ^ g = ι t := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hβ_F
  -- `Z^{g'} - C t` is separable over `k`, hence over `K`.
  have hG_sep : (Polynomial.X ^ g' - Polynomial.C t : Polynomial k).Separable := by
    have hder : (Polynomial.X ^ g' - Polynomial.C t : Polynomial k).derivative =
        Polynomial.C (g' : k) * Polynomial.X ^ (g' - 1) := by
      simp [Polynomial.derivative_X_pow]
    rw [Polynomial.separable_def, hder]
    have hg'_ne : (g' : k) ≠ 0 := by
      intro h0; exact hq_not_dvd_g' ((CharP.cast_eq_zero_iff k q g').mp h0)
    have hcopX : IsCoprime (Polynomial.X ^ g' - Polynomial.C t : Polynomial k)
        (Polynomial.X ^ (g' - 1)) := by
      apply IsCoprime.pow_right
      refine ⟨-Polynomial.C t⁻¹, Polynomial.C t⁻¹ * Polynomial.X ^ (g' - 1), ?_⟩
      have hXg : Polynomial.X ^ (g' - 1) * Polynomial.X = (Polynomial.X ^ g' : Polynomial k) := by
        rw [← pow_succ, Nat.sub_add_cancel hg'_pos]
      calc
        -Polynomial.C t⁻¹ * (Polynomial.X ^ g' - Polynomial.C t) +
            Polynomial.C t⁻¹ * Polynomial.X ^ (g' - 1) * Polynomial.X
          = -Polynomial.C t⁻¹ * Polynomial.X ^ g' + Polynomial.C (t⁻¹ * t) +
            Polynomial.C t⁻¹ * (Polynomial.X ^ (g' - 1) * Polynomial.X) := by
              rw [map_mul]; ring
        _ = 1 := by rw [hXg, inv_mul_cancel₀ ht, map_one]; ring
    exact IsCoprime.mul_right
      ⟨0, Polynomial.C (g' : k)⁻¹, by
        rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hg'_ne, map_one]⟩ hcopX
  -- Compute `rootMultiplicity β ((X^g - C t).map ι) = q ^ r`
  have hmult_F : ((Polynomial.X ^ g - Polynomial.C t : Polynomial k).map ι).rootMultiplicity β =
      q ^ r := by
    set G : Polynomial K := (Polynomial.X ^ g' - Polynomial.C t : Polynomial k).map ι
    set α : K := β ^ (q ^ r)
    have hα_root : G.IsRoot α := by
      simp only [G, α, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← pow_mul, hg_eq, hβ_pow, sub_self]
    have hG_sepK : G.Separable := hG_sep.map
    have hG_ne : G ≠ 0 := hG_sepK.ne_zero
    have hmult_G : G.rootMultiplicity α = 1 := by
      have hle1 : G.rootMultiplicity α ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ G.rootMultiplicity α := by omega
        have hd2 : (Polynomial.X - Polynomial.C α) ^ 2 ∣ G :=
          (Polynomial.le_rootMultiplicity_iff hG_ne).mp h2'
        exact (Polynomial.prime_X_sub_C α).not_isUnit
          (hG_sepK.squarefree _ (by simpa [sq] using hd2))
      have hge1 : 1 ≤ G.rootMultiplicity α := (Polynomial.rootMultiplicity_pos hG_ne).mpr hα_root
      omega
    obtain ⟨Q, hQ_eq, hQ_not⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG_ne α
    rw [hmult_G, pow_one] at hQ_eq
    have hF_expand : (Polynomial.X ^ g - Polynomial.C t : Polynomial k).map ι =
        Polynomial.expand K (q ^ r) G := by
      simp only [G, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        map_sub, map_pow, Polynomial.expand_X, Polynomial.expand_C, ← pow_mul, hg_eq]
    have hexp_lin : Polynomial.expand K (q ^ r) (Polynomial.X - Polynomial.C α) =
        (Polynomial.X - Polynomial.C β) ^ (q ^ r) := by
      rw [map_sub, Polynomial.expand_X, Polynomial.expand_C,
        sub_pow_char_pow (R := Polynomial K) Polynomial.X (Polynomial.C β) r]
      simp [α]
    rw [hF_expand, hQ_eq, map_mul, hexp_lin]
    have hQ_eval : (Polynomial.expand K (q ^ r) Q).eval β ≠ 0 := by
      rw [Polynomial.expand_eval]
      intro h0
      exact hQ_not (Polynomial.dvd_iff_isRoot.mpr h0)
    have hQ_exp_ne : Polynomial.expand K (q ^ r) Q ≠ 0 := by
      intro h0; apply hQ_eval; rw [h0, Polynomial.eval_zero]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β))
          hQ_exp_ne),
        Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero (fun hr => hQ_eval hr), add_zero]
  -- Compute `rootMultiplicity β (h.map ι) = q ^ s`
  have hmult_h : (h.map ι).rootMultiplicity β = q ^ s := by
    set H₀ : Polynomial K := h₀.map ι
    set γ : K := β ^ (q ^ s)
    have hh_expand : h.map ι = Polynomial.expand K (q ^ s) H₀ := by
      rw [hh_eq]
      exact Polynomial.map_expand
    have hγ_root : H₀.IsRoot γ := by
      have := hβ
      rw [Polynomial.IsRoot, hh_expand, Polynomial.expand_eval] at this
      exact this
    have hH₀_sep : H₀.Separable := h₀_sep.map
    have hH₀_ne : H₀ ≠ 0 := hH₀_sep.ne_zero
    have hmult_H₀ : H₀.rootMultiplicity γ = 1 := by
      have hle1 : H₀.rootMultiplicity γ ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ H₀.rootMultiplicity γ := by omega
        have hd2 : (Polynomial.X - Polynomial.C γ) ^ 2 ∣ H₀ :=
          (Polynomial.le_rootMultiplicity_iff hH₀_ne).mp h2'
        exact (Polynomial.prime_X_sub_C γ).not_isUnit
          (hH₀_sep.squarefree _ (by simpa [sq] using hd2))
      have hge1 : 1 ≤ H₀.rootMultiplicity γ :=
        (Polynomial.rootMultiplicity_pos hH₀_ne).mpr hγ_root
      omega
    obtain ⟨Q, hQ_eq, hQ_not⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd H₀ hH₀_ne γ
    rw [hmult_H₀, pow_one] at hQ_eq
    have hexp_lin : Polynomial.expand K (q ^ s) (Polynomial.X - Polynomial.C γ) =
        (Polynomial.X - Polynomial.C β) ^ (q ^ s) := by
      rw [map_sub, Polynomial.expand_X, Polynomial.expand_C,
        sub_pow_char_pow (R := Polynomial K) Polynomial.X (Polynomial.C β) s]
      simp [γ]
    rw [hh_expand, hQ_eq, map_mul, hexp_lin]
    have hQ_eval : (Polynomial.expand K (q ^ s) Q).eval β ≠ 0 := by
      rw [Polynomial.expand_eval]
      intro h0; exact hQ_not (Polynomial.dvd_iff_isRoot.mpr h0)
    have hQ_exp_ne : Polynomial.expand K (q ^ s) Q ≠ 0 := by
      intro h0; apply hQ_eval; rw [h0, Polynomial.eval_zero]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β))
          hQ_exp_ne),
        Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero (fun hr => hQ_eval hr), add_zero]
  -- From `h ^ 2 ∣ X ^ g - C t`, deduce `2 * q ^ s ≤ q ^ r`, hence `s < r`.
  have hle_mult : 2 * q ^ s ≤ q ^ r := by
    have hdvdK : (h.map ι) ^ 2 ∣ (Polynomial.X ^ g - Polynomial.C t : Polynomial k).map ι := by
      rw [← Polynomial.map_pow]
      exact Polynomial.map_dvd ι hsq
    have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hF_K_ne hdvdK β
    have hh_K_ne : h.map ι ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hh_K_ne hh_K_ne), hmult_h, hmult_F] at hle
    omega
  have hs_lt_r : s < r := by
    by_contra hge
    push Not at hge
    have hpow : q ^ r ≤ q ^ s := Nat.pow_le_pow_right hq.pos hge
    have hpos : 0 < q ^ s := pow_pos hq.pos s
    omega
  -- Now `γ = β ^ (q ^ s)` is separable over `k`, and `c = γ ^ (q ^ (r - s - 1) * g')`
  -- is separable over `k` with `c ^ q = ι t`, forcing `c ∈ range ι`!
  set γ : K := β ^ (q ^ s)
  have hγ_root_h₀ : Polynomial.aeval γ h₀ = 0 := by
    have hh_expand : h.map ι = Polynomial.expand K (q ^ s) (h₀.map ι) := by
      rw [hh_eq]; exact Polynomial.map_expand
    have := hβ
    rw [Polynomial.IsRoot, hh_expand, Polynomial.expand_eval] at this
    simpa [Polynomial.aeval_def, Polynomial.eval_map, ι] using this
  have hγ_sep : IsSeparable k γ := by
    have hdvd_min : minpoly k γ ∣ h₀ := minpoly.dvd k γ hγ_root_h₀
    exact h₀_sep.of_dvd hdvd_min
  set c : K := γ ^ (q ^ (r - s - 1) * g')
  have hc_pow : c ^ q = ι t := by
    dsimp only [c, γ]
    rw [← pow_mul, ← pow_mul]
    have hexp : q ^ s * (q ^ (r - s - 1) * g' * q) = g := by
      calc
        q ^ s * (q ^ (r - s - 1) * g' * q)
          = (q ^ s * (q ^ (r - s - 1) * q)) * g' := by ring
        _ = q ^ (s + (r - s - 1) + 1) * g' := by
              rw [← pow_succ, ← pow_add, add_assoc]
        _ = q ^ r * g' := by
              have : s + (r - s - 1) + 1 = r := by omega
              rw [this]
        _ = g := hg_eq
    rw [hexp, hβ_pow]
  have hc_sep : IsSeparable k c := by
    have hpow_sep : ∀ m : ℕ, IsSeparable k (γ ^ m) := by
      intro m
      induction m with
      | zero => simpa using isSeparable_algebraMap (F := k) (K := K) (1 : k)
      | succ m ih => rw [pow_succ]; exact Field.isSeparable_mul ih hγ_sep
    exact hpow_sep _
  have hmin_dvd : minpoly k c ∣ Polynomial.X ^ q - Polynomial.C t := by
    apply minpoly.dvd
    simp [hc_pow, ι]
  have hmin_map_dvd : (minpoly k c).map ι ∣ (Polynomial.X - Polynomial.C c) ^ q := by
    have h1 : (Polynomial.X ^ q - Polynomial.C t : Polynomial k).map ι =
        (Polynomial.X - Polynomial.C c) ^ q := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        sub_pow_char (R := Polynomial K) Polynomial.X (Polynomial.C c), ← map_pow, hc_pow]
    rw [← h1]
    exact Polynomial.map_dvd ι hmin_dvd
  have hmin_sepK : ((minpoly k c).map ι).Separable :=
    Polynomial.Separable.map (hc_sep : (minpoly k c).Separable)
  have hmin_deg_le : ((minpoly k c).map ι).natDegree ≤ 1 := by
    have h_dvd_lin : (minpoly k c).map ι ∣ Polynomial.X - Polynomial.C c := by
      have hsf : Squarefree ((minpoly k c).map ι) := hmin_sepK.squarefree
      rcases (dvd_prime_pow (Polynomial.prime_X_sub_C c) q).mp hmin_map_dvd with
        ⟨d, _, hassoc⟩
      rcases hassoc with ⟨u, hu⟩
      have hu' : Polynomial.map ι (minpoly k c) =
          (Polynomial.X - Polynomial.C c) ^ d * (u.inv : Polynomial K) := by
        rw [← hu, mul_assoc, Units.val_inv, mul_one]
      have hd_le : d ≤ 1 := by
        by_contra hd2
        have hd2' : 2 ≤ d := by omega
        have hsq_lin : (Polynomial.X - Polynomial.C c) ^ 2 ∣ (minpoly k c).map ι := by
          rw [hu']
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ hd2') _
        exact (Polynomial.prime_X_sub_C c).not_isUnit (hsf _ (by simpa [sq] using hsq_lin))
      rw [hu']
      have hd_dvd : (Polynomial.X - Polynomial.C c) ^ d ∣ Polynomial.X - Polynomial.C c := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with rfl | rfl
        · simp
        · simp
      exact (Units.isUnit (u⁻¹)).mul_right_dvd.mpr hd_dvd
    have hne : (Polynomial.X - Polynomial.C c : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero c
    simpa [Polynomial.natDegree_X_sub_C] using Polynomial.natDegree_le_of_dvd h_dvd_lin hne
  have hmin_deg : (minpoly k c).natDegree = 1 := by
    have hge1 : 1 ≤ (minpoly k c).natDegree :=
      (minpoly.irreducible (hc_sep.isIntegral)).natDegree_pos
    rw [Polynomial.natDegree_map] at hmin_deg_le
    omega
  set c₀ : k := -((minpoly k c).coeff 0)
  have hmin_eq : minpoly k c = Polynomial.X - Polynomial.C c₀ := by
    have hmon : (minpoly k c).Monic := minpoly.monic hc_sep.isIntegral
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hmin_deg)
    have hcoeff1 : (minpoly k c).coeff 1 = 1 := by
      rw [← hmin_deg]; exact hmon.leadingCoeff
    rw [hcoeff1, map_one, one_mul] at h1
    rw [h1]
    simp [c₀, sub_eq_add_neg]
  have hc_eq : c = ι c₀ := by
    have haev := minpoly.aeval k c
    rw [hmin_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    exact haev
  apply ht_not_pow c₀
  apply ι.injective
  rw [map_pow, ← hc_eq, hc_pow]

end Capelli


/-! ### Section 5: Multivariate cotangent injectivity, quotient localization, and dimension drop -/

section MultivariateAndQuotient

private lemma map_primeCompl_of_eq_comap {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {Q : Ideal R₁} [Q.IsPrime] {P : Ideal R₂} [P.IsPrime]
    (h : Q = P.comap e.toRingHom) :
    Submonoid.map e.toMonoidHom Q.primeCompl = P.primeCompl := by
  ext y
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    exact hx ((SetLike.ext_iff.mp h x).mpr hy)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro hx
    apply hy
    have h1 : e (e.symm y) ∈ P := (SetLike.ext_iff.mp h (e.symm y)).mp hx
    rwa [e.apply_symm_apply] at h1

private lemma map_maximalIdeal_sq_of_ringEquiv (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {x : R₁}
    (hx : x ∈ (maximalIdeal R₁) ^ 2) : e x ∈ (maximalIdeal R₂) ^ 2 := by
  have hm : (maximalIdeal R₁).map (e : R₁ →+* R₂) = maximalIdeal R₂ :=
    map_ringEquiv_maximalIdeal e
  rw [← hm, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (e : R₁ →+* R₂) hx

private lemma mem_maximalIdeal_sq_of_ringEquiv (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {x : R₁}
    (hx : e x ∈ (maximalIdeal R₂) ^ 2) : x ∈ (maximalIdeal R₁) ^ 2 := by
  have h1 := map_maximalIdeal_sq_of_ringEquiv R₂ R₁ e.symm hx
  rwa [e.symm_apply_apply] at h1

private lemma map_maximalIdeal_sq_of_atPrime_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (Q₁ : Ideal R₁) [Q₁.IsPrime] (Q₂ : Ideal R₂) [Q₂.IsPrime]
    (e : Localization.AtPrime Q₁ ≃+* Localization.AtPrime Q₂) {x : Localization.AtPrime Q₁}
    (hx : x ∈ (maximalIdeal (Localization.AtPrime Q₁)) ^ 2) :
    e x ∈ (maximalIdeal (Localization.AtPrime Q₂)) ^ 2 :=
  map_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q₁) (Localization.AtPrime Q₂) e hx

private lemma isRegularLocalRing_atPrime_of_eq {R : Type*} [CommRing R]
    {P₁ P₂ : Ideal R} [P₁.IsPrime] [P₂.IsPrime] (h : P₁ = P₂)
    (hreg : IsRegularLocalRing (Localization.AtPrime P₁)) :
    IsRegularLocalRing (Localization.AtPrime P₂) := by
  subst h; exact hreg

private lemma mem_maximalIdeal_sq_polynomial_over_atPrime {R : Type*} [CommRing R]
    (QP : Ideal (Polynomial R)) [hQP_prime : QP.IsPrime] {x : R}
    (hx_mem : x ∈ QP.comap Polynomial.C)
    (hx : algebraMap (Polynomial R) (Localization.AtPrime QP) (Polynomial.C x) ∈
      (maximalIdeal (Localization.AtPrime QP)) ^ 2) :
    have : (QP.comap Polynomial.C).IsPrime := Ideal.IsPrime.comap Polynomial.C
    algebraMap R (Localization.AtPrime (QP.comap Polynomial.C)) x ∈
      (maximalIdeal (Localization.AtPrime (QP.comap Polynomial.C))) ^ 2 := by
  set Qm : Ideal R := QP.comap Polynomial.C
  have hQm_prime : Qm.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let B' := Localization.AtPrime Qm
  let S := Polynomial B'
  let pc := Submonoid.map Polynomial.C.toMonoidHom Qm.primeCompl
  let _ : Algebra (Polynomial R) S := Polynomial.algebra R B'
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  set QS : Ideal S := QP.map (algebraMap (Polynomial R) S)
  have hdisj : Disjoint (pc : Set (Polynomial R)) (QP : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmemQP
    exact hr hmemQP
  have hQS_prime : QS.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint pc S QP hQP_prime hdisj
  have hunder : QS.comap (algebraMap (Polynomial R) S) = QP :=
    IsLocalization.under_map_of_isPrime_disjoint pc S hQP_prime hdisj
  have hQS_comap : QS.comap Polynomial.C = maximalIdeal B' := by
    rw [← IsLocalization.map_under Qm.primeCompl B' (QS.comap Polynomial.C),
      ← IsLocalization.map_under Qm.primeCompl B' (maximalIdeal B')]
    congr 1
    have h1 : (QS.comap Polynomial.C).under R = Qm := by
      simp only [QS, Ideal.comap_comap]
      rw [← Polynomial.algebraMap_eq (R := B'),
        ← IsScalarTower.algebraMap_eq R B' S,
        IsScalarTower.algebraMap_eq R (Polynomial R) S, ← Ideal.comap_comap,
        ← Ideal.under_def (Polynomial R),
        IsLocalization.under_map_of_isPrime_disjoint pc S hQP_prime hdisj]
      rfl
    rw [h1, IsLocalization.AtPrime.under_maximalIdeal B' Qm]
  have hmap_QP : (maximalIdeal (Localization.AtPrime QP)) ^ 2 =
      (QP ^ 2).map (algebraMap (Polynomial R) (Localization.AtPrime QP)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
  rw [hmap_QP, IsLocalization.mem_map_algebraMap_iff QP.primeCompl] at hx
  rcases hx with ⟨⟨⟨w, hw⟩, ⟨s0, hs0⟩⟩, hws⟩
  have hws' : algebraMap (Polynomial R) (Localization.AtPrime QP) w =
      algebraMap (Polynomial R) (Localization.AtPrime QP) (Polynomial.C x * s0) := by
    rw [map_mul]; exact hws.symm
  rcases (IsLocalization.eq_iff_exists QP.primeCompl (Localization.AtPrime QP)).mp hws' with
    ⟨⟨u, hu⟩, hu_eq⟩
  set s : Polynomial R := u * s0
  have hs : s ∈ QP.primeCompl := hQP_prime.mul_notMem hu hs0
  have hsx : s * Polynomial.C x ∈ QP ^ 2 := by
    have hmul : s * Polynomial.C x = u * w := by
      dsimp only [s]
      calc u * s0 * Polynomial.C x = u * (Polynomial.C x * s0) := by ring
        _ = u * w := hu_eq.symm
    rw [hmul]; exact (QP ^ 2).mul_mem_left u hw
  have hsx_QS : algebraMap (Polynomial R) S (s * Polynomial.C x) ∈ QS ^ 2 := by
    have h1 : (QP ^ 2).map (algebraMap (Polynomial R) S) = QS ^ 2 := Ideal.map_pow _ _ _
    rw [← h1]
    exact Ideal.mem_map_of_mem _ hsx
  have hsx_loc : algebraMap S (Localization.AtPrime QS)
      (algebraMap (Polynomial R) S s) *
      algebraMap S (Localization.AtPrime QS)
        (algebraMap (Polynomial R) S (Polynomial.C x)) ∈
      (maximalIdeal (Localization.AtPrime QS)) ^ 2 := by
    rw [← map_mul, ← map_mul, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hsx_QS
  have hs_S : algebraMap (Polynomial R) S s ∈ QS.primeCompl := by
    intro hmem
    apply hs
    rw [← hunder]
    exact hmem
  rcases IsLocalization.map_units (Localization.AtPrime QS) ⟨_, hs_S⟩ with ⟨us, hus⟩
  have hmem_QS : algebraMap B' (Localization.AtPrime QS) (algebraMap R B' x) ∈
      (maximalIdeal (Localization.AtPrime QS)) ^ 2 := by
    have halg : algebraMap (Polynomial R) S (Polynomial.C x) =
        Polynomial.C (algebraMap R B' x) := by
      change Polynomial.map (algebraMap R B') (Polynomial.C x) = _
      rw [Polynomial.map_C]
    have hfac : algebraMap S (Localization.AtPrime QS)
        (algebraMap (Polynomial R) S (Polynomial.C x)) =
        (us.inv : Localization.AtPrime QS) *
          (algebraMap S (Localization.AtPrime QS) (algebraMap (Polynomial R) S s) *
            algebraMap S (Localization.AtPrime QS)
              (algebraMap (Polynomial R) S (Polynomial.C x))) := by
      rw [← hus, ← mul_assoc, Units.inv_val, one_mul]
    have hmem' : algebraMap S (Localization.AtPrime QS)
        (algebraMap (Polynomial R) S (Polynomial.C x)) ∈
        (maximalIdeal (Localization.AtPrime QS)) ^ 2 := by
      rw [hfac]
      exact ((maximalIdeal (Localization.AtPrime QS)) ^ 2).mul_mem_left _ hsx_loc
    rw [halg] at hmem'
    exact hmem'
  have hx_B' : algebraMap R B' x ∈ maximalIdeal B' := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx_mem
  exact mem_maximalIdeal_sq_of_polynomial_map_mem_sq QS hQS_comap hx_B' hmem_QS

private lemma mem_maximalIdeal_sq_of_mvPolynomial_map_mem_sq :
    ∀ (m : ℕ) {B : Type*} [CommRing B] [IsLocalRing B]
      (Q : Ideal (MvPolynomial (Fin m) B)) [Q.IsPrime],
      Q.comap MvPolynomial.C = maximalIdeal B →
      ∀ {z : B}, z ∈ maximalIdeal B →
        algebraMap B (Localization.AtPrime Q) z ∈
          (maximalIdeal (Localization.AtPrime Q)) ^ 2 →
        z ∈ (maximalIdeal B) ^ 2
  | 0, B, _, _, Q, hQp, hQ, z, _, hmem => by
    let e : MvPolynomial (Fin 0) B ≃+* B := MvPolynomial.isEmptyRingEquiv B (Fin 0)
    have hQe : Q = (maximalIdeal B).comap e.toRingHom := by
      ext p
      have hp : p = MvPolynomial.C (e p) := (e.symm_apply_apply p).symm
      rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      conv_lhs => rw [hp]
      exact SetLike.ext_iff.mp hQ (e p)
    have hmap_pc : Submonoid.map e.toMonoidHom Q.primeCompl = (maximalIdeal B).primeCompl :=
      map_primeCompl_of_eq_comap e hQe
    let e1 : Localization.AtPrime Q ≃+* Localization.AtPrime (maximalIdeal B) :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q)
        (Localization.AtPrime (maximalIdeal B)) e hmap_pc
    let e2 : B ≃ₐ[B] Localization.AtPrime (maximalIdeal B) :=
      IsLocalization.atUnits B (maximalIdeal B).primeCompl (fun x hx => by
        change IsUnit x
        by_contra hnu
        exact hx ((mem_maximalIdeal x).mpr hnu))
    let eTot : Localization.AtPrime Q ≃+* B := e1.trans e2.toRingEquiv.symm
    have hmapz : eTot (algebraMap B (Localization.AtPrime Q) z) = z := by
      apply e2.injective
      have hlhs : e2 (eTot (algebraMap B (Localization.AtPrime Q) z)) =
          e1 (algebraMap B (Localization.AtPrime Q) z) := by
        simp only [eTot, RingEquiv.trans_apply]
        exact e2.apply_symm_apply _
      rw [hlhs]
      have h1 : algebraMap B (Localization.AtPrime Q) z =
          algebraMap (MvPolynomial (Fin 0) B) (Localization.AtPrime Q) (MvPolynomial.C z) := rfl
      rw [h1]
      dsimp only [e1]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      have heC : e (MvPolynomial.C z) = z := by
        rw [MvPolynomial.isEmptyRingEquiv_apply]
        exact MvPolynomial.coeff_zero_C z
      rw [heC]
      rfl
    have hmem' : eTot (algebraMap B (Localization.AtPrime Q) z) ∈ (maximalIdeal B) ^ 2 :=
      map_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q) B eTot hmem
    rwa [hmapz] at hmem'
  | m + 1, B, _, _, Q, hQp, hQ, z, hz, hmem => by
    let e : MvPolynomial (Fin (m + 1)) B ≃ₐ[B] Polynomial (MvPolynomial (Fin m) B) :=
      MvPolynomial.finSuccEquiv B m
    set R := MvPolynomial (Fin m) B
    set QP : Ideal (Polynomial R) := Q.map e.toRingEquiv.toRingHom
    have hQP_prime : QP.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
    set Qm : Ideal R := QP.comap Polynomial.C
    have hQm_prime : Qm.IsPrime := Ideal.IsPrime.comap Polynomial.C
    have hQm_comap : Qm.comap MvPolynomial.C = maximalIdeal B := by
      ext b
      simp only [Qm, QP, Ideal.mem_comap]
      rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
      constructor
      · rintro ⟨p, hp, hpe⟩
        have hpe' : e p = Polynomial.C (MvPolynomial.C b) := hpe
        have hp_eq : p = MvPolynomial.C b := by
          apply e.injective
          rw [hpe']
          simp [e, MvPolynomial.finSuccEquiv_apply]
        rw [← hQ, Ideal.mem_comap, ← hp_eq]
        exact hp
      · intro hb
        refine ⟨MvPolynomial.C b, ?_, by simp [e, MvPolynomial.finSuccEquiv_apply]⟩
        rw [← hQ] at hb
        exact hb
    have hQ_eq_comap : Q = QP.comap e.toRingEquiv.toRingHom := by
      ext x
      simp only [QP, Ideal.mem_comap]
      rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => e.injective hyx ▸ hy⟩
    have hmap_pc : Submonoid.map e.toRingEquiv.toMonoidHom Q.primeCompl = QP.primeCompl :=
      map_primeCompl_of_eq_comap e.toRingEquiv hQ_eq_comap
    let eQ_QP : Localization.AtPrime Q ≃+* Localization.AtPrime QP :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime QP)
        e.toRingEquiv hmap_pc
    have hmapz_QP : eQ_QP (algebraMap B (Localization.AtPrime Q) z) =
        algebraMap (Polynomial R) (Localization.AtPrime QP) (Polynomial.C (MvPolynomial.C z)) := by
      change eQ_QP (algebraMap (MvPolynomial (Fin (m + 1)) B)
        (Localization.AtPrime Q) (MvPolynomial.C z)) = _
      dsimp only [eQ_QP]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      have heC : e.toRingEquiv (MvPolynomial.C z) = Polynomial.C (MvPolynomial.C z) := by
        simp [e, MvPolynomial.finSuccEquiv_apply]
      rw [heC]
    have hmem_QP : algebraMap (Polynomial R) (Localization.AtPrime QP)
        (Polynomial.C (MvPolynomial.C z)) ∈ (maximalIdeal (Localization.AtPrime QP)) ^ 2 := by
      rw [← hmapz_QP]
      exact map_maximalIdeal_sq_of_atPrime_ringEquiv Q QP eQ_QP hmem
    have hz_Qm : MvPolynomial.C z ∈ Qm := by
      rw [← hQm_comap] at hz
      exact hz
    have hz_B'_sq : algebraMap B (Localization.AtPrime Qm) z ∈
        (maximalIdeal (Localization.AtPrime Qm)) ^ 2 :=
      mem_maximalIdeal_sq_polynomial_over_atPrime QP hz_Qm hmem_QP
    exact mem_maximalIdeal_sq_of_mvPolynomial_map_mem_sq m Qm hQm_comap hz hz_B'_sq

private lemma exists_atPrime_equiv_over_local {A : Type*} [CommRing A] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) A)) [hQp : Q.IsPrime]
    (p : Ideal A) [hp : p.IsPrime] (hQ_comap : Q.comap MvPolynomial.C = p) :
    ∃ (_ : (Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).IsPrime),
      (Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).comap MvPolynomial.C =
          maximalIdeal (Localization.AtPrime p) ∧
      ∃ e : Localization.AtPrime Q ≃+*
          Localization.AtPrime (Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))),
        ∀ r : MvPolynomial (Fin n) A,
          e (algebraMap (MvPolynomial (Fin n) A) (Localization.AtPrime Q) r) =
            algebraMap (MvPolynomial (Fin n) (Localization.AtPrime p))
              (Localization.AtPrime
                (Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))))
              (MvPolynomial.map (algebraMap A (Localization.AtPrime p)) r) := by
  let _ : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) (Localization.AtPrime p)) :=
    MvPolynomial.algebraMvPolynomial
  let pc : Submonoid (MvPolynomial (Fin n) A) := p.primeCompl.map MvPolynomial.C
  have hloc : IsLocalization pc (MvPolynomial (Fin n) (Localization.AtPrime p)) :=
    MvPolynomial.isLocalization p.primeCompl (Localization.AtPrime p)
  have hdisj : Disjoint (pc : Set (MvPolynomial (Fin n) A)) (Q : Set (MvPolynomial (Fin n) A)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hmemQ
    apply ha
    rw [← hQ_comap]
    exact hmemQ
  set Qp : Ideal (MvPolynomial (Fin n) (Localization.AtPrime p)) :=
    Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))
  have hQp_prime : Qp.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint pc (MvPolynomial (Fin n) (Localization.AtPrime p))
      Q hQp hdisj
  have hQp_comap : Qp.comap MvPolynomial.C = maximalIdeal (Localization.AtPrime p) := by
    rw [← IsLocalization.map_under p.primeCompl (Localization.AtPrime p) (Qp.comap MvPolynomial.C),
      ← IsLocalization.map_under p.primeCompl (Localization.AtPrime p)
        (maximalIdeal (Localization.AtPrime p))]
    congr 1
    have h1 : (Qp.comap MvPolynomial.C).under A = p := by
      simp only [Qp, Ideal.comap_comap]
      have hcomm : (MvPolynomial.map (σ := Fin n) (algebraMap A (Localization.AtPrime p))).comp
          MvPolynomial.C = MvPolynomial.C.comp (algebraMap A (Localization.AtPrime p)) := by
        ext a; simp
      rw [← hcomm, ← Ideal.comap_comap]
      have hunder : (Q.map (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).comap
          (MvPolynomial.map (algebraMap A (Localization.AtPrime p))) = Q :=
        IsLocalization.under_map_of_isPrime_disjoint pc
          (MvPolynomial (Fin n) (Localization.AtPrime p)) hQp hdisj
      rw [hunder, hQ_comap]
    rw [h1, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p]
  have hloc_Q : IsLocalization.AtPrime (Localization.AtPrime Qp) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime Qp) Qp
    exact (IsLocalization.under_map_of_isPrime_disjoint pc
      (MvPolynomial (Fin n) (Localization.AtPrime p)) hQp hdisj).symm
  let e : Localization.AtPrime Q ≃ₐ[MvPolynomial (Fin n) A] Localization.AtPrime Qp :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Qp)
  exact ⟨hQp_prime, hQp_comap, e.toRingEquiv, fun r => e.commutes r⟩

private lemma mem_maximalIdeal_sq_mvPolynomial_over_atPrime {R : Type*} [CommRing R] (m : ℕ)
    (Qm : Ideal (MvPolynomial (Fin m) R)) [hQm_prime : Qm.IsPrime] {x : R}
    (hx_mem : x ∈ Qm.comap MvPolynomial.C)
    (hx : algebraMap (MvPolynomial (Fin m) R) (Localization.AtPrime Qm) (MvPolynomial.C x) ∈
      (maximalIdeal (Localization.AtPrime Qm)) ^ 2) :
    have : (Qm.comap MvPolynomial.C).IsPrime := Ideal.IsPrime.comap MvPolynomial.C
    algebraMap R (Localization.AtPrime (Qm.comap MvPolynomial.C)) x ∈
      (maximalIdeal (Localization.AtPrime (Qm.comap MvPolynomial.C))) ^ 2 := by
  set Q₁ : Ideal R := Qm.comap MvPolynomial.C
  have hQ₁_prime : Q₁.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
  obtain ⟨hQmp_prime, hQmp_comap, e_over, he_over⟩ :=
    exists_atPrime_equiv_over_local Qm Q₁ rfl
  set Qmp := Qm.map (MvPolynomial.map (algebraMap R (Localization.AtPrime Q₁)))
  have : Qmp.IsPrime := hQmp_prime
  have hmem_Qmp : algebraMap (Localization.AtPrime Q₁) (Localization.AtPrime Qmp)
      (algebraMap R (Localization.AtPrime Q₁) x) ∈
      (maximalIdeal (Localization.AtPrime Qmp)) ^ 2 := by
    have h1 := map_maximalIdeal_sq_of_atPrime_ringEquiv Qm Qmp e_over hx
    rw [he_over, MvPolynomial.map_C] at h1
    exact h1
  have hx_in_mQ₁ : algebraMap R (Localization.AtPrime Q₁) x ∈
      maximalIdeal (Localization.AtPrime Q₁) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx_mem
  exact mem_maximalIdeal_sq_of_mvPolynomial_map_mem_sq m Qmp hQmp_comap hx_in_mQ₁ hmem_Qmp

private lemma exists_prime_from_over_local {A : Type*} [CommRing A] {n : ℕ}
    (p : Ideal A) [hp : p.IsPrime]
    (Qp : Ideal (MvPolynomial (Fin n) (Localization.AtPrime p))) [hQpp : Qp.IsPrime]
    (hQp_comap : Qp.comap MvPolynomial.C = maximalIdeal (Localization.AtPrime p)) :
    ∃ (_ : (Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).IsPrime),
      (Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).comap
          MvPolynomial.C = p ∧
      ∃ e : Localization.AtPrime
          (Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))) ≃+*
          Localization.AtPrime Qp,
        ∀ r : MvPolynomial (Fin n) A,
          e (algebraMap (MvPolynomial (Fin n) A)
              (Localization.AtPrime
                (Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p))))) r) =
            algebraMap (MvPolynomial (Fin n) (Localization.AtPrime p)) (Localization.AtPrime Qp)
              (MvPolynomial.map (algebraMap A (Localization.AtPrime p)) r) := by
  let _ : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) (Localization.AtPrime p)) :=
    MvPolynomial.algebraMvPolynomial
  set Q : Ideal (MvPolynomial (Fin n) A) :=
    Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hQ_comap : Q.comap MvPolynomial.C = p := by
    change (Qp.comap (MvPolynomial.map (algebraMap A (Localization.AtPrime p)))).comap
      MvPolynomial.C = p
    rw [Ideal.comap_comap]
    have hcomm : (MvPolynomial.map (σ := Fin n) (algebraMap A (Localization.AtPrime p))).comp
        MvPolynomial.C = MvPolynomial.C.comp (algebraMap A (Localization.AtPrime p)) := by
      ext a; simp
    rw [hcomm, ← Ideal.comap_comap, hQp_comap]
    exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p
  let pc : Submonoid (MvPolynomial (Fin n) A) := p.primeCompl.map MvPolynomial.C
  have hloc : IsLocalization pc (MvPolynomial (Fin n) (Localization.AtPrime p)) :=
    MvPolynomial.isLocalization p.primeCompl (Localization.AtPrime p)
  have hloc_Q : IsLocalization.AtPrime (Localization.AtPrime Qp) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime Qp) Qp
  let e : Localization.AtPrime Q ≃ₐ[MvPolynomial (Fin n) A] Localization.AtPrime Qp :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Qp)
  exact ⟨hQ_prime, hQ_comap, e.toRingEquiv, fun r => e.commutes r⟩

private lemma exists_localizationQuotientEquiv {R : Type*} [CommRing R] (f : R)
    (Q : Ideal R) [hQp : Q.IsPrime] (hf : f ∈ Q) :
    ∃ (_ : (Q.map (Ideal.Quotient.mk (Ideal.span ({f} : Set R)))).IsPrime),
      (Q.map (Ideal.Quotient.mk (Ideal.span ({f} : Set R)))).comap
        (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) = Q ∧
      Nonempty (Localization.AtPrime (Q.map (Ideal.Quotient.mk (Ideal.span ({f} : Set R)))) ≃+*
        Localization.AtPrime Q ⧸
          Ideal.span
            ({algebraMap R (Localization.AtPrime Q) f} : Set (Localization.AtPrime Q))) := by
  set S := R ⧸ Ideal.span ({f} : Set R)
  set mk := Ideal.Quotient.mk (Ideal.span ({f} : Set R))
  set P := Q.map mk
  have hle : Ideal.span {f} ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have hP_prime : P.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  have hP_comap : P.comap mk = Q := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change Q ⊔ RingHom.ker mk = Q
    rw [Ideal.mk_ker, sup_eq_left.mpr hle]
  set fQ : Localization.AtPrime Q := algebraMap R (Localization.AtPrime Q) f
  set T := Localization.AtPrime Q ⧸ Ideal.span ({fQ} : Set (Localization.AtPrime Q))
  set mkQ : Localization.AtPrime Q →+* T := Ideal.Quotient.mk (Ideal.span {fQ})
  -- Forward map `φ : Localization.AtPrime P →+* T`
  let φ0 : S →+* T :=
    Ideal.Quotient.lift (Ideal.span {f}) (mkQ.comp (algebraMap R (Localization.AtPrime Q)))
      (fun a ha => by
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨r, rfl⟩
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton fQ)))
  have hφ0_units : ∀ s : P.primeCompl, IsUnit (φ0 s.1) := by
    rintro ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hr : r ∈ Q.primeCompl := by
      intro hrQ
      apply hs
      exact Ideal.mem_map_of_mem mk hrQ
    have hu : IsUnit (algebraMap R (Localization.AtPrime Q) r) :=
      IsLocalization.map_units (Localization.AtPrime Q) ⟨r, hr⟩
    exact hu.map mkQ
  let φ : Localization.AtPrime P →+* T := IsLocalization.lift hφ0_units
  -- Backward map `ψ : T →+* Localization.AtPrime P`
  have hψ0_units : ∀ r : Q.primeCompl,
      IsUnit ((algebraMap S (Localization.AtPrime P)).comp mk r.1) := by
    rintro ⟨r, hr⟩
    have hmk : mk r ∈ P.primeCompl := by
      intro hmem
      apply hr
      rw [← hP_comap]
      exact hmem
    exact IsLocalization.map_units (Localization.AtPrime P) ⟨mk r, hmk⟩
  let ψ0 : Localization.AtPrime Q →+* Localization.AtPrime P := IsLocalization.lift hψ0_units
  let ψ : T →+* Localization.AtPrime P :=
    Ideal.Quotient.lift (Ideal.span {fQ}) ψ0 (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨y, rfl⟩
      rw [map_mul]
      have hf0 : ψ0 fQ = 0 := by
        dsimp only [ψ0, fQ]
        rw [IsLocalization.lift_eq, RingHom.comp_apply]
        have : mk f = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
        rw [this, map_zero]
      rw [hf0, zero_mul])
  have hψφ : ψ.comp φ = RingHom.id (Localization.AtPrime P) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, φ]
    rw [IsLocalization.lift_eq]
    change ψ (mkQ (algebraMap R (Localization.AtPrime Q) r)) = _
    change ψ0 (algebraMap R (Localization.AtPrime Q) r) = _
    dsimp only [ψ0]
    rw [IsLocalization.lift_eq]
    rfl
  have hφψ : φ.comp ψ = RingHom.id T := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext r
    simp only [RingHom.comp_apply]
    change φ (ψ0 (algebraMap R (Localization.AtPrime Q) r)) = _
    dsimp only [ψ0]
    rw [IsLocalization.lift_eq]
    change φ (algebraMap S (Localization.AtPrime P) (mk r)) = _
    dsimp only [φ]
    rw [IsLocalization.lift_eq]
    rfl
  refine ⟨hP_prime, hP_comap, ⟨{
    __ := φ
    invFun := ψ
    left_inv := fun x => by simpa using RingHom.congr_fun hψφ x
    right_inv := fun y => by simpa using RingHom.congr_fun hφψ y
  }⟩⟩

private lemma ringKrullDim_quotient_f_add_one_le {A : Type*} [CommRing A]
    (t : A) {n : ℕ} (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (Q : Ideal (MvPolynomial (Fin n) A)) [hQp : Q.IsPrime]
    (hf : (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t ∈ Q) :
    let R := MvPolynomial (Fin n) A
    let f : R := (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t
    ringKrullDim (Localization.AtPrime Q ⧸
        Ideal.span ({algebraMap R (Localization.AtPrime Q) f} : Set (Localization.AtPrime Q))) + 1 ≤
      ringKrullDim (Localization.AtPrime Q) := by
  intro R f
  set fQ : Localization.AtPrime Q := algebraMap R (Localization.AtPrime Q) f
  set T := Localization.AtPrime Q ⧸ Ideal.span ({fQ} : Set (Localization.AtPrime Q))
  have hI : Ideal.span ({fQ} : Set (Localization.AtPrime Q)) ≤
      maximalIdeal (Localization.AtPrime Q) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hf
  have : Nontrivial T := quotient_nontrivial_of_le_maximalIdeal hI
  have : Nonempty (PrimeSpectrum T) := inferInstance
  have : Nonempty (PrimeSpectrum (Localization.AtPrime Q)) := inferInstance
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  have hstep : ∀ l : LTSeries (PrimeSpectrum T),
      ((l.length : ℕ∞) + 1) ≤
        ⨆ l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)), (l'.length : ℕ∞) := by
    intro l
    set mkQ : Localization.AtPrime Q →+* T := Ideal.Quotient.mk (Ideal.span {fQ})
    let g : PrimeSpectrum T → PrimeSpectrum (Localization.AtPrime Q) :=
      fun P => ⟨P.asIdeal.comap mkQ, Ideal.IsPrime.comap mkQ⟩
    have hg_strict : StrictMono g := by
      intro P₁ P₂ hlt
      change P₁.asIdeal.comap mkQ < P₂.asIdeal.comap mkQ
      refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) ?_
      intro heq
      apply ne_of_lt hlt
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact SetLike.ext_iff.mp heq y
    let Q₀ : Ideal R := (g (l 0)).asIdeal.comap (algebraMap R (Localization.AtPrime Q))
    have hQ₀_prime : Q₀.IsPrime := Ideal.IsPrime.comap _
    have hf_Q₀ : f ∈ Q₀ := by
      show mkQ fQ ∈ (l 0).asIdeal
      have : mkQ fQ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton fQ))
      rw [this]
      exact (l 0).asIdeal.zero_mem
    have hQ₀_le_Q : Q₀ ≤ Q := by
      intro r hr
      by_contra hrQ
      have hr_pc : r ∈ Q.primeCompl := hrQ
      have hu : IsUnit (algebraMap R (Localization.AtPrime Q) r) :=
        IsLocalization.map_units (Localization.AtPrime Q) ⟨r, hr_pc⟩
      exact (g (l 0)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr hu)
    let p₀ : Ideal A := Q₀.comap MvPolynomial.C
    have hp₀_prime : p₀.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
    let p₀R : Ideal R := p₀.map MvPolynomial.C
    have hp₀R_prime : p₀R.IsPrime := by
      have hker : RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk p₀) :
          R →+* MvPolynomial (Fin n) (A ⧸ p₀)) = p₀R := by
        rw [MvPolynomial.ker_map, Ideal.mk_ker]
      rw [← hker]
      have : IsDomain (A ⧸ p₀) := Ideal.Quotient.isDomain p₀
      have : (⊥ : Ideal (MvPolynomial (Fin n) (A ⧸ p₀))).IsPrime := Ideal.isPrime_bot
      exact Ideal.IsPrime.comap _
    have hp₀R_le_Q₀ : p₀R ≤ Q₀ := Ideal.map_comap_le
    have hf_not_p₀R : f ∉ p₀R := by
      intro hmem
      have hker : RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk p₀) :
          R →+* MvPolynomial (Fin n) (A ⧸ p₀)) = p₀R := by
        rw [MvPolynomial.ker_map, Ideal.mk_ker]
      rw [← hker, RingHom.mem_ker] at hmem
      let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e
      have hd_ne : d ≠ 0 := by
        intro h0
        have : e ⟨0, hn⟩ = 0 := by
          have := congrArg (fun x : Fin n →₀ ℕ => x ⟨0, hn⟩) h0
          simpa [d] using this
        have := he ⟨0, hn⟩
        omega
      have hcoeff_f : MvPolynomial.coeff d f = 1 := by
        dsimp only [f]
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg hd_ne.symm, sub_zero]
        have hprod : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) = MvPolynomial.monomial d 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          symm
          rw [Finset.prod_subset (Finset.subset_univ _)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            simp [d]
          · intro i _ hi
            have : d i = 0 := Finsupp.notMem_support_iff.mp hi
            have : e i = 0 := by simpa [d] using this
            have := he i; omega
        rw [hprod, MvPolynomial.coeff_monomial, if_pos rfl]
      have h0 := congrArg (MvPolynomial.coeff d) hmem
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, hcoeff_f, map_one] at h0
      have : IsDomain (A ⧸ p₀) := Ideal.Quotient.isDomain p₀
      exact one_ne_zero h0
    have hdisj_p₀ : Disjoint (Q.primeCompl : Set R) (p₀R : Set R) := by
      rw [Set.disjoint_left]
      intro r hrQ hrp₀
      exact hrQ (hQ₀_le_Q (hp₀R_le_Q₀ hrp₀))
    let P_bot : PrimeSpectrum (Localization.AtPrime Q) :=
      ⟨p₀R.map (algebraMap R (Localization.AtPrime Q)),
        IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ p₀R hp₀R_prime hdisj_p₀⟩
    have hP_bot_lt : P_bot < g (l 0) := by
      change p₀R.map (algebraMap R (Localization.AtPrime Q)) < (g (l 0)).asIdeal
      refine lt_of_le_of_ne ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        exact hp₀R_le_Q₀
      · intro heq
        apply hf_not_p₀R
        have hunder : (p₀R.map (algebraMap R (Localization.AtPrime Q))).comap
            (algebraMap R (Localization.AtPrime Q)) = p₀R :=
          IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl _ hp₀R_prime hdisj_p₀
        rw [← hunder, heq]
        exact hf_Q₀
    let l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)) :=
      (l.map g hg_strict).cons P_bot hP_bot_lt
    have hlen : l'.length = l.length + 1 := by
      dsimp only [l', RelSeries.cons, RelSeries.append, RelSeries.singleton,
        LTSeries.map, LTSeries.mk]
      omega
    have hle_sup : (l'.length : ℕ∞) ≤
        ⨆ x : LTSeries (PrimeSpectrum (Localization.AtPrime Q)), (x.length : ℕ∞) :=
      le_iSup (fun x : LTSeries (PrimeSpectrum (Localization.AtPrime Q)) => (x.length : ℕ∞)) l'
    simpa [hlen, Nat.cast_add] using hle_sup
  -- Deduce `↑(⨆ l, ↑l.length) + 1 ≤ ↑(⨆ l', ↑l'.length)` in `WithBot ℕ∞`
  have hsup_enat : (⨆ l : LTSeries (PrimeSpectrum T), (l.length : ℕ∞)) + 1 ≤
      ⨆ l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)), (l'.length : ℕ∞) := by
    cases h : (⨆ l : LTSeries (PrimeSpectrum T), (l.length : ℕ∞)) with
    | top =>
      have htop : ∀ N : ℕ, (N : ℕ∞) ≤
          ⨆ l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)), (l'.length : ℕ∞) := by
        intro N
        by_contra hlt
        push Not at hlt
        have hleN : (⨆ l : LTSeries (PrimeSpectrum T), (l.length : ℕ∞)) ≤ (N : ℕ∞) := by
          apply iSup_le
          intro l
          have h1 := lt_of_le_of_lt (hstep l) hlt
          have h1' : ((l.length + 1 : ℕ) : ℕ∞) < (N : ℕ∞) := by simpa [Nat.cast_add] using h1
          have h1'' : l.length + 1 < N := Nat.cast_lt.mp h1'
          exact Nat.cast_le.mpr (by omega)
        rw [h] at hleN
        exact absurd hleN (by simp)
      have hRHS_top : (⨆ l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)),
          (l'.length : ℕ∞)) = ⊤ := by
        rw [eq_top_iff]
        cases hR : (⨆ l' : LTSeries (PrimeSpectrum (Localization.AtPrime Q)),
            (l'.length : ℕ∞)) with
        | top => exact le_rfl
        | coe M =>
          have := htop (M + 1)
          rw [hR] at this
          have h' : M + 1 ≤ M := Nat.cast_le.mp this
          omega
      rw [hRHS_top]; simp
    | coe M =>
      have hex : ∃ l : LTSeries (PrimeSpectrum T), M ≤ l.length := by
        by_contra hall
        push Not at hall
        by_cases hM0 : M = 0
        · subst hM0
          rcases (inferInstance : Nonempty (PrimeSpectrum T)) with ⟨P⟩
          exact absurd (hall (RelSeries.singleton _ P)) (by simp)
        · have hle : (⨆ l : LTSeries (PrimeSpectrum T), (l.length : ℕ∞)) ≤ ((M - 1 : ℕ) : ℕ∞) := by
            apply iSup_le
            intro l
            have := hall l
            exact Nat.cast_le.mpr (by omega)
          rw [h] at hle
          have h' : M ≤ M - 1 := Nat.cast_le.mp hle
          omega
      rcases hex with ⟨l, hl⟩
      have h1 := hstep l
      refine le_trans ?_ h1
      have hcast : ((M : ℕ∞) + 1) = ((M + 1 : ℕ) : ℕ∞) := by norm_cast
      have hcast2 : ((l.length : ℕ∞) + 1) = ((l.length + 1 : ℕ) : ℕ∞) := by norm_cast
      rw [hcast, hcast2]
      exact Nat.cast_le.mpr (by omega)
  exact_mod_cast hsup_enat

end MultivariateAndQuotient

/-! ### Section 6: Laurent localization transfer and 1-variable criterion -/

section LaurentAndUnivariate

private noncomputable def laurentEmbed (B : Type*) [CommRing B] (n : ℕ) :
    MvPolynomial (Fin n) B →ₐ[B] AddMonoidAlgebra B (Fin n → ℤ) :=
  MvPolynomial.aeval (fun i : Fin n =>
    AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) (1 : B))

private lemma laurentEmbed_X_pow {B : Type*} [CommRing B] {n : ℕ} (i : Fin n) (k : ℕ) :
    laurentEmbed B n (MvPolynomial.X i ^ k) =
      AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (k : ℤ)) (1 : B) := by
  induction k with
  | zero =>
    simp only [pow_zero, map_one, Nat.cast_zero, Pi.single_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, map_mul, ih, laurentEmbed, MvPolynomial.aeval_X,
      AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, Nat.cast_succ]

private lemma laurentEmbed_prod_X_pow {B : Type*} [CommRing B] {n : ℕ} (e : Fin n → ℕ) :
    laurentEmbed B n (∏ i : Fin n, MvPolynomial.X i ^ e i) =
      AddMonoidAlgebra.single (fun i => (e i : ℤ)) (1 : B) := by
  rw [map_prod]
  have hsub : ∀ s : Finset (Fin n),
      (∏ i ∈ s, laurentEmbed B n (MvPolynomial.X i ^ e i)) =
        AddMonoidAlgebra.single (∑ i ∈ s, Pi.single (M := fun _ : Fin n => ℤ) i (e i : ℤ))
          (1 : B) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, laurentEmbed_X_pow,
        AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hsub Finset.univ]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma laurentEmbed_monomial {B : Type*} [CommRing B] {n : ℕ}
    (d : Fin n →₀ ℕ) (b : B) :
    laurentEmbed B n (MvPolynomial.monomial d b) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) b := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : laurentEmbed B n (MvPolynomial.C b) = AddMonoidAlgebra.single (0 : Fin n → ℤ) b := by
    simp [laurentEmbed]
  have hprod : (d.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ k) =
      ∏ i : Fin n, MvPolynomial.X i ^ d i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [hC, hprod, laurentEmbed_prod_X_pow, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private lemma laurentEmbed_coeff {B : Type*} [CommRing B] {n : ℕ}
    (p : MvPolynomial (Fin n) B) (d : Fin n →₀ ℕ) :
    (laurentEmbed B n p).coeff (fun i => (d i : ℤ)) = MvPolynomial.coeff d p := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, AddMonoidAlgebra.coeff_sum]
  simp only [laurentEmbed_monomial, AddMonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hne
      rw [if_neg]
      intro hfun
      apply hne
      ext i
      exact Int.ofNat.inj (congrFun hfun i)
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hd).symm
    · intro d' hd'
      rw [if_neg]
      intro hfun
      apply hd
      have : d' = d := by
        ext i; exact Int.ofNat.inj (congrFun hfun i)
      exact this ▸ hd'

private lemma laurentEmbed_injective (B : Type*) [CommRing B] (n : ℕ) :
    Function.Injective (laurentEmbed B n) := by
  intro p q hpq
  ext d
  rw [← laurentEmbed_coeff p d, ← laurentEmbed_coeff q d, hpq]

private lemma isLocalization_laurent (B : Type*) [CommRing B] (n : ℕ) :
    letI : Algebra (MvPolynomial (Fin n) B) (AddMonoidAlgebra B (Fin n → ℤ)) :=
      (laurentEmbed B n).toRingHom.toAlgebra
    IsLocalization (Submonoid.powers (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) B)))
      (AddMonoidAlgebra B (Fin n → ℤ)) := by
  classical
  let _ : Algebra (MvPolynomial (Fin n) B) (AddMonoidAlgebra B (Fin n → ℤ)) :=
    (laurentEmbed B n).toRingHom.toAlgebra
  set prodX : MvPolynomial (Fin n) B := ∏ i : Fin n, MvPolynomial.X i
  have hprodX : laurentEmbed B n prodX =
      AddMonoidAlgebra.single (fun _ : Fin n => (1 : ℤ)) (1 : B) := by
    have := laurentEmbed_prod_X_pow (B := B) (fun _ : Fin n => (1 : ℕ))
    simpa [prodX] using this
  have hprodX_pow : ∀ N : ℕ, laurentEmbed B n (prodX ^ N) =
      AddMonoidAlgebra.single (fun _ : Fin n => (N : ℤ)) (1 : B) := by
    intro N
    induction N with
    | zero =>
      simp only [pow_zero, map_one, Nat.cast_zero]
      rfl
    | succ N ih =>
      rw [pow_succ, map_mul, ih, hprodX, AddMonoidAlgebra.single_mul_single, one_mul]
      have hadd : (fun _ : Fin n => (N : ℤ)) + (fun _ : Fin n => (1 : ℤ)) =
          fun _ : Fin n => ((N + 1 : ℕ) : ℤ) := by
        ext i; simp [Nat.cast_succ]
      rw [hadd]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, N, rfl⟩
    change IsUnit (laurentEmbed B n (prodX ^ N))
    rw [hprodX_pow N]
    refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (fun _ => -(N : ℤ)) 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (fun _ : Fin n => (N : ℤ)) + (fun _ : Fin n => -(N : ℤ)) = 0 := by
      ext i; simp
    rw [h0]; rfl
  · intro z
    set N : ℕ := z.coeff.support.sup (fun v => Finset.univ.sup (fun i => (v i).natAbs))
    let q : MvPolynomial (Fin n) B :=
      ∑ v ∈ z.coeff.support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i + (N : ℤ)).toNat)) (z.coeff v)
    refine ⟨(q, ⟨prodX ^ N, N, rfl⟩), ?_⟩
    change z * laurentEmbed B n (prodX ^ N) = laurentEmbed B n q
    have hz_sum : z = ∑ v ∈ z.coeff.support, AddMonoidAlgebra.single v (z.coeff v) := by
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_single]
      exact (Finsupp.sum_single z.coeff).symm
    rw [hprodX_pow N, map_sum]
    conv_lhs => rw [hz_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one, laurentEmbed_monomial]
    congr 1
    ext i
    have hle : (v i).natAbs ≤ N := by
      have h1 : (v i).natAbs ≤ Finset.univ.sup (fun j : Fin n => (v j).natAbs) :=
        Finset.le_sup (f := fun j : Fin n => (v j).natAbs) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j : Fin n => (v j).natAbs) ≤ N :=
        Finset.le_sup (f := fun w : Fin n → ℤ => Finset.univ.sup (fun j : Fin n => (w j).natAbs)) hv
      omega
    have hto : ((Finsupp.equivFunOnFinite.symm (fun j : Fin n => (v j + (N : ℤ)).toNat)) i : ℤ) =
        ((v i + (N : ℤ)).toNat : ℤ) := rfl
    rw [hto]
    simp only [Pi.add_apply]
    omega
  · intro p q hpq
    exact ⟨1, by simp [laurentEmbed_injective B n hpq]⟩

private lemma exists_laurent_transfer {B : Type*} [CommRing B] [IsLocalRing B]
    {n : ℕ} (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (t : B)
    (Q : Ideal (MvPolynomial (Fin n) B)) [hQp : Q.IsPrime]
    (hQ_comap : Q.comap MvPolynomial.C = maximalIdeal B)
    (hQ_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q) :
    let g := Finset.univ.gcd e
    ∃ (Q' : Ideal (MvPolynomial (Fin n) B)) (_ : Q'.IsPrime),
      Q'.comap MvPolynomial.C = maximalIdeal B ∧
      (∀ i : Fin n, MvPolynomial.X i ∉ Q') ∧
      ∃ eqv : Localization.AtPrime Q ≃+* Localization.AtPrime Q',
        eqv (algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q)
            ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t)) =
          algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q')
            (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t) := by
  intro g
  obtain ⟨φ, hφ⟩ := exists_addEquiv_single_gcd hn e he
  set L := AddMonoidAlgebra B (Fin n → ℤ)
  set ι : MvPolynomial (Fin n) B →ₐ[B] L := laurentEmbed B n
  let _ : Algebra (MvPolynomial (Fin n) B) L := ι.toRingHom.toAlgebra
  set prodX : MvPolynomial (Fin n) B := ∏ i : Fin n, MvPolynomial.X i
  set M : Submonoid (MvPolynomial (Fin n) B) := Submonoid.powers prodX
  have hloc : IsLocalization M L := isLocalization_laurent B n
  have hprodX_not : prodX ∉ Q := by
    intro hmem
    obtain ⟨i, _, hi⟩ := hQp.prod_mem_iff.mp hmem
    exact hQ_X i hi
  have hdisj : Disjoint (M : Set (MvPolynomial (Fin n) B)) (Q : Set (MvPolynomial (Fin n) B)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨N, rfl⟩ hmem
    exact hprodX_not (hQp.mem_of_pow_mem N hmem)
  set QL : Ideal L := Q.map ι.toRingHom
  have hQL_prime : QL.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L Q hQp hdisj
  let Φ : L ≃ₐ[B] L := AddMonoidAlgebra.domCongr B B φ
  set QL' : Ideal L := QL.map Φ.toRingEquiv.toRingHom
  have hQL'_prime : QL'.IsPrime := Ideal.map_isPrime_of_equiv Φ.toRingEquiv
  set Q' : Ideal (MvPolynomial (Fin n) B) := QL'.comap ι.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.IsPrime.comap _
  have hQ'_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q' := by
    intro i hi
    have hu : IsUnit (ι (MvPolynomial.X i)) := by
      have hX : ι (MvPolynomial.X i) =
          AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) (1 : B) := by
        simpa [ι, pow_one] using laurentEmbed_X_pow (B := B) i 1
      rw [hX]
      refine isUnit_iff_exists_inv.mpr
        ⟨AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (-1 : ℤ)) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
      simp; rfl
    exact hQL'_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)
  have hιC : ∀ b : B, ι (MvPolynomial.C b) = algebraMap B L b := fun b => ι.commutes b
  have hQ'_comap : Q'.comap MvPolynomial.C = maximalIdeal B := by
    ext b
    simp only [Q', QL', QL, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hΦC : Φ (ι (MvPolynomial.C b)) = ι (MvPolynomial.C b) := by
      rw [hιC, AlgEquiv.commutes]
    rw [← hΦC, Ideal.mem_map_iff_of_surjective Φ.toRingEquiv.toRingHom Φ.surjective]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hx_eq : x = ι (MvPolynomial.C b) := Φ.injective hxe
      rw [hx_eq] at hx
      have hunder : QL.comap ι.toRingHom = Q :=
        IsLocalization.under_map_of_isPrime_disjoint M L hQp hdisj
      have hbQ : MvPolynomial.C b ∈ Q := by rw [← hunder]; exact hx
      rw [← hQ_comap]; exact hbQ
    · intro hb
      refine ⟨ι (MvPolynomial.C b), ?_, rfl⟩
      apply Ideal.mem_map_of_mem
      rw [← hQ_comap] at hb
      exact hb
  have hlocQ : IsLocalization.AtPrime (Localization.AtPrime QL) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime QL) QL
    exact (IsLocalization.under_map_of_isPrime_disjoint M L hQp hdisj).symm
  have hlocQ' : IsLocalization.AtPrime (Localization.AtPrime QL') Q' :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime QL') QL'
  let e1 : Localization.AtPrime Q ≃ₐ[MvPolynomial (Fin n) B] Localization.AtPrime QL :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime QL)
  have hQL_eq : QL = QL'.comap Φ.toRingEquiv.toRingHom := by
    ext x
    simp only [QL', Ideal.mem_comap]
    rw [Ideal.mem_map_iff_of_surjective Φ.toRingEquiv.toRingHom Φ.surjective]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Φ.injective hyx ▸ hy⟩
  have hmap_pc : Submonoid.map Φ.toRingEquiv.toMonoidHom QL.primeCompl = QL'.primeCompl :=
    map_primeCompl_of_eq_comap Φ.toRingEquiv hQL_eq
  let e2 : Localization.AtPrime QL ≃+* Localization.AtPrime QL' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime QL) (Localization.AtPrime QL')
      Φ.toRingEquiv hmap_pc
  let e3 : Localization.AtPrime QL' ≃ₐ[MvPolynomial (Fin n) B] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q'.primeCompl (Localization.AtPrime QL') (Localization.AtPrime Q')
  let eqv : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    (e1.toRingEquiv.trans e2).trans e3.toRingEquiv
  have hΦ_f : Φ (ι ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t)) =
      ι (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t) := by
    rw [map_sub, map_sub, map_sub, laurentEmbed_prod_X_pow, laurentEmbed_X_pow]
    have h1 : Φ (AddMonoidAlgebra.single (fun i => (e i : ℤ)) (1 : B)) =
        AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) ⟨0, hn⟩ (g : ℤ)) (1 : B) := by
      dsimp only [Φ]
      rw [AddMonoidAlgebra.domCongr_single, hφ]
    have h2 : Φ (ι (MvPolynomial.C t)) = ι (MvPolynomial.C t) := by
      rw [hιC, AlgEquiv.commutes]
    rw [h1, h2]
  refine ⟨Q', hQ'_prime, hQ'_comap, hQ'_X, eqv, ?_⟩
  change e3 (e2 (e1 (algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q) _))) = _
  rw [e1.commutes]
  change e3 (e2 (algebraMap L (Localization.AtPrime QL) (ι _))) = _
  dsimp only [e2]
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  change e3 (algebraMap L (Localization.AtPrime QL') (Φ (ι _))) = _
  rw [hΦ_f]
  exact e3.commutes _

private lemma exists_laurent_transfer_bwd {B : Type*} [CommRing B] [IsLocalRing B]
    {n : ℕ} (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (t : B)
    (Q' : Ideal (MvPolynomial (Fin n) B)) [hQ'p : Q'.IsPrime]
    (hQ'_comap : Q'.comap MvPolynomial.C = maximalIdeal B)
    (hQ'_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q') :
    let g := Finset.univ.gcd e
    ∃ (Q : Ideal (MvPolynomial (Fin n) B)) (_ : Q.IsPrime),
      Q.comap MvPolynomial.C = maximalIdeal B ∧
      (∀ i : Fin n, MvPolynomial.X i ∉ Q) ∧
      ∃ eqv : Localization.AtPrime Q ≃+* Localization.AtPrime Q',
        eqv (algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q)
            ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t)) =
          algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q')
            (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t) := by
  intro g
  obtain ⟨φ, hφ⟩ := exists_addEquiv_single_gcd hn e he
  set L := AddMonoidAlgebra B (Fin n → ℤ)
  set ι : MvPolynomial (Fin n) B →ₐ[B] L := laurentEmbed B n
  let _ : Algebra (MvPolynomial (Fin n) B) L := ι.toRingHom.toAlgebra
  set prodX : MvPolynomial (Fin n) B := ∏ i : Fin n, MvPolynomial.X i
  set M : Submonoid (MvPolynomial (Fin n) B) := Submonoid.powers prodX
  have hloc : IsLocalization M L := isLocalization_laurent B n
  have hprodX_not : prodX ∉ Q' := by
    intro hmem
    obtain ⟨i, _, hi⟩ := hQ'p.prod_mem_iff.mp hmem
    exact hQ'_X i hi
  have hdisj' : Disjoint (M : Set (MvPolynomial (Fin n) B))
      (Q' : Set (MvPolynomial (Fin n) B)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨N, rfl⟩ hmem
    exact hprodX_not (hQ'p.mem_of_pow_mem N hmem)
  set QL' : Ideal L := Q'.map ι.toRingHom
  have hQL'_prime : QL'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L Q' hQ'p hdisj'
  let Φ : L ≃ₐ[B] L := AddMonoidAlgebra.domCongr B B φ
  set QL : Ideal L := QL'.map Φ.symm.toRingEquiv.toRingHom
  have hQL_prime : QL.IsPrime := Ideal.map_isPrime_of_equiv Φ.symm.toRingEquiv
  set Q : Ideal (MvPolynomial (Fin n) B) := QL.comap ι.toRingHom
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hQ_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q := by
    intro i hi
    have hu : IsUnit (ι (MvPolynomial.X i)) := by
      have hX : ι (MvPolynomial.X i) =
          AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) (1 : B) := by
        simpa [ι, pow_one] using laurentEmbed_X_pow (B := B) i 1
      rw [hX]
      refine isUnit_iff_exists_inv.mpr
        ⟨AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (-1 : ℤ)) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
      simp; rfl
    exact hQL_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)
  have hιC : ∀ b : B, ι (MvPolynomial.C b) = algebraMap B L b := fun b => ι.commutes b
  have hQ_comap : Q.comap MvPolynomial.C = maximalIdeal B := by
    ext b
    simp only [Q, QL, QL', Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hΦC : Φ.symm (ι (MvPolynomial.C b)) = ι (MvPolynomial.C b) := by
      rw [hιC, AlgEquiv.commutes]
    rw [← hΦC, Ideal.mem_map_iff_of_surjective Φ.symm.toRingEquiv.toRingHom Φ.symm.surjective]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hx_eq : x = ι (MvPolynomial.C b) := Φ.symm.injective hxe
      rw [hx_eq] at hx
      have hunder : QL'.comap ι.toRingHom = Q' :=
        IsLocalization.under_map_of_isPrime_disjoint M L hQ'p hdisj'
      have hbQ' : MvPolynomial.C b ∈ Q' := by rw [← hunder]; exact hx
      rw [← hQ'_comap]; exact hbQ'
    · intro hb
      refine ⟨ι (MvPolynomial.C b), ?_, rfl⟩
      apply Ideal.mem_map_of_mem
      rw [← hQ'_comap] at hb
      exact hb
  have hlocQ : IsLocalization.AtPrime (Localization.AtPrime QL) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime QL) QL
  have hlocQ' : IsLocalization.AtPrime (Localization.AtPrime QL') Q' := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime QL') QL'
    exact (IsLocalization.under_map_of_isPrime_disjoint M L hQ'p hdisj').symm
  let e1 : Localization.AtPrime Q ≃ₐ[MvPolynomial (Fin n) B] Localization.AtPrime QL :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime QL)
  have hQL_eq : QL = QL'.comap Φ.toRingEquiv.toRingHom := by
    ext x
    simp only [QL, Ideal.mem_comap]
    rw [Ideal.mem_map_iff_of_surjective Φ.symm.toRingEquiv.toRingHom Φ.symm.surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
      have : Φ x = y := by rw [← hyx]; exact Φ.apply_symm_apply y
      exact this ▸ hy,
      fun hx => ⟨Φ x, hx, Φ.symm_apply_apply x⟩⟩
  have hmap_pc : Submonoid.map Φ.toRingEquiv.toMonoidHom QL.primeCompl = QL'.primeCompl :=
    map_primeCompl_of_eq_comap Φ.toRingEquiv hQL_eq
  let e2 : Localization.AtPrime QL ≃+* Localization.AtPrime QL' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime QL) (Localization.AtPrime QL')
      Φ.toRingEquiv hmap_pc
  let e3 : Localization.AtPrime QL' ≃ₐ[MvPolynomial (Fin n) B] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q'.primeCompl (Localization.AtPrime QL') (Localization.AtPrime Q')
  let eqv : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    (e1.toRingEquiv.trans e2).trans e3.toRingEquiv
  have hΦ_f : Φ (ι ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t)) =
      ι (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t) := by
    rw [map_sub, map_sub, map_sub, laurentEmbed_prod_X_pow, laurentEmbed_X_pow]
    have h1 : Φ (AddMonoidAlgebra.single (fun i => (e i : ℤ)) (1 : B)) =
        AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) ⟨0, hn⟩ (g : ℤ)) (1 : B) := by
      dsimp only [Φ]
      rw [AddMonoidAlgebra.domCongr_single, hφ]
    have h2 : Φ (ι (MvPolynomial.C t)) = ι (MvPolynomial.C t) := by
      rw [hιC, AlgEquiv.commutes]
    rw [h1, h2]
  refine ⟨Q, hQ_prime, hQ_comap, hQ_X, eqv, ?_⟩
  change e3 (e2 (e1 (algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q) _))) = _
  rw [e1.commutes]
  change e3 (e2 (algebraMap L (Localization.AtPrime QL) (ι _))) = _
  dsimp only [e2]
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  change e3 (algebraMap L (Localization.AtPrime QL') (Φ (ι _))) = _
  rw [hΦ_f]
  exact e3.commutes _

private lemma exists_mvPolySplitFirstEquiv (B : Type*) [CommRing B] (m : ℕ) :
    ∃ e : MvPolynomial (Fin (m + 1)) B ≃ₐ[B] MvPolynomial (Fin m) (Polynomial B),
      e (MvPolynomial.X (0 : Fin (m + 1))) = MvPolynomial.C Polynomial.X ∧
      ∀ b : B, e (MvPolynomial.C b) = MvPolynomial.C (Polynomial.C b) := by
  let toF : MvPolynomial (Fin (m + 1)) B →ₐ[B] MvPolynomial (Fin m) (Polynomial B) :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.C Polynomial.X) MvPolynomial.X)
  let invR : MvPolynomial (Fin m) (Polynomial B) →+* MvPolynomial (Fin (m + 1)) B :=
    MvPolynomial.eval₂Hom
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1)))).toRingHom
      (fun i : Fin m => MvPolynomial.X i.succ)
  let invF : MvPolynomial (Fin m) (Polynomial B) →ₐ[B] MvPolynomial (Fin (m + 1)) B :=
    { __ := invR
      commutes' := fun b => by
        change invR (MvPolynomial.C (Polynomial.C b)) = MvPolynomial.C b
        simp [invR] }
  let e : MvPolynomial (Fin (m + 1)) B ≃ₐ[B] MvPolynomial (Fin m) (Polynomial B) :=
    AlgEquiv.ofAlgHom toF invF
      (by
        apply AlgHom.ext
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          induction c using Polynomial.induction_on' with
          | add c₁ c₂ ih₁ ih₂ =>
            simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at ih₁ ih₂ ⊢
            rw [ih₁, ih₂]
          | monomial k b =>
            change toF (invR (MvPolynomial.C (Polynomial.monomial k b))) =
              MvPolynomial.C (Polynomial.monomial k b)
            dsimp only [invR]
            rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.aeval_monomial, map_mul, map_pow]
            have hC : toF (algebraMap B (MvPolynomial (Fin (m + 1)) B) b) =
                MvPolynomial.C (Polynomial.C b) := by
              rw [AlgHom.commutes]; rfl
            have hX : toF (MvPolynomial.X (0 : Fin (m + 1))) = MvPolynomial.C Polynomial.X := by
              simp [toF]
            rw [hC, hX, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂]
        | mul_X p i ih =>
          simp only [map_mul, AlgHom.comp_apply, AlgHom.id_apply] at ih ⊢
          rw [ih]
          congr 1
          change toF (invR (MvPolynomial.X i)) = MvPolynomial.X i
          simp [invR, toF])
      (by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.cases ?_ ?_ i
        · change invR (toF (MvPolynomial.X 0)) = MvPolynomial.X 0
          simp [toF, invR]
        · intro j
          change invR (toF (MvPolynomial.X j.succ)) = MvPolynomial.X j.succ
          simp [toF, invR])
  refine ⟨e, ?_, fun b => ?_⟩
  · change toF (MvPolynomial.X (0 : Fin (m + 1))) = MvPolynomial.C Polynomial.X
    simp [toF]
  · change e (algebraMap B (MvPolynomial (Fin (m + 1)) B) b) = _
    rw [AlgEquiv.commutes]
    rfl

private lemma derivative_mem_of_mem_sq {R : Type*} [CommRing R] {J : Ideal (Polynomial R)}
    {p : Polynomial R} (hp : p ∈ J ^ 2) : Polynomial.derivative p ∈ J := by
  rw [sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [Polynomial.derivative_mul]
    exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_right _ ha)
  · intro x y hx hy
    rw [map_add]
    exact J.add_mem hx hy

private lemma pderiv_mem_of_mem_sq {R σ : Type*} [CommRing R] (i : σ)
    {J : Ideal (MvPolynomial σ R)} {p : MvPolynomial σ R} (hp : p ∈ J ^ 2) :
    MvPolynomial.pderiv i p ∈ J := by
  rw [sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_right _ hb)
  · intro x y hx hy
    rw [map_add]
    exact J.add_mem hx hy

private lemma binomial_pow_sub_mem_sq {B : Type*} [CommRing B] {Q : Ideal (Polynomial B)}
    {q : ℕ} (hq : q.Prime) (hqQ : Polynomial.C (q : B) ∈ Q)
    {h₀ : Polynomial B} (hh₀ : h₀ ∈ Q) (a t : B) :
    (h₀ + Polynomial.C a) ^ q - Polynomial.C t - Polynomial.C (a ^ q - t) ∈ Q ^ 2 := by
  have hexp : (h₀ + Polynomial.C a) ^ q =
      ∑ j ∈ Finset.range (q + 1), h₀ ^ j * (Polynomial.C a) ^ (q - j) * ↑(q.choose j) :=
    add_pow h₀ (Polynomial.C a) q
  have hq_sub : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one] at hexp
  have hsplit : ∑ j ∈ Finset.range q, h₀ ^ j * (Polynomial.C a) ^ (q - j) * ↑(q.choose j) =
      (Polynomial.C a) ^ q +
        ∑ j ∈ Finset.range (q - 1),
          h₀ ^ (j + 1) * (Polynomial.C a) ^ (q - (j + 1)) * ↑(q.choose (j + 1)) := by
    conv_lhs => rw [← hq_sub, Finset.sum_range_succ']
    simp [hq_sub, add_comm]
  rw [hsplit] at hexp
  have hsub : (h₀ + Polynomial.C a) ^ q - Polynomial.C t - Polynomial.C (a ^ q - t) =
      h₀ ^ q + ∑ j ∈ Finset.range (q - 1),
        h₀ ^ (j + 1) * (Polynomial.C a) ^ (q - (j + 1)) * ↑(q.choose (j + 1)) := by
    rw [hexp, map_sub, map_pow]
    ring
  rw [hsub]
  refine (Q ^ 2).add_mem ?_ ?_
  · have hq2 : 2 ≤ q := hq.two_le
    have : h₀ ^ q = h₀ ^ 2 * h₀ ^ (q - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hq2]
    rw [this]
    exact (Q ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hh₀ 2)
  · apply (Q ^ 2).sum_mem
    intro j hj
    rw [Finset.mem_range] at hj
    have hdvd : q ∣ q.choose (j + 1) := hq.dvd_choose_self (by omega) (by omega)
    rcases hdvd with ⟨c, hc⟩
    have hcast : (↑(q.choose (j + 1)) : Polynomial B) = Polynomial.C (q : B) * ↑c := by
      rw [hc, Nat.cast_mul, Polynomial.C_eq_natCast]
    have hrew : h₀ ^ (j + 1) * Polynomial.C a ^ (q - (j + 1)) * (Polynomial.C (q : B) * ↑c) =
        (h₀ * Polynomial.C (q : B)) * (h₀ ^ j * Polynomial.C a ^ (q - (j + 1)) * ↑c) := by
      rw [pow_succ']; ring
    rw [hcast, hrew, sq]
    exact (Q * Q).mul_mem_right _ (Ideal.mul_mem_mul hh₀ hqQ)

end LaurentAndUnivariate

section UnivariateCriterion

private lemma univariate_X_pow_sub_C_mem_sq_forward
    {B : Type*} [CommRing B] [IsLocalRing B] {t : B} (ht : t ∉ maximalIdeal B)
    {g : ℕ} (hg : 0 < g) (Q₁ : Ideal (Polynomial B)) [hQ₁p : Q₁.IsPrime]
    (hQ₁_comap : Q₁.comap Polynomial.C = maximalIdeal B)
    (hfQ₁ : Polynomial.X ^ g - Polynomial.C t ∈ Q₁)
    (hmem : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
        (Polynomial.X ^ g - Polynomial.C t) ∈
          (maximalIdeal (Localization.AtPrime Q₁)) ^ 2) :
    ∃ q : ℕ, q.Prime ∧ (q : B) ∈ maximalIdeal B ∧ q ∣ g ∧
      ∃ a : B, t - a ^ q ∈ (maximalIdeal B) ^ 2 := by
  classical
  set mB := maximalIdeal B
  set k := ResidueField B
  have hX_not : Polynomial.X ∉ Q₁ := by
    intro hX
    have hXg : Polynomial.X ^ g ∈ Q₁ := Q₁.pow_mem_of_mem hX g hg
    have hCt : Polynomial.C t ∈ Q₁ := by
      have : Polynomial.C t = Polynomial.X ^ g - (Polynomial.X ^ g - Polynomial.C t) := by ring
      rw [this]; exact Q₁.sub_mem hXg hfQ₁
    exact ht (hQ₁_comap ▸ hCt)
  -- Unpack `∃ s ∉ Q₁, s * (X^g - C t) ∈ Q₁ ^ 2`
  have hmap : (maximalIdeal (Localization.AtPrime Q₁)) ^ 2 =
      (Q₁ ^ 2).map (algebraMap (Polynomial B) (Localization.AtPrime Q₁)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
  rw [hmap, IsLocalization.mem_map_algebraMap_iff Q₁.primeCompl] at hmem
  rcases hmem with ⟨⟨⟨w, hw⟩, ⟨s0, hs0⟩⟩, hws⟩
  have hws' : algebraMap (Polynomial B) (Localization.AtPrime Q₁) w =
      algebraMap (Polynomial B) (Localization.AtPrime Q₁)
        ((Polynomial.X ^ g - Polynomial.C t) * s0) := by
    rw [map_mul]; exact hws.symm
  rcases (IsLocalization.eq_iff_exists Q₁.primeCompl (Localization.AtPrime Q₁)).mp hws' with
    ⟨⟨u, hu⟩, hu_eq⟩
  set s : Polynomial B := u * s0
  have hsQ₁ : s ∉ Q₁ := hQ₁p.mul_notMem hu hs0
  have hsf : s * (Polynomial.X ^ g - Polynomial.C t) ∈ Q₁ ^ 2 := by
    have hmul : s * (Polynomial.X ^ g - Polynomial.C t) = u * w := by
      dsimp only [s]
      calc u * s0 * (Polynomial.X ^ g - Polynomial.C t)
          = u * ((Polynomial.X ^ g - Polynomial.C t) * s0) := by ring
        _ = u * w := hu_eq.symm
    rw [hmul]; exact (Q₁ ^ 2).mul_mem_left u hw
  -- Step 1: Derivative forces `(g : B) ∈ mB`, hence `q = ringChar k` is prime and `q ∣ g`.
  have hder_mem : Polynomial.derivative (s * (Polynomial.X ^ g - Polynomial.C t)) ∈ Q₁ :=
    derivative_mem_of_mem_sq hsf
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero] at hder_mem
  have hsgX : s * (Polynomial.C (g : B) * Polynomial.X ^ (g - 1)) ∈ Q₁ := by
    have h1 := Q₁.sub_mem hder_mem (Q₁.mul_mem_left s.derivative hfQ₁)
    have heq : s.derivative * (Polynomial.X ^ g - Polynomial.C t) +
        s * (Polynomial.C (g : B) * Polynomial.X ^ (g - 1)) -
        s.derivative * (Polynomial.X ^ g - Polynomial.C t) =
        s * (Polynomial.C (g : B) * Polynomial.X ^ (g - 1)) := by ring
    rwa [heq] at h1
  have hg_mem_mB : (g : B) ∈ mB := by
    rcases hQ₁p.mem_or_mem hsgX with hs_in | h2
    · exact absurd hs_in hsQ₁
    · rcases hQ₁p.mem_or_mem h2 with hCg | hXp
      · exact hQ₁_comap ▸ hCg
      · exact absurd (hQ₁p.mem_of_pow_mem (g - 1) hXp) hX_not
  set q : ℕ := ringChar k
  have : CharP k q := ringChar.charP k
  have hgk0 : (g : k) = 0 := by
    have : residue B (g : B) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg_mem_mB
    simpa using this
  have hq_dvd_g : q ∣ g := (CharP.cast_eq_zero_iff k q g).mp hgk0
  have hq_ne_zero : q ≠ 0 := by
    intro hq0
    rw [hq0, zero_dvd_iff] at hq_dvd_g
    omega
  have hq_prime : q.Prime := (CharP.char_is_prime_or_zero k q).resolve_right hq_ne_zero
  have hq_mem_mB : (q : B) ∈ mB := by
    have h0 : residue B (q : B) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero k q
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  -- Step 2: `residue B t` MUST be a `q`-th power in `k` (else contradicts Capelli!).
  have htk_ne : residue B t ≠ 0 := fun h0 => ht (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hex_c : ∃ c : k, c ^ q = residue B t := by
    by_contra hno
    push Not at hno
    set π : Polynomial B →+* Polynomial k := Polynomial.mapRingHom (residue B)
    have hQ₁_ne : Q₁ ≠ mB.map Polynomial.C := by
      intro hEq
      have hcoeff : (Polynomial.X ^ g - Polynomial.C t : Polynomial B).coeff g ∈ mB :=
        mem_map_C_iff_coeff.mp (hEq ▸ hfQ₁) g
      have hc1 : (Polynomial.X ^ g - Polynomial.C t : Polynomial B).coeff g = 1 := by
        simp [Polynomial.coeff_C, hg.ne']
      rw [hc1] at hcoeff
      exact (maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ hcoeff isUnit_one)
    have hmax : (Q₁.comap Polynomial.C).IsMaximal := hQ₁_comap ▸ maximalIdeal.isMaximal B
    obtain ⟨h, hh_monic, hh_eq⟩ :=
      Polynomial.exists_monic_span_sup_map_eq B Q₁ hmax (hQ₁_comap ▸ hQ₁_ne)
    rw [hQ₁_comap] at hh_eq
    -- `π h` is irreducible in `k[X]` (since `Q₁.map π = span {π h}` is a nonzero prime ideal!)
    have hπ_Q₁ : Q₁.map π = Ideal.span {π h} := by
      rw [hh_eq, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hbot : (mB.map Polynomial.C).map π = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker]
        have hker : RingHom.ker π = mB.map Polynomial.C := by
          change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk mB)) = mB.map Polynomial.C
          rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
        rw [hker]
      rw [hbot, bot_sup_eq]
    have hπQ₁_prime : (Ideal.span {π h} : Ideal (Polynomial k)).IsPrime := by
      rw [← hπ_Q₁]
      have hker : RingHom.ker π ≤ Q₁ := by
        have hk : RingHom.ker π = mB.map Polynomial.C := by
          change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk mB)) = mB.map Polynomial.C
          rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
        rw [hk, hh_eq]; exact le_sup_left
      exact Ideal.map_isPrime_of_surjective (Polynomial.map_surjective _ residue_surjective) hker
    have hπh_ne : π h ≠ 0 := (hh_monic.map (residue B)).ne_zero
    have hπh_prime : Prime (π h) :=
      (Ideal.span_singleton_prime hπh_ne).mp hπQ₁_prime
    have hπh_irr : Irreducible (π h) := hπh_prime.irreducible
    -- Reducing `s * (X^g - C t) ∈ Q₁ ^ 2` mod `mB` gives `(π h)^2 ∣ π s * (X^g - C (residue B t))`
    have hmem_sq : π (s * (Polynomial.X ^ g - Polynomial.C t)) ∈
        (Ideal.span {π h} : Ideal (Polynomial k)) ^ 2 := by
      rw [← hπ_Q₁, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π hsf
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul] at hmem_sq
    have hπs_not : ¬ π h ∣ π s := by
      intro hd
      apply hsQ₁
      have hmem_map : π s ∈ Q₁.map π := by
        rw [hπ_Q₁, Ideal.mem_span_singleton]; exact hd
      have hcom : (Q₁.map π).comap π = Q₁ := by
        rw [Ideal.comap_map_of_surjective π (Polynomial.map_surjective _ residue_surjective)]
        change Q₁ ⊔ RingHom.ker π = Q₁
        have hk : RingHom.ker π = mB.map Polynomial.C := by
          change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk mB)) = mB.map Polynomial.C
          rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
        rw [hk, hh_eq, sup_eq_left.mpr le_sup_left]
      rw [← hcom]; exact hmem_map
    have hcop : IsCoprime (π h ^ 2) (π s) :=
      ((hπh_irr.coprime_iff_not_dvd).mpr hπs_not).pow_left
    have hdvd_F : π h ^ 2 ∣ Polynomial.X ^ g - Polynomial.C (residue B t) := by
      have h1 : π (Polynomial.X ^ g - Polynomial.C t) =
          Polynomial.X ^ g - Polynomial.C (residue B t) := by
        simp [π]
      rw [← h1]
      exact hcop.dvd_of_dvd_mul_left hmem_sq
    exact not_irreducible_sq_dvd_X_pow_sub_C hq_prime hg htk_ne hno hπh_irr hdvd_F
  -- Step 3: Lift `c` to `a : B`, expand `X^g - C t = (h₀ + C a)^q - C t`, apply Lemma 3!
  rcases hex_c with ⟨c, hc⟩
  obtain ⟨a, ha⟩ := residue_surjective c
  set h₀ : Polynomial B := Polynomial.X ^ (g / q) - Polynomial.C a
  have hgq : g / q * q = g := Nat.div_mul_cancel hq_dvd_g
  have hh₀_add : (h₀ + Polynomial.C a) ^ q = Polynomial.X ^ g := by
    simp only [h₀, sub_add_cancel, ← pow_mul, hgq]
  have haq_mem : a ^ q - t ∈ mB := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change residue B (a ^ q - t) = 0
    rw [map_sub, map_pow, ha, hc, sub_self]
  have hqC : Polynomial.C (q : B) ∈ Q₁ := (SetLike.ext_iff.mp hQ₁_comap (q : B)).mpr hq_mem_mB
  have hh₀_mem : h₀ ∈ Q₁ := by
    set π : Polynomial B →+* Polynomial k := Polynomial.mapRingHom (residue B)
    have : Fact (Nat.Prime q) := ⟨hq_prime⟩
    have hπ_eq : π (h₀ ^ q - (Polynomial.X ^ g - Polynomial.C t)) = 0 := by
      rw [map_sub, map_pow]
      have h1 : π h₀ = Polynomial.X ^ (g / q) - Polynomial.C (residue B a) := by simp [π, h₀]
      have h2 : π (Polynomial.X ^ g - Polynomial.C t) =
          Polynomial.X ^ g - Polynomial.C (residue B t) := by simp [π]
      rw [h1, h2, sub_pow_char (R := Polynomial k), ← pow_mul, hgq, ← map_pow, ha, hc, sub_self]
    have hdiff_mB : h₀ ^ q - (Polynomial.X ^ g - Polynomial.C t) ∈ mB.map Polynomial.C := by
      have hk : RingHom.ker π = mB.map Polynomial.C := by
        change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk mB)) = mB.map Polynomial.C
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      rw [← hk, RingHom.mem_ker]; exact hπ_eq
    have hdiff_Q₁ : h₀ ^ q - (Polynomial.X ^ g - Polynomial.C t) ∈ Q₁ := by
      have hle : mB.map Polynomial.C ≤ Q₁ := hQ₁_comap ▸ Ideal.map_comap_le
      exact hle hdiff_mB
    have hh₀q : h₀ ^ q ∈ Q₁ := by
      have := Q₁.add_mem hdiff_Q₁ hfQ₁
      simpa using this
    exact hQ₁p.mem_of_pow_mem q hh₀q
  have hbin : (Polynomial.X ^ g - Polynomial.C t) - Polynomial.C (a ^ q - t) ∈ Q₁ ^ 2 := by
    rw [← hh₀_add]
    exact binomial_pow_sub_mem_sq hq_prime hqC hh₀_mem a t
  have hCaq_mem : algebraMap B (Localization.AtPrime Q₁) (a ^ q - t) ∈
      (maximalIdeal (Localization.AtPrime Q₁)) ^ 2 := by
    have hbin_loc : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
        ((Polynomial.X ^ g - Polynomial.C t) - Polynomial.C (a ^ q - t)) ∈
          (maximalIdeal (Localization.AtPrime Q₁)) ^ 2 := by
      rw [hmap]; exact Ideal.mem_map_of_mem _ hbin
    have hf_loc : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
        (Polynomial.X ^ g - Polynomial.C t) ∈ (maximalIdeal (Localization.AtPrime Q₁)) ^ 2 := by
      rw [hmap]
      have hsf_loc : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
          (s * (Polynomial.X ^ g - Polynomial.C t)) ∈
          (Q₁ ^ 2).map (algebraMap (Polynomial B) (Localization.AtPrime Q₁)) :=
        Ideal.mem_map_of_mem _ hsf
      rw [map_mul] at hsf_loc
      have hs_pc : s ∈ Q₁.primeCompl := hsQ₁
      rcases IsLocalization.map_units (Localization.AtPrime Q₁) ⟨s, hs_pc⟩ with ⟨us, hus⟩
      have hfac : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
          (Polynomial.X ^ g - Polynomial.C t) =
          (us.inv : Localization.AtPrime Q₁) *
            (algebraMap (Polynomial B) (Localization.AtPrime Q₁) s *
              algebraMap (Polynomial B) (Localization.AtPrime Q₁)
                (Polynomial.X ^ g - Polynomial.C t)) := by
        rw [← hus, ← mul_assoc, Units.inv_val, one_mul]
      rw [hfac]
      exact ((Q₁ ^ 2).map _).mul_mem_left _ hsf_loc
    have hsub := ((maximalIdeal (Localization.AtPrime Q₁)) ^ 2).sub_mem hf_loc hbin_loc
    have hsub_eq : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
        (Polynomial.X ^ g - Polynomial.C t) -
        algebraMap (Polynomial B) (Localization.AtPrime Q₁)
          (Polynomial.X ^ g - Polynomial.C t - Polynomial.C (a ^ q - t)) =
        algebraMap B (Localization.AtPrime Q₁) (a ^ q - t) := by
      rw [← map_sub, sub_sub_cancel]
      rfl
    rwa [hsub_eq] at hsub
  have haq_sq : a ^ q - t ∈ mB ^ 2 :=
    mem_maximalIdeal_sq_of_polynomial_map_mem_sq Q₁ hQ₁_comap haq_mem hCaq_mem
  refine ⟨q, hq_prime, hq_mem_mB, hq_dvd_g, a, ?_⟩
  have : t - a ^ q = -(a ^ q - t) := by ring
  rw [this]
  exact (mB ^ 2).neg_mem haq_sq

private lemma exists_prime_univariate_X_pow_sub_C_mem_sq
    {B : Type*} [CommRing B] [IsLocalRing B] {t : B} (ht : t ∉ maximalIdeal B)
    {g : ℕ} (hg : 0 < g) {q : ℕ} (hq : q.Prime) (hqB : (q : B) ∈ maximalIdeal B)
    (hqg : q ∣ g) {a : B} (ha : t - a ^ q ∈ (maximalIdeal B) ^ 2) :
    ∃ (Q₁ : Ideal (Polynomial B)) (_ : Q₁.IsPrime),
      Q₁.comap Polynomial.C = maximalIdeal B ∧
      Polynomial.X ∉ Q₁ ∧
      Polynomial.X ^ g - Polynomial.C t ∈ Q₁ ^ 2 := by
  set mB := maximalIdeal B
  set k := ResidueField B
  set π : Polynomial B →+* Polynomial k := Polynomial.mapRingHom (residue B)
  have ha_ne : residue B a ≠ 0 := by
    intro h0
    have hta : t - a ^ q ∈ mB := Ideal.pow_le_self (by omega) ha
    have ham : a ∈ mB := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have haqm : a ^ q ∈ mB := mB.pow_mem_of_mem ham q hq.pos
    have htm : t ∈ mB := by
      have := mB.add_mem hta haqm; simpa using this
    exact ht htm
  have hgq_pos : 0 < g / q := Nat.div_pos (Nat.le_of_dvd hg hqg) hq.pos
  set p₀ : Polynomial k := Polynomial.X ^ (g / q) - Polynomial.C (residue B a)
  have hp₀_deg : p₀.natDegree = g / q := by
    dsimp only [p₀]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (g / q)
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hgq_pos
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp₀_deg; omega
  have hp₀_not_unit : ¬ IsUnit p₀ := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨hb, hb_irr, hb_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp₀_not_unit hp₀_ne
  have hb_prime : Prime hb := UniqueFactorizationMonoid.irreducible_iff_prime.mp hb_irr
  have hspan_prime : (Ideal.span ({hb} : Set (Polynomial k))).IsPrime :=
    (Ideal.span_singleton_prime hb_irr.ne_zero).mpr hb_prime
  set Q₁ : Ideal (Polynomial B) := (Ideal.span {hb}).comap π
  have hQ₁_prime : Q₁.IsPrime := Ideal.IsPrime.comap π
  have hQ₁_comap : Q₁.comap Polynomial.C = mB := by
    ext b
    simp only [Q₁, Ideal.mem_comap, Ideal.mem_span_singleton]
    have hπC : π (Polynomial.C b) = Polynomial.C (residue B b) := by simp [π]
    rw [hπC]
    constructor
    · intro hd
      by_contra hbm
      have hrb : residue B b ≠ 0 := fun h0 => hbm (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hu : IsUnit (Polynomial.C (residue B b)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hrb)
      exact hb_irr.not_isUnit (isUnit_of_dvd_unit hd hu)
    · intro hbm
      have hrb : residue B b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbm
      rw [hrb, map_zero]; exact dvd_zero hb
  have hX_not : Polynomial.X ∉ Q₁ := by
    intro hX
    have hdX : hb ∣ Polynomial.X := by
      simpa [Q₁, π, Ideal.mem_span_singleton] using hX
    have hX_irr : Irreducible (Polynomial.X : Polynomial k) := Polynomial.irreducible_X
    rcases (hX_irr.dvd_iff.mp hdX) with hu | hassoc
    · exact hb_irr.not_isUnit hu
    · have hX_dvd_p₀ : Polynomial.X ∣ p₀ := dvd_trans hassoc.dvd hb_dvd
      have h0 : p₀.eval 0 = 0 := by
        rcases hX_dvd_p₀ with ⟨w, hw⟩
        simp [hw]
      simp [p₀, zero_pow hgq_pos.ne'] at h0
      exact ha_ne h0
  set h₀ : Polynomial B := Polynomial.X ^ (g / q) - Polynomial.C a
  have hh₀_mem : h₀ ∈ Q₁ := by
    show π h₀ ∈ Ideal.span {hb}
    have hπh₀ : π h₀ = p₀ := by simp [π, h₀, p₀]
    rw [hπh₀, Ideal.mem_span_singleton]
    exact hb_dvd
  have hgq : g / q * q = g := Nat.div_mul_cancel hqg
  have hh₀_add : (h₀ + Polynomial.C a) ^ q = Polynomial.X ^ g := by
    simp only [h₀, sub_add_cancel, ← pow_mul, hgq]
  have hqC : Polynomial.C (q : B) ∈ Q₁ := (SetLike.ext_iff.mp hQ₁_comap (q : B)).mpr hqB
  have hbin : (Polynomial.X ^ g - Polynomial.C t) - Polynomial.C (a ^ q - t) ∈ Q₁ ^ 2 := by
    rw [← hh₀_add]
    exact binomial_pow_sub_mem_sq hq hqC hh₀_mem a t
  have hCaq : Polynomial.C (a ^ q - t) ∈ Q₁ ^ 2 := by
    have ha' : a ^ q - t ∈ mB ^ 2 := by
      have : a ^ q - t = -(t - a ^ q) := by ring
      rw [this]; exact (mB ^ 2).neg_mem ha
    have hle1 : mB.map Polynomial.C ≤ Q₁ := hQ₁_comap ▸ Ideal.map_comap_le
    have hle : (mB ^ 2).map Polynomial.C ≤ Q₁ ^ 2 := by
      rw [Ideal.map_pow, sq, sq]; exact Ideal.mul_mono hle1 hle1
    exact hle (Ideal.mem_map_of_mem _ ha')
  have hf_sq : Polynomial.X ^ g - Polynomial.C t ∈ Q₁ ^ 2 := by
    have := (Q₁ ^ 2).add_mem hbin hCaq
    simpa using this
  exact ⟨Q₁, hQ₁_prime, hQ₁_comap, hX_not, hf_sq⟩

private lemma mvPolynomial_X0_pow_sub_C_mem_sq_forward
    {B : Type*} [CommRing B] [IsLocalRing B] {t : B} (ht : t ∉ maximalIdeal B)
    {n : ℕ} (hn : 0 < n) {g : ℕ} (hg : 0 < g)
    (Q' : Ideal (MvPolynomial (Fin n) B)) [hQ'p : Q'.IsPrime]
    (hQ'_comap : Q'.comap MvPolynomial.C = maximalIdeal B)
    (hfQ' : MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t ∈ Q')
    (hmem : algebraMap (MvPolynomial (Fin n) B) (Localization.AtPrime Q')
        (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t) ∈
          (maximalIdeal (Localization.AtPrime Q')) ^ 2) :
    ∃ q : ℕ, q.Prime ∧ (q : B) ∈ maximalIdeal B ∧ q ∣ g ∧
      ∃ a : B, t - a ^ q ∈ (maximalIdeal B) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨e, he_X0, he_C⟩ := exists_mvPolySplitFirstEquiv B m
  set Qm : Ideal (MvPolynomial (Fin m) (Polynomial B)) := Q'.map e.toRingHom
  have hQm_prime : Qm.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  set Q₁ : Ideal (Polynomial B) := Qm.comap MvPolynomial.C
  have hQ₁_prime : Q₁.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
  have hQ₁_comap : Q₁.comap Polynomial.C = maximalIdeal B := by
    ext b
    simp only [Q₁, Qm, Ideal.mem_comap]
    rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
    constructor
    · rintro ⟨p, hp, hpe⟩
      have hp_eq : p = MvPolynomial.C b := e.injective (hpe.trans (he_C b).symm)
      rw [← hQ'_comap, Ideal.mem_comap, ← hp_eq]; exact hp
    · intro hb
      exact ⟨MvPolynomial.C b, (SetLike.ext_iff.mp hQ'_comap b).mpr hb, he_C b⟩
  have hf_e : e (MvPolynomial.X (0 : Fin (m + 1)) ^ g - MvPolynomial.C t) =
      MvPolynomial.C (Polynomial.X ^ g - Polynomial.C t) := by
    rw [map_sub, map_pow, he_X0, he_C, map_sub, map_pow]
  have hfQ₁ : Polynomial.X ^ g - Polynomial.C t ∈ Q₁ := by
    show MvPolynomial.C (Polynomial.X ^ g - Polynomial.C t) ∈ Qm
    rw [← hf_e]
    exact Ideal.mem_map_of_mem _ hfQ'
  have hQ'_eq : Q' = Qm.comap e.toRingEquiv.toRingHom := by
    ext x
    simp only [Qm, Ideal.mem_comap]
    rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => e.injective hyx ▸ hy⟩
  have hmap_pc : Submonoid.map e.toRingEquiv.toMonoidHom Q'.primeCompl = Qm.primeCompl :=
    map_primeCompl_of_eq_comap e.toRingEquiv hQ'_eq
  let eQ'_Qm : Localization.AtPrime Q' ≃+* Localization.AtPrime Qm :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q') (Localization.AtPrime Qm)
      e.toRingEquiv hmap_pc
  have hmem_Qm : algebraMap (MvPolynomial (Fin m) (Polynomial B)) (Localization.AtPrime Qm)
      (MvPolynomial.C (Polynomial.X ^ g - Polynomial.C t)) ∈
      (maximalIdeal (Localization.AtPrime Qm)) ^ 2 := by
    have hmap_eq : eQ'_Qm (algebraMap (MvPolynomial (Fin (m + 1)) B) (Localization.AtPrime Q')
        (MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t)) =
        algebraMap (MvPolynomial (Fin m) (Polynomial B)) (Localization.AtPrime Qm)
          (MvPolynomial.C (Polynomial.X ^ g - Polynomial.C t)) := by
      dsimp only [eQ'_Qm]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0]
      change algebraMap _ (Localization.AtPrime Qm)
        (e (MvPolynomial.X 0 ^ g - MvPolynomial.C t)) = _
      rw [hf_e]
    rw [← hmap_eq]
    exact map_maximalIdeal_sq_of_atPrime_ringEquiv Q' Qm eQ'_Qm hmem
  have hmem_Q₁ : algebraMap (Polynomial B) (Localization.AtPrime Q₁)
      (Polynomial.X ^ g - Polynomial.C t) ∈ (maximalIdeal (Localization.AtPrime Q₁)) ^ 2 :=
    mem_maximalIdeal_sq_mvPolynomial_over_atPrime m Qm hfQ₁ hmem_Qm
  exact univariate_X_pow_sub_C_mem_sq_forward ht hg Q₁ hQ₁_comap hfQ₁ hmem_Q₁

private lemma exists_prime_mvPolynomial_X0_pow_sub_C_mem_sq
    {B : Type*} [CommRing B] [IsLocalRing B] {t : B} (ht : t ∉ maximalIdeal B)
    {n : ℕ} (hn : 0 < n) {g : ℕ} (hg : 0 < g)
    {q : ℕ} (hq : q.Prime) (hqB : (q : B) ∈ maximalIdeal B) (hqg : q ∣ g)
    {a : B} (ha : t - a ^ q ∈ (maximalIdeal B) ^ 2) :
    ∃ (Q' : Ideal (MvPolynomial (Fin n) B)) (_ : Q'.IsPrime),
      Q'.comap MvPolynomial.C = maximalIdeal B ∧
      (∀ i : Fin n, MvPolynomial.X i ∉ Q') ∧
      MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t ∈ Q' ^ 2 := by
  obtain ⟨Q₁, hQ₁p, hQ₁_comap, hX_not, hfQ₁_sq⟩ :=
    exists_prime_univariate_X_pow_sub_C_mem_sq ht hg hq hqB hqg ha
  let ev₁ : MvPolynomial (Fin n) B →ₐ[B] Polynomial B :=
    MvPolynomial.aeval (fun i : Fin n => if i = ⟨0, hn⟩ then Polynomial.X else 1)
  let inc₀ : Polynomial B →ₐ[B] MvPolynomial (Fin n) B :=
    Polynomial.aeval (MvPolynomial.X ⟨0, hn⟩)
  set Q' : Ideal (MvPolynomial (Fin n) B) := Q₁.comap ev₁.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.IsPrime.comap _
  have hQ'_comap : Q'.comap MvPolynomial.C = maximalIdeal B := by
    ext b
    change ev₁ (MvPolynomial.C b) ∈ Q₁ ↔ b ∈ maximalIdeal B
    have hevC : ev₁ (MvPolynomial.C b) = Polynomial.C b := by simp [ev₁]
    rw [hevC]
    exact SetLike.ext_iff.mp hQ₁_comap b
  have hQ'_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q' := by
    intro i hi
    change ev₁ (MvPolynomial.X i) ∈ Q₁ at hi
    dsimp only [ev₁] at hi
    rw [MvPolynomial.aeval_X] at hi
    split_ifs at hi with h0
    · exact hX_not hi
    · exact hQ₁p.ne_top (Ideal.eq_top_of_isUnit_mem _ hi isUnit_one)
  have hle : Q₁.map inc₀.toRingHom ≤ Q' := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change ev₁ (inc₀ p) ∈ Q₁
    have hcomp : ev₁ (inc₀ p) = p := by
      have : ev₁.comp inc₀ = AlgHom.id B (Polynomial B) := by
        apply Polynomial.algHom_ext
        simp [ev₁, inc₀]
      exact AlgHom.congr_fun this p
    rwa [hcomp]
  have hf_inc : inc₀ (Polynomial.X ^ g - Polynomial.C t) =
      MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t := by
    simp [inc₀]
  have hfQ'_sq : MvPolynomial.X ⟨0, hn⟩ ^ g - MvPolynomial.C t ∈ Q' ^ 2 := by
    rw [← hf_inc]
    have h2 : (Q₁ ^ 2).map inc₀.toRingHom ≤ Q' ^ 2 := by
      rw [Ideal.map_pow, sq, sq]; exact Ideal.mul_mono hle hle
    exact h2 (Ideal.mem_map_of_mem _ hfQ₁_sq)
  exact ⟨Q', hQ'_prime, hQ'_comap, hQ'_X, hfQ'_sq⟩

end UnivariateCriterion

/-! ### Section 7: Special locus, generic locus, and main theorem -/

section MainProof

private lemma genSemistableModel_equiv_of_n1_e1 {A : Type*} [CommRing A] (t : A)
    (e : Fin 1 → ℕ) (he : ∀ i : Fin 1, e i = 1) :
    Nonempty (MvPolynomial (Fin 1) A ⧸
        Ideal.span ({(∏ i : Fin 1, MvPolynomial.X i ^ e i) - MvPolynomial.C t} :
          Set (MvPolynomial (Fin 1) A)) ≃+* A) := by
  have hf_eq : (∏ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) A) ^ e i) -
      MvPolynomial.C t = MvPolynomial.X 0 - MvPolynomial.C t := by
    simp [he 0]
  let ev : MvPolynomial (Fin 1) A →ₐ[A] A := MvPolynomial.aeval (fun _ : Fin 1 => t)
  have hev_surj : Function.Surjective ev := fun a => ⟨MvPolynomial.C a, by simp [ev]⟩
  have hker : RingHom.ker ev.toRingHom =
      Ideal.span ({(∏ i : Fin 1, MvPolynomial.X i ^ e i) - MvPolynomial.C t} :
        Set (MvPolynomial (Fin 1) A)) := by
    rw [hf_eq]
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      -- Use `MvPolynomial.finSuccEquiv` or `Polynomial.dvd_iff_isRoot` via `finOneEquiv`!
      let e1 : MvPolynomial (Fin 1) A ≃ₐ[A] Polynomial A :=
        (MvPolynomial.finSuccEquiv A 0).trans
          (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)))
      have hev_eval : ∀ q : MvPolynomial (Fin 1) A, ev q = (e1 q).eval t := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a =>
          have h1 : e1 (MvPolynomial.C a) = Polynomial.C a := by
            change e1 (algebraMap A _ a) = algebraMap A _ a; exact e1.commutes a
          rw [h1]; simp [ev]
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q i ih =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          have hX : e1 (MvPolynomial.X 0) = Polynomial.X := by
            simp [e1, MvPolynomial.finSuccEquiv_apply]
          simp [map_mul, ih, hX, ev]
      have hroot : (e1 p).eval t = 0 := by rw [← hev_eval p]; exact hp
      rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨w, hw⟩
      have hX_sub : e1 (MvPolynomial.X 0 - MvPolynomial.C t) = Polynomial.X - Polynomial.C t := by
        have hX : e1 (MvPolynomial.X 0) = Polynomial.X := by
          simp [e1, MvPolynomial.finSuccEquiv_apply]
        have hC : e1 (MvPolynomial.C t) = Polynomial.C t := by
          change e1 (algebraMap A _ t) = algebraMap A _ t; exact e1.commutes t
        rw [map_sub, hX, hC]
      rw [Ideal.mem_span_singleton]
      refine ⟨e1.symm w, e1.injective ?_⟩
      rw [map_mul, hX_sub, e1.apply_symm_apply, hw]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show ev (MvPolynomial.X 0 - MvPolynomial.C t) = 0
      simp [ev]
  have eQ := Ideal.quotientKerAlgEquivOfSurjective (f := ev) hev_surj
  exact ⟨(Ideal.quotientEquivAlgOfEq A hker.symm).toRingEquiv.trans eQ.toRingEquiv⟩

private lemma prod_X_pow_mem_sq_of_sum_ge_two {A : Type*} [CommRing A] {n : ℕ}
    (e : Fin n → ℕ) (Q : Ideal (MvPolynomial (Fin n) A))
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, MvPolynomial.X i ∈ Q)
    (hsum : 2 ≤ ∑ i ∈ S, e i) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) ∈ Q ^ 2 := by
  classical
  -- Split `∏ i ∈ univ = (∏ i ∈ S) * (∏ i ∈ univ \ S)`
  have hsplit : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) =
      (∏ i ∈ S, MvPolynomial.X i ^ e i) * (∏ i ∈ Finset.univ \ S, MvPolynomial.X i ^ e i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff)]
    congr 1
    ext i; simp [or_comm]
  rw [hsplit]
  refine (Q ^ 2).mul_mem_right _ ?_
  -- Prove by induction on `S` that `∏ i ∈ S, X i ^ e i ∈ Q ^ (∑ i ∈ S, e i)`
  have hpow : ∀ T : Finset (Fin n), (∀ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) A) ∈ Q) →
      (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) ∈ Q ^ (∑ i ∈ T, e i) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (hT a (Finset.mem_insert_self a T)) (e a))
        (ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)))
  exact Ideal.pow_le_pow_right hsum (hpow S hS)

lemma main_iff {A : Type u} [CommRing A] [IsRegularRing A]
    (t : A) (n : ℕ) (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i : Fin n, 0 < e i) :
    IsRegularRing (MvPolynomial (Fin n) A ⧸
        Ideal.span ({(∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t} :
          Set (MvPolynomial (Fin n) A))) ↔
      (((n = 1 ∧ ∀ i : Fin n, e i = 1) ∨
        ∀ (p : Ideal A) [p.IsPrime], t ∈ p →
          algebraMap A (Localization.AtPrime p) t ∉
            (maximalIdeal (Localization.AtPrime p)) ^ 2) ∧
       (∀ (p : Ideal A) [p.IsPrime], t ∉ p →
        ∀ q : ℕ, q.Prime → (q : A) ∈ p → q ∣ Finset.univ.gcd e →
          ∀ a : Localization.AtPrime p,
            algebraMap A (Localization.AtPrime p) t - a ^ q ∉
              (maximalIdeal (Localization.AtPrime p)) ^ 2)) := by
  classical
  set R := MvPolynomial (Fin n) A
  set f : R := (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t
  set S := R ⧸ Ideal.span ({f} : Set R)
  have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing A
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  -- Equivalence: `IsRegularRing S ↔ ∀ Q [Q.IsPrime], f ∈ Q → algebraMap R R_Q f ∉ m_Q^2`
  have hS_iff : IsRegularRing S ↔
      ∀ (Q : Ideal R) [Q.IsPrime], f ∈ Q →
        algebraMap R (Localization.AtPrime Q) f ∉ (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
    rw [isRegularRing_iff]
    constructor
    · intro hreg Q hQp hfQ hfsq
      obtain ⟨hPp, _, ⟨eLoc⟩⟩ := exists_localizationQuotientEquiv f Q hfQ
      have hregP : IsRegularLocalRing (Localization.AtPrime (Q.map (Ideal.Quotient.mk _))) :=
        hreg _
      have hregQ : IsRegularLocalRing (Localization.AtPrime Q ⧸
          Ideal.span ({algebraMap R (Localization.AtPrime Q) f} : Set (Localization.AtPrime Q))) :=
        IsRegularLocalRing.of_ringEquiv eLoc
      have hf_mQ : algebraMap R (Localization.AtPrime Q) f ∈
          maximalIdeal (Localization.AtPrime Q) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hfQ
      have hdim := ringKrullDim_quotient_f_add_one_le t hn e he Q hfQ
      have : IsRegularLocalRing (Localization.AtPrime Q) :=
        IsRegularRing.isRegularLocalRing_localization Q
      exact not_isRegularLocalRing_quotient_span_singleton_of_mem_sq hf_mQ hfsq hdim hregQ
    · intro hnot P hPp
      set mk := Ideal.Quotient.mk (Ideal.span ({f} : Set R))
      set Q : Ideal R := P.comap mk
      have hQp : Q.IsPrime := Ideal.IsPrime.comap mk
      have hfQ : f ∈ Q := by
        show mk f ∈ P
        have : mk f = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
        rw [this]; exact P.zero_mem
      have hQ_map : Q.map mk = P := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective P
      obtain ⟨_, _, ⟨eLoc⟩⟩ := exists_localizationQuotientEquiv f Q hfQ
      have hfsq : algebraMap R (Localization.AtPrime Q) f ∉
          (maximalIdeal (Localization.AtPrime Q)) ^ 2 := hnot Q hfQ
      have hf_mQ : algebraMap R (Localization.AtPrime Q) f ∈
          maximalIdeal (Localization.AtPrime Q) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hfQ
      have : IsRegularLocalRing (Localization.AtPrime Q) :=
        IsRegularRing.isRegularLocalRing_localization Q
      have hregQ : IsRegularLocalRing (Localization.AtPrime Q ⧸
          Ideal.span ({algebraMap R (Localization.AtPrime Q) f} : Set (Localization.AtPrime Q))) :=
        isRegularLocalRing_quotient_span_singleton_of_not_mem_sq hf_mQ hfsq
      have hreg_map : IsRegularLocalRing (Localization.AtPrime (Q.map mk)) :=
        IsRegularLocalRing.of_ringEquiv eLoc.symm
      exact isRegularLocalRing_atPrime_of_eq hQ_map hreg_map
  constructor
  · -- Forward direction: `IsRegularRing S → Cond1 ∧ Cond2`
    intro hregS
    have hnot := hS_iff.mp hregS
    constructor
    · -- Condition 1
      by_cases hn1 : n = 1 ∧ ∀ i : Fin n, e i = 1
      · exact Or.inl hn1
      · right
        intro p hp htp ht_sq
        -- Construct prime `Q = p.map C ⊔ span (range X)` (kernel of `R → A/p` sending `X_i ↦ 0`)
        let ev0 : R →+* A ⧸ p := MvPolynomial.eval₂Hom (Ideal.Quotient.mk p) (fun _ => 0)
        set Q : Ideal R := RingHom.ker ev0
        have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
        have : (⊥ : Ideal (A ⧸ p)).IsPrime := Ideal.isPrime_bot
        have hQp : Q.IsPrime := Ideal.IsPrime.comap ev0
        have hX_in_Q : ∀ i : Fin n, MvPolynomial.X i ∈ Q := fun i => by
          simp [Q, ev0]
        have hsum_ge2 : 2 ≤ ∑ i : Fin n, e i := by
          by_contra hlt
          have hle1 : ∑ i : Fin n, e i ≤ 1 := by omega
          have hge_n : n ≤ ∑ i : Fin n, e i := by
            calc n = ∑ _i : Fin n, 1 := by simp
              _ ≤ ∑ i : Fin n, e i := Finset.sum_le_sum (fun i _ => he i)
          have hn_eq : n = 1 := by omega
          apply hn1
          refine ⟨hn_eq, fun i => ?_⟩
          have h1 : e i ≤ ∑ j : Fin n, e j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have := he i
          omega
        have hprod_sq : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q ^ 2 :=
          prod_X_pow_mem_sq_of_sum_ge_two e Q Finset.univ (fun i _ => hX_in_Q i) hsum_ge2
        have hQ_comap : Q.comap MvPolynomial.C = p := by
          ext a
          change MvPolynomial.eval₂Hom (Ideal.Quotient.mk p) (fun _ => 0) (MvPolynomial.C a) = 0 ↔
            a ∈ p
          rw [MvPolynomial.eval₂Hom_C, Ideal.Quotient.eq_zero_iff_mem]
        have hfQ : f ∈ Q := by
          have hprodQ : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q :=
            Ideal.pow_le_self (by omega) hprod_sq
          have hCtQ : MvPolynomial.C t ∈ Q := (SetLike.ext_iff.mp hQ_comap t).mpr htp
          exact Q.sub_mem hprodQ hCtQ
        obtain ⟨hQpp, hQp_comap, eLoc, heLoc⟩ := exists_atPrime_equiv_over_local Q p hQ_comap
        set Ap := Localization.AtPrime p
        set Qp := Q.map (MvPolynomial.map (algebraMap A Ap))
        have : Qp.IsPrime := hQpp
        have hCt_Qp : algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Qp)
            (MvPolynomial.C (algebraMap A Ap t)) ∈
            (maximalIdeal (Localization.AtPrime Qp)) ^ 2 := by
          have hle : (maximalIdeal Ap).map (algebraMap Ap (Localization.AtPrime Qp)) ≤
              maximalIdeal (Localization.AtPrime Qp) := by
            rw [Ideal.map_le_iff_le_comap]
            intro b hb
            rw [← Localization.AtPrime.map_eq_maximalIdeal]
            change algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Qp)
              (MvPolynomial.C b) ∈ Qp.map _
            apply Ideal.mem_map_of_mem
            rw [← hQp_comap] at hb
            exact hb
          have hle2 : ((maximalIdeal Ap) ^ 2).map (algebraMap Ap (Localization.AtPrime Qp)) ≤
              (maximalIdeal (Localization.AtPrime Qp)) ^ 2 := by
            rw [Ideal.map_pow, sq, sq]; exact Ideal.mul_mono hle hle
          exact hle2 (Ideal.mem_map_of_mem _ ht_sq)
        have hCt_Q : algebraMap R (Localization.AtPrime Q) (MvPolynomial.C t) ∈
            (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
          apply mem_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q)
            (Localization.AtPrime Qp) eLoc
          rw [heLoc, MvPolynomial.map_C]
          exact hCt_Qp
        have hprod_Q : algebraMap R (Localization.AtPrime Q)
            (∏ i : Fin n, MvPolynomial.X i ^ e i) ∈
            (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hprod_sq
        have hf_sq : algebraMap R (Localization.AtPrime Q) f ∈
            (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
          dsimp only [f]; rw [map_sub]
          exact ((maximalIdeal (Localization.AtPrime Q)) ^ 2).sub_mem hprod_Q hCt_Q
        exact hnot Q hfQ hf_sq
    · -- Condition 2
      intro p hp htp q hq hqp hqg a hta_sq
      set Ap := Localization.AtPrime p
      have htp_m : algebraMap A Ap t ∉ maximalIdeal Ap := by
        intro hmem
        apply htp
        have : (maximalIdeal Ap).comap (algebraMap A Ap) = p :=
          IsLocalization.AtPrime.under_maximalIdeal Ap p
        rw [← this]; exact hmem
      have hqp_m : (q : Ap) ∈ maximalIdeal Ap := by
        have h1 : (q : Ap) = algebraMap A Ap (q : A) := (map_natCast (algebraMap A Ap) q).symm
        rw [h1, ← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hqp
      have hg_pos : 0 < Finset.univ.gcd e := by
        apply Nat.pos_of_ne_zero
        intro h0
        have := Finset.gcd_eq_zero_iff.mp h0 ⟨0, hn⟩ (Finset.mem_univ _)
        have := he ⟨0, hn⟩; omega
      obtain ⟨Q', hQ'p, hQ'_comap, hQ'_X, hfQ'_sq⟩ :=
        exists_prime_mvPolynomial_X0_pow_sub_C_mem_sq htp_m hn hg_pos hq hqp_m hqg hta_sq
      obtain ⟨Qp, hQpp, hQp_comap, _, eqv, heqv⟩ :=
        exists_laurent_transfer_bwd hn e he (algebraMap A Ap t) Q' hQ'_comap hQ'_X
      obtain ⟨hQp_R, _, eLoc, heLoc⟩ := exists_prime_from_over_local p Qp hQp_comap
      set Q : Ideal R := Qp.comap (MvPolynomial.map (algebraMap A Ap))
      have : Q.IsPrime := hQp_R
      have hf_Qp_sq : algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Qp)
          ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C (algebraMap A Ap t)) ∈
          (maximalIdeal (Localization.AtPrime Qp)) ^ 2 := by
        apply mem_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Qp)
          (Localization.AtPrime Q') eqv
        rw [heqv, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hfQ'_sq
      have hf_Q_sq : algebraMap R (Localization.AtPrime Q) f ∈
          (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
        apply mem_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q)
          (Localization.AtPrime Qp) eLoc
        rw [heLoc]
        have hmap_f : MvPolynomial.map (algebraMap A Ap) f =
            (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C (algebraMap A Ap t) := by
          simp [f]
        rw [hmap_f]
        exact hf_Qp_sq
      have hf_in_Q : f ∈ Q := by
        have h1 : algebraMap R (Localization.AtPrime Q) f ∈ maximalIdeal (Localization.AtPrime Q) :=
          Ideal.pow_le_self (by omega) hf_Q_sq
        have hunder : (maximalIdeal (Localization.AtPrime Q)).comap
            (algebraMap R (Localization.AtPrime Q)) = Q :=
          IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q) Q
        rw [← hunder]; exact h1
      exact hnot Q hf_in_Q hf_Q_sq
  · -- Backward direction: `Cond1 ∧ Cond2 → IsRegularRing S`
    rintro ⟨hCond1, hCond2⟩
    rcases hCond1 with ⟨rfl, he1⟩ | hCond1'
    · -- Special case `n = 1 ∧ ∀ i, e i = 1`: `S ≃+* A`!
      obtain ⟨eS⟩ := genSemistableModel_equiv_of_n1_e1 t e he1
      exact IsRegularRing.of_ringEquiv eS.symm
    · -- General case: show `f ∉ m_Q ^ 2` for every prime `Q` of `R` containing `f`
      rw [hS_iff]
      intro Q hQp hfQ hfsq
      set p : Ideal A := Q.comap MvPolynomial.C
      have hp : p.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
      by_cases htp : t ∈ p
      · -- Case B: `t ∈ p`
        have hprod_in_Q : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q := by
          have : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) = f + MvPolynomial.C t := by
            dsimp only [f]; ring
          rw [this]; exact Q.add_mem hfQ htp
        set S_X : Finset (Fin n) := Finset.univ.filter (fun i => MvPolynomial.X i ∈ Q)
        have hSX_ne : S_X.Nonempty := by
          obtain ⟨i, _, hi⟩ := hQp.prod_mem_iff.mp hprod_in_Q
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hQp.mem_of_pow_mem (e i) hi⟩⟩
        by_cases hsum2 : 2 ≤ ∑ i ∈ S_X, e i
        · -- Subcase B1: `∑_{i ∈ S_X} e_i ≥ 2`, so `∏ X_i^{e_i} ∈ Q^2`, forcing `t ∈ m_p^2`!
          have hprod_sq : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q ^ 2 :=
            prod_X_pow_mem_sq_of_sum_ge_two e Q S_X
              (fun i hi => (Finset.mem_filter.mp hi).2) hsum2
          have hprod_mQ : algebraMap R (Localization.AtPrime Q)
              (∏ i : Fin n, MvPolynomial.X i ^ e i) ∈
              (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
            rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
            exact Ideal.mem_map_of_mem _ hprod_sq
          have hCt_mQ : algebraMap R (Localization.AtPrime Q) (MvPolynomial.C t) ∈
              (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
            have := ((maximalIdeal (Localization.AtPrime Q)) ^ 2).sub_mem hprod_mQ hfsq
            have heq : algebraMap R (Localization.AtPrime Q) (∏ i : Fin n, MvPolynomial.X i ^ e i) -
                algebraMap R (Localization.AtPrime Q) f =
                algebraMap R (Localization.AtPrime Q) (MvPolynomial.C t) := by
              rw [← map_sub]; dsimp only [f]; congr 1; ring
            rwa [heq] at this
          obtain ⟨hQpp, hQp_comap, eLoc, heLoc⟩ := exists_atPrime_equiv_over_local Q p rfl
          set Ap := Localization.AtPrime p
          set Qp := Q.map (MvPolynomial.map (algebraMap A Ap))
          have : Qp.IsPrime := hQpp
          have hCt_Qp : algebraMap Ap (Localization.AtPrime Qp) (algebraMap A Ap t) ∈
              (maximalIdeal (Localization.AtPrime Qp)) ^ 2 := by
            have h1 := map_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q)
              (Localization.AtPrime Qp) eLoc hCt_mQ
            rw [heLoc, MvPolynomial.map_C] at h1
            exact h1
          have ht_mAp : algebraMap A Ap t ∈ maximalIdeal Ap := by
            rw [← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ htp
          have ht_sq := mem_maximalIdeal_sq_of_mvPolynomial_map_mem_sq n Qp hQp_comap ht_mAp hCt_Qp
          exact hCond1' p htp ht_sq
        · -- Subcase B2: `∑_{i ∈ S_X} e_i = 1`, so `S_X = {i₀}` with `e i₀ = 1`; use `pderiv i₀`!
          have hsum1 : ∑ i ∈ S_X, e i = 1 := by
            obtain ⟨i₀, hi₀⟩ := hSX_ne
            have hge1 : 1 ≤ ∑ i ∈ S_X, e i :=
              le_trans (he i₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
            omega
          obtain ⟨i₀, hi₀S⟩ := hSX_ne
          have hei₀ : e i₀ = 1 := by
            have hle : e i₀ ≤ ∑ i ∈ S_X, e i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀S
            have := he i₀; omega
          have hother : ∀ j : Fin n, j ≠ i₀ → MvPolynomial.X j ∉ Q := by
            intro j hji hjQ
            have hjS : j ∈ S_X := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjQ⟩
            have hsub : ({i₀, j} : Finset (Fin n)) ⊆ S_X := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hsum_pair : e i₀ + e j ≤ ∑ i ∈ S_X, e i := by
              have h1 := Finset.sum_le_sum_of_subset (f := e) hsub
              rw [Finset.sum_pair hji.symm] at h1
              exact h1
            have := he j; omega
          -- Unpack `∃ s ∉ Q, s * f ∈ Q ^ 2` and apply `MvPolynomial.pderiv i₀`!
          have hmap : (maximalIdeal (Localization.AtPrime Q)) ^ 2 =
              (Q ^ 2).map (algebraMap R (Localization.AtPrime Q)) := by
            rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
          rw [hmap, IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at hfsq
          rcases hfsq with ⟨⟨⟨w, hw⟩, ⟨s0, hs0⟩⟩, hws⟩
          have hws' : algebraMap R (Localization.AtPrime Q) w =
              algebraMap R (Localization.AtPrime Q) (f * s0) := by
            rw [map_mul]; exact hws.symm
          rcases (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hws' with
            ⟨⟨u, hu⟩, hu_eq⟩
          set s : R := u * s0
          have hsQ : s ∉ Q := hQp.mul_notMem hu hs0
          have hsf : s * f ∈ Q ^ 2 := by
            have hmul : s * f = u * w := by
              dsimp only [s]
              calc u * s0 * f = u * (f * s0) := by ring
                _ = u * w := hu_eq.symm
            rw [hmul]; exact (Q ^ 2).mul_mem_left u hw
          have hpd : MvPolynomial.pderiv i₀ (s * f) ∈ Q := pderiv_mem_of_mem_sq i₀ hsf
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hpd
          have hpdf : MvPolynomial.pderiv i₀ f =
              ∏ j ∈ Finset.univ.erase i₀, (MvPolynomial.X j : R) ^ e j := by
            dsimp only [f]
            rw [map_sub, MvPolynomial.pderiv_C, sub_zero]
            have hsplit : (∏ j : Fin n, (MvPolynomial.X j : R) ^ e j) =
                MvPolynomial.X i₀ * ∏ j ∈ Finset.univ.erase i₀, MvPolynomial.X j ^ e j := by
              rw [← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X j : R) ^ e j)
                (Finset.mem_univ i₀), hei₀, pow_one]
            rw [hsplit, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X_self,
              mul_one]
            have hpd_rest : MvPolynomial.pderiv i₀
                (∏ j ∈ Finset.univ.erase i₀, (MvPolynomial.X j : R) ^ e j) = 0 := by
              have hzero : ∀ T : Finset (Fin n), i₀ ∉ T →
                  MvPolynomial.pderiv i₀ (∏ j ∈ T, (MvPolynomial.X j : R) ^ e j) = 0 := by
                intro T hiT
                induction T using Finset.induction_on with
                | empty => simp
                | insert a T ha ih =>
                  have hai : a ≠ i₀ := fun h => hiT (h ▸ Finset.mem_insert_self a T)
                  have hiT' : i₀ ∉ T := fun h => hiT (Finset.mem_insert_of_mem h)
                  rw [Finset.prod_insert ha, Derivation.leibniz, ih hiT', smul_zero, zero_add,
                    Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hai]
                  simp
              exact hzero _ (Finset.notMem_erase i₀ Finset.univ)
            rw [hpd_rest, mul_zero, zero_add]
          rw [hpdf] at hpd
          have hs_prod : s * ∏ j ∈ Finset.univ.erase i₀, (MvPolynomial.X j : R) ^ e j ∈ Q := by
            have := Q.sub_mem hpd (Q.mul_mem_left (MvPolynomial.pderiv i₀ s) hfQ)
            simpa [mul_comm] using this
          rcases hQp.mem_or_mem hs_prod with hs_in | hprod_in
          · exact hsQ hs_in
          · obtain ⟨j, hj, hj_mem⟩ := hQp.prod_mem_iff.mp hprod_in
            exact hother j (Finset.ne_of_mem_erase hj) (hQp.mem_of_pow_mem (e j) hj_mem)
      · -- Case A: `t ∉ p`
        have hQ_X : ∀ i : Fin n, MvPolynomial.X i ∉ Q := by
          intro i hiQ
          have hprod : (∏ j : Fin n, (MvPolynomial.X j : R) ^ e j) ∈ Q := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X j : R) ^ e j)
              (Finset.mem_univ i)]
            exact Q.mul_mem_right _ (Q.pow_mem_of_mem hiQ (e i) (he i))
          have hCt : MvPolynomial.C t ∈ Q := by
            have : MvPolynomial.C t = (∏ j : Fin n, MvPolynomial.X j ^ e j) - f := by
              dsimp only [f]; ring
            rw [this]; exact Q.sub_mem hprod hfQ
          exact htp hCt
        obtain ⟨hQpp, hQp_comap, eLoc, heLoc⟩ := exists_atPrime_equiv_over_local Q p rfl
        set Ap := Localization.AtPrime p
        set Qp := Q.map (MvPolynomial.map (algebraMap A Ap))
        have : Qp.IsPrime := hQpp
        have hQp_X : ∀ i : Fin n, MvPolynomial.X i ∉ Qp := by
          intro i hiQp
          have hunder : Qp.comap (MvPolynomial.map (algebraMap A Ap)) = Q := by
            let _ : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) Ap) :=
              MvPolynomial.algebraMvPolynomial
            let pc : Submonoid (MvPolynomial (Fin n) A) := p.primeCompl.map MvPolynomial.C
            have hloc : IsLocalization pc (MvPolynomial (Fin n) Ap) :=
              MvPolynomial.isLocalization p.primeCompl Ap
            have hdisj : Disjoint (pc : Set (MvPolynomial (Fin n) A))
                (Q : Set (MvPolynomial (Fin n) A)) := by
              rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ h; exact ha h
            exact IsLocalization.under_map_of_isPrime_disjoint pc _ hQp hdisj
          apply hQ_X i
          rw [← hunder, Ideal.mem_comap, MvPolynomial.map_X]
          exact hiQp
        obtain ⟨Q', hQ'p, hQ'_comap, _, eqv, heqv⟩ :=
          exists_laurent_transfer hn e he (algebraMap A Ap t) Qp hQp_comap hQp_X
        have hf_Q'_sq : algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Q')
            (MvPolynomial.X ⟨0, hn⟩ ^ Finset.univ.gcd e - MvPolynomial.C (algebraMap A Ap t)) ∈
            (maximalIdeal (Localization.AtPrime Q')) ^ 2 := by
          rw [← heqv]
          have h1 := map_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Q)
            (Localization.AtPrime Qp) eLoc hfsq
          rw [heLoc] at h1
          have hmap_f : MvPolynomial.map (algebraMap A Ap) f =
              (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C (algebraMap A Ap t) := by
            simp [f]
          rw [hmap_f] at h1
          exact map_maximalIdeal_sq_of_ringEquiv (Localization.AtPrime Qp)
            (Localization.AtPrime Q') eqv h1
        have hf_Q' : MvPolynomial.X ⟨0, hn⟩ ^ Finset.univ.gcd e -
            MvPolynomial.C (algebraMap A Ap t) ∈ Q' := by
          have h1 : algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Q')
              (MvPolynomial.X ⟨0, hn⟩ ^ Finset.univ.gcd e - MvPolynomial.C (algebraMap A Ap t)) ∈
              maximalIdeal (Localization.AtPrime Q') := Ideal.pow_le_self (by omega) hf_Q'_sq
          have hunder : (maximalIdeal (Localization.AtPrime Q')).comap
              (algebraMap (MvPolynomial (Fin n) Ap) (Localization.AtPrime Q')) = Q' :=
            IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q') Q'
          rw [← hunder]; exact h1
        have htp_m : algebraMap A Ap t ∉ maximalIdeal Ap := by
          intro hmem
          apply htp
          have : (maximalIdeal Ap).comap (algebraMap A Ap) = p :=
            IsLocalization.AtPrime.under_maximalIdeal Ap p
          rw [← this]; exact hmem
        have hg_pos : 0 < Finset.univ.gcd e := by
          apply Nat.pos_of_ne_zero
          intro h0
          have := Finset.gcd_eq_zero_iff.mp h0 ⟨0, hn⟩ (Finset.mem_univ _)
          have := he ⟨0, hn⟩; omega
        obtain ⟨q, hq, hqm, hqg, a, hta_sq⟩ :=
          mvPolynomial_X0_pow_sub_C_mem_sq_forward htp_m hn hg_pos Q' hQ'_comap hf_Q' hf_Q'_sq
        have hqp : (q : A) ∈ p := by
          have hunder : (maximalIdeal Ap).comap (algebraMap A Ap) = p :=
            IsLocalization.AtPrime.under_maximalIdeal Ap p
          rw [← hunder, Ideal.mem_comap, map_natCast]
          exact hqm
        exact hCond2 p htp q hq hqp hqg a hta_sq

end MainProof

end OMA.P_mo_20599

theorem OMA.solution : type_of% @OMA.S_mo_20599.main :=
  fun _ _ _ t n hn e he => OMA.P_mo_20599.main_iff t n hn e he
