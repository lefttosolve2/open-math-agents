import OMAStatements.S_mo_120273

open Set Function IsLocalRing Submodule
open OMA.S_mo_120273

namespace OMA.X_mo_120273

noncomputable section

variable {k S R : Type} [Field k] [CommRing S] [CommRing R]
  [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
  [IsLocalRing S] [IsLocalRing R] [IsLocalHom (algebraMap S R)]
  [IsNoetherianRing S] [Module.Finite S R]

private theorem field_point_surjective {A : Type} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) : Surjective f :=
  fun a => ⟨algebraMap k A a, by simp⟩

private theorem has_field_point_quotient {A : Type} [CommRing A] [Algebra k A] [IsLocalRing A]
    (f : A →ₐ[k] k) {I : Ideal A} (hI : I ≤ maximalIdeal A) :
    Nonempty ((A ⧸ I) →ₐ[k] k) := by
  refine ⟨Ideal.Quotient.liftₐ I f fun x hx => ?_⟩
  have he := ker_eq_maximalIdeal f.toRingHom (field_point_surjective f)
  exact show x ∈ RingHom.ker f.toRingHom from he ▸ hI hx

private theorem proper_of_le_maximalIdeal {A : Type} [CommRing A] [IsLocalRing A]
    {I : Ideal A} (hI : I ≤ maximalIdeal A) : I ≠ ⊤ :=
  (hI.trans_lt (maximalIdeal.isMaximal A).lt_top).ne

private theorem artin_power_quotient (f : S →ₐ[k] k) (n : ℕ) :
    Artin k (S ⧸ maximalIdeal S ^ (n + 1)) := by
  let I := maximalIdeal S ^ (n + 1)
  let A := S ⧸ I
  have hI : I ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero n)
  let := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le_maximalIdeal hI)
  let hloc : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine ⟨hloc, (isArtinianRing_iff_isNilpotent_maximalIdeal A).mpr ?_,
    has_field_point_quotient f hI⟩
  refine ⟨n + 1, ?_⟩
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

private abbrev reduced (I : Ideal S) (R : Type) [CommRing R] [Algebra S R] :=
  R ⧸ I.map (algebraMap S R)

private abbrev quotientBase (I : Ideal S) (R : Type) [CommRing R] [Algebra S R] :
    Algebra (S ⧸ I) (reduced I R) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

omit [IsLocalRing S] [IsLocalRing R] [IsLocalHom (algebraMap S R)]
  [IsNoetherianRing S] [Module.Finite S R] in
private theorem quotient_tower (I : Ideal S) :
    letI := quotientBase I R
    IsScalarTower S (S ⧸ I) (reduced I R) :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [IsNoetherianRing S] in
/-- At an Artinian quotient point the representing algebra is the corresponding quotient of R. -/
private theorem quotient_flat (hF : FlatFibers (IsScalarTower.toAlgHom k S R))
    (fR : R →ₐ[k] k) (I : Ideal S) (hI : I ≤ maximalIdeal S) (hA : Artin k (S ⧸ I)) :
    letI := quotientBase I R
    Module.Flat (S ⧸ I) (reduced I R) := by
  let φ := IsScalarTower.toAlgHom k S R
  let B := S ⧸ I
  let J := I.map (algebraMap S R)
  let Q := reduced I R
  let := quotientBase I R
  let := quotient_tower (R := R) I
  let ξ := Ideal.Quotient.mkₐ k I
  let q := Ideal.Quotient.mkₐ k J
  let jQ : B →ₐ[k] Q := Ideal.quotientMapₐ J φ Ideal.le_comap_map
  have jQrel : q.comp φ = jQ.comp ξ := (Ideal.quotient_map_comp_mkₐ _ _ _).symm
  have hJ : J ≤ maximalIdeal R :=
    (Ideal.map_mono hI).trans (map_maximalIdeal_le (algebraMap S R))
  let := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le_maximalIdeal hJ)
  have hQB : Module.Finite B Q := Module.Finite.of_restrictScalars_finite S B Q
  have hArtQ : Artin k Q := by
    let := hA.2.1
    exact ⟨IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      IsArtinianRing.of_finite B Q, has_field_point_quotient fR hJ⟩
  obtain ⟨T, _, _, j, r, hT, hjr, hFlat, hUni⟩ := hF B hA ξ
  let := j.toRingHom.toAlgebra
  let := hFlat.2
  have hker : J ≤ RingHom.ker r.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    have he := AlgHom.congr_fun hjr s
    have hz : ξ s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs
    change r ((algebraMap S R) s) = 0
    simpa [hz] using he
  let ψ : Q →ₐ[k] T := Ideal.Quotient.liftₐ J r fun _ h => hker h
  have hψq : ψ.comp q = r := Ideal.Quotient.liftₐ_comp _ _ _
  have hψj : ψ.comp jQ = j := by
    apply AlgHom.ext
    intro b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I b
    have h₁ := AlgHom.congr_fun jQrel s
    have h₂ := AlgHom.congr_fun hψq (φ s)
    have h₃ := AlgHom.congr_fun hjr s
    exact (congrArg ψ h₁).symm.trans (h₂.trans h₃)
  obtain ⟨s, ⟨hsj, hsq⟩, _⟩ := hUni Q hArtQ jQ q jQrel
  have hψs : ψ.comp s = AlgHom.id k T := by
    refine (hUni T hT j r hjr).unique ⟨?_, ?_⟩ ⟨AlgHom.id_comp _, AlgHom.id_comp _⟩
    · rw [AlgHom.comp_assoc, hsj, hψj]
    · rw [AlgHom.comp_assoc, hsq, hψq]
  have hsψ : s.comp ψ = AlgHom.id k Q := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
    exact (congrArg s (AlgHom.congr_fun hψq a)).trans (AlgHom.congr_fun hsq a)
  let ψB : Q →ₐ[B] T :=
    { ψ.toRingHom with
      commutes' := fun b => AlgHom.congr_fun hψj b }
  refine Module.Flat.of_linearEquiv (LinearEquiv.ofBijective ψB.toLinearMap ?_)
  have hleft : LeftInverse s ψ := AlgHom.congr_fun hsψ
  have hright : RightInverse s ψ := AlgHom.congr_fun hψs
  exact ⟨hleft.injective, hright.surjective⟩

private abbrev reduceLinear (I : Ideal S) (R : Type) [CommRing R] [Algebra S R] :
    R →ₗ[S] reduced I R :=
  (IsScalarTower.toAlgHom S R (reduced I R)).toLinearMap

omit [IsLocalRing R] [IsLocalHom (algebraMap S R)] [IsNoetherianRing S] in
private theorem reduction_span {ι : Type} (v : ι → R) (I : Ideal S)
    (hI : I ≤ maximalIdeal S) :
    letI := quotientBase I R
    span (S ⧸ I) (range (reduceLinear I R ∘ v)) = ⊤ ↔ span S (range v) = ⊤ := by
  let B := S ⧸ I
  let Q := reduced I R
  let q := reduceLinear I R
  let := quotientBase I R
  let := quotient_tower (R := R) I
  let P := span S (range v)
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have hmap : P.map q = (span B (range (q ∘ v))).restrictScalars S := by
    dsimp [P]
    rw [Submodule.map_span, ← Set.range_comp,
      restrictScalars_span S B Ideal.Quotient.mk_surjective]
  change span B (range (q ∘ v)) = ⊤ ↔ P = ⊤
  constructor
  · intro h
    rw [h, restrictScalars_top] at hmap
    apply top_unique
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson (⊥ : Ideal S)) ?_
    intro x _
    have hx : q x ∈ P.map q := by rw [hmap]; trivial
    obtain ⟨y, hy, hye⟩ := hx
    have hmem : x - y ∈ I.map (algebraMap S R) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (x - y) = 0
      simp [hye]
    have hxsub : x - y ∈ maximalIdeal S • (⊤ : Submodule S R) := by
      rw [Ideal.smul_top_eq_map]
      exact (Ideal.map_mono hI) hmem
    simpa using (Submodule.add_mem_sup hy hxsub)
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hq] at hmap
    exact (restrictScalars_eq_top_iff S B Q).mp hmap.symm

omit [IsLocalRing R] [IsLocalHom (algebraMap S R)] [IsNoetherianRing S] in
/-- The images of a smallest spanning family are a basis in each free Artinian reduction. -/
private theorem reduction_injective {d : ℕ} (v : Fin d → R) (hv : span S (range v) = ⊤)
    (hmin : ∀ (e : ℕ) (w : Fin e → R), span S (range w) = ⊤ → d ≤ e)
    (I : Ideal S) (hI : I ≤ maximalIdeal S) :
    letI := quotientBase I R
    Module.Free (S ⧸ I) (reduced I R) →
    Injective (Fintype.linearCombination (S ⧸ I) (reduceLinear I R ∘ v)) := by
  let B := S ⧸ I
  let Q := reduced I R
  let q := reduceLinear I R
  let := quotientBase I R
  let := quotient_tower (R := R) I
  let : Module.Finite B Q := Module.Finite.of_restrictScalars_finite S B Q
  let := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le_maximalIdeal hI)
  intro hFree
  let b := Module.finBasis B Q
  choose w hw using fun i => (show Surjective q from Ideal.Quotient.mk_surjective) (b i)
  have hwspan : span S (range w) = ⊤ := by
    apply (reduction_span w I hI).mp
    rw [show q ∘ w = ⇑b from funext hw]
    exact b.span_eq
  have hle : Module.finrank B (Fin d → B) ≤ Module.finrank B Q := by
    simpa using hmin _ w hwspan
  have hsurj : Surjective (Fintype.linearCombination B (q ∘ v)) := by
    apply LinearMap.range_eq_top.mp
    rw [Fintype.range_linearCombination]
    exact (reduction_span v I hI).mpr hv
  exact (OrzechProperty.bijective_of_surjective_of_finrank_le _ hsurj hle).injective

private theorem free_of_flat_reductions (fS : S →ₐ[k] k) (fR : R →ₐ[k] k)
    (hF : FlatFibers (IsScalarTower.toAlgHom k S R)) : Module.Free S R := by
  classical
  let P (d : ℕ) := ∃ v : Fin d → R, span S (range v) = ⊤
  have hP : ∃ d, P d := Module.Finite.exists_fin
  let d := Nat.find hP
  obtain ⟨v, hv⟩ := Nat.find_spec hP
  have hmin (e : ℕ) (w : Fin e → R) (hw : span S (range w) = ⊤) : d ≤ e :=
    Nat.find_min' hP ⟨w, hw⟩
  let g := Fintype.linearCombination S v
  have hsurj : Surjective g := by
    apply LinearMap.range_eq_top.mp
    exact (Fintype.range_linearCombination S v).trans hv
  have hinj : Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    funext i
    change x i = 0
    apply (Ideal.mem_bot : x i ∈ (⊥ : Ideal S) ↔ x i = 0).mp
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S) (maximalIdeal.isMaximal S).ne_top]
    apply Ideal.mem_iInf.mpr
    intro n
    cases n with
    | zero => simp
    | succ n =>
      let I := maximalIdeal S ^ (n + 1)
      have hI : I ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero n)
      let B := S ⧸ I
      let Q := reduced I R
      let := quotientBase I R
      let := quotient_tower (R := R) I
      let := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le_maximalIdeal hI)
      let hArt := artin_power_quotient fS n
      let := hArt.1
      let : Module.Finite B Q := Module.Finite.of_restrictScalars_finite S B Q
      let : Module.Flat B Q := quotient_flat hF fR I hI hArt
      have hgI := reduction_injective v hv hmin I hI Module.free_of_flat_of_isLocalRing
      let gI := Fintype.linearCombination B (reduceLinear I R ∘ v)
      let xI : Fin d → B := fun j => algebraMap S B (x j)
      have hxI : gI xI = 0 := by
        have he := congrArg (reduceLinear I R) hx
        simp only [g, Fintype.linearCombination_apply, map_sum, map_smul, map_zero] at he
        simpa [gI, xI, Fintype.linearCombination_apply, ← IsScalarTower.algebraMap_smul B] using he
      have he := hgI (hxI.trans (gI.map_zero.symm))
      have hx0 := congrFun he i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
  exact Module.Free.of_basis ((Pi.basisFun S (Fin d)).map (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩))

end

end OMA.X_mo_120273

open OMA.X_mo_120273 in
theorem OMA.solution : type_of% @OMA.S_mo_120273.main := by
  intro k S R _ _ _ _ _ _ _ _ _ _ _ _ hS hR hF
  obtain ⟨fS⟩ := hS
  obtain ⟨fR⟩ := hR
  let := free_of_flat_reductions fS fR hF
  infer_instance
