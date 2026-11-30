import OMAStatements.S_mo_293993

-- Problem: Length modulo a nonzero scalar in a torsion-free module of finite rank
-- Upstream: statements/mo-293993.lean (declaration OMA.S_mo_293993.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_293993.Proof

open scoped TensorProduct Pointwise

/-! ### Step 1: Every finitely generated `R`-module annihilated by `d ≠ 0` has finite length
    over a 1-dimensional Noetherian domain `R`. -/

private lemma length_ne_top_of_smul_eq_zero
    {R N : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hdim : ringKrullDim R = 1) {d : R} (hd : d ≠ 0)
    (hann : ∀ x : N, d • x = 0) : Module.length R N ≠ ⊤ := by
  let I : Ideal R := Ideal.span ({d} : Set R)
  -- Every prime ideal of R ⧸ I is maximal, because every nonzero prime of R is maximal
  have hkrull0 : Ring.KrullDimLE 0 (R ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    -- Pull P back to a prime ideal Q of R containing d
    let Q : Ideal R := P.comap (Ideal.Quotient.mk I)
    have hQprime : Q.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)
    have hdQ : d ∈ Q := by
      change Ideal.Quotient.mk I d ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))]
      exact P.zero_mem
    have hQne : (⊥ : Ideal R) < Q := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      rw [hbot, Ideal.mem_bot] at hdQ
      exact hd hdQ
    have hQmax : Q.IsMaximal := by
      rw [Ideal.isMaximal_def]
      refine ⟨hQprime.ne_top, fun J hQJ => ?_⟩
      by_contra hJne
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJne
      have hQM : Q < M := lt_of_lt_of_le hQJ hJM
      -- Chain ⊥ < Q < M of length 2 in PrimeSpectrum R contradicts ringKrullDim R = 1
      let s : LTSeries (PrimeSpectrum R) :=
        { length := 2
          toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨Q, hQprime⟩, ⟨M, hMmax.isPrime⟩]
          step := fun i => by
            fin_cases i
            · exact hQne
            · exact hQM }
      have hle : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : ℕ∞)) s)
      rw [hdim] at hle
      exact absurd hle (by decide)
    -- Push maximality of Q down to P
    rw [Ideal.isMaximal_def]
    refine ⟨hP.ne_top, fun J hPJ => ?_⟩
    have hQJ : Q < J.comap (Ideal.Quotient.mk I) := by
      refine lt_of_le_of_ne (Ideal.comap_mono hPJ.le) ?_
      intro hEq
      obtain ⟨y, hyJ, hyP⟩ := SetLike.exists_of_lt hPJ
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hr : r ∈ J.comap (Ideal.Quotient.mk I) := hyJ
      rw [← hEq] at hr
      exact hyP hr
    have htop : J.comap (Ideal.Quotient.mk I) = ⊤ := (Ideal.isMaximal_def.mp hQmax).2 _ hQJ
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : r ∈ J.comap (Ideal.Quotient.mk I) := by rw [htop]; trivial
    exact this
  haveI : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
    ⟨inferInstance, hkrull0⟩
  -- Equip N with an (R ⧸ I)-module structure directly via Quotient.liftOn'
  have hI_zero : ∀ r ∈ I, ∀ x : N, r • x = 0 := by
    intro r hr x
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rw [mul_comm, mul_smul, hann, smul_zero]
  let smulQ : (R ⧸ I) → N → N := fun q x =>
    Quotient.liftOn' q (fun r => r • x) fun r₁ r₂ h => by
      have hdiff : r₁ - r₂ ∈ I := (Submodule.quotientRel_def I).mp h
      have h0 : (r₁ - r₂) • x = 0 := hI_zero _ hdiff x
      rw [sub_smul, sub_eq_zero] at h0
      exact h0
  letI : Module (R ⧸ I) N :=
    { smul := smulQ
      one_smul := fun x => one_smul R x
      mul_smul := fun q₁ q₂ x =>
        Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => mul_smul r₁ r₂ x
      smul_zero := fun q => Quotient.inductionOn' q fun r => smul_zero r
      smul_add := fun q x y => Quotient.inductionOn' q fun r => smul_add r x y
      add_smul := fun q₁ q₂ x =>
        Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => add_smul r₁ r₂ x
      zero_smul := fun x => zero_smul R x }
  have hsmul_mk : ∀ (r : R) (x : N), (Ideal.Quotient.mk I r) • x = r • x := fun _ _ => rfl
  haveI : IsScalarTower R (R ⧸ I) N :=
    IsScalarTower.of_algebraMap_smul fun r x => hsmul_mk r x
  haveI : Module.Finite (R ⧸ I) N := Module.Finite.of_restrictScalars_finite R (R ⧸ I) N
  haveI : IsArtinian (R ⧸ I) N := inferInstance
  haveI : IsNoetherian (R ⧸ I) N := inferInstance
  -- Transfer IsArtinian from R ⧸ I to R via order iso on submodules
  let e : Submodule R N ≃o Submodule (R ⧸ I) N :=
    { toFun := fun S =>
        { carrier := S
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun q x hx => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            rw [hsmul_mk]
            exact S.smul_mem r hx }
      invFun := fun S => S.restrictScalars R
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  haveI : IsArtinian R N :=
    ⟨OrderEmbedding.wellFounded e.toOrderEmbedding (wellFounded_lt (α := Submodule (R ⧸ I) N))⟩
  haveI : IsNoetherian R N := inferInstance
  exact Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, inferInstance⟩)

/-! ### Step 2: Canonical map `M → K ⊗[R] M` is injective for torsion-free `M`, and
    extracting a full-rank free submodule `F ≤ M` -/

private lemma tmul_one_injective
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] :
    Function.Injective (fun m : M => (1 : FractionRing R) ⊗ₜ[R] m) := by
  intro m₁ m₂ hEq
  dsimp only at hEq
  have h0 : (1 : FractionRing R) ⊗ₜ[R] (m₁ - m₂) = 0 := by
    rw [TensorProduct.tmul_sub, hEq, sub_self]
  let eK : Localization (nonZeroDivisors R) ≃ₗ[R] FractionRing R :=
    (IsLocalization.algEquiv (nonZeroDivisors R) (Localization (nonZeroDivisors R))
      (FractionRing R)).toLinearEquiv
  let eMod : LocalizedModule (nonZeroDivisors R) M ≃ₗ[R] (FractionRing R ⊗[R] M) :=
    ((LocalizedModule.equivTensorProduct (nonZeroDivisors R) M).restrictScalars R).trans
      (TensorProduct.congr eK (LinearEquiv.refl R M))
  have hcomp : eMod.toLinearMap.comp (LocalizedModule.mkLinearMap (nonZeroDivisors R) M) =
      TensorProduct.mk R (FractionRing R) M 1 := by
    ext m
    change eMod (LocalizedModule.mk m 1) = (1 : FractionRing R) ⊗ₜ[R] m
    simp [eMod, eK]
  have hzero_loc : LocalizedModule.mk (m₁ - m₂) (1 : nonZeroDivisors R) =
      LocalizedModule.mk (0 : M) 1 := by
    apply eMod.injective
    have h1 : eMod (LocalizedModule.mk (m₁ - m₂) 1) = (1 : FractionRing R) ⊗ₜ[R] (m₁ - m₂) :=
      LinearMap.congr_fun hcomp (m₁ - m₂)
    have h2 : eMod (LocalizedModule.mk (0 : M) 1) = (1 : FractionRing R) ⊗ₜ[R] (0 : M) :=
      LinearMap.congr_fun hcomp 0
    rw [h1, h2, h0, TensorProduct.tmul_zero]
  obtain ⟨c, hc⟩ := (LocalizedModule.mk_eq (S := nonZeroDivisors R)).mp hzero_loc
  have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hsmul : (c : R) • (m₁ - m₂) = 0 := by simpa [Submonoid.smul_def] using hc
  have hsub : m₁ - m₂ = 0 := (smul_eq_zero.mp hsmul).resolve_left hc0
  exact sub_eq_zero.mp hsub

/-- For a finitely generated torsion-free module `M` of finite rank `r` over a 1D Noetherian
domain `R`, `length(M / aM) = r * length(R / aR)` for every `a ≠ 0`. -/
private lemma length_quot_eq_of_finite
    {R M : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] [Module.Finite R M]
    [Module.Finite (FractionRing R) (FractionRing R ⊗[R] M)]
    (hdim : ringKrullDim R = 1) {a : R} (ha : a ≠ 0) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) =
      (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) : ℕ∞) *
        Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  classical
  let K := FractionRing R
  set r := Module.finrank K (K ⊗[R] M)
  -- The image of M spans K ⊗[R] M over K
  let ι : M →ₗ[R] (K ⊗[R] M) := TensorProduct.mk R K M 1
  have hspan : Submodule.span K (Set.range ι) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    clear ‹z ∈ ⊤›
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul q m =>
      have : q ⊗ₜ[R] m = q • ι m := by simp [ι, TensorProduct.smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  -- Extract a K-basis from Set.range ι
  obtain ⟨S, hSsub, hSspan, hSli⟩ := exists_linearIndependent K (Set.range ι)
  rw [hspan] at hSspan
  let b : Module.Basis S K (K ⊗[R] M) := Module.Basis.mk hSli (by simpa using hSspan.ge)
  haveI : Finite S := Module.Finite.finite_basis b
  letI : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = r := by
    rw [← Module.finrank_eq_card_basis b]
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  -- Lift each basis vector b (eS i) ∈ Set.range ι to v i : M
  have hv_ex : ∀ i : Fin r, ∃ m : M, ι m = (eS i : K ⊗[R] M) := fun i => hSsub (eS i).2
  choose v hv using hv_ex
  have hv_Kli : LinearIndependent K (fun i : Fin r => ι (v i)) := by
    have heq : (fun i : Fin r => ι (v i)) = b ∘ eS := by
      funext i; simp [b, hv i]
    rw [heq]
    exact b.linearIndependent.comp eS eS.injective
  have hv_Rli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j : Fin r, (algebraMap R K (c j)) • ι (v j) = 0 := by
      have h1 : ι (∑ j : Fin r, c j • v j) = 0 := by rw [hc, map_zero]
      simpa [map_sum, map_smul, ι, TensorProduct.smul_tmul'] using h1
    have hci := Fintype.linearIndependent_iff.mp hv_Kli (fun j => algebraMap R K (c j)) h0 i
    exact IsFractionRing.injective R K (by simpa using hci)
  -- Let F = span R (range v) ≤ M, isomorphic to Fin r → R
  let F : Submodule R M := Submodule.span R (Set.range v)
  let eF : (Fin r → R) ≃ₗ[R] F := (Module.Basis.span hv_Rli).equivFun.symm
  -- For every m : M, there exists nonzero s : R with s • m ∈ F
  have hclear : ∀ m : M, ∃ s : R, s ≠ 0 ∧ s • m ∈ F := by
    intro m
    let c := b.repr (ι m)
    -- Express each c j : K as a_j / s_j with s_j ∈ nonZeroDivisors R
    have hfrac : ∀ j : S, ∃ (a_j : R) (s_j : nonZeroDivisors R),
        algebraMap R K s_j * c j = algebraMap R K a_j := fun j => by
      obtain ⟨⟨a_j, s_j⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (c j)
      exact ⟨a_j, s_j, by rw [mul_comm]; exact h⟩
    choose aj sj hsj using hfrac
    let s : nonZeroDivisors R := ∏ j : S, sj j
    refine ⟨s, nonZeroDivisors.ne_zero s.2, ?_⟩
    -- Express s • m as an R-linear combination of v
    let coeff (i : Fin r) : R :=
      (∏ j ∈ Finset.univ.erase (eS i), (sj j : R)) * aj (eS i)
    have hsum : s.1 • m = ∑ i : Fin r, coeff i • v i := by
      apply tmul_one_injective (R := R)
      change ι (s.1 • m) = ι (∑ i : Fin r, coeff i • v i)
      have hrepr : ι m = ∑ j : S, c j • b j := (b.sum_repr (ι m)).symm
      rw [map_smul, map_sum, ← IsScalarTower.algebraMap_smul K s.1 (ι m), hrepr]
      rw [Finset.smul_sum]
      rw [← Equiv.sum_comp eS]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbi : b (eS i) = ι (v i) := by simp [b, hv i]
      rw [hbi, map_smul, ← IsScalarTower.algebraMap_smul K (coeff i) (ι (v i)), smul_smul]
      congr 1
      have hs_eq : (s : R) = (∏ j ∈ Finset.univ.erase (eS i), (sj j : R)) * (sj (eS i) : R) := by
        simp only [s, Submonoid.coe_finset_prod]
        rw [Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
      rw [hs_eq, map_mul, mul_assoc, hsj (eS i), ← map_mul]
    rw [hsum]
    exact Submodule.sum_mem F fun i _ => Submodule.smul_mem F _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Since M is finitely generated, one nonzero d annihilates M ⧸ F
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose sd hsd_ne hsd_mem using fun g : G => hclear g.1
  let d : R := ∏ g : G, sd g
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hsd_ne g
  have hd_mem : ∀ m : M, d • m ∈ F := by
    intro m
    have hm : m ∈ Submodule.span R (G : Set M) := by rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      have hd_eq : d = (∏ g ∈ Finset.univ.erase (⟨x, hx⟩ : G), sd g) * sd ⟨x, hx⟩ := by
        rw [Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
      rw [hd_eq, mul_smul]
      exact Submodule.smul_mem F _ (hsd_mem ⟨x, hx⟩)
    | zero => simp
    | add x y _ _ ihx ihy => rw [smul_add]; exact Submodule.add_mem F ihx ihy
    | smul c x _ ihx => rw [smul_comm]; exact Submodule.smul_mem F c ihx
  -- Hence M ⧸ F has finite length!
  have hMF_fin : Module.length R (M ⧸ F) ≠ ⊤ := by
    refine length_ne_top_of_smul_eq_zero hdim hd_ne fun q => ?_
    refine Quotient.inductionOn' q fun m => ?_
    change Submodule.Quotient.mk (d • m) = 0
    exact (Submodule.Quotient.mk_eq_zero F).mpr (hd_mem m)
  -- Define aF = a • F ≤ F ≤ M and aM = a • ⊤ ≤ M
  let aF : Submodule R M := a • F
  let aM : Submodule R M := a • (⊤ : Submodule R M)
  have haF_le_F : aF ≤ F := by
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem F a hx
  have haF_le_aM : aF ≤ aM := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, trivial, rfl⟩
  -- Length of F ⧸ aF equals r * length(R ⧸ (a))
  have hlen_FaF : Module.length R (F ⧸ aF.comap F.subtype) =
      (r : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
    -- Build isomorphism F ⧸ aF.comap F.subtype ≃ₗ[R] (Fin r → R ⧸ Ideal.span {a})
    let φ : F →ₗ[R] (Fin r → R ⧸ Ideal.span ({a} : Set R)) :=
      { toFun := fun x i => Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (eF.symm x i)
        map_add' := fun x y => by ext i; simp
        map_smul' := fun c x => by
          ext i
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
          rfl }
    have hφ_surj : Function.Surjective φ := by
      intro q
      choose g hg using fun i => Ideal.Quotient.mk_surjective (q i)
      refine ⟨eF g, ?_⟩
      ext i
      simp [φ, hg i]
    have hφ_ker : LinearMap.ker φ = aF.comap F.subtype := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, aF]
      constructor
      · intro hx
        have hdvd : ∀ i, a ∣ eF.symm x i := fun i => by
          have hi : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (eF.symm x i) = 0 := congrFun hx i
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
          exact hi
        choose c hc using hdvd
        have hxe : x = a • eF c := by
          apply eF.symm.injective
          ext i
          simp [hc i]
        exact ⟨(eF c : M), (eF c).2, congrArg Subtype.val hxe.symm⟩
      · rintro ⟨y, hyF, hya⟩
        ext i
        change Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (eF.symm x i) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hx_eq : x = a • ⟨y, hyF⟩ := Subtype.ext hya.symm
        rw [hx_eq, map_smul]
        exact ⟨eF.symm ⟨y, hyF⟩ i, rfl⟩
    let iso : (F ⧸ aF.comap F.subtype) ≃ₗ[R] (Fin r → R ⧸ Ideal.span ({a} : Set R)) :=
      (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
    rw [iso.length_eq]
    -- Length of (Fin r → R ⧸ (a)) is r * length (R ⧸ (a)) by induction on r
    have hpi : ∀ (k : ℕ),
        Module.length R (Fin k → R ⧸ Ideal.span ({a} : Set R)) =
          (k : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
      intro k
      induction k with
      | zero => simp
      | succ k' ih =>
        let e : (Fin (k' + 1) → R ⧸ Ideal.span ({a} : Set R)) ≃ₗ[R]
            ((R ⧸ Ideal.span ({a} : Set R)) × (Fin k' → R ⧸ Ideal.span ({a} : Set R))) :=
          { toFun := fun g => (g 0, fun i => g i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun ⟨x, y⟩ => by ext <;> simp
            map_add' := fun _ _ => by ext <;> simp
            map_smul' := fun _ _ => by ext <;> simp }
        rw [e.length_eq, Module.length_prod, ih]
        push_cast
        rw [add_mul, one_mul, add_comm]
    exact hpi r
  -- Multiplication by a gives M ⧸ F ≃ₗ[R] aM ⧸ aF.comap aM.subtype
  have hlen_aMaF : Module.length R (aM ⧸ aF.comap aM.subtype) = Module.length R (M ⧸ F) := by
    let ψ : M →ₗ[R] (aM ⧸ aF.comap aM.subtype) :=
      { toFun := fun m => Submodule.Quotient.mk ⟨a • m, Submodule.smul_mem_pointwise_smul m a ⊤ Submodule.mem_top⟩
        map_add' := fun x y => by
          rw [← Submodule.Quotient.mk_add]; congr 1; ext; exact smul_add a x y
        map_smul' := fun c x => by
          rw [← Submodule.Quotient.mk_smul]; congr 1; ext; exact smul_comm a c x }
    have hψ_surj : Function.Surjective ψ := by
      intro q
      refine Quotient.inductionOn' q fun ⟨y, hy⟩ => ?_
      rcases hy with ⟨m, _, rfl⟩
      exact ⟨m, rfl⟩
    have hψ_ker : LinearMap.ker ψ = F := by
      ext m
      simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, aF]
      constructor
      · rintro ⟨y, hyF, hya⟩
        have hya' : a • y = a • m := hya
        have h0 : a • (y - m) = 0 := by rw [smul_sub, hya', sub_self]
        have heq : y = m := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ha)
        rwa [← heq]
      · intro hmF
        exact Submodule.smul_mem_pointwise_smul m a F hmF
    let iso : (M ⧸ F) ≃ₗ[R] (aM ⧸ aF.comap aM.subtype) :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective hψ_surj)
    exact iso.length_eq.symm
  -- Additivity of length for A ≤ B ≤ M: length(M/A) = length(B/A) + length(M/B)
  have hadd : ∀ {A B : Submodule R M}, A ≤ B →
      Module.length R (M ⧸ A) = Module.length R (B ⧸ A.comap B.subtype) + Module.length R (M ⧸ B) := by
    intro A B hAB
    let f : (B ⧸ A.comap B.subtype) →ₗ[R] (M ⧸ A) :=
      Submodule.mapQ (A.comap B.subtype) A B.subtype le_rfl
    let g : (M ⧸ A) →ₗ[R] (M ⧸ B) := Submodule.factor hAB
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Quotient.inductionOn' q (fun x hx => ?_) hq
      change Submodule.Quotient.mk (x : M) = (0 : M ⧸ A) at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    have hg_surj : Function.Surjective g := Submodule.factor_surjective hAB
    have hexact : Function.Exact f g := by
      rw [LinearMap.exact_iff]
      ext q
      refine Quotient.inductionOn' q fun m => ?_
      simp only [LinearMap.mem_ker, LinearMap.mem_range, g, f]
      change Submodule.Quotient.mk m = (0 : M ⧸ B) ↔
        ∃ z : B ⧸ A.comap B.subtype, Submodule.mapQ (A.comap B.subtype) A B.subtype le_rfl z =
          Submodule.Quotient.mk m
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hmB
        exact ⟨Submodule.Quotient.mk ⟨m, hmB⟩, rfl⟩
      · rintro ⟨z, hz⟩
        refine Quotient.inductionOn' z (fun b hb => ?_) hz
        change Submodule.Quotient.mk (b : M) = Submodule.Quotient.mk m at hb
        have hsub : (b : M) - m ∈ A := (Submodule.Quotient.eq A).mp hb
        have : m = (b : M) - ((b : M) - m) := by abel
        rw [this]
        exact B.sub_mem b.2 (hAB hsub)
    exact (Module.length_eq_add_of_exact f g hf_inj hg_surj hexact)
  have h1 := hadd haF_le_F
  have h2 := hadd haF_le_aM
  rw [hlen_FaF] at h1
  rw [hlen_aMaF] at h2
  have h3 : Module.length R (M ⧸ aM) + Module.length R (M ⧸ F) =
      (r : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) + Module.length R (M ⧸ F) := by
    rw [add_comm, ← h2, h1]
  exact WithTop.add_right_cancel hMF_fin h3

/-! ### Step 3: General (possibly non-finitely generated) `M` via finite chains -/

theorem main_proof : type_of% @OMA.S_mo_293993.main := by
  classical
  intro R M _ _ _ _ _ _ _ hdim a ha
  let K := FractionRing R
  let aM : Submodule R M := a • (⊤ : Submodule R M)
  rw [Module.length, WithBot.unbot_le_iff, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
  refine iSup_le fun s => ?_
  -- For each step i < s.length, pick m_i ∈ M whose class lies in s (i + 1) \ s i
  have hwit : ∀ i : Fin s.length, ∃ m : M,
      Submodule.Quotient.mk (p := aM) m ∈ s i.succ ∧
      Submodule.Quotient.mk (p := aM) m ∉ s i.castSucc := fun i => by
    have hlt : s i.castSucc < s i.succ := s.step i
    obtain ⟨q, hq1, hq2⟩ := SetLike.exists_of_lt hlt
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective aM q
    exact ⟨m, hq1, hq2⟩
  choose m hm1 hm2 using hwit
  let M₀ : Submodule R M := Submodule.span R (Set.range m)
  haveI : Module.Finite R M₀ :=
    Module.Finite.iff_fg.mpr ⟨Finset.univ.image m, by simp [M₀, Finset.coe_image]⟩
  -- K ⊗[R] M₀ injects into K ⊗[R] M (since K is flat over R)
  have hinj_tensor : Function.Injective (LinearMap.lTensor K M₀.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap M₀.subtype Subtype.val_injective
  let fK : (K ⊗[R] M₀) →ₗ[K] (K ⊗[R] M) :=
    { toFun := LinearMap.lTensor K M₀.subtype
      map_add' := map_add _
      map_smul' := fun q z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul c x => simp [TensorProduct.smul_tmul']
        | add x y ihx ihy => simp [smul_add, ihx, ihy] }
  have hfK_inj : Function.Injective fK := hinj_tensor
  haveI : Module.Finite K (K ⊗[R] M₀) := Module.Finite.of_injective fK hfK_inj
  have hrank_le : Module.finrank K (K ⊗[R] M₀) ≤ Module.finrank K (K ⊗[R] M) :=
    LinearMap.finrank_le_finrank_of_injective hfK_inj
  -- Pull back the strict chain s along φ : M₀ ⧸ (a • ⊤) →ₗ[R] M ⧸ aM
  let aM₀ : Submodule R M₀ := a • (⊤ : Submodule R M₀)
  let φ : (M₀ ⧸ aM₀) →ₗ[R] (M ⧸ aM) :=
    Submodule.mapQ aM₀ aM M₀.subtype (by
      rintro x ⟨y, _, rfl⟩
      exact ⟨(y : M), trivial, rfl⟩)
  let s₀ : LTSeries (Submodule R (M₀ ⧸ aM₀)) :=
    { length := s.length
      toFun := fun j => (s j).comap φ
      step := fun i => by
        refine lt_of_le_of_ne (Submodule.comap_mono (s.step i).le) ?_
        intro hEq
        have hmem : Submodule.Quotient.mk (p := aM₀) ⟨m i, Submodule.subset_span ⟨i, rfl⟩⟩ ∈
            (s i.succ).comap φ := hm1 i
        rw [← hEq] at hmem
        exact hm2 i hmem }
  have hs_le : (s.length : ℕ∞) ≤ Module.length R (M₀ ⧸ aM₀) := by
    rw [Module.length, WithBot.le_unbot_iff, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
    exact le_iSup (fun t : LTSeries (Submodule R (M₀ ⧸ aM₀)) => (t.length : ℕ∞)) s₀
  have hM₀_eq := length_quot_eq_of_finite (R := R) (M := M₀) hdim ha
  calc
    (s.length : ℕ∞) ≤ Module.length R (M₀ ⧸ aM₀) := hs_le
    _ = (Module.finrank K (K ⊗[R] M₀) : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) :=
          hM₀_eq
    _ ≤ (Module.finrank K (K ⊗[R] M) : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
          gcongr

end OMA.S_mo_293993.Proof

theorem OMA.solution : type_of% @OMA.S_mo_293993.main :=
  OMA.S_mo_293993.Proof.main_proof
