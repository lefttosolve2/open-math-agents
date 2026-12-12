import OMAStatements.S_mo_271189

open Function Metric Module Set Topology unitInterval
open scoped ContinuousMap RealInnerProductSpace
open OMA.S_mo_271189

noncomputable section

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X]

private theorem flip_ne_one : c₂Generator ≠ 1 := by decide

private theorem one_or_flip (g : C₂) : g = 1 ∨ g = c₂Generator := by
  change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
  generalize g.toAdd = a
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem flip_sphere (d : ℕ) (x : Sphere d) : c₂Generator • x = -x :=
  if_neg flip_ne_one

private theorem projection_quotient : IsQuotientMap (π X) :=
  isQuotientMap_quotient_mk'

private theorem projection_smul (g : C₂) (x : X) : π X (g • x) = π X x :=
  Quotient.sound ⟨g, rfl⟩

private theorem sphere_pathConnected (d : ℕ) (hd : 2 ≤ d) : PathConnectedSpace (Sphere d) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast (show 1 < d + 1 by omega)

private theorem quotient_homotopy_surjective [ContinuousConstSMul C₂ X] {d : ℕ} {f : C(Sphere d, X)} (hf : Equivariant f)
    (hall : ∀ g : C(Sphere d, X), Equivariant g → Surjective g)
    (cov : IsCoveringMap (π X)) {q : C(Projective d, Orbit X)}
    (hq : ∀ x, q (π (Sphere d) x) = π X (f x))
    {g : C(Projective d, Orbit X)} (hg : q.Homotopic g) : Surjective g := by
  obtain ⟨H⟩ := hg
  let F : C(I × Sphere d, Orbit X) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (π (Sphere d)))
  have F_zero (x : Sphere d) : F (0, x) = π X (f x) := by
    change H (0, π (Sphere d) x) = _
    rw [H.apply_zero, hq]
  let L := cov.liftHomotopy F f F_zero
  have lift_apply (t : I) (x : Sphere d) : π X (L (t, x)) = F (t, x) :=
    congr_fun (cov.liftHomotopy_lifts F f F_zero) (t, x)
  -- Both lifts of each time path start at the same point.
  have last_equivariant (x : Sphere d) : L (1, -x) = c₂Generator • L (1, x) := by
    have h₁ : Continuous (fun t : I => L (t, -x)) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have h₂ : Continuous (fun t : I => c₂Generator • L (t, x)) :=
      (continuous_const_smul c₂Generator).comp
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hproj : (π X) ∘ (fun t : I => L (t, -x)) =
        (π X) ∘ (fun t : I => c₂Generator • L (t, x)) := by
      funext t
      change π X (L (t, -x)) = π X (c₂Generator • L (t, x))
      rw [projection_smul, lift_apply, lift_apply]
      change H (t, π (Sphere d) (-x)) = H (t, π (Sphere d) x)
      rw [← flip_sphere, projection_smul]
    have hstart : L (0, -x) = c₂Generator • L (0, x) := by
      change cov.liftHomotopy F f F_zero (0, -x) = c₂Generator • cov.liftHomotopy F f F_zero (0, x)
      rw [cov.liftHomotopy_zero, cov.liftHomotopy_zero]
      exact hf x
    exact congr_fun (cov.eq_of_comp_eq h₁ h₂ hproj 0 hstart) 1
  let k : C(Sphere d, X) := L.comp ((ContinuousMap.const (Sphere d) (1 : I)).prodMk (ContinuousMap.id (Sphere d)))
  have hk : Surjective k := hall k last_equivariant
  intro y
  obtain ⟨z, rfl⟩ := (projection_quotient (X := X)).surjective y
  obtain ⟨x, hx⟩ := hk z
  refine ⟨π (Sphere d) x, ?_⟩
  rw [← hx]
  change g (π (Sphere d) x) = π X (L (1, x))
  rw [lift_apply]
  exact (H.apply_one _).symm

private theorem orbit_fundamentalGroup {d : ℕ} (hd : 2 ≤ d) {f : C(Sphere d, X)}
    (hf : Equivariant f) (cov : IsQuotientCoveringMap (π X) C₂) :
    ∃ x : X, ∃ χ : FundamentalGroup (Orbit X) (π X x) →* C₂ᵐᵒᵖ,
      Injective (FundamentalGroup.map (π X) x) ∧
      χ.ker = (FundamentalGroup.map (π X) x).range ∧
      ∃ γ : FundamentalGroup (Orbit X) (π X x), χ γ ≠ 1 ∧ γ * γ = 1 := by
  let := sphere_pathConnected d hd
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let pole : Sphere d := Classical.choice (inferInstance : Nonempty (Sphere d))
  let V := (ℝ ∙ (pole : E))ᗮ
  let : Fact (finrank ℝ E = d + 1) := ⟨by simp [E]⟩
  have hdV : finrank ℝ V = d :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere pole)
  let T := sphere (0 : V) 1
  let : PathConnectedSpace T := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere _ _ zero_le_one
    rw [← finrank_eq_rank, hdV]
    exact_mod_cast (show 1 < d by omega)
  -- The equator gives a path between antipodes in the complement of the pole.
  let a : T := Classical.choice (inferInstance : Nonempty T)
  let p : Path a (-a) := PathConnectedSpace.somePath a (-a)
  let p' : Path (-a) a := (p.map continuous_neg).cast rfl (neg_neg a).symm

  let e := stereographic (norm_eq_of_mem_sphere pole)
  let : ContractibleSpace e.target := by
    have he : e.target = (univ : Set V) := stereographic_target _
    rw [he]
    exact (convex_univ : Convex ℝ (univ : Set V)).contractibleSpace Set.univ_nonempty
  let : ContractibleSpace e.source := e.toHomeomorphSourceTarget.contractibleSpace
  have incl_mem (z : T) : ((z : V) : E) ∈ Sphere d := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_eq_of_mem_sphere z
  let j : C(T, Sphere d) :=
    { toFun := fun z => ⟨((z : V) : E), incl_mem z⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk incl_mem }
  have j_neg (z : T) : j (-z) = -j z := by
    apply Subtype.ext
    rfl
  have j_mem (z : T) : j z ∈ e.source := by
    change j z ≠ pole
    intro h
    have hz : (pole : E) ∈ V := by
      rw [← congrArg Subtype.val h]
      exact (z : V).property
    have hz' := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz)
    have hp := norm_eq_of_mem_sphere pole
    rw [real_inner_self_eq_norm_sq, hp] at hz'
    norm_num at hz'
  let j₀ : C(T, e.source) := ⟨fun z => ⟨j z, j_mem z⟩, j.continuous.subtype_mk j_mem⟩
  let F : C(T, Orbit X) := (π X).comp (f.comp j)
  let F₀ : C(e.source, Orbit X) :=
    (π X).comp (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have F_neg (z : T) : F (-z) = F z := by
    change π X (f (j (-z))) = π X (f (j z))
    rw [j_neg, hf, projection_smul]

  let x := f (j a)
  let δ : Path x (c₂Generator • x) :=
    ((p.map j.continuous).map f.continuous).cast rfl (by rw [j_neg, hf])
  let γ : Path (π X x) (π X x) :=
    (δ.map (π X).continuous).cast rfl (projection_smul c₂Generator x).symm
  let G : FundamentalGroup (Orbit X) (π X x) := FundamentalGroup.fromPath (.mk γ)
  let base : (π X) ⁻¹' {π X x} := ⟨x, rfl⟩
  let χ := cov.fundamentalGroupToMulOpposite base
  refine ⟨x, χ, cov.isCoveringMap.injective_path_homotopic_map x x, ?_, G, ?_, ?_⟩
  · rw [IsQuotientCoveringMap.ker_fundamentalGroupToMulOpposite,
        cov.ker_monodromyPerm base]
    have hmap : FundamentalGroup.mapOfEq (π X) (rfl : π X x = π X x) =
        FundamentalGroup.map (π X) x := by
      apply MonoidHom.ext
      intro loop
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    exact congrArg MonoidHom.range hmap
  · have hmon : cov.isCoveringMap.monodromy G base = ⟨c₂Generator • x, projection_smul c₂Generator x⟩ :=
      cov.isCoveringMap.monodromy_eq_of_map_eq (.mk δ) rfl
    intro h
    have heq := (cov.fundamentalGroupToMulOpposite_eq_one_iff (e := base)).mp h
    rw [hmon] at heq
    exact flip_ne_one (isCancelSMul_iff_eq_one_of_smul_eq.mp cov.isCancelSMul _ _
      (congrArg Subtype.val heq))
  · -- The concatenation projects to two traversals of the same loop.
    have hnull : ((p.trans p').map F.continuous).Homotopic (Path.refl (F a)) := by
      have h₀ := SimplyConnectedSpace.paths_homotopic ((p.trans p').map j₀.continuous)
        (Path.refl (j₀ a))
      have hpmap : ((p.trans p').map j₀.continuous).map F₀.continuous =
          (p.trans p').map F.continuous := by
        ext t
        rfl
      have hrefl : (Path.refl (j₀ a)).map F₀.continuous = Path.refl (F a) := by
        ext t
        rfl
      have hm := h₀.map F₀
      rwa [hpmap, hrefl] at hm
    have hconcat : (p.trans p').map F.continuous = γ.trans γ := by
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.cast_coe, γ, δ, p']
      split
      · rfl
      · exact F_neg _
    rw [FundamentalGroup.mul_def, FundamentalGroup.one_def]
    change (Path.Homotopic.Quotient.mk γ).trans (.mk γ) = .mk (Path.refl (F a))
    rw [← Path.Homotopic.Quotient.mk_trans, ← hconcat, Path.Homotopic.Quotient.eq]
    exact hnull

private theorem equivariant_restriction : EquivariantRestriction := by
  intro d hd X _ _ _ _ _ _ f hf hall
  let := sphere_pathConnected d hd
  let : PathConnectedSpace X := (hall f hf).pathConnectedSpace f.continuous
  have cov : IsQuotientCoveringMap (π X) C₂ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hconst : FactorsThrough ((π X).comp f) (π (Sphere d)) := by
    intro a b hab
    obtain ⟨g, hg⟩ := Quotient.eq''.mp hab
    rw [← hg]
    rcases one_or_flip g with rfl | rfl
    · simp
    · change π X (f (c₂Generator • b)) = π X (f b)
      rw [flip_sphere, hf, projection_smul]
  let q := projection_quotient.lift ((π X).comp f) hconst
  have hq (x : Sphere d) : q (π (Sphere d) x) = π X (f x) :=
    ContinuousMap.congr_fun (projection_quotient.lift_comp ((π X).comp f) hconst) x
  have hclass : ∀ g : C(Projective d, Orbit X), q.Homotopic g → Surjective g :=
    fun _ hg => quotient_homotopy_surjective hf hall cov.isCoveringMap hq hg
  refine ⟨inferInstance, projection_quotient.surjective.pathConnectedSpace (π X).continuous,
    ⟨q, hq, hclass⟩, ?_, ?_, orbit_fundamentalGroup hd hf cov⟩
  · intro u hu
    have hqu : q.Homotopic (u.comp q) := by simpa using hu.comp (.refl q)
    intro y
    obtain ⟨z, hz⟩ := hclass _ hqu y
    exact ⟨q z, hz⟩
  · intro u hu y
    have huf : Equivariant (u.comp f) := fun x => by
      change u (f (-x)) = c₂Generator • u (f x)
      rw [hf, hu]
    obtain ⟨z, hz⟩ := hall (u.comp f) huf y
    exact ⟨f z, hz⟩

private theorem lift_from_contractible {A E Z : Type*}
    [TopologicalSpace A] [ContractibleSpace A] [TopologicalSpace E] [TopologicalSpace Z]
    {p : E → Z} (hp : IsCoveringMap p) (hsurj : Surjective p) (q : C(A, Z)) :
    ∃ l : C(A, E), ∀ x, p (l x) = q x := by
  have hq : q.Nullhomotopic := by simpa using (id_nullhomotopic A).comp_right q
  obtain ⟨z, hz⟩ := hq
  obtain ⟨a, ha⟩ := hsurj z
  obtain ⟨H⟩ := hz.symm
  have h₀ (x : A) : H (0, x) = p ((ContinuousMap.const A a) x) :=
    (H.apply_zero x).trans ha.symm
  let l := hp.liftHomotopy H.toContinuousMap (ContinuousMap.const A a) h₀
  let slice : C(A, I × A) :=
    (ContinuousMap.const A (1 : I)).prodMk (ContinuousMap.id A)
  refine ⟨l.comp slice, fun x => ?_⟩
  exact (congr_fun (hp.liftHomotopy_lifts H.toContinuousMap
    (ContinuousMap.const A a) h₀) (1, x)).trans (H.apply_one x)

/-- A punctured sphere still meets every antipodal orbit. Any lift there is
invariant on the twice-punctured sphere when the deck group has no order-two element. -/
private theorem projective_nullhomotopic {d : ℕ} (hd : 2 ≤ d)
    {E Z G : Type*} [TopologicalSpace E] [ContractibleSpace E] [TopologicalSpace Z]
    [Group G] [MulAction G E] {p : E → Z} (hp : IsQuotientCoveringMap p G)
    (htwo : ∀ g : G, g * g = 1 → g = 1) (q : C(Projective d, Z)) :
    q.Nullhomotopic := by
  let := sphere_pathConnected d hd
  let D := EuclideanSpace ℝ (Fin (d + 1))
  let pole : Sphere d := Classical.choice (inferInstance : Nonempty (Sphere d))
  let V := (ℝ ∙ (pole : D))ᗮ
  let e := stereographic (norm_eq_of_mem_sphere pole)
  have hsource (x : Sphere d) : x ∈ e.source ↔ x ≠ pole := Iff.rfl
  have htarget : e.target = (univ : Set V) := stereographic_target _
  have hpole : -pole ≠ pole := by
    intro h
    have heq : -(pole : D) = (pole : D) := congrArg Subtype.val h
    have hsum : (2 : ℝ) • (pole : D) = 0 := by
      calc
        _ = (pole : D) + pole := two_smul ℝ _
        _ = -(pole : D) + pole := congrArg (· + (pole : D)) heq.symm
        _ = 0 := neg_add_cancel _
    exact ne_zero_of_mem_unit_sphere pole ((smul_eq_zero.mp hsum).resolve_left (by norm_num))
  have hneg : -pole ∈ e.source := (hsource _).mpr hpole
  have hzero : e (-pole) = 0 := stereographic_apply_neg pole
  let : ContractibleSpace e.target := by
    rw [htarget]
    exact (convex_univ : Convex ℝ (univ : Set V)).contractibleSpace Set.univ_nonempty
  let : ContractibleSpace e.source := e.toHomeomorphSourceTarget.contractibleSpace
  let W : Set (Sphere d) := e.source ∩ (fun x : Sphere d => -x) ⁻¹' e.source
  have hzero_iff (x : Sphere d) (hx : x ∈ e.source) : e x = 0 ↔ x = -pole := by
    rw [← hzero]
    exact ⟨e.injOn hx hneg, congrArg e⟩
  have hW : W = e.symm '' ({0}ᶜ : Set V) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨e x, ?_, e.left_inv hx⟩
      intro h
      have hxp := (hzero_iff x hx).mp h
      exact (hsource _).mp hx' (by
        change -x = pole
        rw [hxp, neg_neg])
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ e.target := by rw [htarget]; trivial
      have hx := e.map_target hy'
      refine ⟨hx, (hsource _).mpr ?_⟩
      intro h
      change -e.symm y = pole at h
      have heq : e.symm y = -pole := (neg_neg _).symm.trans (congrArg Neg.neg h)
      exact hy ((e.right_inv hy').symm.trans ((hzero_iff _ hx).mpr heq))
  let : Fact (finrank ℝ D = d + 1) := ⟨by simp [D]⟩
  have hdim : finrank ℝ V = d :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere pole)
  have hrank : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank, hdim]
    exact_mod_cast (show 1 < d by omega)
  let : PathConnectedSpace W := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    rw [hW]
    apply (isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : V)).image'
    exact e.continuousOn_invFun.mono (by rw [htarget]; exact subset_univ _)
  let i : C(W, e.source) :=
    ⟨fun x => ⟨x, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(W, e.source) :=
    ⟨fun x => ⟨-(x : Sphere d), x.2.2⟩,
      (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩
  let antipode (x : W) : W :=
    ⟨-(x : Sphere d), ⟨x.2.2, by
      change - -(x : Sphere d) ∈ e.source
      rw [neg_neg]
      exact x.2.1⟩⟩
  let P : C(e.source, Projective d) := (π (Sphere d)).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hπneg (x : Sphere d) : π (Sphere d) (-x) = π (Sphere d) x := by
    rw [← flip_sphere, projection_smul]
  have hPsurj : Surjective P := by
    intro y
    obtain ⟨x, rfl⟩ := (projection_quotient (X := Sphere d)).surjective y
    by_cases hx : x = pole
    · subst x
      exact ⟨⟨-pole, hneg⟩, hπneg pole⟩
    · exact ⟨⟨x, (hsource x).mpr hx⟩, rfl⟩
  let : ContinuousConstSMul C₂ (Sphere d) := ⟨fun g => by
    rcases one_or_flip g with rfl | rfl
    · simp only [one_smul]
      exact continuous_id
    · simpa only [flip_sphere] using
        (continuous_neg : Continuous (fun x : Sphere d => -x))⟩
  have hopen : IsOpenMap (π (Sphere d)) := isOpenMap_quotient_mk'_mul
  have hP : IsQuotientMap P :=
    (hopen.comp e.open_source.isOpenMap_subtype_val).isQuotientMap P.continuous hPsurj
  obtain ⟨l, hl⟩ := lift_from_contractible hp.isCoveringMap hp.surjective (q.comp P)
  have hfib (x : W) : p (l (j x)) = p (l (i x)) := by
    rw [hl, hl]
    exact congrArg q (hπneg x)
  let a : W := Classical.choice (inferInstance : Nonempty W)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hfib a)
  have hstep (x : W) : l (j x) = g • l (i x) := by
    have heq := hp.isCoveringMap.eq_of_comp_eq
      (l.continuous.comp j.continuous)
      ((hp.continuous_const_smul g).comp (l.continuous.comp i.continuous))
      (funext fun x => (hfib x).trans (hp.map_smul g).symm) a hg.symm
    exact congr_fun heq x
  have hsq : g * g = 1 := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mp hp.isCancelSMul _ (l (i a))
    rw [mul_smul, ← hstep a]
    have hi : i (antipode a) = j a := rfl
    have hj : j (antipode a) = i a := Subtype.ext (neg_neg _)
    have hback := hstep (antipode a)
    rw [hi, hj] at hback
    exact hback.symm
  have hfac : FactorsThrough l P := by
    intro x y hxy
    obtain ⟨b, hb⟩ := Quotient.eq''.mp
      (show π (Sphere d) (x : Sphere d) = π (Sphere d) (y : Sphere d) from hxy)
    rcases one_or_flip b with rfl | rfl
    · exact congrArg l (Subtype.ext (by simpa only [one_smul] using hb.symm))
    · have hxy' : (x : Sphere d) = -(y : Sphere d) := by
        simpa only [flip_sphere] using hb.symm
      have hm : -(y : Sphere d) ∈ e.source := hxy' ▸ x.property
      let z : W := ⟨y, ⟨y.property, hm⟩⟩
      have hj : j z = x := Subtype.ext hxy'.symm
      have hi : i z = y := rfl
      simpa only [htwo g hsq, one_smul, hi, hj] using hstep z
  let L := hP.lift l hfac
  have hL (x : e.source) : L (P x) = l x :=
    ContinuousMap.congr_fun (hP.lift_comp l hfac) x
  let pMap : C(E, Z) := ⟨p, hp.isCoveringMap.continuous⟩
  have heq : pMap.comp L = q := by
    ext y
    obtain ⟨x, rfl⟩ := hPsurj y
    change p (L (P x)) = q (P x)
    rw [hL, hl]
    rfl
  rw [← heq]
  have hLnull : L.Nullhomotopic := by simpa using (id_nullhomotopic E).comp_left L
  exact hLnull.comp_right pMap

private theorem exclude_covered_homotopy_type {d : ℕ} (hd : 2 ≤ d)
    {Y E Z G : Type*} [TopologicalSpace Y] [TopologicalSpace E] [ContractibleSpace E]
    [TopologicalSpace Z] [Group G] [MulAction G E] {p : E → Z}
    (hp : IsQuotientCoveringMap p G) (htwo : ∀ g : G, g * g = 1 → g = 1)
    (hG : Nontrivial G) {q : C(Projective d, Y)}
    (hall : ∀ g : C(Projective d, Y), q.Homotopic g → Surjective g) :
    IsEmpty (Y ≃ₕ Z) := by
  refine ⟨fun e => ?_⟩
  have hn := (projective_nullhomotopic hd hp htwo (e.toFun.comp q)).comp_right e.invFun
  obtain ⟨y, hy⟩ := hn
  have hcomp : q.Homotopic (e.invFun.comp (e.toFun.comp q)) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using
      e.left_inv.symm.comp (.refl q)
  have hconst := hall _ (hcomp.trans hy)
  have hy_eq (x : Y) : y = x := by
    obtain ⟨_, hx⟩ := hconst x
    exact hx
  have hid : ContinuousMap.id Y = ContinuousMap.const Y y :=
    ContinuousMap.ext fun x => (hy_eq x).symm
  let : ContractibleSpace Y := (contractible_iff_id_nullhomotopic Y).mpr ⟨y, hid ▸ .refl _⟩
  let : SimplyConnectedSpace Z := e.symm.simplyConnectedSpace
  let a : E := Classical.choice (inferInstance : Nonempty E)
  let base : p ⁻¹' {p a} := ⟨a, rfl⟩
  let := hG
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective base (MulOpposite.op g)
  rw [Subsingleton.elim γ 1, map_one] at hγ
  exact hg (MulOpposite.op_injective hγ.symm)

/-- The projective-space conclusion uses only surjectivity throughout the homotopy class. -/
theorem projective_homotopy_restriction {d : ℕ} (hd : 2 ≤ d)
    (Y : Type*) [TopologicalSpace Y] : ProjectiveRestriction d Y := by
  intro q hall
  let := sphere_pathConnected d hd
  let : PathConnectedSpace (Projective d) :=
    projection_quotient.surjective.pathConnectedSpace (π (Sphere d)).continuous
  refine ⟨(hall q (.refl q)).pathConnectedSpace q.continuous, ?_, ?_⟩
  · let G := AddSubgroup.zmultiples (1 : ℝ)
    have hp : IsQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) (Multiplicative G) :=
      (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _
    have htwo (g : Multiplicative G) (hg : g * g = 1) : g = 1 := by
      have heq := congrArg (fun h : Multiplicative G => (h.toAdd : ℝ)) hg
      change (g.toAdd : ℝ) + (g.toAdd : ℝ) = 0 at heq
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (g.toAdd : ℝ) = 0
      linarith
    have hG : Nontrivial (Multiplicative G) := by
      let g : G := ⟨1, AddSubgroup.mem_zmultiples _⟩
      refine ⟨⟨Multiplicative.ofAdd g, 1, fun h => ?_⟩⟩
      have h' := congrArg (fun k : Multiplicative G => (k.toAdd : ℝ)) h
      change (1 : ℝ) = 0 at h'
      norm_num at h'
    exact exclude_covered_homotopy_type hd hp htwo hG hall
  · intro Z _ E _ _ G _ _ p hp htwo hG
    exact exclude_covered_homotopy_type hd hp htwo hG hall

theorem OMA.solution : type_of% @OMA.S_mo_271189.main := by
  exact ⟨fun _ hd Y _ => projective_homotopy_restriction hd Y, equivariant_restriction⟩
