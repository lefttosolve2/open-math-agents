import OMAStatements.S_mo_472751

open scoped Manifold ContDiff BigOperators Topology Cardinal
open Set Filter OMA.S_mo_472751
namespace OMA.Flat

section FlatCharts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : Type*} [TopologicalSpace N] [AddCommGroup N]
variable (q : E →+ N)

lemma eq_add_locally (hq : IsLocalHomeomorph q) {X : Type*} {l : Filter X}
    {f g : X → E} {a b : E} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hab : q a = q b) (he : (q ∘ f) =ᶠ[l] (q ∘ g)) :
    f =ᶠ[l] fun y => g y + (a - b) := by
  obtain ⟨e, hx, heq⟩ := hq a
  have h1 := e.open_source.mem_nhds hx
  have h2 : b + (a - b) = a := by abel
  have h3 : q (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hc : Tendsto (fun y => g y + (a - b)) l (𝓝 (b + (a - b))) := hg.add tendsto_const_nhds
  have hb : ∀ᶠ y in l, g y + (a - b) ∈ e.source := hc (by rw [h2]; exact h1)
  filter_upwards [hf h1, hb, he] with y hy hz hyz
  apply e.injOn hy hz
  rw [← heq, map_add, h3, add_zero]
  exact hyz

variable [ChartedSpace E N]

lemma transition (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q)
    {p p' : N} {x : E} (hx : x ∈ ((chartAt E p).symm.trans (chartAt E p')).source) :
    ((chartAt E p') ∘ (chartAt E p).symm) =ᶠ[𝓝 x]
      fun y => y + ((chartAt E p') ((chartAt E p).symm x) - x) := by
  let e := chartAt E p'
  have hs : ∀ᶠ y in 𝓝 x, y ∈ ((chartAt E p).symm.trans e).source :=
    (((chartAt E p).symm.trans e).open_source.eventually_mem hx)
  have hc := (((chartAt E p).symm.trans e).continuousOn x hx).continuousAt hs
  have he : (q ∘ (e ∘ (chartAt E p).symm)) =ᶠ[𝓝 x] (q ∘ id) := by
    filter_upwards [hs] with y hy
    change y ∈ (chartAt E p).symm.source ∩ (chartAt E p).symm ⁻¹' e.source at hy
    change q (e ((chartAt E p).symm y)) = q y
    calc
      _ = (chartAt E p).symm y := by rw [← hchart p']; exact e.left_inv hy.2
      _ = _ := congrFun (hchart p) y
  exact eq_add_locally q hq hc continuousAt_id he.eq_of_nhds he

lemma flatManifold (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q)
    (hatlas : atlas E N = Set.range (chartAt E : N → _)) : IsManifold (𝓘(ℝ, E)) ∞ N := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  rw [hatlas] at he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  intro x hx
  have hh := transition q hq hchart (p := p) (p' := p') (x := x) hx.1
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hh).contDiffWithinAt

abbrev I := Icc (0 : ℝ) 1
abbrev J := Ioo (0 : ℝ) 1
lemma zI : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
lemma oI : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
noncomputable abbrev diff (γ : ℝ → N) (t : ℝ) : ℝ →L[ℝ] E := mfderivWithin (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) γ I t

lemma atlasDeriv {γ : ℝ → N} {t : ℝ} {d : ℝ →L[ℝ] E} :
    HasMFDerivWithinAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) γ I t d ↔
    ContinuousWithinAt γ I t ∧ HasFDerivWithinAt ((chartAt E (γ t)) ∘ γ) d I t := by
  unfold HasMFDerivWithinAt
  change _ ∧ HasFDerivWithinAt _ _ (I ∩ range (id : ℝ → ℝ)) t ↔ _
  rw [range_id, inter_univ]
  rfl

lemma atlasSmooth {γ : ℝ → N} {t : ℝ} {n : WithTop ℕ∞} :
    ContMDiffWithinAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) n γ I t ↔
    ContinuousWithinAt γ I t ∧ ContDiffWithinAt ℝ n ((chartAt E (γ t)) ∘ γ) I t := by
  rw [contMDiffWithinAt_iff]
  change _ ∧ ContDiffWithinAt ℝ n _ (I ∩ range (id : ℝ → ℝ)) t ↔ _
  rw [range_id, inter_univ]
  rfl

lemma flatCurve (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q)
    {γ : ℝ → N} {Γ : ℝ → E} {t : ℝ} (ht : t ∈ I) (hγ : ContinuousWithinAt γ I t)
    (hΓ : ContinuousWithinAt Γ I t) (hl : EqOn (q ∘ Γ) γ I) :
    ((chartAt E (γ t)) ∘ γ) =ᶠ[𝓝[I] t] fun s => Γ s + (chartAt E (γ t) (γ t) - Γ t) := by
  let e := chartAt E (γ t)
  have hm := mem_chart_source E (γ t)
  have he : ContinuousAt e (γ t) := (e.continuousOn _ hm).continuousAt (e.open_source.mem_nhds hm)
  have hk : q (e (γ t)) = γ t := by rw [← hchart (γ t)]; exact e.left_inv hm
  apply eq_add_locally q hq (he.comp_continuousWithinAt hγ) hΓ (hk.trans (hl ht).symm)
  filter_upwards [hγ (e.open_source.mem_nhds hm), self_mem_nhdsWithin] with s hs hs'
  change q (e (γ s)) = q (Γ s)
  rw [show q (Γ s) = γ s from hl hs', ← hchart (γ t)]
  exact e.left_inv hs

lemma recoverDeriv {γ : ℝ → N} {Γ : ℝ → E} {t : ℝ} {c : E}
    (ht : t ∈ I) (hγ : ContMDiffWithinAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) 1 γ I t)
    (h : ((chartAt E (γ t)) ∘ γ) =ᶠ[𝓝[I] t] fun s => Γ s + c) :
    HasFDerivWithinAt Γ (diff γ t) I t := by
  have hd : HasFDerivWithinAt ((chartAt E (γ t)) ∘ γ) (diff γ t) I t :=
    (atlasDeriv.mp (hγ.mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt).2
  have hp : t ∈ {s | Γ s + c = ((chartAt E (γ t)) ∘ γ) s} := mem_of_mem_nhdsWithin ht h.symm
  have hd' := hd.congr_of_eventuallyEq h.symm hp
  simpa only [add_sub_cancel_right] using hd'.sub_const c

lemma sendDeriv {Γ : ℝ → E} {t : ℝ} {d : ℝ →L[ℝ] E} {c : E}
    (ht : t ∈ I) (hc : ContinuousWithinAt (q ∘ Γ) I t) (hd : HasFDerivWithinAt Γ d I t)
    (h : ((chartAt E ((q ∘ Γ) t)) ∘ (q ∘ Γ)) =ᶠ[𝓝[I] t] fun s => Γ s + c) :
    diff (q ∘ Γ) t = d := by
  have hp : t ∈ {s | ((chartAt E ((q ∘ Γ) t)) ∘ (q ∘ Γ)) s = Γ s + c} := mem_of_mem_nhdsWithin ht h
  have hm : HasMFDerivWithinAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) (q ∘ Γ) I t d :=
    atlasDeriv.mpr ⟨hc, (hd.add_const c).congr_of_eventuallyEq h hp⟩
  exact hm.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)

variable [IsManifold (𝓘(ℝ, E)) ∞ N]

lemma flatCoord (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q)
    {p p' z : N} (hp : z ∈ (chartAt E p).source) (hp' : z ∈ (chartAt E p').source) :
    tangentCoordChange (𝓘(ℝ, E)) p p' z = ContinuousLinearMap.id ℝ E := by
  have hx : chartAt E p z ∈ ((chartAt E p).symm.trans (chartAt E p')).source := by
    refine ⟨(chartAt E p).map_source hp, ?_⟩
    change (chartAt E p).symm (chartAt E p z) ∈ (chartAt E p').source
    rwa [(chartAt E p).left_inv hp]
  have hh := transition q hq hchart (p := p) (p' := p') hx
  rw [tangentCoordChange_def]
  change fderivWithin ℝ (chartAt E p' ∘ (chartAt E p).symm) (range (id : E → E)) (chartAt E p z) = _
  rw [range_id, fderivWithin_univ]
  exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hh).fderiv

lemma flatChartSnd (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q)
    {p z : TangentBundle (𝓘(ℝ, E)) N} (hz : z ∈ (chartAt (ModelProd E E) p).source) :
    (chartAt (ModelProd E E) p z).2 = z.snd := by
  rw [TangentBundle.chartAt]
  change (trivializationAt E (TangentSpace (𝓘(ℝ, E))) p.proj z).2 = z.snd
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange (𝓘(ℝ, E)) z.proj p.proj z.proj z.snd = z.snd
  rw [flatCoord q hq hchart (mem_chart_source E _) (TangentBundle.mem_chart_source_iff z p |>.mp hz)]
  rfl

lemma flatSnd (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q) :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun z : TangentBundle (𝓘(ℝ, E)) N => (z.snd : E)) := by
  intro p
  have hh := contMDiffAt_extChartAt (I := (𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (n := ∞) (x := p)
  have hS : ContMDiff (𝓘(ℝ,E × E)) (𝓘(ℝ,E)) ∞ (Prod.snd : E × E → E) :=
    (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff
  apply (hS.contMDiffAt.comp p hh).congr_of_eventuallyEq
  filter_upwards [(chartAt (ModelProd E E) p).open_source.eventually_mem (mem_chart_source _ p)] with z hz
  exact (flatChartSnd q hq hchart hz).symm

lemma flatSection (hq : IsLocalHomeomorph q) (hchart : ∀ p : N, ⇑(chartAt E p).symm = q) (w : E) :
    Continuous (fun p : N => (⟨p, w⟩ : TangentBundle (𝓘(ℝ,E)) N)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let v : TangentBundle (𝓘(ℝ,E)) N := ⟨p,w⟩
  let e := chartAt (ModelProd E E) v
  let d := chartAt E p
  have hp := mem_chart_source E p
  have hv := mem_chart_source (ModelProd E E) v
  have hd : ContinuousAt d p := (d.continuousOn p hp).continuousAt (d.open_source.mem_nhds hp)
  have hval : (d p,w) = e v := Prod.ext rfl (flatChartSnd q hq hchart hv).symm
  have he : ContinuousAt e.symm (d p,w) := by
    rw [hval]
    exact (e.symm.continuousOn _ (e.map_source hv)).continuousAt (e.open_target.mem_nhds (e.map_source hv))
  have hpair : ContinuousAt (fun z : N => (d z,w)) p := hd.prodMk continuousAt_const
  have hcomp := he.comp (f := fun z : N => (d z,w)) (x := p) hpair
  apply hcomp.congr
  filter_upwards [d.open_source.eventually_mem hp] with z hz
  have hz' : (⟨z,w⟩ : TangentBundle (𝓘(ℝ,E)) N) ∈ e.source := (TangentBundle.mem_chart_source_iff _ _).mpr hz
  have hh : (d z,w) = e ⟨z,w⟩ := Prod.ext rfl (flatChartSnd q hq hchart hz').symm
  change e.symm (d z,w) = (⟨z,w⟩ : TangentBundle (𝓘(ℝ,E)) N)
  rw [hh, e.left_inv hz']
end FlatCharts

universe u v
abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin (k + 2 + 1))
abbrev Raw (k : ℕ) := ℝ × ℝ × ℝ × (Fin k → ℝ)
abbrev C := AddCircle (1 : ℝ)
abbrev Base (k : ℕ) := ℝ × C × C × (Fin k → ℝ)
abbrev M (k : ℕ) := ULift.{u} (Base k)
instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unc {k : ℕ} (x : Raw k) : Fin (k+2+1) → ℝ := Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2.1 x.2.2.2))

noncomputable def repr (k : ℕ) : Euc k ≃ₗ[ℝ] Raw k where
  toFun x := (x 0, x (0 : Fin (k+2)).succ, x (0 : Fin (k+1)).succ.succ, fun i => x i.succ.succ.succ)
  invFun x := WithLp.toLp 2 (unc x)
  left_inv x := by
    apply WithLp.ofLp_injective
    funext i
    change unc (x 0, x (0 : Fin (k+2)).succ, x (0 : Fin (k+1)).succ.succ, fun i : Fin k => x i.succ.succ.succ) i = x i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i <;>
      simp only [unc, Fin.cons_zero, Fin.cons_succ]
  right_inv x := by
    change (unc x 0, unc x (0 : Fin (k+2)).succ, unc x (0 : Fin (k+1)).succ.succ,
      fun i : Fin k => unc x i.succ.succ.succ) = x
    simp only [unc, Fin.cons_zero, Fin.cons_succ]
  map_add' x y := rfl
  map_smul' a x := rfl

noncomputable def reprC (k : ℕ) : Euc k ≃L[ℝ] Raw k := (repr k).toContinuousLinearEquiv
noncomputable def cq : ℝ →+ C := QuotientAddGroup.mk' _
noncomputable def bq (k : ℕ) : Raw k →+ Base k :=
  (AddMonoidHom.id ℝ).prodMap (cq.prodMap (cq.prodMap (AddMonoidHom.id _)))
noncomputable def cover (k : ℕ) : Euc k →+ M k :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp ((bq k).comp (repr k).toAddMonoidHom)

lemma ihProd {A B D F : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [TopologicalSpace F] {f : A → B} {g : D → F} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨e, hx, he⟩ := hf x.1
  obtain ⟨d, hy, hd⟩ := hg x.2
  exact ⟨e.prod d, ⟨hx,hy⟩, by rw [he,hd]; rfl⟩

lemma ihCover (k : ℕ) : IsLocalHomeomorph (cover k : Euc k → M k) := by
  have hc : IsLocalHomeomorph cq := AddCircle.isLocalHomeomorph_coe 1
  have hi {X : Type} [TopologicalSpace X] : IsLocalHomeomorph (id : X → X) := (Homeomorph.refl X).isLocalHomeomorph
  have hb : IsLocalHomeomorph (bq k) := ihProd hi (ihProd hc (ihProd hc hi))
  intro x
  obtain ⟨e, hx, he⟩ := hb (repr k x)
  exact ⟨((reprC k).toHomeomorph.toOpenPartialHomeomorph.trans e).transHomeomorph Homeomorph.ulift.symm,
    ⟨mem_univ _, hx⟩, by funext y; exact congrArg ULift.up (congrFun he (repr k y))⟩

lemma surCover (k : ℕ) : Function.Surjective (cover k : Euc k → M k) := by
  rintro ⟨t,x,y,z⟩
  obtain ⟨x, rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective cq) x
  obtain ⟨y, rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective cq) y
  refine ⟨(repr k).symm (t,x,y,z), ?_⟩
  change ULift.up (bq k (repr k ((repr k).symm (t,x,y,z)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

noncomputable instance (k : ℕ) : ChartedSpace (Euc k) (M k) := (ihCover k).chartedSpace (surCover k)
lemma chartInv (k : ℕ) (p : M k) : ⇑(chartAt (Euc k) p).symm = cover k := by
  funext x
  apply congrFun ((ihCover k).localInverseAt_symm _)
lemma chartRange (k : ℕ) : atlas (Euc k) (M k) = range (chartAt (Euc k) : M k → _) := rfl
instance (k : ℕ) : ConnectedSpace (M k) := (surCover k).connectedSpace (ihCover k).continuous
instance (k : ℕ) : IsManifold (𝓘(ℝ,Euc k)) ∞ (M k) :=
  flatManifold (cover k) (ihCover k) (chartInv k) (chartRange k)

lemma liftC (γ : C(unitInterval, C)) : ∃ Γ : C(unitInterval, ℝ), ∀ t, cq (Γ t) = γ t := by
  obtain ⟨x, hx⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective cq) (γ 0)
  obtain ⟨Γ, hΓ, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts γ x hx.symm
  exact ⟨Γ, congrFun hΓ⟩

lemma liftCover (k : ℕ) {γ : ℝ → M k} (hγ : ContinuousOn γ I) :
    ∃ Γ : ℝ → Euc k, Continuous Γ ∧ EqOn ((cover k) ∘ Γ) γ I := by
  let δ : C(unitInterval, Base k) := ⟨ULift.down ∘ γ ∘ Subtype.val,
    Homeomorph.ulift.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hγ)⟩
  let δx : C(unitInterval, C) := ⟨fun t => (δ t).2.1, δ.continuous.snd.fst⟩
  let δy : C(unitInterval, C) := ⟨fun t => (δ t).2.2.1, δ.continuous.snd.snd.fst⟩
  obtain ⟨X, hX⟩ := liftC δx
  obtain ⟨Y, hY⟩ := liftC δy
  let G : unitInterval → Raw k := fun t => ((δ t).1, X t, Y t, (δ t).2.2.2)
  have hG : Continuous G := δ.continuous.fst.prodMk (X.continuous.prodMk (Y.continuous.prodMk δ.continuous.snd.snd.snd))
  let pr := projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨(reprC k).symm ∘ G ∘ pr, (reprC k).symm.continuous.comp (hG.comp continuous_projIcc), ?_⟩
  intro t ht
  have hp : pr t = ⟨t,ht⟩ := projIcc_of_mem zero_le_one ht
  change ULift.up (bq k (reprC k ((reprC k).symm (G (pr t))))) = γ t
  rw [ContinuousLinearEquiv.apply_symm_apply, hp]
  apply ULift.ext
  change ((δ ⟨t,ht⟩).1, cq (X ⟨t,ht⟩), cq (Y ⟨t,ht⟩), (δ ⟨t,ht⟩).2.2.2) = δ ⟨t,ht⟩
  rw [hX,hY]
  rfl

noncomputable def skew (k : ℕ) : Raw k ≃ₗ[ℝ] Raw k where
  toFun x := (x.1 + x.2.1, x.1 - x.2.1, x.2.2.1 - Real.sqrt 2 * x.2.1, x.2.2.2)
  invFun x := ((x.1 + x.2.1) / 2, (x.1 - x.2.1) / 2, x.2.2.1 + Real.sqrt 2 * ((x.1 - x.2.1) / 2), x.2.2.2)
  left_inv x := by rcases x with ⟨a,b,c,z⟩; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, trivial⟩
  right_inv x := by rcases x with ⟨a,b,c,z⟩; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, trivial⟩
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, trivial⟩
  map_smul' a x := by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, RingHom.id_apply]; exact ⟨by ring, by ring, by ring, trivial⟩

noncomputable def frame (k : ℕ) : Euc k ≃ₗ[ℝ] (Fin (k+2+1) → ℝ) :=
  (repr k).trans ((skew k).trans ((repr k).symm.trans (WithLp.linearEquiv 2 ℝ _)))
lemma frame_def (k : ℕ) (v : Euc k) : frame k v = unc (skew k (repr k v)) := rfl
noncomputable def fcoord (k : ℕ) (i : Fin (k+2+1)) : Euc k →L[ℝ] ℝ :=
  ((LinearMap.proj i).comp (frame k).toLinearMap).toContinuousLinearMap
noncomputable def lor (k : ℕ) : Euc k →L[ℝ] Euc k →L[ℝ] ℝ :=
  -((fcoord k 0).smulRight (fcoord k 0)) + ∑ i : Fin (k+2), (fcoord k i.succ).smulRight (fcoord k i.succ)
lemma lor_eval (k : ℕ) (v w : Euc k) : lor k v w =
    -(frame k v 0 * frame k w 0) + ∑ i : Fin (k+2), frame k v i.succ * frame k w i.succ := by simp [lor, fcoord]
noncomputable def tim (k : ℕ) : Euc k := (frame k).symm (Fin.cons 1 0)
lemma lor_tim (k : ℕ) (v : Euc k) : lor k v (tim k) = -((repr k v).1 + (repr k v).2.1) := by
  rw [lor_eval]
  simp only [tim, LinearEquiv.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, mul_one, frame_def k v, unc]
  rfl
lemma lor_self (k : ℕ) (v : Euc k) : lor k v v =
    -4 * (repr k v).1 * (repr k v).2.1 + ((repr k v).2.2.1 - Real.sqrt 2 * (repr k v).2.1)^2 +
      ∑ i : Fin k, ((repr k v).2.2.2 i)^2 := by
  rw [lor_eval, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [frame_def, unc, Fin.cons_zero, Fin.cons_succ, ← pow_two]
  change -(((repr k v).1+(repr k v).2.1)^2) + (((repr k v).1-(repr k v).2.1)^2 +
    (((repr k v).2.2.1-Real.sqrt 2*(repr k v).2.1)^2 + (∑ i : Fin k, ((repr k v).2.2.2 i)^2))) = _
  ring

noncomputable def g (k : ℕ) : MetricField (k+2) (M k) := fun _ => lor k
noncomputable def T (k : ℕ) : TimeField (k+2) (M k) := fun _ => tim k
lemma oriented (k : ℕ) : IsTimeOrientedLorentzian (g k) (T k) := by
  refine ⟨fun _ => ⟨frame k, lor_eval k⟩, ?_, flatSection (cover k) (ihCover k) (chartInv k) _, ?_⟩
  · have hl : ContDiff ℝ ∞ (fun v : Euc k => lor k v v) := (lor k).contDiff.clm_apply contDiff_id
    exact hl.contMDiff.comp (flatSnd (cover k) (ihCover k) (chartInv k))
  · intro p
    change lor k (tim k) (tim k) < 0
    rw [lor_eval]
    simp [tim]

lemma slope {f d : ℝ → ℝ} (hc : ContinuousOn f I) (hd : ∀ t ∈ J, HasDerivAt f (d t) t) :
    ∃ t ∈ J, d t = f 1 - f 0 := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f zero_lt_one hc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  refine ⟨t, ht, ?_⟩
  rwa [(hd t ht).deriv, sub_zero, div_one] at he

lemma sign_time {a b s : ℝ} (hs : 0 ≤ s) (h : -4*a*b+s ≤ 0) (hx : 0 < a+b) : 0 ≤ a := by
  have hab : 0 ≤ a*b := by linarith
  rcases mul_nonneg_iff.mp hab with h' | h'
  · exact h'.1
  · linarith [h'.1,h'.2]

lemma time_pos (k : ℕ) (v : Euc k) (h : lor k v v < 0) (ht : lor k v (tim k) < 0) : 0 < (repr k v).1 := by
  rw [lor_self] at h
  rw [lor_tim] at ht
  have hs : 0 ≤ (∑ i : Fin k, ((repr k v).2.2.2 i)^2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp := sign_time (add_nonneg (sq_nonneg ((repr k v).2.2.1 - Real.sqrt 2 * (repr k v).2.1)) hs) (by linarith) (by linarith : 0 < (repr k v).1 + (repr k v).2.1)
  by_contra! hh
  have hz : (repr k v).1 = 0 := le_antisymm hh hp
  rw [hz] at h
  nlinarith [sq_nonneg ((repr k v).2.2.1 - Real.sqrt 2 * (repr k v).2.1)]

lemma travel {k : ℕ} {a b c : ℝ → ℝ} {z : Fin k → ℝ → ℝ} {da db dc : ℝ → ℝ} {dz : Fin k → ℝ → ℝ}
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (hc : ContinuousOn c I) (hz : ∀ i, ContinuousOn (z i) I)
    (hda : ∀ t ∈ J, HasDerivAt a (da t) t) (hdb : ∀ t ∈ J, HasDerivAt b (db t) t)
    (hdc : ∀ t ∈ J, HasDerivAt c (dc t) t) (hdz : ∀ i, ∀ t ∈ J, HasDerivAt (z i) (dz i t) t)
    (h : ∀ t ∈ J, -4 * da t * db t + (dc t - Real.sqrt 2 * db t)^2 + ∑ i, (dz i t)^2 ≤ 0)
    (ht : ∀ t ∈ J, 0 < da t + db t) :
    a 0 < a 1 ∨ (a 1 = a 0 ∧ 0 < b 1 - b 0 ∧ c 1 - c 0 = Real.sqrt 2 * (b 1 - b 0) ∧ ∀ i, z i 1 = z i 0) := by
  have han (t : ℝ) (ht' : t ∈ J) : 0 ≤ da t := by
    have hs : 0 ≤ ∑ i, (dz i t)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact sign_time (add_nonneg (sq_nonneg (dc t - Real.sqrt 2 * db t)) hs) (by linarith [h t ht']) (ht t ht')
  have hmon : MonotoneOn a I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) ha
    · rw [interior_Icc]; exact fun t ht => (hda t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hda t ht).deriv]; exact han t ht
  rcases (hmon zI oI zero_le_one).lt_or_eq with hp | hp
  · exact Or.inl hp
  right
  refine ⟨hp.symm, ?_⟩
  have haz (t : ℝ) (ht : t ∈ J) : da t = 0 := by
    have he : a =ᶠ[𝓝 t] fun _ => a 0 := by
      filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs
      exact le_antisymm ((hmon (Ioo_subset_Icc_self hs) oI hs.2.le).trans_eq hp.symm)
        (hmon zI (Ioo_subset_Icc_self hs) hs.1.le)
    exact ((hda t ht).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (a 0))
  have hpos (t : ℝ) (ht' : t ∈ J) : 0 < db t := by simpa [haz t ht'] using ht t ht'
  have hzero (t : ℝ) (ht' : t ∈ J) : dc t - Real.sqrt 2 * db t = 0 ∧ ∀ i, dz i t = 0 := by
    have hs := h t ht'
    rw [haz t ht'] at hs
    have s : 0 ≤ ∑ i, (dz i t)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have e : ∑ i, (dz i t)^2 = 0 := by nlinarith [sq_nonneg (dc t - Real.sqrt 2 * db t)]
    refine ⟨by nlinarith, ?_⟩
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (dz i t))).mp e i (Finset.mem_univ i)
    nlinarith
  obtain ⟨t, ht', hh⟩ := slope hb hdb
  refine ⟨hh ▸ hpos t ht', ?_, ?_⟩
  · obtain ⟨s, hs, he⟩ := slope (hc.sub (continuousOn_const.mul hb)) (fun t ht' => (hdc t ht').sub ((hdb t ht').const_mul (Real.sqrt 2)))
    change dc s - Real.sqrt 2 * db s = (c 1 - Real.sqrt 2 * b 1) - (c 0 - Real.sqrt 2 * b 0) at he
    linarith [(hzero s hs).1]
  · intro i
    obtain ⟨s, hs, he⟩ := slope (hz i) (hdz i)
    linarith [(hzero s hs).2 i]

lemma floorTravel {k : ℕ} (a b c : ℝ) (z : Fin k → ℝ) (ha : 0 < a) :
    ∃ (m n : ℤ), -4*a*(b+m) + ((c+n) - Real.sqrt 2*(b+m))^2 + ∑ i, (z i)^2 < 0 ∧ 0 < a + (b+m) := by
  let S := ∑ i, (z i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨m, hm⟩ := exists_int_gt ((1+S)/(4*a) - b)
  have hh : (1+S)/(4*a) < b + m := by linarith
  have hp : 0 < 4*a := by positivity
  have ht := (div_lt_iff₀ hp).mp hh
  let d := Real.sqrt 2 * (b+m) - c
  refine ⟨m, ⌊d⌋, ?_, ?_⟩
  · have hl := Int.floor_le d
    have hu := Int.lt_floor_add_one d
    have hsq : (c + (⌊d⌋ : ℝ) - Real.sqrt 2 * (b+m))^2 ≤ 1 := by
      rw [show c + (⌊d⌋ : ℝ) - Real.sqrt 2 * (b+m) = (⌊d⌋ : ℝ) - d by dsimp [d]; ring]
      nlinarith [mul_nonneg (show 0 ≤ d - (⌊d⌋ : ℝ) by linarith) (show 0 ≤ 1 - (d - (⌊d⌋ : ℝ)) by linarith)]
    dsimp [S] at ht
    linarith
  · have : 0 < (1+S)/(4*a) := div_pos (by linarith) hp
    linarith

lemma cqInt (n : ℤ) : cq n = 0 := by
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp [zsmul_eq_mul]⟩
lemma nullInt {a b : ℝ} (h1 : cq a = 0) (h2 : cq b = 0) (ha : 0 < a) (hb : b = Real.sqrt 2 * a) : False := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
  simp [zsmul_eq_mul] at hm hn
  have h : Irrational ((n : ℝ) / (m : ℝ)) := by
    rw [hm, hn, hb, mul_div_cancel_right₀ _ ha.ne']
    exact irrational_sqrt_two
  exact Int.not_irrational n ((irrational_div_intCast_iff).mp h).2

def tm {k : ℕ} (p : M k) : ℝ := p.down.1
lemma tm_cover {k : ℕ} (v : Euc k) : tm (cover k v) = (repr k v).1 := rfl

noncomputable abbrev vel {k : ℕ} (γ : ℝ → M k) (t : ℝ) : ℝ →L[ℝ] Euc k := diff γ t
lemma liftSmooth {k : ℕ} {γ : ℝ → M k} (hγ : ContMDiffOn (𝓘(ℝ,ℝ)) (𝓡 (k+2+1)) 1 γ I) :
    ∃ Γ : ℝ → Euc k, Continuous Γ ∧ EqOn (cover k ∘ Γ) γ I ∧
      ∀ t ∈ J, HasFDerivAt Γ (vel γ t) t := by
  obtain ⟨Γ, hΓ, hl⟩ := liftCover k hγ.continuousOn
  refine ⟨Γ, hΓ, hl, ?_⟩
  intro t ht
  have hm := Ioo_subset_Icc_self ht
  have he := flatCurve (cover k) (ihCover k) (chartInv k) hm (hγ t hm).continuousWithinAt hΓ.continuousAt.continuousWithinAt hl
  have hnh : I ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) (show J ⊆ I from Ioo_subset_Icc_self)
  exact (recoverDeriv hm (hγ t hm) he).hasFDerivAt hnh

lemma readDeriv {k : ℕ} {Γ : ℝ → Euc k} {d : ℝ →L[ℝ] Euc k} {t : ℝ} (h : HasFDerivAt Γ d t) (L : Raw k →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (repr k (Γ s))) (L (repr k (d 1))) t :=
  ((L.comp (reprC k).toContinuousLinearMap).hasFDerivAt.comp t h).hasDerivAt

abbrev A (k : ℕ) := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × (Fin k → ℝ))
abbrev B (k : ℕ) := (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ _)
abbrev D (k : ℕ) := ((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)).comp (ContinuousLinearMap.snd ℝ ℝ _)
abbrev Z (k : ℕ) (i : Fin k) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp
  (ContinuousLinearMap.snd ℝ ℝ _)).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

noncomputable def nullVec (k : ℕ) (s : ℝ) : Euc k := (repr k).symm (0,s,Real.sqrt 2 * s,0)
lemma null_add (k : ℕ) (a b : ℝ) : nullVec k (a+b) = nullVec k a + nullVec k b := by
  unfold nullVec
  rw [← map_add]
  congr 1
  simp [mul_add]

lemma weakPiece {k : ℕ} {γ : ℝ → M k} (hγ : ContMDiffOn (𝓘(ℝ,ℝ)) (𝓡 (k+2+1)) 1 γ I)
    (hv : ∀ t ∈ I, lor k (vel γ t 1) (vel γ t 1) ≤ 0 ∧ lor k (vel γ t 1) (tim k) < 0) :
    tm (γ 0) < tm (γ 1) ∨ (tm (γ 1) = tm (γ 0) ∧ ∃ s > 0, γ 1 = γ 0 + cover k (nullVec k s)) := by
  obtain ⟨Γ, hΓ, hl, hd⟩ := liftSmooth hγ
  have hR := (reprC k).continuous.comp hΓ
  have ht0 : tm (γ 0) = (repr k (Γ 0)).1 := (congrArg tm (hl zI)).symm
  have ht1 : tm (γ 1) = (repr k (Γ 1)).1 := (congrArg tm (hl oI)).symm
  rw [ht0,ht1]
  have hz (i : Fin k) : Continuous (fun t => (repr k (Γ t)).2.2.2 i) := (continuous_apply i).comp hR.snd.snd.snd
  rcases travel hR.fst.continuousOn hR.snd.fst.continuousOn hR.snd.snd.fst.continuousOn (fun i => (hz i).continuousOn)
    (fun t ht => readDeriv (hd t ht) (A k)) (fun t ht => readDeriv (hd t ht) (B k))
    (fun t ht => readDeriv (hd t ht) (D k)) (fun i t ht => readDeriv (hd t ht) (Z k i))
    (fun t ht => (lor_self k _ ▸ (hv t (Ioo_subset_Icc_self ht)).1))
    (fun t ht => neg_lt_zero.mp (lor_tim k _ ▸ (hv t (Ioo_subset_Icc_self ht)).2)) with hs | ⟨ha,hb,hc,hz⟩
  · exact Or.inl hs
  refine Or.inr ⟨ha, _, hb, ?_⟩
  change γ 1 = γ 0 + cover k (nullVec k ((repr k (Γ 1)).2.1 - (repr k (Γ 0)).2.1))
  have hdisp : Γ 1 - Γ 0 = nullVec k ((repr k (Γ 1)).2.1 - (repr k (Γ 0)).2.1) := by
    apply (repr k).injective
    rw [map_sub, nullVec, LinearEquiv.apply_symm_apply]
    refine Prod.ext (sub_eq_zero.mpr ha) (Prod.ext rfl (Prod.ext hc ?_))
    funext i
    exact sub_eq_zero.mpr (hz i)
  have h0 : cover k (Γ 0) = γ 0 := hl zI
  have h1 : cover k (Γ 1) = γ 1 := hl oI
  rw [← hdisp, map_sub, h0, h1]
  abel

lemma strongPiece {k : ℕ} {γ : ℝ → M k} (hγ : ContMDiffOn (𝓘(ℝ,ℝ)) (𝓡 (k+2+1)) 1 γ I)
    (hv : ∀ t ∈ I, lor k (vel γ t 1) (vel γ t 1) < 0 ∧ lor k (vel γ t 1) (tim k) < 0) : tm (γ 0) < tm (γ 1) := by
  obtain ⟨Γ, hΓ, hl, hd⟩ := liftSmooth hγ
  obtain ⟨t, ht, he⟩ := slope ((reprC k).continuous.comp hΓ).fst.continuousOn (fun t ht => readDeriv (hd t ht) (A k))
  have hp := time_pos k _ (hv t (Ioo_subset_Icc_self ht)).1 (hv t (Ioo_subset_Icc_self ht)).2
  have ht0 : tm (γ 0) = (repr k (Γ 0)).1 := (congrArg tm (hl zI)).symm
  have ht1 : tm (γ 1) = (repr k (Γ 1)).1 := (congrArg tm (hl oI)).symm
  rw [ht0,ht1]
  change (repr k (vel γ t 1)).1 = (repr k (Γ 1)).1 - (repr k (Γ 0)).1 at he
  linarith

lemma causal (k : ℕ) : IsCausal (g k) (T k) := by
  let R : M k → M k → Prop := fun p q => tm p < tm q ∨ (tm q = tm p ∧ ∃ s > 0, q = p + cover k (nullVec k s))
  have ht : ∀ {a b c}, R a b → R b c → R a c := by
    intro a b c hab hbc
    rcases hab with hab | ⟨hab,s,hs,he⟩ <;> rcases hbc with hbc | ⟨hbc,t,ht,he'⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc.symm ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · refine Or.inr ⟨hbc.trans hab,s+t,add_pos hs ht,?_⟩
      rw [he',he,null_add,map_add,add_assoc]
  have hp : ∀ {p q : M k}, FuturePath (· ≤ ·) (g k) (T k) p q → R p q := by
    intro p q h
    induction h with
    | single h =>
      obtain ⟨γ,rfl,rfl,hγ,hv⟩ := h
      exact weakPiece hγ hv
    | tail _ h ih =>
      obtain ⟨γ,rfl,rfl,hγ,hv⟩ := h
      exact ht ih (weakPiece hγ hv)
  intro p h
  rcases hp h with h' | ⟨_,s,hs,he⟩
  · exact lt_irrefl _ h'
  have hq : cover k (nullVec k s) = (0 : M k) := by
    have h' : p + cover k (nullVec k s) = p + 0 := by rw [← he,add_zero]
    exact add_left_cancel h'
  change ULift.up (bq k (repr k ((repr k).symm (0,s,Real.sqrt 2*s,0)))) = _ at hq
  rw [LinearEquiv.apply_symm_apply] at hq
  exact nullInt (congrArg (fun p : M k => p.down.2.1) hq) (congrArg (fun p : M k => p.down.2.2.1) hq) hs rfl

lemma segment {k : ℕ} (x v : Euc k) (h1 : lor k v v < 0) (h2 : lor k v (tim k) < 0) :
    FuturePath (· < ·) (g k) (T k) (cover k x) (cover k (x+v)) := by
  let D : ℝ →L[ℝ] Euc k := ContinuousLinearMap.toSpanSingleton ℝ v
  let Γ : ℝ → Euc k := fun t => D t + x
  let γ := cover k ∘ Γ
  have hΓ : ContDiff ℝ ∞ Γ := D.contDiff.add contDiff_const
  have hγ : Continuous γ := (ihCover k).continuous.comp hΓ.continuous
  have he (t : ℝ) (ht : t ∈ I) := flatCurve (cover k) (ihCover k) (chartInv k) ht hγ.continuousAt.continuousWithinAt hΓ.continuous.continuousAt.continuousWithinAt (fun _ _ => rfl)
  apply Relation.TransGen.single
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · simp [γ,Γ,D]
  · simp [γ,Γ,D,add_comm]
  · intro t ht
    refine atlasSmooth.mpr ⟨hγ.continuousAt.continuousWithinAt, ?_⟩
    exact ((hΓ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.add contDiffAt_const).contDiffWithinAt.congr_of_eventuallyEq_of_mem (he t ht) ht
  · intro t ht
    have hd : HasFDerivWithinAt Γ D I t := (D.hasFDerivAt.add_const x).hasFDerivWithinAt
    have hvel := sendDeriv (cover k) ht hγ.continuousAt.continuousWithinAt hd (he t ht)
    change lor k (vel γ t 1) (vel γ t 1) < 0 ∧ lor k (vel γ t 1) (tim k) < 0
    rw [show vel γ t = D from hvel]
    simpa [D] using And.intro h1 h2

lemma chronological (k : ℕ) (p q : M k) : FuturePath (· < ·) (g k) (T k) p q ↔ tm p < tm q := by
  constructor
  · intro h
    induction h with
    | single h =>
      obtain ⟨γ,rfl,rfl,hγ,hv⟩ := h
      exact strongPiece hγ hv
    | tail _ h ih =>
      obtain ⟨γ,rfl,rfl,hγ,hv⟩ := h
      exact ih.trans (strongPiece hγ hv)
  · intro h
    obtain ⟨x,rfl⟩ := surCover k p
    obtain ⟨y,rfl⟩ := surCover k q
    let r := repr k (y-x)
    have ha : 0 < r.1 := by change 0 < (repr k (y-x)).1; rw [map_sub]; exact sub_pos.mpr h
    obtain ⟨m,n,hm,hn⟩ := floorTravel r.1 r.2.1 r.2.2.1 r.2.2.2 ha
    let v := (repr k).symm (r.1,r.2.1+m,r.2.2.1+n,r.2.2.2)
    have hr : cover k v = cover k (y-x) := by
      change ULift.up (bq k (repr k ((repr k).symm (r.1,r.2.1+m,r.2.2.1+n,r.2.2.2)))) = ULift.up (bq k r)
      rw [LinearEquiv.apply_symm_apply]
      apply congrArg ULift.up
      change (r.1,cq (r.2.1+m),cq (r.2.2.1+n),r.2.2.2) = (r.1,cq r.2.1,cq r.2.2.1,r.2.2.2)
      simp [map_add,cqInt]
    have hq : cover k (x+v) = cover k y := by rw [map_add,hr,← map_add]; congr 1; abel
    rw [← hq]
    apply segment x v
    · rw [lor_self]; simp only [v, LinearEquiv.apply_symm_apply]; exact hm
    · rw [lor_tim]; simp only [v, LinearEquiv.apply_symm_apply]; exact neg_lt_zero.mpr hn

lemma ends {K : Type*} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] [Nonempty K]
    (e : (ℝ × K) ≃ₜ ((ℝ × ℝ) × K)) : False := by
  let f : (ℝ × ℝ) × K → ℝ := fun x => (e.symm x).1
  have hf : Continuous f := continuous_fst.comp e.symm.continuous
  have hslice : IsCompact (e '' (({0} : Set ℝ) ×ˢ (univ : Set K))) :=
    (isCompact_singleton.prod isCompact_univ).image e.continuous
  have hproj : IsCompact (Prod.fst '' (e '' (({0} : Set ℝ) ×ˢ (univ : Set K)))) := hslice.image continuous_fst
  obtain ⟨R, hR⟩ := hproj.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let L : Set (ℝ × ℝ) := ((Ioi R ×ˢ univ) ∪ (univ ×ˢ Ioi R)) ∪ ((Iio (-R) ×ˢ univ) ∪ (univ ×ˢ Iio (-R)))
  have hL : IsConnected L := by
    unfold L
    apply IsConnected.union
    · exact ⟨(R + 1, -R - 1), Or.inl ⟨by simp, mem_univ _⟩, Or.inr ⟨mem_univ _, by simp⟩⟩
    · exact IsConnected.union ⟨(R + 1, R + 1), ⟨by simp, mem_univ _⟩, ⟨mem_univ _, by simp⟩⟩
        (isConnected_Ioi.prod isConnected_univ) (isConnected_univ.prod isConnected_Ioi)
    · exact IsConnected.union ⟨(-R - 1, -R - 1), ⟨by simp, mem_univ _⟩, ⟨mem_univ _, by simp⟩⟩
        (isConnected_Iio.prod isConnected_univ) (isConnected_univ.prod isConnected_Iio)
  have hn : ∀ x ∈ L ×ˢ (univ : Set K), f x ≠ 0 := by
    intro x hx h0
    have hmem : x ∈ e '' (({0} : Set ℝ) ×ˢ (univ : Set K)) :=
      ⟨e.symm x, ⟨h0, mem_univ _⟩, e.apply_symm_apply x⟩
    have hb := hR (mem_image_of_mem Prod.fst hmem)
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hb
    rcases hx.1 with (⟨hp, _⟩ | ⟨_, hp⟩) | (⟨hp, _⟩ | ⟨_, hp⟩) <;> simp only [mem_Ioi, mem_Iio] at hp <;> linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]
  let B : Set ((ℝ × ℝ) × K) := (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ univ
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨S, hS⟩ := (hB.image hf).isBounded.subset_closedBall (0 : ℝ)
  let a : ℝ := max S 0 + 1
  have ha : S < a := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have ha0 : 0 < a := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let k : K := Classical.choice ‹Nonempty K›
  have hh (t : ℝ) (ht : S < |t|) : e (t,k) ∈ L ×ˢ (univ : Set K) := by
    have hnot : e (t,k) ∉ B := by
      intro hx
      have hb := hS (mem_image_of_mem f hx)
      have hf' : f (e (t,k)) = t := by simp [f]
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hf'] at hb
      exact (not_le_of_gt ht) hb
    refine ⟨?_, mem_univ _⟩
    simp only [B, mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hnot
    simp only [L, mem_union, mem_prod, mem_Ioi, mem_Iio, mem_univ, and_true, true_and]
    tauto
  have hp := hh a (by rwa [abs_of_pos ha0])
  have hm := hh (-a) (by rwa [abs_neg, abs_of_pos ha0])
  have hconn := (hL.prod isConnected_univ).image f hf.continuousOn
  have ha' : a ∈ f '' (L ×ˢ (univ : Set K)) := ⟨e (a,k), hp, by simp [f]⟩
  have hm' : -a ∈ f '' (L ×ˢ (univ : Set K)) := ⟨e (-a,k), hm, by simp [f]⟩
  obtain ⟨x, hx, h0⟩ := hconn.isPreconnected.ordConnected.out hm' ha' ⟨by linarith, ha0.le⟩
  exact hn x hx h0

noncomputable def H0 : M.{u} 0 ≃ₜ ℝ × (C × C) := Homeomorph.ulift.trans
  ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl C).prodCongr (Homeomorph.prodUnique C (Fin 0 → ℝ))))
noncomputable def H1 : M.{u} 1 ≃ₜ ℝ × ((C × C) × ℝ) := Homeomorph.ulift.trans
  ((Homeomorph.refl ℝ).prodCongr (((Homeomorph.refl C).prodCongr ((Homeomorph.refl C).prodCongr
    (Homeomorph.funUnique (Fin 1) ℝ))).trans (Homeomorph.prodAssoc C C ℝ).symm))
lemma notHome : ¬ Nonempty (M.{u} 0 ≃ₜ M.{v} 1) := by
  rintro ⟨h⟩
  have H : (ℝ × ((C × C) × ℝ)) ≃ₜ ((ℝ × ℝ) × (C × C)) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm (C × C) ℝ)).trans (Homeomorph.prodAssoc ℝ ℝ (C × C)).symm
  exact ends (H0.symm.trans (h.trans (H1.trans H)))

lemma cardC : Cardinal.mk C = Cardinal.mk ℝ := by
  rw [Cardinal.mk_congr (AddCircle.equivIco (1 : ℝ) 0), zero_add, Cardinal.mk_Ico_real zero_lt_one, Cardinal.mk_real]
noncomputable def equivFib : (C × C) ≃ (C × C) × ℝ := by
  apply Classical.choice
  apply Cardinal.eq.mp
  simp [Cardinal.mk_prod, cardC, Cardinal.mk_real, Cardinal.continuum_mul_self]
noncomputable def iso : M.{u} 0 ≃ M.{v} 1 := H0.toEquiv.trans ((Equiv.prodCongr (Equiv.refl ℝ) equivFib).trans H1.toEquiv.symm)
lemma isoTime (p : M.{u} 0) : tm ((iso : M.{u} 0 ≃ M.{v} 1) p) = tm p := rfl

end OMA.Flat

open OMA.Flat

theorem OMA.solution : type_of% @OMA.S_mo_472751.main := by
  intro h
  have he := h 2 3 (M 0) (M 1) (g 0) (g 1) (T 0) (T 1)
    (oriented 0) (oriented 1) notHome (causal 0) (causal 1) (by
      refine ⟨iso, ?_⟩
      intro p q
      rw [chronological, chronological, isoTime, isoTime])
  omega
