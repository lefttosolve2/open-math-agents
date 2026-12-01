import OMAStatements.S_mo_426550

open Set Function Topology
open scoped unitInterval

namespace KleinBottle426550

private abbrev Torus := UnitAddCircle × UnitAddCircle
private abbrev Deck := DihedralGroup 1

private noncomputable def halfTurn : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

private theorem halfTurn_add : halfTurn + halfTurn = 0 := by
  rw [halfTurn, ← AddCircle.coe_add]
  norm_num

private theorem halfTurn_ne : halfTurn ≠ 0 := by
  intro h
  have hm : (1 / 2 : ℝ) ∈ Ico 0 1 := by constructor <;> norm_num
  have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp h
  norm_num at hz

private noncomputable def reflectShift (x : Torus) : Torus :=
  (x.1 + halfTurn, -x.2)

private theorem reflectShift_sq (x : Torus) : reflectShift (reflectShift x) = x := by
  simp [reflectShift, add_assoc, halfTurn_add]

private noncomputable instance : MulAction Deck Torus where
  smul
    | .r _, x => x
    | .sr _, x => reflectShift x
  one_smul _ := rfl
  mul_smul g h x := by cases g <;> cases h <;> first | rfl | exact (reflectShift_sq x).symm

private instance : ContinuousConstSMul Deck Torus where
  continuous_const_smul g := by
    cases g
    · exact continuous_id
    · change Continuous reflectShift
      unfold reflectShift
      fun_prop

private theorem reflectShift_ne (x : Torus) : reflectShift x ≠ x := by
  intro h
  apply halfTurn_ne
  have hh : x.1 + halfTurn = x.1 + 0 := by
    simpa [reflectShift] using congrArg Prod.fst h
  exact add_left_cancel hh

private instance : IsCancelSMul Deck Torus where
  right_cancel' g h x e := by
    cases g <;> cases h
    · congr 1
      exact Subsingleton.elim _ _
    · exact (reflectShift_ne x e.symm).elim
    · exact (reflectShift_ne x e).elim
    · congr 1
      exact Subsingleton.elim _ _

private abbrev K := Quotient (MulAction.orbitRel Deck Torus)

private noncomputable def cover : Torus → K := Quotient.mk _

private theorem cover_isOpenQuotient : IsOpenQuotientMap cover :=
  MulAction.isOpenQuotientMap_quotientMk

private theorem cover_covering : IsCoveringMap cover :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Deck) (E := Torus)).isCoveringMap

private theorem cover_shift (x : Torus) : cover (reflectShift x) = cover x :=
  Quotient.sound ⟨DihedralGroup.sr 0, rfl⟩

private theorem cover_eq {x y : Torus} : cover x = cover y ↔ x = y ∨ x = reflectShift y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    cases g
    · exact Or.inl hg.symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · rfl
    · exact cover_shift y

private instance : SecondCountableTopology K :=
  ContinuousConstSMul.secondCountableTopology (Γ := Deck)

private noncomputable def projection : K → UnitAddCircle :=
  Quotient.lift (fun x : Torus => 2 • x.1) (by
    rintro x y ⟨g, hg⟩
    cases g
    · exact congrArg (fun p : Torus => 2 • p.1) hg.symm
    · change reflectShift y = x at hg
      subst x
      simp [reflectShift, two_nsmul halfTurn, halfTurn_add])

private theorem projection_cover (x : Torus) : projection (cover x) = 2 • x.1 := rfl

private theorem circle_nsmul (n : ℕ) [NeZero n] :
    IsOpenQuotientMap (n • · : UnitAddCircle → UnitAddCircle) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isOpenQuotientMap

private theorem projection_openQuotient : IsOpenQuotientMap projection :=
  (cover_isOpenQuotient.of_comp_iff).mp
    ((circle_nsmul 2).comp (isOpenQuotientMap_fst (Y := UnitAddCircle)))

private theorem double_eq {u v : UnitAddCircle} (h : 2 • u = 2 • v) :
    u = v ∨ u = v + halfTurn := by
  have hz : 2 • (u - v) = 0 := by rw [nsmul_sub, h, sub_self]
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (by decide)).mp hz
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with (rfl | rfl)
  · left
    exact sub_eq_zero.mp (by simpa using he.symm)
  · right
    have h' : u - v = halfTurn := by simpa [halfTurn] using he.symm
    rw [sub_eq_iff_eq_add] at h'
    simpa [add_comm] using h'

private theorem projection_fiber (z : UnitAddCircle) :
    Nonempty (↥(projection ⁻¹' {z}) ≃ₜ UnitAddCircle) := by
  obtain ⟨u, hu⟩ := (circle_nsmul 2).surjective z
  let f : UnitAddCircle → ↥(projection ⁻¹' {z}) := fun v =>
    ⟨cover (u, v), (projection_cover (u, v)).trans hu⟩
  have hf : Continuous f :=
    (cover_isOpenQuotient.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hf' : Bijective f := by
    constructor
    · intro v w e
      rcases cover_eq.mp (congrArg Subtype.val e) with h | h
      · exact congrArg Prod.snd h
      · exact (halfTurn_ne (add_left_cancel (by
          simpa [reflectShift] using (congrArg Prod.fst h).symm :
            u + halfTurn = u + 0))).elim
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := cover_isOpenQuotient.surjective x
      have ha : 2 • a = 2 • u := hx.trans hu.symm
      rcases double_eq ha with hh | hh
      · subst a
        exact ⟨b, rfl⟩
      · subst a
        exact ⟨-b, Subtype.ext ((cover_shift (u, -b)).symm.trans (by simp [reflectShift]))⟩
  exact ⟨((Equiv.ofBijective f hf').toHomeomorphOfContinuousClosed hf hf.isClosedMap).symm⟩

private theorem projection_nowhereDense (z : UnitAddCircle) :
    interior (closure (projection ⁻¹' {z})) = ∅ := by
  rw [(isClosed_singleton.preimage projection_openQuotient.continuous).closure_eq]
  have hn : ¬ IsOpen ({z} : Set UnitAddCircle) := by
    intro h
    have hs : ({z} : Set UnitAddCircle) = univ :=
      IsClopen.eq_univ ⟨isClosed_singleton, h⟩ ⟨z, rfl⟩
    have hall (a : UnitAddCircle) : a = z := by
      change a ∈ ({z} : Set UnitAddCircle)
      rw [hs]
      trivial
    exact halfTurn_ne ((hall halfTurn).trans (hall 0).symm)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h₁ : projection x = z := show x ∈ projection ⁻¹' {z} from interior_subset hx
  have h₂ : projection '' interior (projection ⁻¹' {z}) = {z} :=
    subset_antisymm
      (by rintro _ ⟨y, hy, rfl⟩; exact (interior_subset hy : y ∈ projection ⁻¹' {z}))
      (Set.singleton_subset_iff.mpr ⟨x, hx, h₁⟩)
  exact hn (h₂ ▸ projection_openQuotient.isOpenMap _ isOpen_interior)

-- Translating a loop along another loop gives a homotopy from the identity to itself.
private theorem torus_loops_commute {x : Torus} (a b : Path x x) :
    (a.trans b).Homotopic (b.trans a) := by
  let F : (ContinuousMap.id Torus).Homotopy (ContinuousMap.id Torus) :=
    { toFun := fun p => p.2 + (b p.1 - x)
      continuous_toFun := by fun_prop
      map_zero_left := by intro t; simp
      map_one_left := by intro t; simp }
  have hb : F.evalAt x = b := by
    apply Path.ext
    funext t
    change x + (b t - x) = b t
    abel
  simpa [hb] using Path.Homotopic.map_trans_evalAt F a

private theorem loops_commute_of_homeomorph (e : K ≃ₜ Torus) {x : K} (a b : Path x x) :
    (a.trans b).Homotopic (b.trans a) := by
  let f : C(Torus, K) := ⟨e.symm, e.symm.continuous⟩
  have h := (torus_loops_commute (a.map e.continuous) (b.map e.continuous)).map f
  have htrans (p q : Path x x) :
      (((p.map e.continuous).trans (q.map e.continuous)).map f.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = p.trans q := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.map_coe, Path.trans_apply, comp_apply]
    split_ifs <;> exact e.symm_apply_apply _
  simpa only [htrans] using h.pathCast
    (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm

private noncomputable def horizontal : Path ((0, 0) : Torus) (halfTurn, 0) :=
  (((Path.segment (0 : ℝ) (1 / 2)).map (AddCircle.continuous_mk' (1 : ℝ))).cast
    (by simp) rfl).prod (Path.refl 0)

private noncomputable def circleLoop (v : ℝ) (hv : (v : UnitAddCircle) = 0) :
    Path (0 : UnitAddCircle) 0 :=
  ((Path.segment 0 v).map (AddCircle.continuous_mk' (1 : ℝ))).cast (by simp) hv.symm

private theorem coe_one : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period (1 : ℝ)

private theorem coe_neg_one : ((-1 : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_neg, coe_one, neg_zero]

private noncomputable def positiveLoop : Path (0 : UnitAddCircle) 0 := circleLoop 1 coe_one

private noncomputable def negativeLoop : Path (0 : UnitAddCircle) 0 :=
  circleLoop (-1) coe_neg_one

private theorem vertical_opposite (t : I) : negativeLoop t = -positiveLoop t := by
  change ((Path.segment (0 : ℝ) (-1) t : ℝ) : UnitAddCircle) =
    -((Path.segment (0 : ℝ) 1 t : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_neg]
  congr 1
  simp [Path.segment_apply, AffineMap.lineMap_apply]

-- Positive and negative winding lift to the endpoints 1 and -1 of the real cover.
private theorem vertical_not_homotopic : ¬ negativeLoop.Homotopic positiveLoop := by
  intro h
  let cov : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hneg : negativeLoop 0 = ((0 : ℝ) : UnitAddCircle) := by simp
  have hpos : positiveLoop 0 = ((0 : ℝ) : UnitAddCircle) := by simp
  have hn : (Path.segment (0 : ℝ) (-1)).toContinuousMap =
      cov.liftPath negativeLoop.toContinuousMap 0 hneg :=
    (cov.eq_liftPath_iff' hneg).2 ⟨rfl, (Path.segment (0 : ℝ) (-1)).source⟩
  have hp : (Path.segment (0 : ℝ) 1).toContinuousMap =
      cov.liftPath positiveLoop.toContinuousMap 0 hpos :=
    (cov.eq_liftPath_iff' hpos).2 ⟨rfl, (Path.segment (0 : ℝ) 1).source⟩
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h 0 hneg hpos
  rw [← hn, ← hp] at he
  have : (-1 : ℝ) = 1 :=
    (Path.segment (0 : ℝ) (-1)).target.symm.trans (he.trans (Path.segment (0 : ℝ) 1).target)
  norm_num at this

private theorem horizontal_endpoint : cover (halfTurn, 0) = cover (0, 0) := by
  simpa [reflectShift] using cover_shift ((0, 0) : Torus)

private theorem not_homeomorph : ¬ Nonempty (K ≃ₜ Torus) := by
  rintro ⟨e⟩
  let v₀ := (Path.refl (0 : UnitAddCircle)).prod positiveLoop
  let v₁ := (Path.refl halfTurn).prod negativeLoop
  let hc := cover_isOpenQuotient.continuous
  let a := (horizontal.map hc).cast rfl horizontal_endpoint.symm
  let b := v₀.map hc
  have h₁ : ((horizontal.trans v₁).map cover_covering.continuous) =
      (a.trans b).cast rfl horizontal_endpoint := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.map_coe, Path.trans_apply, comp_apply]
    split_ifs
    · rfl
    · change cover (halfTurn, negativeLoop _) = cover (0, positiveLoop _)
      rw [vertical_opposite]
      simpa [reflectShift] using cover_shift ((0 : UnitAddCircle), positiveLoop _)
  have h₂ : ((v₀.trans horizontal).map cover_covering.continuous) =
      (b.trans a).cast rfl horizontal_endpoint := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.map_coe, Path.trans_apply, comp_apply]
    split_ifs <;> rfl
  have h := (loops_commute_of_homeomorph e a b).pathCast rfl horizontal_endpoint
  rw [← h₁, ← h₂] at h
  have ht : (horizontal.trans v₁).Homotopic (v₀.trans horizontal) := by
    apply Path.Homotopic.Quotient.eq.mp
    apply cover_covering.injective_path_homotopic_map
    dsimp only
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    exact Path.Homotopic.Quotient.eq.mpr h
  let snd : C(Torus, UnitAddCircle) := ⟨Prod.snd, continuous_snd⟩
  have hs : horizontal.map snd.continuous = Path.refl (0 : UnitAddCircle) := rfl
  have hv₀ : v₀.map snd.continuous = positiveLoop := by
    apply Path.ext
    rfl
  have hv₁ : v₁.map snd.continuous = negativeLoop := by
    apply Path.ext
    rfl
  have hv := ht.map snd
  rw [Path.map_trans, Path.map_trans, hs, hv₀, hv₁] at hv
  exact vertical_not_homotopic
    (Path.Homotopic.trans ⟨(Path.Homotopy.reflTrans negativeLoop).symm⟩
      (hv.trans ⟨Path.Homotopy.transRefl positiveLoop⟩))

end KleinBottle426550

open KleinBottle426550 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426550.main) := by
  intro h
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  exact not_homeomorph (h K projection projection_openQuotient.continuous
    projection_openQuotient.surjective projection_openQuotient.isOpenMap
    projection_openQuotient.continuous.isClosedMap projection_fiber projection_nowhereDense)
