import OMAStatements.S_mo_297267

open Set Polynomial Function

namespace PolynomialIntervalAux

open OMA.S_mo_297267

lemma exists_product_homeomorph {E B X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [TopologicalSpace B] [CompactSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {p : E → X} (cov : IsCoveringMap p)
    (g : B ≃ₜ X) (a : B) [Finite (p ⁻¹' {g a})] :
    Nonempty (((p ⁻¹' {g a}) : Set E) × B ≃ₜ E) := by
  classical
  let F : Set E := p ⁻¹' {g a}
  let G : C(B, X) := ⟨g, g.continuous⟩
  let : DiscreteTopology F := (cov (g a)).discreteTopology_fiber
  have lifts (b : B) (z : E) (hz : p z = g b) :=
    cov.existsUnique_continuousMap_lifts G b z hz
  let L (z : F) : C(B, E) := (lifts a z z.2).exists.choose
  have hL (z : F) : L z a = (z : E) ∧ p ∘ L z = G :=
    (lifts a z z.2).exists.choose_spec
  have hcomp (z : F) (b : B) : p (L z b) = g b := congrFun (hL z).2 b
  let f : F × B → E := fun z => L z.1 z.2
  have hcont : Continuous f :=
    continuous_prod_of_discrete_left.mpr fun z => (L z).continuous
  have hinj : Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    change L i b = L j c at h
    have hbc : b = c := g.injective ((hcomp i b).symm.trans ((congrArg p h).trans (hcomp j c)))
    subst c
    obtain ⟨s, _, hu⟩ := lifts b (L i b) (hcomp i b)
    have hEq : L i = L j :=
      (hu _ ⟨rfl, (hL i).2⟩).trans (hu _ ⟨h.symm, (hL j).2⟩).symm
    exact Prod.ext (Subtype.ext ((hL i).1.symm.trans
      ((congrArg (fun s : C(B,E) => s a) hEq).trans (hL j).1))) rfl
  have hsurj : Surjective f := by
    intro z
    let b := g.symm (p z)
    have hb : p z = g b := (g.apply_symm_apply _).symm
    obtain ⟨s, ⟨hs, hp⟩, _⟩ := lifts b z hb
    let i : F := ⟨s a, congrFun hp a⟩
    obtain ⟨t, _, hu⟩ := lifts a i i.2
    have hEq : L i = s := (hu _ (hL i)).trans (hu _ ⟨rfl, hp⟩).symm
    exact ⟨(i, b), show L i b = z from
      (congrArg (fun s : C(B,E) => s b) hEq).trans hs⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let : CompactSpace F := Finite.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont⟩

lemma product_components {E F B : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [DiscreteTopology F] [TopologicalSpace B] [PreconnectedSpace B] (a : B)
    (h : F × B ≃ₜ E) :
    Nonempty (ConnectedComponents E ≃ F) ∧
      ∀ z : E, Nonempty (connectedComponent z ≃ₜ B) := by
  let label : E → F := fun z => (h.symm z).1
  have hcont : Continuous label := continuous_fst.comp h.symm.continuous
  have hmem (z y : E) : y ∈ connectedComponent z ↔ label y = label z := by
    constructor
    · intro hy
      exact hcont.image_eq_of_connectedComponent_eq y z (connectedComponent_eq hy).symm
    · intro hy
      let f : B → E := fun b => h (label z, b)
      have hf : Continuous f := h.continuous.comp (continuous_const.prodMk continuous_id)
      have hz : z ∈ range f := ⟨(h.symm z).2, h.apply_symm_apply z⟩
      apply (isPreconnected_range hf).subset_connectedComponent hz
      refine ⟨(h.symm y).2, ?_⟩
      change h (label z, (h.symm y).2) = y
      rw [← hy]
      exact h.apply_symm_apply y
  constructor
  · refine ⟨Equiv.ofBijective hcont.connectedComponentsLift ⟨?_, ?_⟩⟩
    · intro c d
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
      intro he
      exact ConnectedComponents.coe_eq_coe'.2 ((hmem y x).2 he)
    · intro i
      refine ⟨ConnectedComponents.mk (h (i, a)), ?_⟩
      change (h.symm (h (i, a))).1 = i
      simp
  · intro z
    refine ⟨{
      toFun := fun y => (h.symm y.1).2
      invFun := fun b => ⟨h (label z, b), (hmem z _).2 (by simp [label])⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_snd.comp (h.symm.continuous.comp continuous_subtype_val)
      continuous_invFun := (h.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    }⟩
    · intro y
      apply Subtype.ext
      change h (label z, (h.symm y.1).2) = y.1
      rw [← (hmem _ _).1 y.2]
      exact h.apply_symm_apply y.1
    · intro b
      change (h.symm (h (label z, b))).2 = b
      simp

lemma segment_homeo : Nonempty (realSegment ≃ₜ complexSegment) := by
  have hre (z : complexSegment) : z.1.re ∈ realSegment := by
    obtain ⟨r, hr, eq⟩ := z.2
    simpa [← eq] using hr
  refine ⟨{
    toFun := fun r => ⟨Complex.ofReal r.1, mem_image_of_mem _ r.2⟩
    invFun := fun z => ⟨z.1.re, hre z⟩
    left_inv := fun r => Subtype.ext (Complex.ofReal_re r.1)
    right_inv := ?_
    continuous_toFun := (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk hre
  }⟩
  · intro z
    obtain ⟨r, _, eq⟩ := z.2
    apply Subtype.ext
    change Complex.ofReal z.1.re = z.1
    rw [← eq, Complex.ofReal_re]

lemma root_polynomial_ne_zero (p : ℂ[X])
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    {w : ℂ} (hw : w ∈ complexSegment) : p - C w ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  exact hp 0 (by simpa [he'] using hw) (by simp [he'])

lemma polynomial_cover (p : ℂ[X])
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0) :
    IsCoveringMap (complexSegment.restrictPreimage p.eval) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply p.isClosedMap_eval.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    have h := finite_setOfPred_isRoot (root_polynomial_ne_zero p hp hw)
    convert h using 1
    ext z
    simp [Polynomial.IsRoot, sub_eq_zero]
  · intro z hz
    have hd := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv (hp z hz)
    exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source,
      hd.toOpenPartialHomeomorph_coe⟩

lemma fiber_equiv_fin (p : ℂ[X])
    (hp : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0) (w : complexSegment) :
    Nonempty (((complexSegment.restrictPreimage p.eval) ⁻¹' {w} :
      Set (preimageSegment p)) ≃ Fin p.natDegree) := by
  classical
  let q := p - C w.1
  have hq : q ≠ 0 := root_polynomial_ne_zero p hp w.2
  have hroot (z : ℂ) : z ∈ q.roots ↔ p.eval z = w.1 := by
    rw [mem_roots hq]
    simp [Polynomial.IsRoot, q, sub_eq_zero]
  have hnd : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hm
    have hr := (one_lt_rootMultiplicity_iff_isRoot hq).mp hm
    have he : p.eval z = w.1 := by simpa [Polynomial.IsRoot, q, sub_eq_zero] using hr.1
    exact hp z (he ▸ w.2) (by simpa [Polynomial.IsRoot, q, derivative_sub] using hr.2)
  let e : ((complexSegment.restrictPreimage p.eval) ⁻¹' {w} :
      Set (preimageSegment p)) ≃ q.roots.toFinset := {
    toFun z := ⟨z.1.1, Multiset.mem_toFinset.mpr ((hroot _).mpr
      (congrArg Subtype.val (mem_singleton_iff.mp z.2)))⟩
    invFun z := by
      have hz := (hroot _).mp (Multiset.mem_toFinset.mp z.2)
      exact ⟨⟨z.1, show p.eval z.1 ∈ complexSegment from hz ▸ w.2⟩,
        mem_singleton_iff.mpr (Subtype.ext hz)⟩
    left_inv z := Subtype.ext (Subtype.ext rfl)
    right_inv z := Subtype.ext rfl
  }
  have hn : Fintype.card q.roots.toFinset = p.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, show q.natDegree = p.natDegree from natDegree_sub_C]
  exact ⟨e.trans ((Fintype.equivFin _).trans (finCongr hn))⟩

end PolynomialIntervalAux

open OMA.S_mo_297267 PolynomialIntervalAux

theorem OMA.solution : type_of% @OMA.S_mo_297267.main := by
  intro p hp
  have hconv : Convex ℝ realSegment := convex_Icc _ _
  let a : realSegment := ⟨0, by norm_num [realSegment]⟩
  let : ContractibleSpace realSegment := hconv.contractibleSpace ⟨a.1, a.2⟩
  let : LocallyPathConnectedSpace realSegment := hconv.locallyPathConnectedSpace
  let : CompactSpace realSegment := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨g⟩ := segment_homeo
  have cov := polynomial_cover p hp
  obtain ⟨e⟩ := fiber_equiv_fin p hp (g a)
  let _ : Finite ((complexSegment.restrictPreimage p.eval) ⁻¹' {g a}) :=
    Finite.of_equiv (Fin p.natDegree) e.symm
  let _ := (cov (g a)).discreteTopology_fiber
  obtain ⟨h⟩ := exists_product_homeomorph cov g a
  obtain ⟨⟨components⟩, shapes⟩ := product_components a h
  exact ⟨⟨components.trans e⟩, shapes⟩
