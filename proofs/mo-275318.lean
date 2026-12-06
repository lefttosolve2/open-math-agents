import OMAStatements.S_mo_275318

open Set Function Filter Topology
open OMA.S_mo_275318

namespace OMA.S_mo_275318

noncomputable section

universe u v

variable {B C X D : Type u} [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace D]
variable {A : Set B} {i : C(B, C)}

namespace Double

theorem right_of_mem {A : Set B} {i : C(B, C)} {b : B} (hb : b ∈ A) :
    right A i b = left A i (i b) := by
  simp [right, hb]

theorem right_of_notMem {A : Set B} {i : C(B, C)} {b : B} (hb : b ∉ A) :
    right A i b = ⟨Sum.inr ⟨b, hb⟩⟩ := by
  simp [right, hb]

theorem continuous_iff {A : Set B} {i : C(B, C)} {X : Type u} [TopologicalSpace X]
    {k : Double A i → X} :
    Continuous k ↔ Continuous (k ∘ left A i) ∧ Continuous (k ∘ right A i) := by
  rw [show Continuous k ↔ Continuous (k ∘ Sum.elim (left A i) (right A i)) from
    continuous_coinduced_dom]
  constructor
  · intro h
    exact ⟨h.comp continuous_inl, h.comp continuous_inr⟩
  · rintro ⟨hl, hr⟩
    exact continuous_sum_dom.mpr ⟨hl, hr⟩

end Double

private theorem fold_left (c : C) : Double.fold A i (Double.jC A i c) = c := rfl

private theorem fold_right (b : B) : Double.fold A i (Double.jB A i b) = i b := by
  change Double.fold A i (Double.right A i b) = i b
  by_cases hb : b ∈ A
  · rw [Double.right_of_mem hb]
    rfl
  · rw [Double.right_of_notMem hb]
    rfl

private theorem double_cases (d : Double A i) :
    (∃ c, Double.jC A i c = d) ∨ (∃ b, Double.jB A i b = d) := by
  rcases d with ⟨c | b⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨b, Double.right_of_notMem b.property⟩

private theorem left_closed (hA : IsClosed A) : IsClosed (range (Double.jC A i)) := by
  change @IsClosed (Double A i)
    (TopologicalSpace.coinduced (Sum.elim (Double.left A i) (Double.right A i)) _) _
  rw [isClosed_coinduced, isClosed_sum_iff]
  constructor
  · convert isClosed_univ (X := C) using 1
    ext c
    simp [Double.jC]
  · convert hA using 1
    ext b
    change (∃ c, Double.left A i c = Double.right A i b) ↔ b ∈ A
    by_cases hb : b ∈ A
    · rw [Double.right_of_mem hb]
      exact ⟨fun _ => hb, fun _ => ⟨i b, rfl⟩⟩
    · rw [Double.right_of_notMem hb]
      constructor
      · rintro ⟨c, hc⟩
        have heq := congrArg Double.point hc
        cases heq
      · exact fun h => (hb h).elim

private def glued (f : C(B, X)) (g : FixedOn A i f) : C(Double A i, X) where
  toFun d := d.point.elim g.val (fun b : {b : B // b ∉ A} => f b.val)
  continuous_toFun := by
    apply Double.continuous_iff.mpr
    refine ⟨g.val.continuous, ?_⟩
    have heq : (fun d : Double A i => d.point.elim g.val (fun b : {b : B // b ∉ A} => f b.val)) ∘
        Double.right A i = f := by
      funext b
      by_cases hb : b ∈ A
      · simp [Double.right_of_mem hb, Double.left, g.property b hb]
      · simp [Double.right_of_notMem hb]
    rw [heq]
    exact f.continuous

@[simp] private theorem glued_left (f : C(B, X)) (g : FixedOn A i f) (c : C) :
    glued f g (Double.jC A i c) = g.val c := rfl

@[simp] private theorem glued_right (f : C(B, X)) (g : FixedOn A i f) (b : B) :
    glued f g (Double.jB A i b) = f b := by
  change glued f g (Double.right A i b) = f b
  by_cases hb : b ∈ A
  · rw [Double.right_of_mem hb]
    exact g.property b hb
  · rw [Double.right_of_notMem hb]
    rfl

private theorem continuous_glued (hA : IsClosed A) (f : C(B, X)) :
    Continuous (glued (A := A) (i := i) f) := by
  refine ContinuousMap.continuous_compactOpen.mpr fun K hK U hU => ?_
  let L := Double.fold A i '' (K ∩ range (Double.jC A i))
  have hL : IsCompact L := (hK.inter_right (left_closed hA)).image (Double.fold A i).continuous
  let condition : Prop := ∀ b, Double.jB A i b ∈ K → f b ∈ U
  have hsets : {g | MapsTo (glued f g) K U} =
      ((fun g : FixedOn A i f => g.val) ⁻¹' {g : C(C, X) | MapsTo g L U}) ∩
        {g : FixedOn A i f | condition} := by
    ext g
    constructor
    · intro h
      refine ⟨?_, fun b hb => by simpa using h hb⟩
      rintro _ ⟨d, ⟨hd, c, rfl⟩, rfl⟩
      simpa [fold_left] using h hd
    · rintro ⟨hl, hr⟩ d hd
      rcases double_cases d with ⟨c, rfl⟩ | ⟨b, rfl⟩
      · rw [glued_left]
        apply hl
        exact ⟨_, ⟨hd, mem_range_self c⟩, fold_left c⟩
      · simpa using hr b hd
  rw [hsets]
  have hopen : IsOpen {g : FixedOn A i f | condition} := by
    by_cases hc : condition <;> simp [hc]
  exact ((ContinuousMap.isOpen_setOfPred_mapsTo hL hU).preimage
    continuous_subtype_val).inter hopen

private theorem compact_family_image {T : Type v} [TopologicalSpace T]
    (k : C(T, C(C, D))) {J : Set T} {K : Set C} (hJ : IsCompact J) (hK : IsCompact K) :
    IsCompact (⋃ t ∈ J, k t '' K) := by
  classical
  refine isCompact_of_finite_subcover fun U hU hcover => ?_
  let V := fun F : Finset _ => {t | MapsTo (k t) K (⋃ j ∈ F, U j)}
  have hV (F) : IsOpen (V F) :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j)).preimage k.continuous
  have hcoverV : J ⊆ ⋃ F, V F := by
    intro t ht
    have htu : k t '' K ⊆ ⋃ j, U j := fun d hd =>
      hcover (mem_iUnion₂.mpr ⟨t, ht, hd⟩)
    obtain ⟨F, hF⟩ := (hK.image (k t).continuous).elim_finite_subcover U hU htu
    exact mem_iUnion.mpr ⟨F, fun _ hx => hF (mem_image_of_mem (k t) hx)⟩
  obtain ⟨Fs, hFs⟩ := hJ.elim_finite_subcover V hV hcoverV
  refine ⟨Fs.biUnion id, ?_⟩
  rintro d hd
  rcases mem_iUnion₂.mp hd with ⟨t, ht, x, hx, rfl⟩
  rcases mem_iUnion₂.mp (hFs ht) with ⟨F, hFFs, htF⟩
  rcases mem_iUnion₂.mp (htF hx) with ⟨j, hjF, hj⟩
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_biUnion.mpr ⟨F, hFFs, hjF⟩, hj⟩

private theorem continuous_varying_precomp (k : C(unitInterval, C(C, D))) :
    Continuous (fun z : unitInterval × C(D, X) => z.2.comp (k z.1)) := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro ⟨t, g⟩ K hK U hU hg
  let W := {v | MapsTo (k v) K (g ⁻¹' U)}
  have hW : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK (hU.preimage g.continuous)).preimage k.continuous
  obtain ⟨J, hJ, htJ, hJW⟩ := exists_compact_subset hW (show t ∈ W from hg)
  let L := ⋃ v ∈ J, k v '' K
  have hL : IsCompact L := compact_family_image k hJ hK
  have hgL : MapsTo g L U := by
    rintro d hd
    rcases mem_iUnion₂.mp hd with ⟨v, hv, x, hx, rfl⟩
    exact hJW hv hx
  have htime : ∀ᶠ v in 𝓝 t, v ∈ J := mem_interior_iff_mem_nhds.mp htJ
  exact (htime.prod_nhds (ContinuousMap.eventually_mapsTo hL hU hgL)).mono
    fun ⟨v, g'⟩ ⟨hv, hg'⟩ _ hx =>
      hg' (mem_iUnion₂.mpr ⟨v, hv, mem_image_of_mem (k v) hx⟩)

private theorem criterion_of_components
    (h : ∀ (Y : Type u) [TopologicalSpace Y] (f : C(B, Y)),
      BijectiveOnComponents (inclusion (A := A) (i := i) f)) : FoldCriterion A i := by
  obtain ⟨s, hs⟩ := (h (Double A i) (Double.jB A i)).1 (firstMap A i)
  refine ⟨s, hs.symm, (h C i).2 _ _ ?_⟩
  let P : FixedOn A i (Double.jB A i) → FixedOn A i i := fun g =>
    ⟨(Double.fold A i).comp g.val, fun b hb => by
      change Double.fold A i (g.val (i b)) = i b
      rw [g.property b hb, fold_right]⟩
  have hP : Continuous P :=
    ((ContinuousMap.continuous_postcomp (Double.fold A i)).comp
      continuous_subtype_val).subtype_mk _
  obtain ⟨q⟩ := hs.symm
  have h1 : P (firstMap A i) = inclusion i (identityMap i) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro c
    exact fold_left (A := A) (i := i) c
  have h2 : P (inclusion (Double.jB A i) s) = inclusion i (foldMap A i s) := by
    apply Subtype.ext
    rfl
  simpa [h1, h2] using (show Joined (P (firstMap A i))
    (P (inclusion (Double.jB A i) s)) from ⟨q.map hP⟩)

private theorem equivalence_of_criterion (hA : IsClosed A) (h : FoldCriterion A i)
    (f : C(B, X)) :
    ∃ e : ContinuousMap.HomotopyEquiv (FixedOn univ i f) (FixedOn A i f),
      e.toFun = inclusion f := by
  obtain ⟨s, ⟨q⟩, ⟨r⟩⟩ := h
  let R : C(FixedOn A i f, FixedOn univ i f) :=
    ⟨fun g => ⟨(glued f g).comp s.val, fun b _ => by
      change glued f g (s.val (i b)) = f b
      rw [s.property b (mem_univ b), glued_right]⟩,
      ((ContinuousMap.continuous_precomp s.val).comp (continuous_glued hA f)).subtype_mk _⟩
  have hfac (g : FixedOn univ i f) (d : Double A i) :
      glued f (inclusion f g) d = g.val (Double.fold A i d) := by
    rcases double_cases d with ⟨c, rfl⟩ | ⟨b, rfl⟩
    · rfl
    · rw [glued_right, fold_right, g.property b (mem_univ b)]
  let k : C(unitInterval, C(C, Double A i)) :=
    ⟨fun t => (q t).val, continuous_subtype_val.comp q.continuous⟩
  let l : C(unitInterval, C(C, C)) :=
    ⟨fun t => (r t).val, continuous_subtype_val.comp r.continuous⟩
  let Q : C(unitInterval × FixedOn A i f, FixedOn A i f) :=
    ⟨fun z => ⟨(glued f z.2).comp (k z.1), fun b hb => by
      change glued f z.2 ((q z.1).val (i b)) = f b
      rw [(q z.1).property b hb, glued_right]⟩,
      ((continuous_varying_precomp k).comp
        (continuous_fst.prodMk ((continuous_glued hA f).comp continuous_snd))).subtype_mk _⟩
  let S : C(unitInterval × FixedOn univ i f, FixedOn univ i f) :=
    ⟨fun z => ⟨z.2.val.comp (l z.1), fun b hb => by
      change z.2.val ((r z.1).val (i b)) = f b
      rw [(r z.1).property b hb, z.2.property b hb]⟩,
      ((continuous_varying_precomp l).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨⟨inclusion f, R, ?_, ?_⟩, rfl⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨S, ?_, ?_⟩⟩
    · intro g
      apply Subtype.ext
      ext c
      change g.val ((r 0).val c) = g.val c
      rw [r.source]
      rfl
    · intro g
      apply Subtype.ext
      ext c
      change g.val ((r 1).val c) = glued f (inclusion f g) (s.val c)
      rw [r.target, hfac]
      rfl
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨Q, ?_, ?_⟩⟩
    · intro g
      apply Subtype.ext
      ext c
      change glued f g ((q 0).val c) = g.val c
      rw [q.source]
      rfl
    · intro g
      apply Subtype.ext
      ext c
      change glued f g ((q 1).val c) = glued f g (s.val c)
      rw [q.target]
      rfl

private theorem components_of_equivalence {Y : Type u} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv Y X) : BijectiveOnComponents e.toFun := by
  constructor
  · intro x
    obtain ⟨H⟩ := e.right_inv
    exact ⟨e.invFun x, ⟨H.evalAt x⟩⟩
  · intro y z h
    obtain ⟨p⟩ := h
    obtain ⟨H⟩ := e.left_inv
    exact ⟨((H.evalAt y).symm.trans (p.map e.invFun.continuous)).trans (H.evalAt z)⟩

end
end OMA.S_mo_275318

theorem OMA.solution : type_of% @OMA.S_mo_275318.main := by
  intro B C _ _ A i hA hi
  refine ⟨⟨criterion_of_components, ?_⟩, ?_⟩
  · intro h X _ f
    obtain ⟨e, he⟩ := equivalence_of_criterion hA h f
    rw [← he]
    exact components_of_equivalence e
  · intro h X _ f
    exact equivalence_of_criterion hA h f
