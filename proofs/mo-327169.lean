import OMAStatements.S_mo_327169

namespace OMA.S_mo_327169

open Finset
noncomputable section

variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P]

private theorem mem_vertices {a : P} : a ∈ vertices P ↔ IsAtom a := by
  simp [vertices]

private theorem mem_support {x a : P} : a ∈ support x ↔ IsAtom a ∧ a ≤ x := by
  simp [support, mem_vertices]

private theorem support_mono {x y : P} (h : x ≤ y) : support x ⊆ support y := by
  intro a ha
  exact mem_support.mpr ⟨(mem_support.mp ha).1, (mem_support.mp ha).2.trans h⟩

private theorem support_subset_vertices (x : P) : support x ⊆ vertices P :=
  fun _ ha => mem_vertices.mpr (mem_support.mp ha).1

omit [Fintype P] in
private theorem maps_bottom {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k)) :
    e ⟨⊥, bot_le⟩ = ∅ := by
  have hb : (⟨⊥, bot_le⟩ : Set.Iic x) ≤ e.symm ∅ := bot_le (α := P)
  have hh := e.monotone hb
  simpa using hh

omit [Fintype P] in
private theorem atom_iff_singleton {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k))
    (a : Set.Iic x) : IsAtom a.1 ↔ ∃ j, e a = {j} := by
  classical
  constructor
  · intro ha
    have hn : e a ≠ ∅ := by
      intro h
      have he := e.injective (h.trans (maps_bottom e).symm)
      exact ha.1 (congrArg Subtype.val he)
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    refine ⟨j, ?_⟩
    let b := e.symm ({j} : Finset (Fin k))
    have hba : b ≤ a := by
      apply e.le_iff_le.mp
      simpa [b, Finset.singleton_subset_iff] using hj
    by_contra hne
    have hba' : b.1 ≤ a.1 := hba
    have hstrict : b.1 < a.1 := lt_of_le_of_ne hba' fun h =>
      hne (by rw [← Subtype.ext h]; simp [b])
    have hb0 := ha.2 b.1 hstrict
    have h0 : b = (⟨⊥, bot_le⟩ : Set.Iic x) := Subtype.ext hb0
    have hb := congrArg e h0
    simp [b, maps_bottom e] at hb
  · rintro ⟨j, hj⟩
    refine ⟨fun h => ?_, fun y hy => ?_⟩
    · have h0 : a = (⟨⊥, bot_le⟩ : Set.Iic x) := Subtype.ext h
      have hh := hj
      rw [h0, maps_bottom e] at hh
      simp at hh
    · let b : Set.Iic x := ⟨y, hy.le.trans a.2⟩
      have hsub : e b ⊆ {j} := by
        rw [← hj]
        exact e.monotone (show b ≤ a from hy.le)
      have hne : e b ≠ {j} := by
        intro h
        have hba := e.injective (h.trans hj.symm)
        exact hy.ne (congrArg Subtype.val hba)
      have he : e b = ∅ := by
        by_contra hb
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hb
        have hij : i = j := by simpa using hsub hi
        subst i
        exact hne (subset_antisymm hsub (Finset.singleton_subset_iff.mpr hi))
      have hb := e.injective (he.trans (maps_bottom e).symm)
      exact congrArg Subtype.val hb

private def vertexOf {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k))
    (j : Fin k) : P := (e.symm {j}).1

omit [Fintype P] [OrderBot P] in
private theorem vertexOf_injective {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k)) :
    Function.Injective (vertexOf e) := by
  intro j l h
  have he : e.symm {j} = e.symm {l} := Subtype.ext h
  simpa using e.symm.injective he

private theorem mem_support_index {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k))
    (y : Set.Iic x) (a : P) :
    a ∈ support y.1 ↔ ∃ j ∈ e y, vertexOf e j = a := by
  constructor
  · intro ha
    obtain ⟨hat, hay⟩ := mem_support.mp ha
    let b : Set.Iic x := ⟨a, hay.trans y.2⟩
    obtain ⟨j, hj⟩ := (atom_iff_singleton e b).mp hat
    have hs : {j} ⊆ e y := hj ▸ e.monotone (show b ≤ y from hay)
    have hv : e.symm {j} = b := e.injective (by simpa using hj.symm)
    exact ⟨j, Finset.singleton_subset_iff.mp hs, congrArg Subtype.val hv⟩
  · rintro ⟨j, hj, rfl⟩
    have hatt : IsAtom (vertexOf e j) :=
      (atom_iff_singleton e (e.symm {j})).mpr ⟨j, e.apply_symm_apply _⟩
    have hle : e.symm ({j} : Finset (Fin k)) ≤ y := by
      apply e.le_iff_le.mp
      simpa [Finset.singleton_subset_iff] using hj
    exact mem_support.mpr ⟨hatt, hle⟩

private theorem face_under {x : P} (hP : IsSimplicial P)
    (s : Finset P) (hs : s ⊆ support x) :
    ∃ y : P, y ≤ x ∧ support y = s := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := hP x
  let t : Finset (Fin k) := univ.filter fun j => vertexOf e j ∈ s
  let y := e.symm t
  refine ⟨y.1, y.2, ?_⟩
  ext a
  rw [mem_support_index e y a]
  have he : e y = t := e.apply_symm_apply _
  rw [he]
  simp only [t, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro ha
    obtain ⟨j, _, heq⟩ := (mem_support_index e ⟨x, le_rfl⟩ a).mp (hs ha)
    exact ⟨j, heq ▸ ha, heq⟩

private theorem reflect_in_interval {x y z : P} (hP : IsSimplicial P)
    (hy : y ≤ x) (hz : z ≤ x) (hs : support y ⊆ support z) :
    y ≤ z := by
  obtain ⟨k, ⟨e⟩⟩ := hP x
  let y' : Set.Iic x := ⟨y, hy⟩
  let z' : Set.Iic x := ⟨z, hz⟩
  have hle : y' ≤ z' := by
    apply e.le_iff_le.mp
    intro j hj
    have hm : vertexOf e j ∈ support y :=
      (mem_support_index e y' _).mpr ⟨j, hj, rfl⟩
    obtain ⟨l, hl, he⟩ := (mem_support_index e z' _).mp (hs hm)
    have hlj := vertexOf_injective e he
    simpa only [hlj] using hl
  exact hle

private theorem rank_boolean {x : P} {k : ℕ} (e : Set.Iic x ≃o Finset (Fin k)) :
    rank x = k := by
  classical
  have he : e ⟨x, le_rfl⟩ = univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hle : e.symm (univ : Finset (Fin k)) ≤ (⟨x, le_rfl⟩ : Set.Iic x) :=
      (e.symm univ).2
    have hh := e.monotone hle
    rw [e.apply_symm_apply] at hh
    exact hh (mem_univ j)
  have hs : support x = univ.image (vertexOf e) := by
    ext a
    rw [mem_support_index e ⟨x, le_rfl⟩ a, he, Finset.mem_image]
  unfold rank
  rw [hs, card_image_of_injective _ (vertexOf_injective e)]
  simp

private theorem rank_strict (hP : IsSimplicial P) {x y : P} (h : x < y) :
    rank x < rank y := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨support_mono h.le, ?_⟩
  intro he
  exact h.not_ge (reflect_in_interval hP le_rfl h.le (fun _ ha => he ▸ ha))

private theorem exists_maximal_retained (hP : IsSimplicial P) (s : Finset P)
    {x : P} (hx : retained s x) :
    ∃ y : P, x ≤ y ∧ MaximalRetained s y := by
  classical
  let F : Finset P := univ.filter fun y => x ≤ y ∧ retained s y
  obtain ⟨y, hy, hmax⟩ := F.exists_max_image rank ⟨x, by simp [F, hx]⟩
  have hym := (mem_filter.mp hy).2
  refine ⟨y, hym.1, hym.2, fun z hz hyz => ?_⟩
  by_contra hne
  have hlt : y < z := lt_of_le_of_ne hyz (Ne.symm hne)
  have hzm : z ∈ F := mem_filter.mpr ⟨mem_univ _, hym.1.trans hyz, hz⟩
  exact (not_le_of_gt (rank_strict hP hlt)) (hmax z hzm)

private theorem augmentation_iff (hP : IsSimplicial P) :
    (∀ kept : Finset P, IsPure kept) ↔ Augments P := by
  classical
  constructor
  · intro h x y hxy
    let kept := support x ∪ support y
    obtain ⟨X, hxX, hX⟩ := exists_maximal_retained hP kept (x := x) subset_union_left
    obtain ⟨Y, hyY, hY⟩ := exists_maximal_retained hP kept (x := y) subset_union_right
    have hXR : rank x < rank X :=
      hxy.trans_le ((card_le_card (support_mono hyY)).trans (h kept X Y hX hY).ge)
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_notMem_of_card_lt_card hXR
    have hay : a ∈ support y := ((Finset.mem_union.mp (hX.1 ha)).resolve_left hax)
    have hi : insert a (support x) ⊆ support X := Finset.insert_subset ha (support_mono hxX)
    obtain ⟨z, hz, hzs⟩ := face_under hP _ hi
    have hxz : x ≤ z := reflect_in_interval hP hxX hz (by
      rw [hzs]
      exact Finset.subset_insert _ _)
    exact ⟨a, hay, hax, z, hxz, hzs⟩
  · intro h kept x y hx hy
    apply le_antisymm
    · by_contra! hxy
      obtain ⟨a, ha, han, z, hyz, hz⟩ := h y x hxy
      have hzr : retained kept z := by
        rw [retained, hz]
        exact Finset.insert_subset (hx.1 ha) hy.1
      have he := hy.2 z hzr hyz
      have hm : a ∈ support z := hz.symm ▸ mem_insert_self _ _
      exact han (he ▸ hm)
    · by_contra! hxy
      obtain ⟨a, ha, han, z, hxz, hz⟩ := h x y hxy
      have hzr : retained kept z := by
        rw [retained, hz]
        exact Finset.insert_subset (hy.1 ha) hx.1
      have he := hx.2 z hzr hxz
      have hm : a ∈ support z := hz.symm ▸ mem_insert_self _ _
      exact han (he ▸ hm)

private theorem retained_iff (kept : Finset P) (x : P) :
    retained kept x ↔ ∀ a : P, IsAtom a → a ∉ kept → ¬ a ≤ x := by
  classical
  constructor
  · intro h a hat hn hle
    exact hn (h (mem_support.mpr ⟨hat, hle⟩))
  · intro h a ha
    by_contra hn
    exact h a (mem_support.mp ha).1 hn (mem_support.mp ha).2

private theorem minimal_vertex_restriction (hP : IsSimplicial P)
    (h : ∀ x : P, (∀ y : P, x ≤ y → y = x) →
      Nonempty (Set.Iic x ≃o Finset (Fin (vertices P).card)))
    (kept : Finset P) (x : P) (hx : MaximalRetained kept x) :
    support x = (open Classical in kept ∩ vertices P) := by
  classical
  obtain ⟨X, hxX, hX⟩ :=
    exists_maximal_retained hP (vertices P) (x := x) (support_subset_vertices x)
  obtain ⟨e⟩ := h X (fun y hxy => hX.2 y (support_subset_vertices y) hxy)
  have hXall : support X = vertices P :=
    eq_of_subset_of_card_le (support_subset_vertices X) (rank_boolean e).ge
  have hsub : kept ∩ vertices P ⊆ support X := by
    rw [hXall]
    exact inter_subset_right
  obtain ⟨z, hzX, hz⟩ := face_under hP _ hsub
  have hxz : x ≤ z := reflect_in_interval hP hxX hzX (by
    rw [hz]
    exact subset_inter hx.1 (support_subset_vertices x))
  have hzk : retained kept z := by
    rw [retained, hz]
    exact inter_subset_left
  have hzx := hx.2 z hzk hxz
  exact hzx ▸ hz

end
end OMA.S_mo_327169

open OMA.S_mo_327169

theorem OMA.solution : type_of% @OMA.S_mo_327169.main := by
  intro P _ _ _ hP
  refine ⟨augmentation_iff hP, retained_iff, fun h => ⟨minimal_vertex_restriction hP h, ?_⟩⟩
  intro kept x y hx hy
  unfold rank
  rw [minimal_vertex_restriction hP h kept x hx, minimal_vertex_restriction hP h kept y hy]
