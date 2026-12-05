import OMAStatements.S_mo_447093

namespace OMA.P_mo_447093

open OMA.S_mo_447093

structure Shape (N : Finset (List Bool)) : Prop where
  root : [] ∈ N
  pre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N
  full : ∀ v ∈ N, (v ++ [false] ∈ N ↔ v ++ [true] ∈ N)

lemma mem_node_nil (l r : FBT) : ([] : List Bool) ∈ (FBT.node l r).nodes := by
  simp [FBT.nodes]

lemma mem_node_cons (l r : FBT) (b : Bool) (p : List Bool) :
    b :: p ∈ (FBT.node l r).nodes ↔ (if b then p ∈ r.nodes else p ∈ l.nodes) := by
  cases b <;> simp [FBT.nodes]

lemma nil_mem (T : FBT) : ([] : List Bool) ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

theorem shape (T : FBT) : Shape T.nodes := by
  induction T with
  | leaf =>
    refine ⟨by simp [FBT.nodes], ?_, ?_⟩
    · intro v hv u hu
      simp only [FBT.nodes, Finset.mem_singleton] at hv ⊢
      subst hv
      exact List.prefix_nil.mp hu
    · intro v _
      simp [FBT.nodes]
  | node l r ihl ihr =>
    refine ⟨mem_node_nil l r, ?_, ?_⟩
    · intro v hv u hu
      cases v with
      | nil => rw [List.prefix_nil.mp hu]; exact mem_node_nil l r
      | cons b p =>
        rcases List.prefix_cons_iff.mp hu with h | ⟨t, rfl, ht⟩
        · rw [h]; exact mem_node_nil l r
        · rw [mem_node_cons] at hv ⊢
          cases b
          · simp only [Bool.false_eq_true, if_false] at hv ⊢; exact ihl.pre p hv t ht
          · simp only [if_true] at hv ⊢; exact ihr.pre p hv t ht
    · intro v hv
      cases v with
      | nil =>
        simp only [List.nil_append]
        rw [mem_node_cons, mem_node_cons]
        simp [nil_mem]
      | cons b p =>
        simp only [List.cons_append]
        rw [mem_node_cons, mem_node_cons]
        rw [mem_node_cons] at hv
        cases b
        · simp only [Bool.false_eq_true, if_false] at hv ⊢; exact ihl.full p hv
        · simp only [if_true] at hv ⊢; exact ihr.full p hv

def Int' (N : Finset (List Bool)) : Finset (List Bool) := N.filter (fun v => v ++ [false] ∈ N)

theorem int_card (T : FBT) : (Int' T.nodes).card = T.internal := by
  induction T with
  | leaf =>
    have : Int' FBT.leaf.nodes = ∅ := by
      ext v; simp [Int', FBT.nodes]
    simp [this, FBT.internal]
  | node l r ihl ihr =>
    have h : Int' (FBT.node l r).nodes = insert []
        ((Int' l.nodes).image (List.cons false) ∪ (Int' r.nodes).image (List.cons true)) := by
      ext v
      cases v with
      | nil => simp [Int', mem_node_cons, nil_mem]
      | cons b p => cases b <;> simp [Int', mem_node_cons]
    have hdisj : Disjoint ((Int' l.nodes).image (List.cons false))
        ((Int' r.nodes).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hx'
      simp at hc
    rw [h, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective, ihl, ihr, FBT.internal]

def topC (C : Finset (List Bool)) (x : List Bool) : List Bool :=
  if _h : x = [] then [] else if x.dropLast ∈ C then x else topC C x.dropLast
termination_by x.length
decreasing_by
  cases x with
  | nil => exact absurd rfl _h
  | cons a l => simp

lemma topC_nil (C : Finset (List Bool)) : topC C [] = [] := by
  rw [topC]; simp

lemma topC_concat (C : Finset (List Bool)) (v : List Bool) (b : Bool) :
    topC C (v ++ [b]) = if v ∈ C then v ++ [b] else topC C v := by
  rw [topC]; simp

lemma topC_prefix (C : Finset (List Bool)) (x : List Bool) : topC C x <+: x := by
  induction x using List.reverseRecOn with
  | nil => rw [topC_nil]
  | append_singleton v b ih =>
    rw [topC_concat]
    split_ifs
    · exact List.prefix_refl _
    · exact ih.trans (List.prefix_append _ _)

lemma topC_idem (C : Finset (List Bool)) (x : List Bool) : topC C (topC C x) = topC C x := by
  induction x using List.reverseRecOn with
  | nil => rw [topC_nil, topC_nil]
  | append_singleton v b ih =>
    rw [topC_concat]
    split_ifs with h
    · rw [topC_concat, if_pos h]
    · exact ih

lemma topC_empty (x : List Bool) : topC ∅ x = [] := by
  induction x using List.reverseRecOn with
  | nil => rw [topC_nil]
  | append_singleton v b ih =>
    rw [topC_concat, if_neg (Finset.notMem_empty _)]
    exact ih

lemma concat_ne_topC (C : Finset (List Bool)) (v : List Bool) (b : Bool) :
    v ++ [b] ≠ topC C v := by
  intro h
  have h2 := (topC_prefix C v).length_le
  rw [← h] at h2
  simp only [List.length_append, List.length_cons, List.length_nil] at h2
  omega

section Construction

variable {T : FBT}

def blk (C : Finset (List Bool)) (x : List Bool) : Finset (List Bool) :=
  T.nodes.filter (fun y => topC C y = topC C x)

lemma blk_supIndep (C : Finset (List Bool)) :
    (T.nodes.image (blk (T := T) C)).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro B1 hB1 B2 hB2 hne
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hB1 hB2
  obtain ⟨x1, -, rfl⟩ := hB1
  obtain ⟨x2, -, rfl⟩ := hB2
  simp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [blk, Finset.mem_filter] at hy1 hy2
  apply hne
  have : topC C x1 = topC C x2 := hy1.2.symm.trans hy2.2
  simp only [blk, this]

lemma blk_sup (C : Finset (List Bool)) : (T.nodes.image (blk (T := T) C)).sup id = T.nodes := by
  apply le_antisymm
  · apply Finset.sup_le
    intro B hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.filter_subset _ _
  · intro y hy
    exact Finset.mem_sup.mpr ⟨blk C y, Finset.mem_image_of_mem _ hy, by simp [blk, hy]⟩

def PC (T : FBT) (C : Finset (List Bool)) : Finpartition T.nodes :=
  Finpartition.ofErase (T.nodes.image (blk (T := T) C)) (blk_supIndep C) (blk_sup C)

lemma PC_part (C : Finset (List Bool)) {y : List Bool} (hy : y ∈ T.nodes) :
    (PC T C).part y = blk (T := T) C y := by
  have hyb : y ∈ blk (T := T) C y := by simp [blk, hy]
  apply Finpartition.part_eq_of_mem
  · simp only [PC, Finpartition.ofErase_parts, Finset.mem_erase]
    refine ⟨?_, Finset.mem_image_of_mem _ hy⟩
    intro h
    rw [h] at hyb
    simp at hyb
  · exact hyb

lemma PC_mem_parts (C : Finset (List Bool)) {B : Finset (List Bool)} (hB : B ∈ (PC T C).parts) :
    ∃ x ∈ T.nodes, B = blk (T := T) C x := by
  simp only [PC, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image] at hB
  obtain ⟨-, x, hx, rfl⟩ := hB
  exact ⟨x, hx, rfl⟩

lemma blk_fbs (hS : Shape T.nodes) (C : Finset (List Bool)) {x : List Bool} (hx : x ∈ T.nodes) :
    IsFullBinarySubtree (blk (T := T) C x) := by
  refine ⟨topC C x, ?_, ?_, ?_, ?_⟩
  · simp only [blk, Finset.mem_filter]
    exact ⟨hS.pre x hx _ (topC_prefix C x), topC_idem C x⟩
  · intro v hv
    simp only [blk, Finset.mem_filter] at hv
    rw [← hv.2]
    exact topC_prefix C v
  · intro v hv hne
    simp only [blk, Finset.mem_filter] at hv ⊢
    obtain ⟨hvN, hvt⟩ := hv
    rcases List.eq_nil_or_concat v with rfl | ⟨w, b, rfl⟩
    · rw [topC_nil] at hvt
      exact absurd hvt hne
    · rw [List.concat_eq_append] at hvN hvt hne ⊢
      rw [topC_concat] at hvt
      split_ifs at hvt with hw
      · exact absurd hvt hne
      · rw [List.dropLast_concat]
        exact ⟨hS.pre _ hvN w (List.prefix_append _ _), hvt⟩
  · intro v hv
    simp only [blk, Finset.mem_filter] at hv ⊢
    rw [topC_concat, topC_concat]
    by_cases hvC : v ∈ C
    · simp only [hvC, if_true]
      rw [← hv.2]
      exact iff_of_false (fun h => concat_ne_topC C v false h.2)
        (fun h => concat_ne_topC C v true h.2)
    · simp only [hvC, if_false, hv.2, and_true]
      exact hS.full v hv.1

lemma PC_dec (hS : Shape T.nodes) (C : Finset (List Bool)) : IsDecomposition (PC T C) := by
  intro B hB
  obtain ⟨x, hx, rfl⟩ := PC_mem_parts C hB
  exact blk_fbs hS C hx

end Construction

def Φ {T : FBT} (P : Finpartition T.nodes) : Finset (List Bool) :=
  (Int' T.nodes).filter (fun v => v ++ [false] ∉ P.part v)

lemma Φ_PC {T : FBT} (C : Finset (List Bool)) (hC : C ⊆ Int' T.nodes) : Φ (PC T C) = C := by
  ext v
  simp only [Φ, Finset.mem_filter]
  constructor
  · rintro ⟨hvI, hv⟩
    have hvN : v ∈ T.nodes := (Finset.mem_filter.mp hvI).1
    rw [PC_part C hvN] at hv
    by_contra hvC
    apply hv
    simp only [blk, Finset.mem_filter, topC_concat, hvC, if_false]
    exact ⟨(Finset.mem_filter.mp hvI).2, trivial⟩
  · intro hvC
    have hvI := hC hvC
    have hvN : v ∈ T.nodes := (Finset.mem_filter.mp hvI).1
    refine ⟨hvI, ?_⟩
    rw [PC_part C hvN]
    simp only [blk, Finset.mem_filter, topC_concat, hvC, if_true, not_and]
    intro _ h
    exact concat_ne_topC C v false h

section Analysis

variable {T : FBT} (hS : Shape T.nodes) {P : Finpartition T.nodes} (hP : IsDecomposition P)
include hS hP

omit hS in
lemma bon {u : List Bool} (hu : u ∈ T.nodes) (b : Bool) :
    (u ++ [b] ∈ P.part u ↔ u ++ [false] ∈ P.part u) := by
  obtain ⟨t, -, -, -, h4⟩ := hP _ (P.part_mem.2 hu)
  cases b
  · rfl
  · exact (h4 u (P.mem_part hu)).symm

omit hS in
lemma cut {u : List Bool} (hu : u ∈ T.nodes) (huC : u ∈ Φ P) (b : Bool) :
    u ++ [b] ∉ P.part u := by
  rw [bon hP hu b]
  exact (Finset.mem_filter.mp huC).2

lemma noncut {u : List Bool} {b : Bool} (hub : u ++ [b] ∈ T.nodes) (huC : u ∉ Φ P) :
    u ++ [b] ∈ P.part u := by
  have hu : u ∈ T.nodes := hS.pre _ hub u (List.prefix_append _ _)
  have huf : u ++ [false] ∈ T.nodes := by
    cases b
    · exact hub
    · exact (hS.full u hu).2 hub
  have hI : u ∈ Int' T.nodes := Finset.mem_filter.mpr ⟨hu, huf⟩
  rw [bon hP hu b]
  by_contra h
  exact huC (Finset.mem_filter.mpr ⟨hI, h⟩)

lemma topC_mem : ∀ x ∈ T.nodes, topC (Φ P) x ∈ P.part x := by
  intro x
  induction x using List.reverseRecOn with
  | nil => intro hx; rw [topC_nil]; exact P.mem_part hx
  | append_singleton u b ih =>
    intro hx
    have hu : u ∈ T.nodes := hS.pre _ hx u (List.prefix_append _ _)
    rw [topC_concat]
    split_ifs with hC
    · exact P.mem_part hx
    · have h1 := noncut hS hP hx hC
      rw [P.part_eq_of_mem (P.part_mem.2 hu) h1]
      exact ih hu

lemma topC_eq_top {x : List Bool} (hx : x ∈ T.nodes) {t : List Bool}
    (hpre : ∀ v ∈ P.part x, t <+: v) (hpar : ∀ v ∈ P.part x, v ≠ t → v.dropLast ∈ P.part x) :
    topC (Φ P) x = t := by
  have hz := topC_mem hS hP x hx
  by_contra hne
  have hd := hpar _ hz hne
  have hidem := topC_idem (Φ P) x
  rcases List.eq_nil_or_concat (topC (Φ P) x) with h0 | ⟨w, b, hwb⟩
  · have := hpre _ hz
    rw [h0, List.prefix_nil] at this
    exact hne (h0.trans this.symm)
  · rw [List.concat_eq_append] at hwb
    rw [hwb, topC_concat] at hidem
    rw [hwb] at hz hd
    rw [List.dropLast_concat] at hd
    split_ifs at hidem with hw
    · have hwN : w ∈ T.nodes := P.part_subset x hd
      have := cut hP hwN hw b
      rw [P.part_eq_of_mem (P.part_mem.2 hx) hd] at this
      exact this hz
    · exact concat_ne_topC (Φ P) w b hidem.symm

lemma char {x y : List Bool} (hx : x ∈ T.nodes) (hy : y ∈ T.nodes) :
    y ∈ P.part x ↔ topC (Φ P) y = topC (Φ P) x := by
  constructor
  · intro hyx
    have hpy : P.part y = P.part x := P.part_eq_of_mem (P.part_mem.2 hx) hyx
    obtain ⟨t, -, hpre, hpar, -⟩ := hP _ (P.part_mem.2 hx)
    rw [topC_eq_top hS hP hx hpre hpar]
    rw [← hpy] at hpre hpar
    exact topC_eq_top hS hP hy hpre hpar
  · intro h
    have h1 := topC_mem hS hP y hy
    have h2 := topC_mem hS hP x hx
    rw [h] at h1
    have : P.part y = P.part x :=
      P.eq_of_mem_parts (P.part_mem.2 hy) (P.part_mem.2 hx) h1 h2
    rw [← this]
    exact P.mem_part hy

lemma two_le_iff : 2 ≤ P.parts.card ↔ Φ P ≠ ∅ := by
  constructor
  · intro h2 hΦ
    have hall : ∀ x ∈ T.nodes, x ∈ P.part [] := by
      intro x hx
      rw [char hS hP hS.root hx, hΦ, topC_empty, topC_empty]
    have : P.parts.card ≤ 1 := by
      rw [Finset.card_le_one]
      have key : ∀ B ∈ P.parts, B = P.part [] := by
        intro B hB
        obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
        have hxN : x ∈ T.nodes := P.subset hB hxB
        rw [← P.part_eq_of_mem hB hxB]
        exact P.part_eq_of_mem (P.part_mem.2 hS.root) (hall x hxN)
      intro a ha b hb
      rw [key a ha, key b hb]
    omega
  · intro hΦ
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hΦ
    obtain ⟨hvI, hvn⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvN, hvf⟩ := Finset.mem_filter.mp hvI
    have : 1 < P.parts.card := by
      rw [Finset.one_lt_card]
      refine ⟨P.part v, P.part_mem.2 hvN, P.part (v ++ [false]), P.part_mem.2 hvf, ?_⟩
      intro h
      apply hvn
      rw [h]
      exact P.mem_part hvf
    omega

end Analysis

lemma inj {T : FBT} (hS : Shape T.nodes) {P Q : Finpartition T.nodes} (hP : IsDecomposition P)
    (hQ : IsDecomposition Q) (h : Φ P = Φ Q) : P = Q := by
  have hpart : ∀ x ∈ T.nodes, P.part x = Q.part x := by
    intro x hx
    ext y
    by_cases hy : y ∈ T.nodes
    · rw [char hS hP hx hy, char hS hQ hx hy, h]
    · exact iff_of_false (fun h' => hy (P.part_subset x h')) (fun h' => hy (Q.part_subset x h'))
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hxN : x ∈ T.nodes := P.subset hB hx
    rw [← P.part_eq_of_mem hB hx, hpart x hxN]
    exact Q.part_mem.2 hxN
  · intro hB
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    have hxN : x ∈ T.nodes := Q.subset hB hx
    rw [← Q.part_eq_of_mem hB hx, ← hpart x hxN]
    exact P.part_mem.2 hxN

theorem count_all (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  have hS := shape T
  rw [Fintype.card_subtype, ← int_card, ← Finset.card_powerset]
  apply Finset.card_bij (fun P _ => Φ P)
  · intro P _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro P hP Q hQ h
    exact inj hS (Finset.mem_filter.1 hP).2 (Finset.mem_filter.1 hQ).2 h
  · intro S hS'
    exact ⟨PC T S, Finset.mem_filter.2 ⟨Finset.mem_univ _, PC_dec hS S⟩,
      Φ_PC S (Finset.mem_powerset.1 hS')⟩

theorem count_multi (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
      2 ^ T.internal - 1 := by
  have hS := shape T
  rw [Fintype.card_subtype, ← int_card, ← Finset.card_powerset,
    ← Finset.card_erase_of_mem (Finset.empty_mem_powerset _)]
  apply Finset.card_bij (fun P _ => Φ P)
  · intro P hP
    obtain ⟨hd, h2⟩ := (Finset.mem_filter.1 hP).2
    exact Finset.mem_erase.2 ⟨(two_le_iff hS hd).1 h2,
      Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
  · intro P hP Q hQ h
    exact inj hS (Finset.mem_filter.1 hP).2.1 (Finset.mem_filter.1 hQ).2.1 h
  · intro S hS'
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.1 hS'
    have hΦ := Φ_PC S (Finset.mem_powerset.1 hsub)
    refine ⟨PC T S, Finset.mem_filter.2 ⟨Finset.mem_univ _, PC_dec hS S, ?_⟩, hΦ⟩
    rw [two_le_iff hS (PC_dec hS S), hΦ]
    exact hne

end OMA.P_mo_447093

open OMA.P_mo_447093 in
theorem OMA.solution : type_of% @OMA.S_mo_447093.main :=
  fun T => ⟨count_multi T, count_all T⟩
