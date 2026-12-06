import OMAStatements.S_mo_447093
import Mathlib

/-!
# Proof of MathOverflow 447093: Decomposing a full binary tree into full binary sub-trees

We construct an explicit bijection between valid full-binary-tree decompositions
`P : Finpartition T.nodes` of a full binary tree `T : FBT` and subsets `S` of the
internal nodes of `T` (the set of nodes whose children are kept in the same block as
themselves). Since `T` has `T.internal` internal nodes, this yields `2 ^ T.internal`
total decompositions, and removing the unique one-part decomposition (`{T.nodes}`)
gives `2 ^ T.internal - 1` decompositions into at least two parts.
-/

namespace OMA.P_mo_447093

open OMA.S_mo_447093

section Helpers

private lemma length_dropLast_cons {α : Type*} (a : α) (as : List α) :
    (a :: as).dropLast.length < (a :: as).length := by
  induction as generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.dropLast, List.length_cons, Nat.add_lt_add_iff_right]
    exact ih b

private lemma length_dropLast_lt {α : Type*} {u : List α} (hu : u ≠ []) :
    u.dropLast.length < u.length := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a as => exact length_dropLast_cons a as

private lemma dropLast_snoc {α : Type*} (v : List α) (b : α) :
    (v ++ [b]).dropLast = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (x :: ·) ih

private lemma eq_dropLast_append_last {α : Type*} {u : List α} (hu : u ≠ []) :
    ∃ b : α, u = u.dropLast ++ [b] := by
  induction u with
  | nil => exact absurd rfl hu
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons y ys =>
      obtain ⟨b, hb⟩ := ih (by simp)
      refine ⟨b, ?_⟩
      change x :: y :: ys = x :: ((y :: ys).dropLast ++ [b])
      rw [← hb]

private lemma dropLast_prefix {α : Type*} (u : List α) : u.dropLast <+: u := by
  by_cases hu : u = []
  · subst hu; simp
  · obtain ⟨b, hb⟩ := eq_dropLast_append_last hu
    exact ⟨[b], hb.symm⟩

private lemma prefix_length_le {α : Type*} {t v : List α} (htv : t <+: v) :
    t.length ≤ v.length := by
  obtain ⟨k, rfl⟩ := htv
  simp

private lemma mem_sup_id_iff {β : Type*} [DecidableEq β]
    (s : Finset (Finset β)) (x : β) :
    x ∈ s.sup id ↔ ∃ b ∈ s, x ∈ b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.mem_union, ih]

end Helpers

section FBTProps

private lemma nil_mem_nodes (T : FBT) : [] ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

private lemma mem_nodes_cons_false {l r : FBT} {w : List Bool} :
    false :: w ∈ (FBT.node l r).nodes ↔ w ∈ l.nodes := by
  simp [FBT.nodes]

private lemma mem_nodes_cons_true {l r : FBT} {w : List Bool} :
    true :: w ∈ (FBT.node l r).nodes ↔ w ∈ r.nodes := by
  simp [FBT.nodes]

private lemma dropLast_mem_nodes (T : FBT) {v : List Bool} (hv : v ∈ T.nodes) :
    v.dropLast ∈ T.nodes := by
  induction T generalizing v with
  | leaf =>
    simp [FBT.nodes] at hv ⊢
    subst hv
    rfl
  | node l r ihl ihr =>
    cases v with
    | nil => exact nil_mem_nodes _
    | cons b w =>
      cases b with
      | false =>
        rw [mem_nodes_cons_false] at hv
        cases w with
        | nil => exact nil_mem_nodes _
        | cons b' w' =>
          change false :: (b' :: w').dropLast ∈ (FBT.node l r).nodes
          rw [mem_nodes_cons_false]
          exact ihl hv
      | true =>
        rw [mem_nodes_cons_true] at hv
        cases w with
        | nil => exact nil_mem_nodes _
        | cons b' w' =>
          change true :: (b' :: w').dropLast ∈ (FBT.node l r).nodes
          rw [mem_nodes_cons_true]
          exact ihr hv

private lemma nodes_children_iff (T : FBT) (v : List Bool) :
    v ++ [false] ∈ T.nodes ↔ v ++ [true] ∈ T.nodes := by
  induction T generalizing v with
  | leaf =>
    simp [FBT.nodes]
  | node l r ihl ihr =>
    cases v with
    | nil =>
      simp [FBT.nodes, nil_mem_nodes]
    | cons b w =>
      cases b with
      | false =>
        change false :: (w ++ [false]) ∈ (FBT.node l r).nodes ↔
          false :: (w ++ [true]) ∈ (FBT.node l r).nodes
        rw [mem_nodes_cons_false, mem_nodes_cons_false]
        exact ihl w
      | true =>
        change true :: (w ++ [false]) ∈ (FBT.node l r).nodes ↔
          true :: (w ++ [true]) ∈ (FBT.node l r).nodes
        rw [mem_nodes_cons_true, mem_nodes_cons_true]
        exact ihr w

private lemma nodes_isFullBinarySubtree (T : FBT) : IsFullBinarySubtree T.nodes := by
  refine ⟨[], nil_mem_nodes T, ?_, ?_, ?_⟩
  · intro v _
    exact List.nil_prefix
  · intro v hv _
    exact dropLast_mem_nodes T hv
  · intro v _
    exact nodes_children_iff T v

private def internalNodes (T : FBT) : Finset (List Bool) :=
  T.nodes.filter (fun v => v ++ [false] ∈ T.nodes)

private lemma internalNodes_card (T : FBT) : (internalNodes T).card = T.internal := by
  induction T with
  | leaf =>
    have h : internalNodes FBT.leaf = ∅ := by
      ext v
      simp [internalNodes, FBT.nodes]
    simp [h, FBT.internal]
  | node l r ihl ihr =>
    have heq : internalNodes (FBT.node l r) =
        insert [] ((internalNodes l).image (false :: ·) ∪
          (internalNodes r).image (true :: ·)) := by
      ext v
      cases v with
      | nil =>
        simp [internalNodes, FBT.nodes, nil_mem_nodes]
      | cons b w =>
        cases b with
        | false =>
          simp [internalNodes, FBT.nodes]
        | true =>
          simp [internalNodes, FBT.nodes]
    have hnot : [] ∉ (internalNodes l).image (false :: ·) ∪
        (internalNodes r).image (true :: ·) := by
      simp
    have hdisj : Disjoint ((internalNodes l).image (false :: ·))
        ((internalNodes r).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), ihl, ihr, FBT.internal]

end FBTProps

section Bijection

open Classical

private def blockRoot (S : Finset (List Bool)) (u : List Bool) : List Bool :=
  match u with
  | [] => []
  | a :: as =>
    let p := (a :: as).dropLast
    if p ∈ S then blockRoot S p else a :: as
termination_by u.length
decreasing_by
  exact length_dropLast_cons a as

private lemma blockRoot_nil (S : Finset (List Bool)) : blockRoot S [] = [] := by
  rw [blockRoot]

private lemma blockRoot_ne_nil {S : Finset (List Bool)} {u : List Bool} (hu : u ≠ []) :
    blockRoot S u = if u.dropLast ∈ S then blockRoot S u.dropLast else u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a as => rw [blockRoot]

private lemma blockRoot_snoc (S : Finset (List Bool)) (v : List Bool) (b : Bool) :
    blockRoot S (v ++ [b]) = if v ∈ S then blockRoot S v else v ++ [b] := by
  rw [blockRoot_ne_nil (by simp), dropLast_snoc]

private lemma blockRoot_prefix (S : Finset (List Bool)) (u : List Bool) :
    blockRoot S u <+: u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases u with
    | nil => rw [blockRoot_nil]
    | cons a as =>
      rw [blockRoot_ne_nil (by simp)]
      split_ifs with h
      · have hlt : (a :: as).dropLast.length < n := by
          rw [← hn]; exact length_dropLast_cons a as
        exact (ih _ hlt _ rfl).trans (dropLast_prefix _)
      · exact List.prefix_refl _

private lemma blockRoot_idemp (S : Finset (List Bool)) (u : List Bool) :
    blockRoot S (blockRoot S u) = blockRoot S u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases u with
    | nil => rw [blockRoot_nil, blockRoot_nil]
    | cons a as =>
      rw [blockRoot_ne_nil (u := a :: as) (by simp)]
      split_ifs with h
      · have hlt : (a :: as).dropLast.length < n := by
          rw [← hn]; exact length_dropLast_cons a as
        exact ih _ hlt _ rfl
      · rw [blockRoot_ne_nil (u := a :: as) (by simp), if_neg h]

private lemma blockRoot_mem_nodes {T : FBT} (S : Finset (List Bool)) {u : List Bool}
    (hu : u ∈ T.nodes) : blockRoot S u ∈ T.nodes := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases u with
    | nil => rw [blockRoot_nil]; exact nil_mem_nodes T
    | cons a as =>
      rw [blockRoot_ne_nil (by simp)]
      split_ifs with h
      · have hlt : (a :: as).dropLast.length < n := by
          rw [← hn]; exact length_dropLast_cons a as
        exact ih _ hlt (dropLast_mem_nodes T hu) rfl
      · exact hu

private noncomputable def roots (T : FBT) (S : Finset (List Bool)) : Finset (List Bool) :=
  T.nodes.filter (fun t => blockRoot S t = t)

private noncomputable def block (T : FBT) (S : Finset (List Bool)) (t : List Bool) :
    Finset (List Bool) :=
  T.nodes.filter (fun v => blockRoot S v = t)

private lemma block_isFullBinarySubtree {T : FBT} {S : Finset (List Bool)}
    {t : List Bool} (ht : t ∈ roots T S) :
    IsFullBinarySubtree (block T S t) := by
  simp only [roots, Finset.mem_filter] at ht
  refine ⟨t, Finset.mem_filter.mpr ht, ?_, ?_, ?_⟩
  · intro v hv
    simp only [block, Finset.mem_filter] at hv
    rw [← hv.2]
    exact blockRoot_prefix S v
  · intro v hv hne
    simp only [block, Finset.mem_filter] at hv ⊢
    have hv0 : v ≠ [] := by
      intro hnil
      apply hne
      rw [← hv.2, hnil, blockRoot_nil]
    rw [blockRoot_ne_nil hv0] at hv
    split_ifs at hv with hmem
    · exact ⟨dropLast_mem_nodes T hv.1, hv.2⟩
    · exact absurd hv.2 hne
  · intro v hv
    simp only [block, Finset.mem_filter] at hv ⊢
    constructor
    · intro hvf
      refine ⟨(nodes_children_iff T v).mp hvf.1, ?_⟩
      rw [blockRoot_snoc] at hvf ⊢
      split_ifs at hvf with hmem
      · rw [if_pos hmem]; exact hvf.2
      · exfalso
        have hlen := prefix_length_le (blockRoot_prefix S v)
        rw [hv.2, ← hvf.2] at hlen
        simp at hlen
    · intro hvt
      refine ⟨(nodes_children_iff T v).mpr hvt.1, ?_⟩
      rw [blockRoot_snoc] at hvt ⊢
      split_ifs at hvt with hmem
      · rw [if_pos hmem]; exact hvt.2
      · exfalso
        have hlen := prefix_length_le (blockRoot_prefix S v)
        rw [hv.2, ← hvt.2] at hlen
        simp at hlen

private abbrev Decomp (T : FBT) := {P : Finpartition T.nodes // IsDecomposition P}
private abbrev Sub (T : FBT) := {S : Finset (List Bool) // S ⊆ internalNodes T}

private noncomputable def ofSubset (T : FBT) (S : Sub T) : Decomp T := by
  refine ⟨⟨(roots T S.1).image (block T S.1), ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨t₁, _, rfl⟩ := hB₁
    obtain ⟨t₂, _, rfl⟩ := hB₂
    change Disjoint (block T S.1 t₁) (block T S.1 t₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [block, Finset.mem_filter] at hv₁ hv₂
    apply hne
    rw [← hv₁.2, hv₂.2]
  · refine le_antisymm (Finset.sup_le ?_) ?_
    · intro B hB
      simp only [Finset.mem_image] at hB
      obtain ⟨t, _, rfl⟩ := hB
      exact Finset.filter_subset _ _
    · intro v hv
      have hsub : block T S.1 (blockRoot S.1 v) ⊆
          ((roots T S.1).image (block T S.1)).sup id := by
        refine Finset.le_sup (f := id) ?_
        rw [Finset.mem_image]
        refine ⟨blockRoot S.1 v, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨blockRoot_mem_nodes S.1 hv, blockRoot_idemp S.1 v⟩
      exact hsub (Finset.mem_filter.mpr ⟨hv, rfl⟩)
  · intro hbot
    rw [Finset.mem_image] at hbot
    obtain ⟨t, ht, hB⟩ := hbot
    have hmem : t ∈ block T S.1 t := by
      simp only [roots, block, Finset.mem_filter] at ht ⊢
      exact ht
    change block T S.1 t = (∅ : Finset (List Bool)) at hB
    rw [hB] at hmem
    simp at hmem
  · intro B hB
    rw [Finset.mem_image] at hB
    obtain ⟨t, ht, rfl⟩ := hB
    exact block_isFullBinarySubtree ht

private noncomputable def kept (T : FBT) (P : Decomp T) : Sub T :=
  ⟨(internalNodes T).filter (fun v => ∃ B ∈ P.1.parts, v ∈ B ∧ v ++ [false] ∈ B),
    Finset.filter_subset _ _⟩

private lemma partition_disjoint {T : FBT} (P : Finpartition T.nodes)
    {B₁ B₂ : Finset (List Bool)} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts)
    {v : List Bool} (hv₁ : v ∈ B₁) (hv₂ : v ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  have hdisj := (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep) hB₁ hB₂ hne
  exact (Finset.disjoint_left.mp hdisj) hv₁ hv₂

private lemma block_eq_of_part {T : FBT} (P : Decomp T) {B : Finset (List Bool)}
    (hB : B ∈ P.1.parts) {t : List Bool} (ht : t ∈ B)
    (hpref : ∀ v ∈ B, t <+: v)
    (hdrop : ∀ v ∈ B, v ≠ t → v.dropLast ∈ B)
    (hchild : ∀ v ∈ B, v ++ [false] ∈ B ↔ v ++ [true] ∈ B) :
    B = block T (kept T P).1 t ∧ t ∈ roots T (kept T P).1 := by
  have hsubT : ∀ {v : List Bool}, v ∈ B → v ∈ T.nodes := by
    intro v hv
    have hle : B ≤ P.1.parts.sup id := Finset.le_sup (f := id) hB
    rw [P.1.sup_parts] at hle
    exact hle hv
  have hroot : blockRoot (kept T P).1 t = t := by
    by_cases ht0 : t = []
    · rw [ht0, blockRoot_nil]
    · rw [blockRoot_ne_nil ht0]
      split_ifs with hmem
      · exfalso
        simp only [kept, Finset.mem_filter] at hmem
        obtain ⟨B', hB', hdtB', hfcB'⟩ := hmem.2
        have hch' := (P.2 B' hB')
        obtain ⟨t', _, _, _, hchild'⟩ := hch'
        have htcB' : t.dropLast ++ [true] ∈ B' := (hchild' t.dropLast hdtB').mp hfcB'
        obtain ⟨b, hb⟩ := eq_dropLast_append_last ht0
        have htB' : t ∈ B' := by
          rw [hb]
          cases b with
          | false => exact hfcB'
          | true => exact htcB'
        have heq := partition_disjoint P.1 hB hB' ht htB'
        subst heq
        have hlen := prefix_length_le (hpref t.dropLast hdtB')
        have hlt := length_dropLast_lt ht0
        omega
      · rfl
  have hmem_to : ∀ v ∈ B, blockRoot (kept T P).1 v = t := by
    intro v hv
    induction hn : v.length using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases hvt : v = t
      · rw [hvt, hroot]
      · have hvp : v ≠ [] := by
          intro h0
          have hlen0 := prefix_length_le (hpref [] (h0 ▸ hv))
          simp only [List.length_nil, Nat.le_zero] at hlen0
          exact hvt (h0.trans (List.eq_nil_of_length_eq_zero hlen0).symm)
        have hvd : v.dropLast ∈ B := hdrop v hv hvt
        obtain ⟨b, hb⟩ := eq_dropLast_append_last hvp
        have hfc : v.dropLast ++ [false] ∈ B := by
          cases b with
          | false => exact hb ▸ hv
          | true => exact (hchild v.dropLast hvd).mpr (hb ▸ hv)
        have hkept : v.dropLast ∈ (kept T P).1 := by
          simp only [kept, internalNodes, Finset.mem_filter]
          exact ⟨⟨hsubT hvd, hsubT hfc⟩, B, hB, hvd, hfc⟩
        rw [blockRoot_ne_nil hvp, if_pos hkept]
        have hlt : v.dropLast.length < n := by
          rw [← hn]; exact length_dropLast_lt hvp
        exact ih v.dropLast.length hlt v.dropLast hvd rfl
  have hmem_from : ∀ v ∈ T.nodes, blockRoot (kept T P).1 v = t → v ∈ B := by
    intro v hvT hvroot
    induction hn : v.length using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases hvt : v = t
      · exact hvt ▸ ht
      · have hvp : v ≠ [] := by
          intro h0
          rw [h0, blockRoot_nil] at hvroot
          exact hvt (by rw [h0, hvroot])
        rw [blockRoot_ne_nil hvp] at hvroot
        split_ifs at hvroot with hkept
        · have hlt : v.dropLast.length < n := by
            rw [← hn]; exact length_dropLast_lt hvp
          have hvdB : v.dropLast ∈ B :=
            ih v.dropLast.length hlt v.dropLast (dropLast_mem_nodes T hvT) hvroot rfl
          simp only [kept, Finset.mem_filter] at hkept
          obtain ⟨B', hB', hvdB', hfcB'⟩ := hkept.2
          have heq := partition_disjoint P.1 hB hB' hvdB hvdB'
          subst heq
          obtain ⟨b, hb⟩ := eq_dropLast_append_last hvp
          rw [hb]
          cases b with
          | false => exact hfcB'
          | true => exact (hchild v.dropLast hvdB).mp hfcB'
        · exact absurd hvroot hvt
  refine ⟨?_, Finset.mem_filter.mpr ⟨hsubT ht, hroot⟩⟩
  ext v
  simp only [block, Finset.mem_filter]
  exact ⟨fun hv => ⟨hsubT hv, hmem_to v hv⟩, fun hv => hmem_from v hv.1 hv.2⟩

private lemma ofSubset_kept {T : FBT} (P : Decomp T) : ofSubset T (kept T P) = P := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  simp only [ofSubset, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htT : t ∈ T.nodes := (Finset.mem_filter.mp ht).1
    have htroot : blockRoot (kept T P).1 t = t := (Finset.mem_filter.mp ht).2
    rw [← P.1.sup_parts, mem_sup_id_iff] at htT
    obtain ⟨B, hB, htB⟩ := htT
    obtain ⟨tB, htBB, hpref, hdrop, hchild⟩ := P.2 B hB
    obtain ⟨hBeq, _⟩ := block_eq_of_part P hB htBB hpref hdrop hchild
    have ht_eq : tB = t := by
      rw [hBeq] at htB
      simp only [block, Finset.mem_filter] at htB
      rw [htB.2] at htroot
      exact htroot
    rw [← ht_eq, ← hBeq]
    exact hB
  · intro hB
    obtain ⟨t, ht, hpref, hdrop, hchild⟩ := P.2 B hB
    obtain ⟨hBeq, htroot⟩ := block_eq_of_part P hB ht hpref hdrop hchild
    exact ⟨t, htroot, hBeq.symm⟩

private lemma kept_ofSubset {T : FBT} (S : Sub T) : kept T (ofSubset T S) = S := by
  apply Subtype.ext
  ext v
  simp only [kept, ofSubset, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hvint, _, ⟨t, _, rfl⟩, hvB, hvfB⟩
    simp only [block, Finset.mem_filter] at hvB hvfB
    rw [blockRoot_snoc] at hvfB
    split_ifs at hvfB with hvS
    · exact hvS
    · exfalso
      have hlen := prefix_length_le (blockRoot_prefix S.1 v)
      rw [hvB.2, ← hvfB.2] at hlen
      simp at hlen
  · intro hvS
    have hvint : v ∈ internalNodes T := S.2 hvS
    have hvT : v ∈ T.nodes := (Finset.mem_filter.mp hvint).1
    have hvfT : v ++ [false] ∈ T.nodes := (Finset.mem_filter.mp hvint).2
    refine ⟨hvint, block T S.1 (blockRoot S.1 v),
      ⟨blockRoot S.1 v, Finset.mem_filter.mpr ⟨blockRoot_mem_nodes S.1 hvT,
        blockRoot_idemp S.1 v⟩, rfl⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hvT, rfl⟩
    · refine Finset.mem_filter.mpr ⟨hvfT, ?_⟩
      rw [blockRoot_snoc, if_pos hvS]

private noncomputable def decompEquivSub (T : FBT) : Decomp T ≃ Sub T where
  toFun := kept T
  invFun := ofSubset T
  left_inv := ofSubset_kept
  right_inv := kept_ofSubset

private lemma card_decomp (T : FBT) : Fintype.card (Decomp T) = 2 ^ T.internal := by
  have e₁ : Decomp T ≃ (internalNodes T).powerset :=
    (decompEquivSub T).trans
      { toFun := fun S => ⟨S.1, Finset.mem_powerset.mpr S.2⟩
        invFun := fun S => ⟨S.1, Finset.mem_powerset.mp S.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Fintype.card_congr e₁, Fintype.card_coe, Finset.card_powerset, internalNodes_card]

private noncomputable def indiscreteDecomp (T : FBT) : Decomp T := by
  refine ⟨⟨{T.nodes}, ?_, Finset.sup_singleton, ?_⟩, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  · intro hbot
    rw [Finset.mem_singleton] at hbot
    have hnil : [] ∈ (⊥ : Finset (List Bool)) := hbot ▸ nil_mem_nodes T
    simp at hnil
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    exact nodes_isFullBinarySubtree T

private lemma eq_indiscrete_of_not_two_le {T : FBT} (P : Decomp T)
    (hnot : ¬ 2 ≤ P.1.parts.card) : P = indiscreteDecomp T := by
  have hne : P.1.parts.Nonempty := by
    have hnil : [] ∈ P.1.parts.sup id := by
      rw [P.1.sup_parts]; exact nil_mem_nodes T
    rw [mem_sup_id_iff] at hnil
    obtain ⟨B, hB, _⟩ := hnil
    exact ⟨B, hB⟩
  have hcard : P.1.parts.card = 1 := by
    have hpos := Finset.Nonempty.card_pos hne
    omega
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
  have hBT : B = T.nodes := by
    have hsup := P.1.sup_parts
    rw [hB, Finset.sup_singleton] at hsup
    exact hsup
  apply Subtype.ext
  apply Finpartition.ext
  rw [hB, hBT]
  rfl

private lemma card_decomp_ge_two (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
      2 ^ T.internal - 1 := by
  let Q := {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card}
  have e : Q ⊕ Unit ≃ Decomp T :=
    { toFun := fun x => match x with
        | .inl P => ⟨P.1, P.2.1⟩
        | .inr () => indiscreteDecomp T
      invFun := fun P =>
        if h : 2 ≤ P.1.parts.card then .inl ⟨P.1, P.2, h⟩ else .inr ()
      left_inv := fun x => by
        cases x with
        | inl P =>
          simp only [P.2.2, ↓reduceDIte]
          rfl
        | inr u =>
          cases u
          have hnot : ¬ 2 ≤ (indiscreteDecomp T).1.parts.card := by
            simp [indiscreteDecomp]
          simp [hnot]
      right_inv := fun P => by
        dsimp only
        split_ifs with h
        · rfl
        · exact (eq_indiscrete_of_not_two_le P h).symm }
  have hsum := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit, card_decomp] at hsum
  change Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} + 1 =
    2 ^ T.internal at hsum
  omega

theorem proof_main : ∀ T : FBT,
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
        2 ^ T.internal - 1 ∧
      Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  intro T
  exact ⟨card_decomp_ge_two T, card_decomp T⟩

end Bijection

end OMA.P_mo_447093

theorem OMA.solution : type_of% @OMA.S_mo_447093.main := @OMA.P_mo_447093.proof_main
