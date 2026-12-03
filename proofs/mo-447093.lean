import OMAStatements.S_mo_447093

namespace OMA.X_mo_447093

open OMA.S_mo_447093 Finset

abbrev Addr := List Bool

def branches : FBT → Finset Addr
  | .leaf => ∅
  | .node l r => insert [] ((branches l).image (List.cons false) ∪ (branches r).image (List.cons true))

lemma nil_nodes (T : FBT) : [] ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

lemma branches_subset (T : FBT) : branches T ⊆ T.nodes := by
  induction T with
  | leaf => simp [branches]
  | node l r hl hr =>
    simp only [branches, FBT.nodes]
    intro v hv
    rcases mem_insert.mp hv with rfl | hm
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((union_subset_union (image_mono _ hl) (image_mono _ hr)) hm)

lemma child_nodes (T : FBT) (v : Addr) (b : Bool) :
    v ++ [b] ∈ T.nodes ↔ v ∈ branches T := by
  induction T generalizing v with
  | leaf => simp [FBT.nodes, branches]
  | node l r hl hr =>
    cases v with
    | nil => cases b <;> simp [FBT.nodes, branches, nil_nodes]
    | cons a v =>
      cases a <;> simp [FBT.nodes, branches, hl, hr]

lemma card_branches (T : FBT) : (branches T).card = T.internal := by
  induction T with
  | leaf => rfl
  | node l r hl hr =>
    have hdisj : Disjoint ((branches l).image (List.cons false)) ((branches r).image (List.cons true)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      simp at hy
    rw [branches, card_insert_of_notMem (by simp), card_union_of_disjoint hdisj,
      card_image_of_injective _ List.cons_injective, card_image_of_injective _ List.cons_injective,
      hl, hr, FBT.internal]

def root (C : Finset Addr) (v : Addr) : Addr :=
  v.reverseRecOn [] (fun u b r => if u ∈ C then r else u ++ [b])

@[simp] lemma root_nil (C : Finset Addr) : root C [] = [] := by simp [root]

lemma root_child (C : Finset Addr) (v : Addr) (b : Bool) :
    root C (v ++ [b]) = if v ∈ C then root C v else v ++ [b] := by
  simp [root]

lemma root_prefix (C : Finset Addr) (v : Addr) : root C v <+: v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b h =>
    rw [root_child]
    split
    · exact h.trans ⟨[b], rfl⟩
    · exact List.prefix_rfl

lemma root_root (C : Finset Addr) (v : Addr) : root C (root C v) = root C v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b h =>
    by_cases hv : v ∈ C
    · simpa only [root_child, if_pos hv] using h
    · simp only [root_child, if_neg hv]

lemma root_mem (T : FBT) (C : Finset Addr) {v : Addr} (hv : v ∈ T.nodes) :
    root C v ∈ T.nodes := by
  induction v using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton v b h =>
    rw [root_child]
    split
    · exact h (branches_subset T ((child_nodes T v b).mp hv))
    · exact hv

lemma root_child_eq (C : Finset Addr) (v : Addr) (b : Bool) :
    root C (v ++ [b]) = root C v ↔ v ∈ C := by
  by_cases hv : v ∈ C
  · simp [root_child, hv]
  · rw [root_child, if_neg hv]
    have h := (root_prefix C v).length_le
    simp only [hv, iff_false]
    intro he
    have he' := congrArg List.length he
    simp at he'
    omega

def equivalence (C : Finset Addr) : Setoid Addr where
  r u v := root C u = root C v
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance decidableEquivalence (C : Finset Addr) : DecidableRel (equivalence C).r :=
  fun u v => inferInstanceAs (Decidable (root C u = root C v))

def build (T : FBT) (C : Finset Addr) : Finpartition T.nodes :=
  Finpartition.ofSetSetoid (equivalence C) T.nodes

lemma mem_build_part (T : FBT) (C : Finset Addr) {u v : Addr} :
    v ∈ (build T C).part u ↔ u ∈ T.nodes ∧ v ∈ T.nodes ∧ root C u = root C v :=
  Finpartition.mem_part_ofSetSetoid_iff_rel (s := equivalence C) T.nodes (a := u) (b := v)

lemma build_valid (T : FBT) (C : Finset Addr) : IsDecomposition (build T C) := by
  intro B hB
  obtain ⟨u, hu, rfl⟩ := (build T C).part_surjOn hB
  refine ⟨root C u, (mem_build_part T C).mpr ⟨hu, root_mem T C hu, (root_root C u).symm⟩,
    ?_, ?_, ?_⟩
  · intro v hv
    rw [(mem_build_part T C).mp hv |>.2.2]
    exact root_prefix C v
  · intro v hv hne
    obtain ⟨_, hv', hr⟩ := (mem_build_part T C).mp hv
    induction v using List.reverseRecOn with
    | nil => exact False.elim (hne (by simpa using hr.symm))
    | append_singleton v b h =>
      simp only [List.dropLast_concat]
      have hv₀ := (child_nodes T v b).mp hv'
      refine (mem_build_part T C).mpr ⟨hu, branches_subset T hv₀, ?_⟩
      rw [root_child] at hr
      split at hr
      · exact hr
      · exact False.elim (hne hr.symm)
  · intro v hv
    obtain ⟨_, _, hr⟩ := (mem_build_part T C).mp hv
    simp [mem_build_part, child_nodes, hr, eq_comm (a := root C v), root_child_eq]

def keep {T : FBT} (P : Finpartition T.nodes) : Finset Addr :=
  (branches T).filter fun u => u ++ [false] ∈ P.part u

lemma keep_subset {T : FBT} (P : Finpartition T.nodes) : keep P ⊆ branches T :=
  filter_subset _ _

lemma keep_build (T : FBT) {C : Finset Addr} (hC : C ⊆ branches T) :
    keep (build T C) = C := by
  ext u
  simp only [keep, mem_filter, mem_build_part, child_nodes]
  simp only [eq_comm (a := root C u), root_child_eq]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hC h, branches_subset T (hC h), hC h, h⟩⟩

lemma keep_iff_child {T : FBT} {P : Finpartition T.nodes} (hP : IsDecomposition P)
    {u : Addr} (hu : u ∈ branches T) (b : Bool) :
    u ∈ keep P ↔ u ++ [b] ∈ P.part u := by
  have hu' := branches_subset T hu
  obtain ⟨t, ht, hprefix, hparent, hfull⟩ := hP _ (P.part_mem.mpr hu')
  cases b with
  | false => simp [keep, hu]
  | true => simpa [keep, hu] using hfull u (P.mem_part hu')

lemma root_eq_top {T : FBT} {P : Finpartition T.nodes} (hP : IsDecomposition P)
    {B : Finset Addr} (hB : B ∈ P.parts) {t : Addr} (ht : t ∈ B)
    (hprefix : ∀ v ∈ B, t <+: v) (hparent : ∀ v ∈ B, v ≠ t → v.dropLast ∈ B)
    {v : Addr} (hv : v ∈ B) : root (keep P) v = t := by
  induction v using List.reverseRecOn with
  | nil =>
    have hn : t = [] := List.prefix_nil.mp (hprefix [] hv)
    simp [hn]
  | append_singleton u b ih =>
    have hu : u ∈ branches T := (child_nodes T u b).mp (P.le hB hv)
    rw [root_child]
    by_cases hvt : u ++ [b] = t
    · rw [hvt]
      apply if_neg
      intro hkeep
      have hv' := (keep_iff_child hP hu b).mp hkeep
      rw [hvt] at hv'
      have hpart : P.part u = B :=
        (P.part_eq_of_mem (P.part_mem.mpr (branches_subset T hu)) hv').symm.trans
          (P.part_eq_of_mem hB ht)
      have hlen := (hprefix u (hpart ▸ P.mem_part (branches_subset T hu))).length_le
      simp [← hvt] at hlen
    · have huB : u ∈ B := by simpa using hparent _ hv hvt
      have hkeep : u ∈ keep P := by
        apply (keep_iff_child hP hu b).mpr
        rwa [P.part_eq_of_mem hB huB]
      rw [if_pos hkeep, ih huB]

lemma part_root {T : FBT} {P : Finpartition T.nodes} (hP : IsDecomposition P)
    {v : Addr} (hv : v ∈ T.nodes) : root (keep P) v ∈ P.part v := by
  have hB := P.part_mem.mpr hv
  obtain ⟨t, ht, hp, hq, _⟩ := hP _ hB
  rw [root_eq_top hP hB ht hp hq (P.mem_part hv)]
  exact ht

lemma part_equiv_root {T : FBT} {P : Finpartition T.nodes} (hP : IsDecomposition P)
    {u v : Addr} (hu : u ∈ T.nodes) (hv : v ∈ T.nodes) :
    v ∈ P.part u ↔ root (keep P) u = root (keep P) v := by
  have hB := P.part_mem.mpr hu
  constructor
  · intro hv'
    obtain ⟨t, ht, hp, hq, _⟩ := hP _ hB
    rw [root_eq_top hP hB ht hp hq (P.mem_part hu), root_eq_top hP hB ht hp hq hv']
  · intro hr
    have hpart := P.eq_of_mem_parts hB (P.part_mem.mpr hv)
      (part_root hP hu) (hr ▸ part_root hP hv)
    rw [hpart]
    exact P.mem_part hv

lemma build_keep {T : FBT} {P : Finpartition T.nodes} (hP : IsDecomposition P) :
    build T (keep P) = P := by
  have H (u : Addr) (hu : u ∈ T.nodes) :
      (build T (keep P)).part u = P.part u := by
    ext v
    rw [mem_build_part, and_iff_right hu]
    constructor
    · rintro ⟨hv, h⟩
      exact (part_equiv_root hP hu hv).mpr h
    · intro h
      have hv := P.part_subset u h
      exact ⟨hv, (part_equiv_root hP hu hv).mp h⟩
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨u, hu, rfl⟩ := (build T (keep P)).part_surjOn hB
    rw [H u hu]
    exact P.part_mem.mpr hu
  · intro hB
    obtain ⟨u, hu, rfl⟩ := P.part_surjOn hB
    rw [← H u hu]
    exact (build T (keep P)).part_mem.mpr hu

def bijection (T : FBT) : {P : Finpartition T.nodes // IsDecomposition P} ≃ (branches T).powerset where
  toFun P := ⟨keep P.1, mem_powerset.mpr (keep_subset P.1)⟩
  invFun C := ⟨build T C.1, build_valid T C.1⟩
  left_inv P := Subtype.ext (build_keep P.2)
  right_inv C := Subtype.ext (keep_build T (mem_powerset.mp C.2))

end OMA.X_mo_447093

namespace OMA.X_mo_447093

open OMA.S_mo_447093 Finset

lemma whole_subtree (T : FBT) : IsFullBinarySubtree T.nodes := by
  refine ⟨[], nil_nodes T, fun _ _ => List.nil_prefix, ?_, ?_⟩
  · intro v hv hn
    induction v using List.reverseRecOn with
    | nil => exact False.elim (hn rfl)
    | append_singleton v b ih =>
      simpa only [List.dropLast_concat] using branches_subset T ((child_nodes T v b).mp hv)
  · intro v hv
    rw [child_nodes, child_nodes]

abbrev Good (T : FBT) := {P : Finpartition T.nodes // IsDecomposition P}

def onePiece (T : FBT) : Good T :=
  ⟨Finpartition.indiscrete (by simpa using (show T.nodes.Nonempty from ⟨[], nil_nodes T⟩).ne_empty),
    fun B hB => by
      simp only [Finpartition.indiscrete_parts, mem_singleton] at hB
      simpa [hB] using whole_subtree T⟩

lemma onePiece_only (T : FBT) (P : Good T) (h : ¬ 2 ≤ P.val.parts.card) :
    P = onePiece T := by
  apply Subtype.ext
  apply Finpartition.ext
  change P.val.parts = {T.nodes}
  let B := P.val.part []
  have hB : B ∈ P.val.parts := P.val.part_mem.mpr (nil_nodes T)
  have hone := Finset.card_le_one.mp (show P.val.parts.card ≤ 1 by omega)
  have he : P.val.parts = {B} := by
    ext D
    simp only [mem_singleton]
    exact ⟨fun hd => hone D hd B hB, fun hD => hD.symm ▸ hB⟩
  have hsup := P.val.sup_parts
  rw [he, Finset.sup_singleton] at hsup
  change B = T.nodes at hsup
  rw [he, hsup]

lemma counts (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
        2 ^ T.internal - 1 ∧
      Fintype.card (Good T) = 2 ^ T.internal := by
  classical
  have hall : Fintype.card (Good T) = 2 ^ T.internal := by
    simpa [Finset.card_powerset, card_branches] using Fintype.card_congr (bijection T)
  refine ⟨?_, hall⟩
  let S := {P : Good T // ¬ 2 ≤ P.val.parts.card}
  let M := {P : Good T // 2 ≤ P.val.parts.card}
  have hS : Fintype.card S = 1 := by
    let _ : Unique S :=
      { default := ⟨onePiece T, by simp [onePiece]⟩
        uniq := fun P => Subtype.ext (onePiece_only T P.val P.property) }
    exact Fintype.card_unique
  have hM : Fintype.card S = Fintype.card (Good T) - Fintype.card M :=
    Fintype.card_subtype_compl (fun P : Good T => 2 ≤ P.val.parts.card)
  have hsimp : Fintype.card M = 2 ^ T.internal - 1 := by
    rw [hS, hall] at hM
    omega
  let flatten : M ≃ {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} :=
    { toFun := fun P => ⟨P.val.val, P.val.property, P.property⟩
      invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr flatten).symm.trans hsimp

end OMA.X_mo_447093

theorem OMA.solution : type_of% @OMA.S_mo_447093.main := by
  intro T
  exact OMA.X_mo_447093.counts T
