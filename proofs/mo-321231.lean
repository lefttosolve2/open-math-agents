import OMAStatements.S_mo_321231
open OMA.S_mo_321231
namespace OMAAux_S_mo_321231
structure Tr where
  l : List Bool
instance : PartialOrder Tr where
  le s t := t.l <+: s.l
  le_refl s := List.prefix_refl _
  le_trans a b c h1 h2 := h2.trans h1
  le_antisymm a b h1 h2 := by
    have := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
    cases a
    cases b
    simp_all
def cone (s : Tr) : Set Tr := {t | t ≤ s}
lemma dn_cone (s : Tr) : dn (cone s) = cone s := by
  ext p
  constructor
  · intro h
    have comp : ∀ q ≤ p, s.l <+: q.l ∨ q.l <+: s.l := by
      intro q hq
      obtain ⟨r, hr, hrs⟩ := h q hq
      exact List.prefix_or_prefix_of_prefix (show s.l <+: r.l from hrs) (show q.l <+: r.l from hr)
    rcases comp p le_rfl with h1 | h1
    · exact h1
    show s.l <+: p.l
    by_contra hc
    obtain ⟨rest, hrest⟩ := h1
    cases rest with
    | nil =>
      apply hc
      rw [← hrest, List.append_nil]
    | cons b rest =>
      have hq : (⟨p.l ++ [!b]⟩ : Tr) ≤ p := List.prefix_append _ _
      rcases comp _ hq with h2 | h2
      · have h3 : s.l.length ≤ (p.l ++ [!b]).length := h2.length_le
        have h4 : rest = [] := by
          rw [← hrest] at h3
          simp at h3
          exact h3
        have h5 := h2.eq_of_length (by rw [← hrest, h4]; simp)
        rw [← hrest, h4] at h5
        simp at h5
      · change p.l ++ [!b] <+: s.l at h2
        rw [← hrest, List.prefix_append_right_inj] at h2
        simp at h2
  · intro h q hq
    exact ⟨q, le_rfl, le_trans hq h⟩
theorem main_aux : ¬ (∃ F : ∀ {P Q : Type} [PartialOrder P] [PartialOrder Q], (P →o Q) → Inv P Q,
  (∀ (P : Type) [PartialOrder P] (U : Reg P), (F (OrderHom.id (α := P))).obj U = U) ∧
  (∀ {P Q R : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
      (f : P →o Q) (g : Q →o R) (U : Reg R),
    (F (g.comp f)).obj U = (F f).obj ((F g).obj U))) := by
  rintro ⟨F, _, _⟩
  let root : Tr := ⟨[]⟩
  let f : Unit →o Tr := ⟨fun _ => root, fun _ _ _ => le_rfl⟩
  have φ := F f
  let C : Tr → Reg Tr := fun s => ⟨cone s, dn_cone s⟩
  have dn_univ : ∀ {P : Type} [PartialOrder P], dn (Set.univ : Set P) = Set.univ := by
    intro P _
    ext p
    simp only [Set.mem_univ, iff_true]
    intro q _
    exact ⟨q, le_rfl, trivial⟩
  have dn_empty : ∀ {P : Type} [PartialOrder P], dn (∅ : Set P) = ∅ := by
    intro P _
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨_, _, h'⟩ := h p le_rfl
    exact h'
  let top : Reg Tr := ⟨Set.univ, dn_univ⟩
  let bot : Reg Tr := ⟨∅, dn_empty⟩
  have hbot : (φ.obj bot).val = ∅ := by
    have h := φ.join ∅ bot (by
      show ∅ = dn _
      rw [Set.biUnion_empty, dn_empty])
    rw [h, Set.biUnion_empty, dn_empty]
  let S : Set (Reg Tr) := {U | (∃ s, U = C s) ∧ (φ.obj U).val = ∅}
  have htop : (φ.obj top).val = Set.univ := φ.top top rfl
  have hjoin : top.val = dn (⋃ U ∈ S, U.val) := by
    symm
    show _ = Set.univ
    rw [Set.eq_univ_iff_forall]
    intro p q _
    let c0 : Tr := ⟨q.l ++ [false]⟩
    let c1 : Tr := ⟨q.l ++ [true]⟩
    have h01 : bot.val = (C c0).val ∩ (C c1).val := by
      symm
      show cone c0 ∩ cone c1 = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨h0, h1⟩
      have a : q.l ++ [false] <+: r.l := h0
      have b : q.l ++ [true] <+: r.l := h1
      have := List.prefix_of_prefix_length_le a b (by simp)
      rw [List.prefix_append_right_inj] at this
      simp at this
    have hm := φ.meet (C c0) (C c1) bot h01
    rw [hbot] at hm
    have one : (φ.obj (C c0)).val = ∅ ∨ (φ.obj (C c1)).val = ∅ := by
      by_contra hc
      rw [not_or] at hc
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hc.1
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hc.2
      have : x ∈ (φ.obj (C c0)).val ∩ (φ.obj (C c1)).val := ⟨hx, Subsingleton.elim y x ▸ hy⟩
      rw [← hm] at this
      exact this
    rcases one with h | h
    · refine ⟨c0, List.prefix_append _ _, ?_⟩
      exact Set.mem_biUnion (x := C c0) ⟨⟨c0, rfl⟩, h⟩ (show c0 ≤ c0 from le_rfl)
    · refine ⟨c1, List.prefix_append _ _, ?_⟩
      exact Set.mem_biUnion (x := C c1) ⟨⟨c1, rfl⟩, h⟩ (show c1 ≤ c1 from le_rfl)
  have h := φ.join S top hjoin
  have e : (⋃ U ∈ S, (φ.obj U).val) = ∅ := by
    simp only [Set.iUnion_eq_empty]
    exact fun U hU => hU.2
  rw [htop, e, dn_empty] at h
  have : (() : Unit) ∈ (∅ : Set Unit) := h ▸ Set.mem_univ _
  exact this
end OMAAux_S_mo_321231

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by exact @OMAAux_S_mo_321231.main_aux
