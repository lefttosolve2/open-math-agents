import OMAStatements.S_mo_321231
import Mathlib

namespace OMA.S_mo_321231

private structure Node where
  val : List Bool
deriving DecidableEq

private instance : PartialOrder Node where
  le a b := b.val <+: a.val
  le_refl a := List.prefix_refl a.val
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm a b hab hba := by
    cases a
    cases b
    congr
    exact hba.eq_of_length (le_antisymm hba.length_le hab.length_le)

private lemma prefix_comparable :
    ∀ {a b c : List Bool}, a <+: c → b <+: c → a <+: b ∨ b <+: a
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _, [], _, _, _ => Or.inr List.nil_prefix
  | _ :: _, _ :: _, [], ha, _ => by simp at ha
  | _ :: _, _ :: _, _ :: _, ha, hb => by
      rcases List.cons_prefix_cons.mp ha with ⟨rfl, hxa⟩
      rcases List.cons_prefix_cons.mp hb with ⟨rfl, hyb⟩
      rcases prefix_comparable hxa hyb with h | h
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private lemma not_both_prefix :
    ∀ (s : List Bool) {b1 b2 : Bool} {w1 w2 r : List Bool},
      b1 ≠ b2 → s ++ b1 :: w1 <+: r → s ++ b2 :: w2 <+: r → False
  | [], _, _, _, _, [], _, h1, _ => by simp at h1
  | [], _, _, _, _, _ :: _, hne, h1, h2 => by
      rcases List.cons_prefix_cons.mp h1 with ⟨rfl, _⟩
      rcases List.cons_prefix_cons.mp h2 with ⟨h, _⟩
      exact hne h.symm
  | _ :: _, _, _, _, _, [], _, h1, _ => by simp at h1
  | _ :: t, _, _, _, _, _ :: rs, hne, h1, h2 => by
      rcases List.cons_prefix_cons.mp h1 with ⟨_, h1'⟩
      rcases List.cons_prefix_cons.mp h2 with ⟨_, h2'⟩
      exact not_both_prefix t hne h1' h2'

private lemma dn_mono {P : Type} [PartialOrder P] {U V : Set P} (h : U ⊆ V) :
    dn U ⊆ dn V := by
  intro p hp q hq
  obtain ⟨r, hrq, hrU⟩ := hp q hq
  exact ⟨r, hrq, h hrU⟩

private lemma dn_empty (P : Type) [PartialOrder P] : dn (∅ : Set P) = ∅ := by
  ext p
  simp only [dn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨_, _, hr⟩ := h p (le_refl p)
  exact hr

private lemma dn_univ (P : Type) [PartialOrder P] : dn (Set.univ : Set P) = Set.univ := by
  ext p
  simp only [dn, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro q _
  exact ⟨q, le_refl q, trivial⟩

private def basicReg (s : List Bool) : Reg Node :=
  ⟨{t : Node | s <+: t.val}, by
    ext t
    simp only [dn, Set.mem_ofPred_eq]
    constructor
    · intro ht
      by_contra hnot
      by_cases hrev : t.val <+: s
      · obtain ⟨w, hw⟩ := hrev
        cases w with
        | nil =>
          rw [List.append_nil] at hw
          exact hnot (hw ▸ List.prefix_refl t.val)
        | cons b rest =>
          let q : Node := ⟨t.val ++ [!b]⟩
          have hqt : q ≤ t := ⟨[!b], rfl⟩
          obtain ⟨r, hrq, hrs⟩ := ht q hqt
          rw [← hw] at hrs
          exact not_both_prefix t.val (by cases b <;> decide) hrs hrq
      · obtain ⟨r, hrt, hrs⟩ := ht t (le_refl t)
        rcases prefix_comparable hrs hrt with h | h
        · exact hnot h
        · exact hrev h
    · intro hst q hqt
      exact ⟨q, le_refl q, hst.trans hqt⟩⟩

private lemma basicReg_disjoint (s : List Bool) :
    (basicReg (s ++ [false])).val ∩ (basicReg (s ++ [true])).val = ∅ := by
  ext r
  simp only [basicReg, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro h1 h2
  exact not_both_prefix s (by decide) h1 h2

private lemma basicReg_join (s : List Bool) :
    (basicReg s).val =
      dn (⋃ U ∈ ({basicReg (s ++ [false]), basicReg (s ++ [true])} : Set (Reg Node)), U.val) := by
  have hunion :
      (⋃ U ∈ ({basicReg (s ++ [false]), basicReg (s ++ [true])} : Set (Reg Node)), U.val) =
      (basicReg (s ++ [false])).val ∪ (basicReg (s ++ [true])).val := by
    ext r
    simp
  rw [hunion]
  apply Set.Subset.antisymm
  · intro p hp q hqp
    have hsq : s <+: q.val := hp.trans hqp
    obtain ⟨w, hw⟩ := hsq
    cases w with
    | nil =>
      refine ⟨⟨s ++ [false]⟩, ?_, Or.inl (List.prefix_refl _)⟩
      change q.val <+: s ++ [false]
      rw [← hw, List.append_nil]
      exact ⟨[false], rfl⟩
    | cons b rest =>
      refine ⟨q, le_refl q, ?_⟩
      cases b with
      | false =>
        left
        change s ++ [false] <+: q.val
        rw [← hw]
        exact ⟨rest, by simp⟩
      | true =>
        right
        change s ++ [true] <+: q.val
        rw [← hw]
        exact ⟨rest, by simp⟩
  · have hsub : (basicReg (s ++ [false])).val ∪ (basicReg (s ++ [true])).val ⊆ (basicReg s).val := by
      rintro r (hr | hr)
      · exact (List.prefix_append s [false]).trans hr
      · exact (List.prefix_append s [true]).trans hr
    calc dn ((basicReg (s ++ [false])).val ∪ (basicReg (s ++ [true])).val)
        ⊆ dn (basicReg s).val := dn_mono hsub
      _ = (basicReg s).val := (basicReg s).property

private lemma unit_reg_cases (U : Reg Unit) : U.val = ∅ ∨ U.val = Set.univ := by
  by_cases h : () ∈ U.val
  · right
    ext x
    cases x
    simp [h]
  · left
    ext x
    cases x
    simp [h]

private lemma no_inv_unit_node (φ : Inv Unit Node) : False := by
  classical
  let botN : Reg Node := ⟨∅, dn_empty Node⟩
  let topN : Reg Node := ⟨Set.univ, dn_univ Node⟩
  have htop : (φ.obj topN).val = Set.univ := φ.top topN rfl
  have hbot : (φ.obj botN).val = ∅ := by
    have hj := φ.join (∅ : Set (Reg Node)) botN (by simp [botN, dn_empty])
    simpa [dn_empty] using hj
  have hsplit : ∀ s : List Bool, (φ.obj (basicReg s)).val = Set.univ →
      ((φ.obj (basicReg (s ++ [false]))).val = Set.univ ∧
        (φ.obj (basicReg (s ++ [true]))).val = ∅) ∨
      ((φ.obj (basicReg (s ++ [false]))).val = ∅ ∧
        (φ.obj (basicReg (s ++ [true]))).val = Set.univ) := by
    intro s hs
    have hmeet : (φ.obj botN).val =
        (φ.obj (basicReg (s ++ [false]))).val ∩ (φ.obj (basicReg (s ++ [true]))).val :=
      φ.meet (basicReg (s ++ [false])) (basicReg (s ++ [true])) botN (basicReg_disjoint s).symm
    rw [hbot] at hmeet
    have hjoin := φ.join ({basicReg (s ++ [false]), basicReg (s ++ [true])} : Set (Reg Node))
      (basicReg s) (basicReg_join s)
    rw [hs] at hjoin
    rcases unit_reg_cases (φ.obj (basicReg (s ++ [false]))) with hf | hf <;>
      rcases unit_reg_cases (φ.obj (basicReg (s ++ [true]))) with ht | ht
    · exfalso
      have hbi : (⋃ U ∈ ({basicReg (s ++ [false]), basicReg (s ++ [true])} : Set (Reg Node)),
          (φ.obj U).val) = ∅ := by
        ext x
        simp [hf, ht]
      rw [hbi, dn_empty] at hjoin
      have : () ∈ (∅ : Set Unit) := hjoin ▸ Set.mem_univ ()
      exact this
    · exact Or.inr ⟨hf, ht⟩
    · exact Or.inl ⟨hf, ht⟩
    · exfalso
      rw [hf, ht, Set.univ_inter] at hmeet
      have : () ∈ (∅ : Set Unit) := hmeet.symm ▸ Set.mem_univ ()
      exact this
  let pref : ℕ → List Bool := Nat.rec [] fun _ prev =>
    if (φ.obj (basicReg (prev ++ [false]))).val = Set.univ then
      prev ++ [false]
    else
      prev ++ [true]
  let other : ℕ → List Bool := fun n =>
    if (φ.obj (basicReg (pref n ++ [false]))).val = Set.univ then
      pref n ++ [true]
    else
      pref n ++ [false]
  have hpref_univ : ∀ n : ℕ, (φ.obj (basicReg (pref n))).val = Set.univ := by
    intro n
    induction n with
    | zero =>
      have h0 : basicReg [] = topN := by
        apply Subtype.ext
        ext t
        simp [basicReg, topN]
      simpa [pref, h0] using htop
    | succ n ih =>
      dsimp only [pref]
      split_ifs with h
      · exact h
      · rcases hsplit (pref n) ih with ⟨hf, _⟩ | ⟨_, ht⟩
        · exact (h hf).elim
        · exact ht
  have hother_empty : ∀ n : ℕ, (φ.obj (basicReg (other n))).val = ∅ := by
    intro n
    dsimp only [other]
    split_ifs with h
    · rcases hsplit (pref n) (hpref_univ n) with ⟨_, ht⟩ | ⟨hf, _⟩
      · exact ht
      · exfalso
        rw [hf] at h
        have : () ∈ (∅ : Set Unit) := h ▸ Set.mem_univ ()
        exact this
    · rcases hsplit (pref n) (hpref_univ n) with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact (h hf).elim
      · exact hf
  have hcover_len : ∀ n : ℕ, ∀ l : List Bool, l.length = n →
      l = pref n ∨ ∃ k < n, other k <+: l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      left
      exact List.eq_nil_of_length_eq_zero hl
    | succ n ih =>
      intro l hl
      rcases List.eq_nil_or_concat l with rfl | ⟨init, b, rfl⟩
      · simp at hl
      · rw [List.concat_eq_append] at hl ⊢
        have hlen : init.length = n := by
          simp at hl
          omega
        rcases ih init hlen with rfl | ⟨k, hk, hpre⟩
        · by_cases h : (φ.obj (basicReg (pref n ++ [false]))).val = Set.univ
          · cases b with
            | false =>
              left
              change pref n ++ [false] =
                if (φ.obj (basicReg (pref n ++ [false]))).val = Set.univ then
                  pref n ++ [false]
                else pref n ++ [true]
              rw [if_pos h]
            | true =>
              right
              refine ⟨n, Nat.lt_succ_self n, ?_⟩
              dsimp only [other]
              rw [if_pos h]
          · cases b with
            | false =>
              right
              refine ⟨n, Nat.lt_succ_self n, ?_⟩
              dsimp only [other]
              rw [if_neg h]
            | true =>
              left
              change pref n ++ [true] =
                if (φ.obj (basicReg (pref n ++ [false]))).val = Set.univ then
                  pref n ++ [false]
                else pref n ++ [true]
              rw [if_neg h]
        · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hpre.trans (List.prefix_append init [b])⟩
  let S : Set (Reg Node) := Set.range fun n : ℕ => basicReg (other n)
  have hS_dn : topN.val = dn (⋃ U ∈ S, U.val) := by
    apply Set.Subset.antisymm
    · intro p _ q _
      generalize hlen : q.val.length = m
      rcases hcover_len m q.val hlen with hqeq | ⟨k, _, hpre⟩
      · refine ⟨⟨other m⟩, ?_, ?_⟩
        · change q.val <+: other m
          rw [hqeq]
          dsimp only [other]
          split_ifs <;> exact List.prefix_append _ _
        · exact Set.mem_iUnion₂.mpr ⟨basicReg (other m), ⟨m, rfl⟩,
            List.prefix_refl _⟩
      · refine ⟨q, le_refl q, ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨basicReg (other k), ⟨k, rfl⟩, hpre⟩
    · intro _ _
      exact Set.mem_univ _
  have hj := φ.join S topN hS_dn
  rw [htop] at hj
  have hS_empty : (⋃ U ∈ S, (φ.obj U).val) = ∅ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    rintro U ⟨n, rfl⟩ hx
    rw [hother_empty n] at hx
    exact hx
  rw [hS_empty, dn_empty] at hj
  have : () ∈ (∅ : Set Unit) := hj ▸ Set.mem_univ ()
  exact this

end OMA.S_mo_321231

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F, _, _⟩
  let f : Unit →o OMA.S_mo_321231.Node :=
    ⟨fun _ => ⟨[]⟩, fun _ _ _ => le_refl _⟩
  exact OMA.S_mo_321231.no_inv_unit_node (F f)
