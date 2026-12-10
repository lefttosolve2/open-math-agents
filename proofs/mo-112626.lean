import OMAStatements.S_mo_112626

namespace OMA.P_mo_112626

open OMA.S_mo_112626

lemma card_const_on_edge {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) (b : Bool) :
    (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = b)).card =
      2 ^ (Fintype.card V - e.card) := by
  let S := Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = b)
  let e_compl : Finset V := Finset.univ \ e
  have hbij : S.card = Fintype.card (e_compl → Bool) := by
    refine Finset.card_bij (fun c _ => fun x : e_compl => c x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c1 hc1 c2 hc2 hfun
      have h1 : ∀ x ∈ e, c1 x = b := (Finset.mem_filter.mp hc1).2
      have h2 : ∀ x ∈ e, c2 x = b := (Finset.mem_filter.mp hc2).2
      ext x
      by_cases hx : x ∈ e
      · rw [h1 x hx, h2 x hx]
      · have hx' : x ∈ e_compl := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrFun hfun ⟨x, hx'⟩
    · intro f _
      refine ⟨fun x => if hx : x ∈ e then b else f ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => by simp [hx]⟩
      · ext ⟨x, hx⟩
        have hne : x ∉ e := (Finset.mem_sdiff.mp hx).2
        simp [hne]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hcard_compl : e_compl.card = Fintype.card V - e.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hcard_compl]

lemma erdos_three_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hunif : ∀ e ∈ E, e.card = 3) (hcard : E.card < 4) :
    IsTwoColorable E := by
  by_cases hE : E = ∅
  · subst hE
    exact ⟨fun _ => true, by simp⟩
  · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hV3 : 3 ≤ Fintype.card V := by
      have := Finset.card_le_univ e0
      rw [hunif e0 he0] at this
      exact this
    let bad (e : Finset V) : Finset (V → Bool) :=
      Finset.univ.filter (fun c => (∀ x ∈ e, c x = true) ∨ (∀ x ∈ e, c x = false))
    have hbad_le : ∀ e ∈ E, (bad e).card ≤ 2 * 2 ^ (Fintype.card V - 3) := by
      intro e he
      have hsub : bad e ⊆
          Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true) ∪
          Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false) := by
        intro c hc
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases (Finset.mem_filter.mp hc).2 with h | h
        · exact Or.inl ⟨Finset.mem_univ c, h⟩
        · exact Or.inr ⟨Finset.mem_univ c, h⟩
      calc (bad e).card
          ≤ (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true) ∪
              Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true)).card +
            (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false)).card :=
            Finset.card_union_le _ _
        _ = 2 ^ (Fintype.card V - e.card) + 2 ^ (Fintype.card V - e.card) := by
            rw [card_const_on_edge e true, card_const_on_edge e false]
        _ = 2 * 2 ^ (Fintype.card V - 3) := by
            rw [hunif e he]; ring
    have hunion_lt : (E.biUnion bad).card < (Finset.univ : Finset (V → Bool)).card := by
      have h1 : (E.biUnion bad).card ≤ ∑ e ∈ E, (bad e).card := Finset.card_biUnion_le
      have h2 : ∑ e ∈ E, (bad e).card ≤ ∑ _e ∈ E, (2 * 2 ^ (Fintype.card V - 3)) :=
        Finset.sum_le_sum hbad_le
      rw [Finset.sum_const, smul_eq_mul] at h2
      have htot : (Finset.univ : Finset (V → Bool)).card = 8 * 2 ^ (Fintype.card V - 3) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
        have hsplit : Fintype.card V = 3 + (Fintype.card V - 3) := by omega
        conv_lhs => rw [hsplit]
        rw [pow_add]
        norm_num
      rw [htot]
      have hpos : 0 < 2 ^ (Fintype.card V - 3) := pow_pos (by norm_num) _
      have h3 : E.card * (2 * 2 ^ (Fintype.card V - 3)) < 8 * 2 ^ (Fintype.card V - 3) := by
        nlinarith
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    have hex : ∃ c : V → Bool, c ∉ E.biUnion bad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (V → Bool)) ⊆ E.biUnion bad := fun c _ => hall c
      have := Finset.card_le_card hsub
      omega
    rcases hex with ⟨c, hc⟩
    refine ⟨c, fun e he => ?_⟩
    have hnot : c ∉ bad e := fun h => hc (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact hnot

lemma k4_3_two_colorable :
    IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))) := by
  refine ⟨fun i => decide (i.val < 2), ?_⟩
  decide

lemma k5_3_not_two_colorable :
    ¬ IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 5))) := by
  rintro ⟨c, hc⟩
  have hdec : ∀ c : Fin 5 → Bool,
      ∃ e ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)),
        (∀ x ∈ e, c x = true) ∨ (∀ x ∈ e, c x = false) := by
    decide
  rcases hdec c with ⟨e, he, hmono⟩
  rcases hc e he with ⟨ht, hf⟩
  rcases hmono with h | h
  · exact ht h
  · exact hf h

lemma not_mono_triple {c : Fin 7 → Bool} {a b d : Fin 7}
    (h : ¬ (∀ x ∈ ({a, b, d} : Finset (Fin 7)), c x = true) ∧
         ¬ (∀ x ∈ ({a, b, d} : Finset (Fin 7)), c x = false)) :
    ¬ (c a = c b ∧ c b = c d) := by
  rintro ⟨h1, h2⟩
  cases ha : c a
  · apply h.2
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all
  · apply h.1
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all

lemma fano_bool_lemma :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      (b0 = b1 ∧ b1 = b2) ∨ (b0 = b3 ∧ b3 = b4) ∨ (b0 = b5 ∧ b5 = b6) ∨
      (b1 = b3 ∧ b3 = b5) ∨ (b1 = b4 ∧ b4 = b6) ∨ (b2 = b3 ∧ b3 = b6) ∨
      (b2 = b4 ∧ b4 = b5) := by
  decide

lemma fano_not_two_colorable : ¬ IsTwoColorable fanoEdges := by
  rintro ⟨c, hc⟩
  have h := fano_bool_lemma (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  rcases h with h | h | h | h | h | h | h
  · exact not_mono_triple (hc {0, 1, 2} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {0, 3, 4} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {0, 5, 6} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {1, 3, 5} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {1, 4, 6} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {2, 3, 6} (by simp [fanoEdges])) h
  · exact not_mono_triple (hc {2, 4, 5} (by simp [fanoEdges])) h

end OMA.P_mo_112626

theorem OMA.solution : type_of% @OMA.S_mo_112626.main :=
  ⟨fun _ _ _ E hunif hcard => OMA.P_mo_112626.erdos_three_uniform E hunif hcard,
   OMA.P_mo_112626.k4_3_two_colorable,
   OMA.P_mo_112626.k5_3_not_two_colorable,
   OMA.P_mo_112626.fano_not_two_colorable⟩
