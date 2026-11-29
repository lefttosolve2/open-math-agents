import OMAStatements.S_arxiv_2506_03319
import Mathlib

open OMA.S_arxiv_2506_03319

namespace OMA.P_arxiv_2506_03319

lemma indep_insert {V : Type} [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {u w : V} (hS : G.IsIndepSet (S : Set V))
    (h : ∀ b ∈ S, b ≠ u → b ≠ w → ¬ G.Adj w b) :
    G.IsIndepSet ((insert w (S.erase u) : Finset V) : Set V) := by
  rw [G.isIndepSet_iff, Finset.coe_insert]
  apply Set.Pairwise.insert
  · exact ((G.isIndepSet_iff).1 hS).mono (by simp)
  · intro b hb hwb
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hb
    have := h b hb.1 hb.2 (Ne.symm hwb)
    exact ⟨this, fun h' => this (G.adj_symm h')⟩

lemma mem_C1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    v ∈ C1 G X ↔ v ∉ X ∧ (X.filter (G.Adj v)).card ≤ 1 := by
  simp only [C1, projClass, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Y, ⟨-, hY⟩, hv, rfl⟩
    exact ⟨hv, hY⟩
  · rintro ⟨hv, hc⟩
    exact ⟨X.filter (G.Adj v), ⟨Finset.filter_subset _ _, hc⟩, hv, rfl⟩

lemma core {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (X M : Finset V)
    (hM : G.IsIndepSet (M : Set V))
    (hMC : ∀ w ∈ M, w ∉ X ∧ (X.filter (G.Adj w)).card ≤ 1) :
    ∀ n, ∀ S : Finset V, (S \ M).card = n → G.IsIndepSet (S : Set V) → S ⊆ X ∪ M →
      S.card = M.card →
      Relation.ReflTransGen (tjStep G) S M ∧ Relation.ReflTransGen (tjStep G) M S := by
  intro n
  induction n with
  | zero =>
    intro S hn _ _ hc
    have hsub : S ⊆ M := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    have : S = M := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst this
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro S hn hS hSX hc
    -- generic step
    have key : ∀ u w, u ∈ S → u ∉ M → w ∈ M → w ∉ S →
        G.IsIndepSet ((insert w (S.erase u) : Finset V) : Set V) →
        Relation.ReflTransGen (tjStep G) S M ∧ Relation.ReflTransGen (tjStep G) M S := by
      intro u w hu huM hw hwS hS'
      set S' := insert w (S.erase u) with hS'def
      have hwS' : w ∉ S.erase u := fun h => hwS (Finset.mem_of_mem_erase h)
      have hn' : (S' \ M).card = n := by
        have e : S' \ M = (S \ M).erase u := by
          ext x
          simp only [hS'def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨h1 | ⟨h2, h3⟩, h4⟩
            · subst h1; exact absurd hw h4
            · exact ⟨h2, h3, h4⟩
          · rintro ⟨h2, h3, h4⟩
            exact ⟨Or.inr ⟨h2, h3⟩, h4⟩
        rw [e, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hu, huM⟩), hn]
        rfl
      have hSX' : S' ⊆ X ∪ M := by
        intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · subst h; exact Finset.mem_union_right _ hw
        · exact hSX (Finset.mem_of_mem_erase h)
      have hc' : S'.card = M.card := by
        rw [hS'def, Finset.card_insert_of_notMem hwS', Finset.card_erase_of_mem hu]
        have : 0 < S.card := Finset.card_pos.2 ⟨u, hu⟩
        omega
      obtain ⟨h1, h2⟩ := ih S' hn' hS' hSX' hc'
      have step1 : tjStep G S S' := ⟨hS, hS', u, hu, w, hwS, rfl⟩
      have step2 : tjStep G S' S := by
        refine ⟨hS', hS, w, Finset.mem_insert_self _ _, u, ?_, ?_⟩
        · intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hwS (h ▸ hu)
          · simp at h
        · rw [hS'def, Finset.erase_insert hwS', Finset.insert_erase hu]
      exact ⟨Relation.ReflTransGen.head step1 h1, Relation.ReflTransGen.tail h2 step2⟩
    have hne : (S \ M).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, hu⟩ := hne
    rw [Finset.mem_sdiff] at hu
    have huX : ∀ b ∈ S, b ∉ M → b ∈ X := fun b hb hbM => by
      rcases Finset.mem_union.1 (hSX hb) with h | h
      · exact h
      · exact absurd h hbM
    by_cases h : ∃ u ∈ S, u ∉ M ∧ ∃ w ∈ M, G.Adj u w
    · obtain ⟨u, hu, huM, w, hw, hadj⟩ := h
      have hwS : w ∉ S := by
        intro hwS
        exact ((G.isIndepSet_iff).1 hS) hu hwS (G.ne_of_adj hadj) hadj
      apply key u w hu huM hw hwS
      apply indep_insert G hS
      intro b hb hbu hbw hadj'
      by_cases hbM : b ∈ M
      · exact ((G.isIndepSet_iff).1 hM) hw hbM (Ne.symm hbw) hadj'
      · have hbX := huX b hb hbM
        have huX' := huX u hu huM
        have hcard := (hMC w hw).2
        have h2 : ({u, b} : Finset V) ⊆ X.filter (G.Adj w) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.2 ⟨huX', G.adj_symm hadj⟩
          · exact Finset.mem_filter.2 ⟨hbX, hadj'⟩
        have := Finset.card_le_card h2
        rw [Finset.card_pair (Ne.symm hbu)] at this
        omega
    · push Not at h
      have hMS : (M \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hsub : M ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 he
        have : M = S := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hu.2 (this ▸ hu.1)
      obtain ⟨w, hw⟩ := hMS
      rw [Finset.mem_sdiff] at hw
      apply key u w hu.1 hu.2 hw.1 hw.2
      apply indep_insert G hS
      intro b hb hbu hbw hadj'
      by_cases hbM : b ∈ M
      · exact ((G.isIndepSet_iff).1 hM) hw.1 hbM (Ne.symm hbw) hadj'
      · exact h b hb hbM w hw.1 (G.adj_symm hadj')

end OMA.P_arxiv_2506_03319

open OMA.P_arxiv_2506_03319 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03319.main := by
  intro V _ _ G _ Is It k c hIs hIt hks hkt hcol hC
  obtain ⟨C⟩ := hcol
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · -- no vertices at all
    subst hc0
    have hV : ∀ v : V, False := fun v => (C v).elim0
    have h1 : Is = ∅ := Finset.eq_empty_of_forall_notMem (fun v _ => hV v)
    have h2 : It = ∅ := Finset.eq_empty_of_forall_notMem (fun v _ => hV v)
    rw [h1, h2]
  -- pigeonhole on colours inside C1
  have hne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨⟨0, hc0⟩, Finset.mem_univ _⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := C1 G (Is ∪ It)) (t := Finset.univ) (f := fun v => C v) (n := k)
    (fun _ _ => Finset.mem_univ _) hne (by simpa using hC)
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hy
  have hM : G.IsIndepSet (M : Set V) := by
    rw [G.isIndepSet_iff]
    intro a ha b hb _ hab
    have ha' := (Finset.mem_filter.1 (hMsub ha)).2
    have hb' := (Finset.mem_filter.1 (hMsub hb)).2
    exact C.valid hab (ha'.trans hb'.symm)
  have hMC : ∀ w ∈ M, w ∉ Is ∪ It ∧ ((Is ∪ It).filter (G.Adj w)).card ≤ 1 := fun w hw =>
    (mem_C1 G _ w).1 (Finset.mem_filter.1 (hMsub hw)).1
  have hs := core G (Is ∪ It) M hM hMC _ Is rfl hIs
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) (by omega)
  have ht := core G (Is ∪ It) M hM hMC _ It rfl hIt
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) (by omega)
  exact hs.1.trans ht.2
