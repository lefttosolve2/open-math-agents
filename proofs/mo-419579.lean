import OMAStatements.S_mo_419579

namespace OMA.S_mo_419579

open scoped BigOperators

private lemma perm_cons_erase_toList {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∈ s) : (v :: (s.erase v).toList).Perm s.toList := by
  have hnd1 : (v :: (s.erase v).toList).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, (s.erase v).nodup_toList⟩
  have hnd2 : s.toList.Nodup := s.nodup_toList
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨_, hx⟩)
    · exact hv
    · exact hx
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hxv, hx⟩

private lemma toFinset_eq_of_perm_toList {V : Type*} [DecidableEq V] {s : Finset V} {l : List V}
    (h : l.Perm s.toList) : l.toFinset = s := by
  ext x
  simp [h.mem_iff]

private lemma deletionOrders_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (deletionOrders G ∅).card = 1 := by
  classical
  have h : deletionOrders G ∅ = {[]} := by
    ext l
    simp [deletionOrders]
    rintro rfl
    trivial
  rw [h, Finset.card_singleton]

private lemma deletionOrders_not_connected {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s : Finset V} (hs : s ≠ ∅) (hnc : ¬ (G.induce (↑s : Set V)).Connected) :
    (deletionOrders G s).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  simp only [deletionOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hl
  rcases hl with ⟨hperm, hvalid⟩
  cases l with
  | nil =>
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have : x ∈ ([] : List V) := hperm.symm.subset (Finset.mem_toList.mpr hx)
    simp at this
  | cons v vs =>
    have htf : (v :: vs).toFinset = s := toFinset_eq_of_perm_toList hperm
    rw [ValidDeletionOrder, htf] at hvalid
    exact hnc hvalid.1

private lemma deletionOrders_connected {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s : Finset V} (hs : s ≠ ∅) (hc : (G.induce (↑s : Set V)).Connected) :
    (deletionOrders G s).card = ∑ v ∈ s, (deletionOrders G (s.erase v)).card := by
  classical
  have hbi : deletionOrders G s =
      s.biUnion (fun v => (deletionOrders G (s.erase v)).image (v :: ·)) := by
    ext l
    simp only [deletionOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hperm, hvalid⟩
      cases l with
      | nil =>
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have : x ∈ ([] : List V) := hperm.symm.subset (Finset.mem_toList.mpr hx)
        simp at this
      | cons v vs =>
        have hv : v ∈ s := Finset.mem_toList.mp (hperm.subset (List.mem_cons_self ..))
        have hvs : vs.Perm (s.erase v).toList :=
          (hperm.trans (perm_cons_erase_toList hv).symm).cons_inv
        exact ⟨v, hv, vs, ⟨hvs, hvalid.2⟩, rfl⟩
    · rintro ⟨v, hv, vs, ⟨hvs, hvalid_vs⟩, rfl⟩
      have hperm : (v :: vs).Perm s.toList := (hvs.cons v).trans (perm_cons_erase_toList hv)
      refine ⟨hperm, ?_⟩
      rw [ValidDeletionOrder, toFinset_eq_of_perm_toList hperm]
      exact ⟨hc, hvalid_vs⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨vs₁, _, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨vs₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

private lemma deletionOrders_recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) :
    (deletionOrders G s).card = deletionStep G (fun t => (deletionOrders G t).card) s := by
  classical
  unfold deletionStep
  by_cases hs : s = ∅
  · subst hs
    simp [deletionOrders_empty]
  · simp only [hs, ↓reduceIte]
    by_cases hc : (G.induce (↑s : Set V)).Connected
    · simp only [hc, ↓reduceIte]
      exact deletionOrders_connected G hs hc
    · simp only [hc, ↓reduceIte]
      exact deletionOrders_not_connected G hs hc

private lemma recurrence_unique {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (f : Finset V → ℕ) (hf : ∀ s, f s = deletionStep G f s) :
    f = fun s => (deletionOrders G s).card := by
  classical
  funext s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [hf s, deletionOrders_recurrence G s]
    unfold deletionStep
    by_cases hs : s = ∅
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      split_ifs with hc
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hlt : (s.erase v).card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hv
        exact ih _ hlt (s.erase v) rfl
      · rfl

private lemma deletionOrders_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : V) :
    (deletionOrders G {a}).card = 1 := by
  classical
  rw [deletionOrders_recurrence G {a}]
  unfold deletionStep
  have hne : ({a} : Finset V) ≠ ∅ := Finset.singleton_ne_empty a
  have hc : (G.induce (↑({a} : Finset V) : Set V)).Connected := by
    haveI : Nonempty ↑(↑({a} : Finset V) : Set V) := ⟨⟨a, by simp⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : u.1 = a := by simpa using u.2
    have hv : v.1 = a := by simpa using v.2
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    subst huv
    exact SimpleGraph.Reachable.refl _
  simp [hne, hc, deletionOrders_empty]

private lemma even_finset_sum {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ)
    (hg : ∀ x ∈ s, Even (g x)) : Even (∑ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

private lemma deletionOrders_even {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) (hs : 2 ≤ s.card) : Even (deletionOrders G s).card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [deletionOrders_recurrence G s]
    unfold deletionStep
    have hne : s ≠ ∅ := by
      intro h0
      rw [h0, Finset.card_empty] at hs
      omega
    simp only [hne, ↓reduceIte]
    split_ifs with hc
    · by_cases h2 : s.card = 2
      · have hsum : ∑ v ∈ s, (deletionOrders G (s.erase v)).card = ∑ _v ∈ s, 1 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hcard1 : (s.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hv, h2]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          rw [ha]
          exact deletionOrders_singleton G a
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, h2]
        exact ⟨1, rfl⟩
      · refine even_finset_sum s _ fun v hv => ?_
        have hlt : (s.erase v).card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hv
        have hge2 : 2 ≤ (s.erase v).card := by
          rw [Finset.card_erase_of_mem hv]
          omega
        exact ih _ hlt (s.erase v) hge2 rfl
    · exact ⟨0, rfl⟩

end OMA.S_mo_419579

theorem OMA.solution : type_of% @OMA.S_mo_419579.main := by
  intro V _ G
  refine ⟨fun f => ⟨OMA.S_mo_419579.recurrence_unique G f, fun hf => ?_⟩,
    OMA.S_mo_419579.deletionOrders_even G⟩
  subst hf
  exact OMA.S_mo_419579.deletionOrders_recurrence G
