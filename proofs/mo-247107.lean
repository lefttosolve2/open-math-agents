import OMAStatements.S_mo_247107

open Finset OMA.S_mo_247107

private def wds {n : ℕ} : ℕ → Inventory n → (Fin n → Bool) → Bool → Finset (List (Fin n))
  | 0, r, _, _ => if ∀ j, r j = 0 then {[]} else ∅
  | k + 1, r, al, up => (heads r al).biUnion fun i => (wds k (consume r i) (compareNext up i) (!up)).image (i :: ·)

theorem OMA.solution : type_of% @OMA.S_mo_247107.main := by
  have cs {n : ℕ} (r : Inventory n) (i : Fin n) (l : List (Fin n)) :
      (∀ j, (i :: l).count j = r j) ↔ 0 < r i ∧ ∀ j, l.count j = consume r i j := by
    refine ⟨fun h => ⟨by have := h i; simp at this; omega, fun j => ?_⟩, fun ⟨hp, h⟩ j => ?_⟩
    · by_cases hj : j = i
      · subst hj; have := h j; simp [consume, ← this]
      · simpa [consume, hj, List.count_cons_of_ne (Ne.symm hj)] using h j
    · by_cases hj : j = i
      · subst hj; have := h j; simp [consume] at this ⊢; omega
      · simpa [consume, hj, List.count_cons_of_ne (Ne.symm hj)] using h j
  have mw {n : ℕ} (k : ℕ) : ∀ (r : Inventory n) al up w,
      w ∈ wds k r al up ↔ w.length = k ∧ (∀ j, w.count j = r j) ∧ alternating al up w = true := by
    induction k with
    | zero =>
      intro r al up w; cases w with
      | nil =>
        by_cases h : ∀ j, r j = 0
        · rw [wds, if_pos h]; simp only [mem_singleton, List.length_nil, List.count_nil, alternating, true_and, and_true]
          exact ⟨fun _ j => (h j).symm, fun _ => trivial⟩
        · rw [wds, if_neg h]; simp only [notMem_empty, false_iff, not_and]; intro _ hc _; exact h fun j => (hc j).symm
      | cons => by_cases h : ∀ j, r j = 0 <;> simp [wds, h]
    | succ k ih =>
      intro r al up w; cases w with
      | nil => simp [wds]
      | cons i l =>
        simp only [wds, mem_biUnion, mem_image, List.cons.injEq]
        exact ⟨fun ⟨_, hj, _, ht, rfl, rfl⟩ => let ⟨hp, ha⟩ := (mem_filter.1 hj).2; let ⟨hl, hc, hs⟩ := (ih ..).1 ht
            ⟨by simp [hl], (cs ..).2 ⟨hp, hc⟩, by simp [alternating, ha, hs]⟩,
          fun ⟨hl, hc, ha⟩ => let ⟨hp, hc'⟩ := (cs ..).1 hc; let ⟨ha1, hs⟩ := Bool.and_eq_true_iff.1 ha
            ⟨i, mem_filter.2 ⟨mem_univ _, hp, ha1⟩, l, (ih ..).2 ⟨by simpa using hl, hc', hs⟩, rfl, rfl⟩⟩
  have cw {n : ℕ} (k : ℕ) : ∀ (r : Inventory n) al up, (wds k r al up).card = count k r al up := by
    induction k with
    | zero => intro r _ _; by_cases h : ∀ j, r j = 0 <;> simp [wds, count, h]
    | succ k ih =>
      intro r al up; rw [wds, count, card_biUnion]
      · exact sum_congr rfl fun i _ => by rw [card_image_of_injective _ fun _ _ h => (List.cons.inj h).2, ih]
      · intro i _ j _ hij; refine disjoint_left.2 fun _ hi hj => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.1 hi; obtain ⟨_, _, he⟩ := mem_image.1 hj
        exact hij (List.cons.inj he).1.symm
  exact fun n => ⟨_, mw (2 * n) _ _ _, cw (2 * n) _ _ _⟩
