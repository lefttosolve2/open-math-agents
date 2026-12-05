import OMAReductions.R_mo_203962_R2_H2_R1

-- Credit: @para1lel
-- Realize the concave cut profile by assigning integer color multiplicities
-- to the three rectangles. Hall matchings then separate rows and columns.

namespace FerrersHook

theorem cellRegions {D : YoungDiagram} {a b R S : ℕ}
    (hD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i < a ∧ j < b + R) ∨ (i < a + S ∧ j < b))
    {i j : ℕ} (h : (i, j) ∈ D.cells) :
    (i < a ∧ j < b) ∨ (i < a ∧ b ≤ j ∧ j - b < R) ∨
      (a ≤ i ∧ i - a < S ∧ j < b) := by
  have hs := (hD i j).mp ((YoungDiagram.mem_cells _).mp h)
  omega

abbrev HookBlocks (a b R S : ℕ) :=
  (Fin a × Fin R) ⊕ ((Fin b × Fin S) ⊕ (Fin a × Fin b))

private def blockCell {D : YoungDiagram} {a b R S : ℕ}
    (hD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i < a ∧ j < b + R) ∨ (i < a + S ∧ j < b)) :
    HookBlocks a b R S → D.cells
  | .inl (i, j) => ⟨(i, b + j), (YoungDiagram.mem_cells _).mpr
      ((hD _ _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩))⟩
  | .inr (.inl (j, i)) => ⟨(a + i, j), (YoungDiagram.mem_cells _).mpr
      ((hD _ _).mpr (Or.inr ⟨by have := i.isLt; omega, j.isLt⟩))⟩
  | .inr (.inr (i, j)) => ⟨(i, j), (YoungDiagram.mem_cells _).mpr
      ((hD _ _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩))⟩

noncomputable def hookCells {D : YoungDiagram} {a b R S : ℕ}
    (hD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i < a ∧ j < b + R) ∨ (i < a + S ∧ j < b)) :
    HookBlocks a b R S ≃ D.cells := by
  refine Equiv.ofBijective (blockCell hD) ⟨?_, ?_⟩
  · rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) (⟨i', j'⟩ | (⟨i', j'⟩ | ⟨i', j'⟩)) h
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      have hi' := i'.isLt
      have hj' := j'.isLt
      simp only [blockCell, Subtype.mk.injEq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] at h ⊢
      omega
  · rintro ⟨⟨i, j⟩, h⟩
    rcases cellRegions hD h with ⟨hi, hj⟩ | ⟨hi, hj, hjL⟩ | ⟨hi, hiL, hj⟩
    · exact ⟨.inr (.inr (⟨i, hi⟩, ⟨j, hj⟩)), rfl⟩
    · refine ⟨.inl (⟨i, hi⟩, ⟨j - b, hjL⟩), Subtype.ext ?_⟩
      change (i, b + (j - b)) = (i, j)
      rw [Nat.add_sub_of_le hj]
    · refine ⟨.inr (.inl (⟨j, hj⟩, ⟨i - a, hiL⟩)), Subtype.ext ?_⟩
      change (a + (i - a), j) = (i, j)
      rw [Nat.add_sub_of_le hi]


end FerrersHook

namespace FerrersHook

open Finset

private theorem exists_slot_matching {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {q : ℕ} (hq : 0 < q)
    (hrow : ∀ a, (univ.filter (R a)).card = q)
    (hcol : ∀ b, (univ.filter fun a => R a b).card ≤ q) :
    ∃ m : α → β, Function.Injective m ∧ (∀ a, R a (m a)) ∧
      ∀ b, (univ.filter fun a => R a b).card = q → ∃ a, m a = b := by
  classical
  have hHall (s : Finset α) : s.card ≤ (univ.filter fun b => ∃ a ∈ s, R a b).card := by
    let t := (univ.filter fun b => ∃ a ∈ s, R a b)
    apply Nat.le_of_mul_le_mul_right (c := q) _ hq
    apply card_mul_le_card_mul R
    · intro a ha
      have heq : t.bipartiteAbove R a = univ.filter (R a) := by
        ext b
        simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and, t]
        exact ⟨And.right, fun hb => ⟨⟨a, ha, hb⟩, hb⟩⟩
      rw [heq, hrow]
    · intro b _
      exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (hcol b)
  have hsize : Fintype.card α ≤ Fintype.card β := by
    simpa only [card_univ] using (hHall univ).trans (card_le_card (subset_univ _))
  let d := Fintype.card β - Fintype.card α
  let S : α ⊕ Fin d → β → Prop
    | .inl a, b => R a b
    | .inr _, b => (univ.filter fun a => R a b).card < q
  let _ : DecidableRel S := fun x b => Classical.propDecidable (S x b)
  -- Dummy rows can only use unsaturated columns. Hall then forces all saturated columns
  -- to be matched to genuine rows.
  have hS (A : Finset (α ⊕ Fin d)) :
      A.card ≤ (univ.filter fun b => ∃ x ∈ A, S x b).card := by
    let W := (univ.filter fun b => ∃ x ∈ A, S x b)
    by_cases hA : ∃ i, Sum.inr i ∈ A
    · obtain ⟨i, hi⟩ := hA
      have hcover : Wᶜ.card ≤ A.toLeftᶜ.card := by
        apply Nat.le_of_mul_le_mul_right (c := q) _ hq
        apply card_mul_le_card_mul' R
        · intro b hb
          have hbW : b ∉ W := mem_compl.mp hb
          have hsat : (univ.filter fun a => R a b).card = q := by
            apply le_antisymm (hcol b)
            apply Nat.le_of_not_gt
            intro hlt
            exact hbW (mem_filter.mpr ⟨mem_univ _, ⟨.inr i, hi, hlt⟩⟩)
          have heq : A.toLeftᶜ.bipartiteBelow R b = univ.filter (fun a => R a b) := by
            ext a
            simp only [mem_bipartiteBelow, mem_compl, mem_toLeft, mem_filter, mem_univ, true_and]
            exact ⟨And.right, fun h => ⟨fun ha => hbW
              (mem_filter.mpr ⟨mem_univ _, ⟨.inl a, ha, h⟩⟩), h⟩⟩
          rw [heq, hsat]
        · intro a _
          exact (card_le_card (filter_subset_filter _ (subset_univ Wᶜ))).trans (hrow a).le
      have hright : A.toRight.card ≤ d := by
        simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ A.toRight)
      have hsplit := card_toLeft_add_card_toRight (u := A)
      have hα := card_add_card_compl A.toLeft
      have hβ := card_add_card_compl W
      change A.card ≤ W.card
      dsimp [d] at hright
      omega
    · have hr : A.toRight = ∅ := by
        ext i
        simp only [mem_toRight, notMem_empty, iff_false]
        exact fun hi => hA ⟨i, hi⟩
      rw [← card_toLeft_add_card_toRight (u := A), hr, card_empty, Nat.add_zero]
      refine (hHall A.toLeft).trans (card_le_card ?_)
      intro b hb
      obtain ⟨a, ha, hab⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, ⟨.inl a, mem_toLeft.mp ha, hab⟩⟩
  obtain ⟨g, hg, hgS⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective S).mp hS
  have hsurj : Function.Surjective g := by
    apply ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, ?_⟩).2
    simp only [Fintype.card_sum, Fintype.card_fin, d]
    omega
  refine ⟨fun a => g (.inl a), hg.comp Sum.inl_injective, fun a => hgS (.inl a), ?_⟩
  intro b hb
  obtain ⟨a | i, h⟩ := hsurj b
  · exact ⟨a, h⟩
  · have hlt : (univ.filter fun a => R a (g (.inr i))).card < q := hgS (.inr i)
    rw [h, hb] at hlt
    exact (Nat.lt_irrefl q hlt).elim

private theorem exists_slot_fill_finset {α β : Type*} [Fintype α] [Fintype β]
    (q : ℕ) (R : α → β → Prop) [DecidableRel R]
    (hrow : ∀ a, (univ.filter (R a)).card = q)
    (hcol : ∀ b, (univ.filter fun a => R a b).card ≤ q) :
    ∃ f : α → Fin q → β, (∀ a, Function.Injective (f a) ∧ ∀ b, R a b ↔ ∃ j, f a j = b) ∧
      ∀ j, Function.Injective (fun a => f a j) := by
  classical
  induction q generalizing R with
  | zero =>
    refine ⟨fun _ j => j.elim0, fun a => ⟨fun i => i.elim0, fun b => ?_⟩,
      fun j => j.elim0⟩
    constructor
    · intro hab
      have hm : b ∈ univ.filter (R a) := mem_filter.mpr ⟨mem_univ _, hab⟩
      rw [card_eq_zero.mp (hrow a)] at hm
      exact (notMem_empty _ hm).elim
    · rintro ⟨j, _⟩
      exact j.elim0
  | succ q ih =>
    obtain ⟨m, hm, hmR, hsat⟩ := exists_slot_matching R (Nat.succ_pos _) hrow hcol
    let T a b := R a b ∧ b ≠ m a
    let _ : DecidableRel T := fun a b => Classical.propDecidable (T a b)
    have hrowT (a : α) : (univ.filter (T a)).card = q := by
      have heq : univ.filter (T a) = (univ.filter (R a)).erase (m a) := by
        ext b
        simp [T, and_comm]
      have hm' : m a ∈ univ.filter (R a) := mem_filter.mpr ⟨mem_univ _, hmR a⟩
      rw [heq, card_erase_of_mem hm', hrow, Nat.succ_sub_one]
    have hcolT (b : β) : (univ.filter fun a => T a b).card ≤ q := by
      have hsub : (univ.filter fun a => T a b) ⊆ (univ.filter fun a => R a b) :=
        fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩
      by_cases hs : (univ.filter fun a => R a b).card = q + 1
      · obtain ⟨a, ha⟩ := hsat b hs
        have haR : a ∈ univ.filter (fun a => R a b) :=
          mem_filter.mpr ⟨mem_univ _, ha ▸ hmR a⟩
        have haT : a ∉ univ.filter (fun a => T a b) :=
          fun ha' => (mem_filter.mp ha').2.2 ha.symm
        have hstrict := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨a, haR, haT⟩)
        rw [hs] at hstrict
        exact Nat.lt_succ_iff.mp hstrict
      · exact (card_le_card hsub).trans (by have := hcol b; omega)
    obtain ⟨f, hfrow, hfcol⟩ := ih T hrowT hcolT
    let g (a : α) : Fin (q + 1) → β := Fin.cases (m a) (f a)
    refine ⟨g, fun a => ⟨?_, ?_⟩, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [g, Fin.cases_zero, Fin.cases_succ]
      · exact fun _ => trivial
      · intro h
        exact (((hfrow a).2 (f a j)).mpr ⟨j, rfl⟩ |>.2 h.symm).elim
      · intro h
        exact (((hfrow a).2 (f a i)).mpr ⟨i, rfl⟩ |>.2 h).elim
      · exact fun h => congrArg Fin.succ ((hfrow a).1 h)
    · intro b
      constructor
      · intro hb
        by_cases h : b = m a
        · exact ⟨0, by simpa only [g, Fin.cases_zero] using h.symm⟩
        · obtain ⟨j, hj⟩ := ((hfrow a).2 b).mp ⟨hb, h⟩
          exact ⟨j.succ, by simpa only [g, Fin.cases_succ] using hj⟩
      · rintro ⟨j, hj⟩
        subst b
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [g, Fin.cases_zero] using hmR a
        · simpa only [g, Fin.cases_succ] using (((hfrow a).2 (f a j)).mpr ⟨j, rfl⟩).1
    · intro j
      exact Fin.cases (by simpa only [g, Fin.cases_zero] using hm)
        (fun j => by simpa only [g, Fin.cases_succ] using hfcol j) j

private theorem filter_card_eq_natCard {γ : Type*} [Fintype γ] (p : γ → Prop)
    [DecidablePred p] : (univ.filter p).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Enumerate each row's eligible entries in common slots, with distinct entries in each slot. -/
theorem exists_slot_fill {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) {q : ℕ} (hrow : ∀ a, Nat.card {b // R a b} = q)
    (hcol : ∀ b, Nat.card {a // R a b} ≤ q) :
    ∃ f : α → Fin q → β, (∀ a, Function.Injective (f a) ∧ ∀ b, R a b ↔ ∃ j, f a j = b) ∧
      ∀ j, Function.Injective (fun a => f a j) := by
  classical
  exact exists_slot_fill_finset q R (fun a => (filter_card_eq_natCard _).trans (hrow a))
    (fun b => (filter_card_eq_natCard _).le.trans (hcol b))

end FerrersHook

namespace FerrersHook

open scoped BigOperators

private theorem packed_rectangle {β : Type*} [Fintype β] {r n : ℕ}
    (w : β → ℕ) (hs : ∑ t, w t = r * n) (hw : ∀ t, w t ≤ n) :
    ∃ m : Fin n → Fin r → β, (∀ j, Function.Injective (m j)) ∧
      ∀ t, Nat.card {p : Fin n × Fin r // m p.1 p.2 = t} = w t := by
  let e := Fintype.equivFin β
  let v : Fin (Fintype.card β) → ℕ := w ∘ e.symm
  have hv : ∑ i, v i = r * n :=
    (Fintype.sum_equiv e.symm v w fun _ => rfl).trans hs
  let eIndex (t : β) : Fin (w t) ≃ Fin (v (e t)) :=
    (Fin.castOrderIso (congrArg w (e.symm_apply_apply t).symm)).toEquiv
  let idx : (Σ t, Fin (w t)) ≃ Fin (r * n) :=
    (e.sigmaCongr eIndex).trans
      (finSigmaFinEquiv.trans (Fin.castOrderIso hv).toEquiv)
  let pack : (Σ t, Fin (w t)) ≃ Fin n × Fin r :=
    idx.trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
  let m (j : Fin n) (i : Fin r) := (pack.symm (j, i)).1
  have hmod (t : β) (k : Fin (w t)) :
      ((pack ⟨t, k⟩).1 : ℕ) =
        ((∑ j : Fin (e t).val, v (Fin.castLE (e t).isLt.le j)) + (k : ℕ)) % n := by
    let k' : (i : Fin (Fintype.card β)) × Fin (v i) := ⟨e t, eIndex t k⟩
    change ((finProdFinEquiv.symm ((Fin.castOrderIso hv).toEquiv (finSigmaFinEquiv k'))).2 : ℕ) = _
    rw [finProdFinEquiv_symm_apply]
    change ((finSigmaFinEquiv k' : Fin (∑ i, v i)) : ℕ) % n = _
    rw [finSigmaFinEquiv_apply]
    rfl
  refine ⟨m, ?_, ?_⟩
  · intro j i i' hij
    change (pack.symm (j, i)).1 = (pack.symm (j, i')).1 at hij
    generalize h : pack.symm (j, i) = s at hij
    generalize h' : pack.symm (j, i') = s' at hij
    rcases s with ⟨t, k⟩
    rcases s' with ⟨t', k'⟩
    change t = t' at hij
    subst t'
    have hp : pack ⟨t, k⟩ = (j, i) := by rw [← h, Equiv.apply_symm_apply]
    have hp' : pack ⟨t, k'⟩ = (j, i') := by rw [← h', Equiv.apply_symm_apply]
    have hm := (hmod t k).symm.trans ((congrArg (fun p => (p.1 : ℕ)) hp).trans
      ((congrArg (fun p => (p.1 : ℕ)) hp').symm.trans (hmod t k')))
    have hkk : k = k' := Fin.ext ((Nat.ModEq.add_left_cancel' _ hm).eq_of_lt_of_lt
      (k.isLt.trans_le (hw t)) (k'.isLt.trans_le (hw t)))
    subst k'
    exact congrArg Prod.snd (hp.symm.trans hp')
  · intro t
    calc
      _ = Nat.card {s : Σ u, Fin (w u) // s.1 = t} := by
        exact Nat.card_congr (pack.symm.subtypeEquiv fun p => by cases p; rfl)
      _ = w t := (Nat.card_congr (Equiv.sigmaSubtype t)).trans (Nat.card_fin _)

private def occurrenceRows {α ι β : Type*} (f : α → ι → β) (t : β) :=
  {a : α // ∃ j, f a j = t}

private theorem card_occurrenceRows {α ι β : Type*} (f : α → ι → β)
    (hf : ∀ a, Function.Injective (f a)) (t : β) :
    Nat.card (occurrenceRows f t) = Nat.card {p : α × ι // f p.1 p.2 = t} := by
  let g (p : {p : α × ι // f p.1 p.2 = t}) : occurrenceRows f t :=
    ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · rintro ⟨⟨a, i⟩, hi⟩ ⟨⟨b, j⟩, hj⟩ h
    have hab : a = b := congrArg Subtype.val h
    subst b
    have hij : i = j := hf a (hi.trans hj.symm)
    subst j
    rfl
  · rintro ⟨a, j, hj⟩
    exact ⟨⟨(a, j), hj⟩, rfl⟩

private theorem rearrange_slots {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (f : α → Fin q → β) (hf : ∀ a, Function.Injective (f a))
    (hc : ∀ t, Nat.card {p : α × Fin q // f p.1 p.2 = t} ≤ q) :
    ∃ g : α → Fin q → β, (∀ a, Function.Injective (g a)) ∧
      (∀ j, Function.Injective (fun a => g a j)) ∧
      ∀ a t, (∃ j, g a j = t) ↔ (∃ j, f a j = t) := by
  let R a t := ∃ j, f a j = t
  have hrow (a : α) : Nat.card {t // R a t} = q := by
    exact (Nat.card_congr (Equiv.ofInjective (f a) (hf a)).symm).trans (Nat.card_fin _)
  obtain ⟨g, hg, hs⟩ := exists_slot_fill R hrow fun t => (card_occurrenceRows f hf t).trans_le (hc t)
  exact ⟨g, fun a => (hg a).1, hs, fun a t => ((hg a).2 t).symm⟩

private theorem card_rearranged {α ι κ β : Type*} (f : α → ι → β) (g : α → κ → β)
    (hf : ∀ a, Function.Injective (f a)) (hg : ∀ a, Function.Injective (g a))
    (he : ∀ a t, (∃ j, g a j = t) ↔ (∃ j, f a j = t)) (t : β) :
    Nat.card {p : α × κ // g p.1 p.2 = t} = Nat.card {p : α × ι // f p.1 p.2 = t} := by
  rw [← card_occurrenceRows g hg, ← card_occurrenceRows f hf]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => he a t)

private theorem card_sum_rows {α γ ι β : Type*}
    [Finite α] [Finite γ] [Finite ι] (f : α → ι → β) (g : γ → ι → β) (t : β) :
    Nat.card {p : (α ⊕ γ) × ι // Sum.elim f g p.1 p.2 = t} =
      Nat.card {p : α × ι // f p.1 p.2 = t} + Nat.card {p : γ × ι // g p.1 p.2 = t} := by
  let e := (Equiv.sumProdDistrib α γ ι).symm
  let e' := e.subtypeEquivOfSubtype (p := fun p => Sum.elim f g p.1 p.2 = t)
  rw [← Nat.card_congr e']
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

private theorem card_swap {α ι β : Type*} (f : α → ι → β) (t : β) :
    Nat.card {p : ι × α // f p.2 p.1 = t} = Nat.card {p : α × ι // f p.1 p.2 = t} :=
  Nat.card_congr ((Equiv.prodComm ι α).subtypeEquiv fun _ => Iff.rfl)

private def groupedBlocks (a b U V : ℕ) :
    (((Fin a ⊕ Fin V) × Fin b) ⊕ (Fin a × Fin U)) ≃ HookBlocks a b U V where
  toFun
    | .inl (.inl i, j) => .inr (.inr (i, j))
    | .inl (.inr i, j) => .inr (.inl (j, i))
    | .inr p => .inl p
  invFun
    | .inl p => .inr p
    | .inr (.inl (j, i)) => .inl (.inr i, j)
    | .inr (.inr (i, j)) => .inl (.inl i, j)
  left_inv := by rintro (⟨i | i, j⟩ | ⟨i, j⟩) <;> rfl
  right_inv := by rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) <;> rfl

private def rowIndex {a V : ℕ} : Fin a ⊕ Fin V → ℕ
  | .inl i => i
  | .inr i => a + i

private theorem rowIndex_injective {a V : ℕ} : Function.Injective (@rowIndex a V) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext h)
  · have hi := i.isLt
    simp only [rowIndex] at h
    omega
  · have hj := j.isLt
    simp only [rowIndex] at h
    omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

/-- Realize prescribed color counts in the core and both arms of a Ferrers diagram. -/
theorem exists_outline_coloring_by_block {D : YoungDiagram} {a b U V : ℕ} {β : Type*} [Fintype β]
    (hD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i < a ∧ j < b + U) ∨ (i < a + V ∧ j < b))
    (x y z : β → ℕ) (hx : ∑ t, x t = a * b) (hy : ∑ t, y t = a * U)
    (hz : ∑ t, z t = V * b) (hxy : ∀ t, x t + y t ≤ a) (hxz : ∀ t, x t + z t ≤ b)
    (hyU : ∀ t, y t ≤ U) (hzV : ∀ t, z t ≤ V) :
    ∃ c : D.cells → β,
      (∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) ∧
      ∀ t, Nat.card {p : D.cells // c p = t} = x t + y t + z t ∧
        Nat.card {p : Fin a × Fin b // c (hookCells hD (.inr (.inr p))) = t} = x t ∧
        Nat.card {p : Fin a × Fin U // c (hookCells hD (.inl p)) = t} = y t ∧
        Nat.card {p : Fin b × Fin V // c (hookCells hD (.inr (.inl p))) = t} = z t := by
  obtain ⟨mx, hmx, hcx⟩ := packed_rectangle x hx (fun t => (Nat.le_add_right _ _).trans (hxz t))
  obtain ⟨my, hmy, hcy⟩ := packed_rectangle y hy hyU
  obtain ⟨mz, hmz, hcz⟩ := packed_rectangle z (hz.trans (Nat.mul_comm V b)) hzV
  -- Assign the top rows simultaneously so that core and right-arm colors are disjoint in each row.
  let m := Sum.elim mx my
  have hm (s : Fin b ⊕ Fin U) : Function.Injective (m s) := by
    cases s with
    | inl j => exact hmx j
    | inr j => exact hmy j
  have hcm (t : β) : Nat.card {p : (Fin b ⊕ Fin U) × Fin a // m p.1 p.2 = t} ≤ a := by
    change Nat.card {p : (Fin b ⊕ Fin U) × Fin a // Sum.elim mx my p.1 p.2 = t} ≤ a
    rw [card_sum_rows, hcx, hcy]
    exact hxy t
  obtain ⟨top, htop, htopSlot, htopEq⟩ := rearrange_slots m hm hcm
  let core (i : Fin a) (j : Fin b) := top (.inl j) i
  let right (i : Fin a) (j : Fin U) := top (.inr j) i
  have hcore (i : Fin a) : Function.Injective (core i) := by
    intro j j' h
    exact Sum.inl.inj (htopSlot i h)
  have hright (i : Fin a) : Function.Injective (right i) := by
    intro j j' h
    exact Sum.inr.inj (htopSlot i h)
  have hcoreCount (t : β) : Nat.card {p : Fin a × Fin b // core p.1 p.2 = t} = x t := by
    let topCore (j : Fin b) (i : Fin a) := top (.inl j) i
    exact (card_swap topCore t).trans ((card_rearranged mx topCore hmx
      (fun j => htop (.inl j)) (fun j => htopEq (.inl j)) t).trans (hcx t))
  have hrightCount (t : β) : Nat.card {p : Fin a × Fin U // right p.1 p.2 = t} = y t := by
    let topRight (j : Fin U) (i : Fin a) := top (.inr j) i
    exact (card_swap topRight t).trans ((card_rearranged my topRight hmy
      (fun j => htop (.inr j)) (fun j => htopEq (.inr j)) t).trans (hcy t))
  -- Assign the left columns simultaneously, preserving the colors in each row.
  let oldLeft := Sum.elim core mz
  have holdLeft (s : Fin a ⊕ Fin V) : Function.Injective (oldLeft s) := by
    cases s with
    | inl i => exact hcore i
    | inr i => exact hmz i
  have holdLeftCount (t : β) :
      Nat.card {p : (Fin a ⊕ Fin V) × Fin b // oldLeft p.1 p.2 = t} = x t + z t := by
    change Nat.card {p : (Fin a ⊕ Fin V) × Fin b // Sum.elim core mz p.1 p.2 = t} = _
    rw [card_sum_rows, hcoreCount, hcz]
  obtain ⟨left, hleft, hleftSlot, hleftEq⟩ := rearrange_slots oldLeft holdLeft
    (fun t => (holdLeftCount t).trans_le (hxz t))
  let e := (groupedBlocks a b U V).trans (hookCells hD)
  have eLeft (s : Fin a ⊕ Fin V) (j : Fin b) :
      (e (.inl (s, j))).val = (rowIndex s, (j : ℕ)) := by
    cases s <;> rfl
  have eRight (i : Fin a) (j : Fin U) : (e (.inr (i, j))).val = ((i : ℕ), b + j) := rfl
  let labels : (((Fin a ⊕ Fin V) × Fin b) ⊕ (Fin a × Fin U)) → β :=
    Sum.elim (Function.uncurry left) (Function.uncurry right)
  let c : D.cells → β := labels ∘ e.symm
  have hcross (s : Fin a ⊕ Fin V) (j : Fin b) (i : Fin a) (k : Fin U)
      (hadj : rowIndex s = i ∨ (j : ℕ) = b + k) : left s j ≠ right i k := by
    intro heq
    have hi : rowIndex s = i := by
      have hj := j.isLt
      omega
    have hs : s = .inl i := rowIndex_injective hi
    subst s
    obtain ⟨j', hj'⟩ := (hleftEq (.inl i) (right i k)).mp ⟨j, heq⟩
    exact Sum.inl_ne_inr (htopSlot i hj')
  refine ⟨c, ?_, ?_⟩
  · intro p q hpq hadj heq
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    simp only [c, Function.comp_apply, Equiv.symm_apply_apply] at heq
    rcases p with ⟨s, j⟩ | ⟨i, j⟩ <;> rcases q with ⟨s', j'⟩ | ⟨i', j'⟩
    · rw [eLeft, eLeft] at hadj
      apply hpq
      rcases hadj with hs | hj
      · obtain rfl := rowIndex_injective hs
        obtain rfl := hleft s heq
        rfl
      · have hj' : j = j' := Fin.ext hj
        subst j'
        obtain rfl := hleftSlot j heq
        rfl
    · rw [eLeft, eRight] at hadj
      exact hcross s j i' j' hadj heq
    · rw [eRight, eLeft] at hadj
      exact hcross s' j' i j (hadj.imp Eq.symm Eq.symm) heq.symm
    · rw [eRight, eRight] at hadj
      apply hpq
      rcases hadj with hi | hj
      · have hi' : i = i' := Fin.ext hi
        subst i'
        obtain rfl := hright i heq
        rfl
      · have hj' : j = j' := Fin.ext (Nat.add_left_cancel hj)
        subst j'
        obtain rfl := htop (.inr j) heq
        rfl
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · let e' := e.subtypeEquiv (p := fun s => labels s = t) (q := fun p => c p = t)
        fun s => by simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
      rw [← Nat.card_congr e', Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
      change Nat.card {p : (Fin a ⊕ Fin V) × Fin b // left p.1 p.2 = t} +
        Nat.card {p : Fin a × Fin U // right p.1 p.2 = t} = _
      rw [card_rearranged oldLeft left holdLeft hleft hleftEq, holdLeftCount, hrightCount]
      ac_rfl
    · let core' (i : Fin a) (j : Fin b) := left (.inl i) j
      have h : ∀ p : Fin a × Fin b, c (hookCells hD (.inr (.inr p))) = core' p.1 p.2 := by
        rintro ⟨i, j⟩
        change c (e (.inl (.inl i, j))) = _
        simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      simp_rw [h]
      exact (card_rearranged core core' hcore (fun i => hleft (.inl i))
        (fun i => hleftEq (.inl i)) t).trans (hcoreCount t)
    · have h : ∀ p : Fin a × Fin U, c (hookCells hD (.inl p)) = right p.1 p.2 := by
        rintro ⟨i, j⟩
        change c (e (.inr (i, j))) = _
        simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      simp_rw [h, hrightCount]
    · let bottom (i : Fin V) (j : Fin b) := left (.inr i) j
      have h : ∀ p : Fin b × Fin V, c (hookCells hD (.inr (.inl p))) = bottom p.2 p.1 := by
        rintro ⟨j, i⟩
        change c (e (.inl (.inr i, j))) = _
        simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      simp_rw [h]
      exact (card_swap bottom t).trans ((card_rearranged mz bottom hmz (fun i => hleft (.inr i))
        (fun i => hleftEq (.inr i)) t).trans (hcz t))

/-- Realize the total color counts specified by a feasible three-block outline. -/
theorem exists_outline_coloring {D : YoungDiagram} {a b U V : ℕ} {β : Type*} [Fintype β]
    (hD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i < a ∧ j < b + U) ∨ (i < a + V ∧ j < b))
    (x y z : β → ℕ) (hx : ∑ t, x t = a * b) (hy : ∑ t, y t = a * U)
    (hz : ∑ t, z t = V * b) (hxy : ∀ t, x t + y t ≤ a) (hxz : ∀ t, x t + z t ≤ b)
    (hyU : ∀ t, y t ≤ U) (hzV : ∀ t, z t ≤ V) :
    ∃ c : D.cells → β,
      (∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) ∧
      ∀ t, Nat.card {p : D.cells // c p = t} = x t + y t + z t := by
  obtain ⟨c, hp, hc⟩ := exists_outline_coloring_by_block hD x y z hx hy hz hxy hxz hyU hzV
  exact ⟨c, hp, fun t => (hc t).1⟩

end FerrersHook

namespace FerrersHook

/-- The three prefix bounds from the area and the two arms of the hook. -/
def profile (a b U V k : ℕ) : ℕ :=
  let X := min (a * U) (k * min a U)
  let Y := min (b * V) (k * min b V)
  min (a * b + X + Y) (min (a * k + Y) (b * k + X))

theorem profile_zero (a b U V : ℕ) : profile a b U V 0 = 0 := by
  simp [profile]

theorem profile_mono (a b U V : ℕ) : Monotone (profile a b U V) := by
  intro k l hkl
  have hx := min_le_min (le_refl (a * U)) (Nat.mul_le_mul_right (min a U) hkl)
  have hy := min_le_min (le_refl (b * V)) (Nat.mul_le_mul_right (min b V) hkl)
  exact min_le_min (Nat.add_le_add (Nat.add_le_add_left hx (a * b)) hy)
    (min_le_min (Nat.add_le_add (Nat.mul_le_mul_left a hkl) hy)
      (Nat.add_le_add (Nat.mul_le_mul_left b hkl) hx))

private def MidpointConcave (f : ℕ → ℕ) : Prop :=
  ∀ t, f t + f (t + 2) ≤ f (t + 1) + f (t + 1)

private theorem midpoint_const (n : ℕ) : MidpointConcave (fun _ => n) :=
  fun _ => le_rfl

private theorem midpoint_mul (m : ℕ) : MidpointConcave (fun t => t * m) := by
  intro t
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem MidpointConcave.add {f g : ℕ → ℕ}
    (hf : MidpointConcave f) (hg : MidpointConcave g) :
    MidpointConcave (fun t => f t + g t) := by
  intro t
  dsimp only
  have hf' := hf t
  have hg' := hg t
  omega

private theorem MidpointConcave.min {f g : ℕ → ℕ}
    (hf : MidpointConcave f) (hg : MidpointConcave g) :
    MidpointConcave (fun t => min (f t) (g t)) := by
  intro t
  dsimp only
  rcases le_total (f (t + 1)) (g (t + 1)) with h | h
  · rw [min_eq_left h]
    exact (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans (hf t)
  · rw [min_eq_right h]
    exact (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)).trans (hg t)

private theorem profile_midpoint (a b U V : ℕ) : MidpointConcave (profile a b U V) := by
  have hx := (midpoint_const (a * U)).min (midpoint_mul (min a U))
  have hy := (midpoint_const (b * V)).min (midpoint_mul (min b V))
  have ha : MidpointConcave (fun t => a * t) := by
    simpa only [Nat.mul_comm a] using midpoint_mul a
  have hb : MidpointConcave (fun t => b * t) := by
    simpa only [Nat.mul_comm b] using midpoint_mul b
  exact (((midpoint_const (a * b)).add hx).add hy).min ((ha.add hy).min (hb.add hx))

/-- Consecutive prefix differences form a nonincreasing sequence. -/
theorem profile_concave (a b U V : ℕ) :
    Antitone (fun t : ℕ => profile a b U V (t + 1) - profile a b U V t) := by
  apply antitone_nat_of_succ_le
  intro t
  change profile a b U V (t + 2) - profile a b U V (t + 1) ≤
    profile a b U V (t + 1) - profile a b U V t
  have h₁ : profile a b U V t ≤ profile a b U V (t + 1) :=
    profile_mono a b U V (Nat.le_succ t)
  have h₂ : profile a b U V (t + 1) ≤ profile a b U V (t + 2) :=
    profile_mono a b U V (Nat.le_succ (t + 1))
  have hm := profile_midpoint a b U V t
  omega

theorem profile_full (a b U V : ℕ) :
    profile a b U V (max (a + V) (b + U)) = a * b + a * U + b * V := by
  let d := max (a + V) (b + U)
  change profile a b U V d = _
  have haV : a + V ≤ d := le_max_left _ _
  have hbU : b + U ≤ d := le_max_right _ _
  have hx : min (a * U) (d * min a U) = a * U := by
    apply min_eq_left
    rcases le_total a U with h | h
    · rw [min_eq_left h, Nat.mul_comm a U]
      exact Nat.mul_le_mul_right a (by omega)
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right U (by omega)
  have hy : min (b * V) (d * min b V) = b * V := by
    apply min_eq_left
    rcases le_total b V with h | h
    · rw [min_eq_left h, Nat.mul_comm b V]
      exact Nat.mul_le_mul_right b (by omega)
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right V (by omega)
  have ha : a * b + a * U + b * V ≤ a * d + b * V := by
    rw [← Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a hbU) _
  have hb : a * b + a * U + b * V ≤ b * d + a * U := by
    have h := Nat.mul_le_mul_left b haV
    rw [Nat.mul_add, Nat.mul_comm b a] at h
    omega
  unfold profile
  rw [hx, hy, min_eq_left (le_min ha hb)]

theorem profile_le_total (a b U V k : ℕ) :
    profile a b U V k ≤ a * b + a * U + b * V := by
  unfold profile
  exact (min_le_left _ _).trans
    (Nat.add_le_add (Nat.add_le_add_left (min_le_left _ _) _) (min_le_left _ _))

theorem profile_of_ge (a b U V k : ℕ) (hk : max (a + V) (b + U) ≤ k) :
    profile a b U V k = a * b + a * U + b * V := by
  refine le_antisymm (profile_le_total a b U V k) ?_
  rw [← profile_full a b U V]
  exact profile_mono a b U V hk

theorem profile_increment_le (a b U V t : ℕ) :
    profile a b U V (t + 1) - profile a b U V t ≤ min (a + min b V) (b + min a U) := by
  calc
    _ ≤ profile a b U V 1 := by
      simpa only [Nat.zero_add, profile_zero, Nat.sub_zero] using
        profile_concave a b U V (Nat.zero_le t)
    _ ≤ _ := by
      simp only [profile, Nat.mul_one, Nat.one_mul]
      exact (min_le_right _ _).trans (min_le_min
        (Nat.add_le_add_left (min_le_right _ _) _) (Nat.add_le_add_left (min_le_right _ _) _))

end FerrersHook

namespace FerrersHook

open scoped BigOperators

private theorem sum_range_increment {F : ℕ → ℕ} (hzero : F 0 = 0)
    (hmono : Monotone F) (n : ℕ) :
    (∑ i ∈ Finset.range n, (F (i + 1) - F i)) = F n := by
  simpa only [hzero, Nat.sub_zero] using Finset.sum_range_tsub hmono n

/-- The positive excess over a fixed height is attained by the prefix above that height. -/
private theorem sum_excess_eq_prefix {F : ℕ → ℕ} (hzero : F 0 = 0)
    (hmono : Monotone F) (hanti : Antitone (fun i => F (i + 1) - F i))
    (n h : ℕ) :
    ∃ j ≤ n, (∑ i : Fin n, (F (i.val + 1) - F i.val - h)) = F j - j * h := by
  let d := fun i => F (i + 1) - F i
  let hex : ∃ i, n ≤ i ∨ d i ≤ h := ⟨n, Or.inl le_rfl⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex (Or.inl le_rfl)
  have hpre (i : ℕ) (hi : i < j) : h ≤ d i := by
    exact (lt_of_not_ge (fun hle => Nat.find_min hex hi (Or.inr hle))).le
  have hpost (i : ℕ) (hi : i < n) (hji : j ≤ i) : d i ≤ h := by
    rcases Nat.find_spec hex with hn | hd
    · exact False.elim ((not_le_of_gt hi) (hn.trans hji))
    · exact (hanti hji).trans hd
  refine ⟨j, hj, ?_⟩
  change (∑ i : Fin n, (d i.val - h)) = F j - j * h
  rw [Fin.sum_univ_eq_sum_range (fun i => d i - h) n]
  have hcut : (∑ i ∈ Finset.range j, (d i - h)) =
      ∑ i ∈ Finset.range n, (d i - h) := by
    apply Finset.sum_subset (Finset.range_subset.2 fun i hi =>
      Finset.mem_range.2 (hi.trans_le hj))
    intro i hi hnot
    exact Nat.sub_eq_zero_of_le (hpost i (Finset.mem_range.1 hi)
      (Nat.le_of_not_gt (fun hlt => hnot (Finset.mem_range.2 hlt))))
  rw [← hcut]
  have hsplit : (∑ i ∈ Finset.range j, ((d i - h) + h)) = F j := by
    rw [← sum_range_increment hzero hmono j]
    exact Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hpre i (Finset.mem_range.1 hi)))
  rw [Finset.sum_add_distrib] at hsplit
  simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul] at hsplit
  rw [← hsplit, Nat.add_sub_cancel]

private theorem sum_excess_le_of_profile_le {F : ℕ → ℕ} (hzero : F 0 = 0)
    (hmono : Monotone F) (hanti : Antitone (fun i => F (i + 1) - F i))
    (n h B : ℕ) (hbound : ∀ j ≤ n, F j ≤ B + j * h) :
    (∑ i : Fin n, (F (i.val + 1) - F i.val - h)) ≤ B := by
  obtain ⟨j, hj, heq⟩ := sum_excess_eq_prefix hzero hmono hanti n h
  rw [heq]
  exact Nat.sub_le_of_le_add (hbound j hj)

private theorem sum_min_add_sum_excess {n : ℕ} (s : Fin n → ℕ) (h : ℕ) :
    (∑ i, min h (s i)) + (∑ i, (s i - h)) = ∑ i, s i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hle : h ≤ s i
  · rw [min_eq_left hle, Nat.add_sub_of_le hle]
  · have hle' := Nat.le_of_not_ge hle
    rw [min_eq_right hle', Nat.sub_eq_zero_of_le hle', add_zero]

/-- The target size of one color class, given by an increment of the prefix bound. -/
def profileSize (a b U V : ℕ) (i : Fin (max (a + V) (b + U))) : ℕ :=
  profile a b U V (i.val + 1) - profile a b U V i.val

theorem profileSize_sum (a b U V : ℕ) :
    (∑ i, profileSize a b U V i) = a * b + a * U + b * V := by
  unfold profileSize
  rw [Fin.sum_univ_eq_sum_range (fun i => profile a b U V (i + 1) - profile a b U V i)
    (max (a + V) (b + U))]
  rw [sum_range_increment (profile_zero a b U V) (profile_mono a b U V), profile_full]

theorem profileSize_supplies (a b U V : ℕ) :
    (∑ i, (profileSize a b U V i - b)) ≤ a * U ∧
    (∑ i, (profileSize a b U V i - a)) ≤ b * V ∧
    a * U ≤ (∑ i, min (min a U) (profileSize a b U V i)) ∧
    b * V ≤ (∑ i, min (min b V) (profileSize a b U V i)) ∧
    a * U + b * V ≤ (∑ i, min (min a U + min b V) (profileSize a b U V i)) := by
  let n := max (a + V) (b + U)
  let s := profileSize a b U V
  let p := min a U
  let q := min b V
  have excess (h B : ℕ) (hbound : ∀ j ≤ n, profile a b U V j ≤ B + j * h) :
      (∑ i, (s i - h)) ≤ B :=
    sum_excess_le_of_profile_le (profile_zero a b U V) (profile_mono a b U V)
      (profile_concave a b U V) n h B hbound
  have capped (h B C : ℕ) (hCB : C + B = a * b + a * U + b * V)
      (hbound : ∀ j ≤ n, profile a b U V j ≤ B + j * h) : C ≤ ∑ i, min h (s i) := by
    have he := excess h B hbound
    have hsum := (sum_min_add_sum_excess s h).trans (profileSize_sum a b U V)
    omega
  have hbox (j : ℕ) : profile a b U V j ≤
      a * b + min (a * U) (j * p) + min (b * V) (j * q) := by
    unfold profile
    exact min_le_left _ _
  refine ⟨excess b (a * U) ?_, excess a (b * V) ?_,
    capped p (a * b + b * V) (a * U) (by omega) ?_,
    capped q (a * b + a * U) (b * V) (by omega) ?_,
    capped (p + q) (a * b) (a * U + b * V) (by omega) ?_⟩
  · intro j _
    have hb : profile a b U V j ≤ b * j + min (a * U) (j * p) := by
      unfold profile
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [Nat.mul_comm j b]
    exact hb.trans (by simpa [Nat.add_comm] using Nat.add_le_add_left (min_le_left (a * U) (j * p)) (b * j))
  · intro j _
    have ha : profile a b U V j ≤ a * j + min (b * V) (j * q) := by
      unfold profile
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [Nat.mul_comm j a, Nat.add_comm (b * V)]
    exact ha.trans (Nat.add_le_add_left (min_le_left _ _) _)
  · intro j _
    have hx : min (a * U) (j * p) ≤ j * p := min_le_right _ _
    have hy : min (b * V) (j * q) ≤ b * V := min_le_left _ _
    have hj := hbox j
    omega
  · intro j _
    have hx : min (a * U) (j * p) ≤ a * U := min_le_left _ _
    have hy : min (b * V) (j * q) ≤ j * q := min_le_right _ _
    have hj := hbox j
    omega
  · intro j _
    rw [Nat.mul_add]
    have hx : min (a * U) (j * p) ≤ j * p := min_le_right _ _
    have hy : min (b * V) (j * q) ≤ j * q := min_le_right _ _
    have hj := hbox j
    omega

end FerrersHook

open scoped BigOperators

namespace FerrersHook

/-- Split two totals between two groups with individual and joint capacities. -/
private theorem split_supply {A B C A' B' C' X Y : ℕ}
    (hAC : A ≤ C) (hBC : B ≤ C) (hC : C ≤ A + B)
    (hAC' : A' ≤ C') (hBC' : B' ≤ C') (hC' : C' ≤ A' + B')
    (hX : X ≤ A + A') (hY : Y ≤ B + B') (hXY : X + Y ≤ C + C') :
    ∃ x y : ℕ, x ≤ A ∧ y ≤ B ∧ x + y ≤ C ∧ x ≤ X ∧ y ≤ Y ∧
      X - x ≤ A' ∧ Y - y ≤ B' ∧ (X - x) + (Y - y) ≤ C' := by
  let lx := X - A'
  let ly := Y - B'
  let ux := min A X
  let uy := min B Y
  have hx : lx ≤ ux := by dsimp [lx, ux]; omega
  have hy : ly ≤ uy := by dsimp [ly, uy]; omega
  have hl : lx + ly ≤ C := by dsimp [lx, ly]; omega
  have hu : X + Y - C' ≤ ux + uy := by dsimp [ux, uy]; omega
  let total := max (lx + ly) (X + Y - C')
  have ht₁ : lx + ly ≤ total := le_max_left _ _
  have ht₂ : X + Y - C' ≤ total := le_max_right _ _
  have ht₃ : total ≤ C := max_le hl (by omega)
  have ht₄ : total ≤ ux + uy := max_le (Nat.add_le_add hx hy) hu
  let x := min ux (total - ly)
  let y := total - x
  have hx' : lx ≤ x ∧ x ≤ ux := by dsimp [x]; omega
  have hy' : ly ≤ y ∧ y ≤ uy := by dsimp [x, y]; omega
  have ht : x + y = total := by dsimp [x, y]; omega
  dsimp [lx, ly, ux, uy] at hx' hy'
  exact ⟨x, y, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

/-- Individual and joint capacities add when several independent groups share two supplies. -/
private theorem allocate_supply {n : ℕ} (A B C : Fin n → ℕ)
    (hA : ∀ i, A i ≤ C i) (hB : ∀ i, B i ≤ C i) (hC : ∀ i, C i ≤ A i + B i)
    {X Y : ℕ} (hX : X ≤ ∑ i, A i) (hY : Y ≤ ∑ i, B i) (hXY : X + Y ≤ ∑ i, C i) :
    ∃ x y : Fin n → ℕ, (∑ i, x i) = X ∧ (∑ i, y i) = Y ∧
      ∀ i, x i ≤ A i ∧ y i ≤ B i ∧ x i + y i ≤ C i := by
  induction n generalizing X Y with
  | zero =>
    have hX' : X = 0 := by simpa using hX
    have hY' : Y = 0 := by simpa using hY
    exact ⟨fun _ => 0, fun _ => 0, by simp [hX'], by simp [hY'], fun i => Fin.elim0 i⟩
  | succ n ih =>
    let A' (i : Fin n) := A i.succ
    let B' (i : Fin n) := B i.succ
    let C' (i : Fin n) := C i.succ
    have hAC' : (∑ i, A' i) ≤ ∑ i, C' i := Finset.sum_le_sum fun i _ => hA i.succ
    have hBC' : (∑ i, B' i) ≤ ∑ i, C' i := Finset.sum_le_sum fun i _ => hB i.succ
    have hC' : (∑ i, C' i) ≤ (∑ i, A' i) + (∑ i, B' i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hC i.succ
    rw [Fin.sum_univ_succ] at hX hY hXY
    obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀, hx₀X, hy₀Y, hx, hy, hxy⟩ :=
      split_supply (hA 0) (hB 0) (hC 0) hAC' hBC' hC' hX hY hXY
    obtain ⟨x, y, hxSum, hySum, htail⟩ :=
      ih A' B' C' (fun i => hA i.succ) (fun i => hB i.succ) (fun i => hC i.succ) hx hy hxy
    refine ⟨Fin.cons x₀ x, Fin.cons y₀ y, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hxSum]
      omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hySum]
      omega
    · refine Fin.cases ?_ (fun i => ?_)
      · simpa only [Fin.cons_zero] using And.intro hx₀ (And.intro hy₀ hxy₀)
      · simpa only [Fin.cons_succ] using htail i

/-- Allocate fixed totals to the two arms while fitting the remaining color sizes in the core. -/
theorem exists_two_supply {n a b p q X Y : ℕ} (s : Fin n → ℕ)
    (hp : p ≤ a) (hq : q ≤ b) (hs : ∀ t, s t ≤ min (a + q) (b + p))
    (hXlo : (∑ t, (s t - b)) ≤ X) (hYlo : (∑ t, (s t - a)) ≤ Y)
    (hXhi : X ≤ ∑ t, min p (s t)) (hYhi : Y ≤ ∑ t, min q (s t))
    (hXY : X + Y ≤ ∑ t, min (p + q) (s t)) :
    ∃ x y : Fin n → ℕ, (∑ t, x t) = X ∧ (∑ t, y t) = Y ∧
      ∀ t, x t ≤ p ∧ y t ≤ q ∧ x t + y t ≤ s t ∧ s t - y t ≤ a ∧ s t - x t ≤ b := by
  let lx (t : Fin n) := s t - b
  let ly (t : Fin n) := s t - a
  let A (t : Fin n) := min p (s t) - lx t
  let B (t : Fin n) := min q (s t) - ly t
  let C (t : Fin n) := min (p + q) (s t) - (lx t + ly t)
  have hA (t : Fin n) : A t ≤ C t := by
    have ht := hs t
    dsimp [A, C, lx, ly]
    omega
  have hB (t : Fin n) : B t ≤ C t := by
    have ht := hs t
    dsimp [B, C, lx, ly]
    omega
  have hC (t : Fin n) : C t ≤ A t + B t := by
    have ht := hs t
    dsimp [A, B, C, lx, ly]
    omega
  have hsumA : (∑ t, lx t) + (∑ t, A t) = ∑ t, min p (s t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := hs t
    dsimp [A, lx]
    omega
  have hsumB : (∑ t, ly t) + (∑ t, B t) = ∑ t, min q (s t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := hs t
    dsimp [B, ly]
    omega
  have hsumC : (∑ t, lx t) + (∑ t, ly t) + (∑ t, C t) = ∑ t, min (p + q) (s t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := hs t
    dsimp [C, lx, ly]
    omega
  have hXlow : (∑ t, lx t) ≤ X := hXlo
  have hYlow : (∑ t, ly t) ≤ Y := hYlo
  have hx : X - (∑ t, lx t) ≤ ∑ t, A t := by omega
  have hy : Y - (∑ t, ly t) ≤ ∑ t, B t := by omega
  have hxy : X - (∑ t, lx t) + (Y - (∑ t, ly t)) ≤ ∑ t, C t := by omega
  obtain ⟨x, y, hxSum, hySum, halloc⟩ := allocate_supply A B C hA hB hC hx hy hxy
  refine ⟨fun t => lx t + x t, fun t => ly t + y t, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hxSum]
    omega
  · rw [Finset.sum_add_distrib, hySum]
    omega
  · intro t
    obtain ⟨hxt, hyt, hxyt⟩ := halloc t
    have ht := hs t
    dsimp [A, B, C, lx, ly] at hxt hyt hxyt ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end FerrersHook

namespace FerrersHook

/-- Integer multiplicities for the core, the right arm, and the lower arm. -/
theorem exists_block_counts (a b U V : ℕ) :
    ∃ x y z : Fin (max (a+V) (b+U)) → ℕ,
      (∑ t, x t) = a*b ∧ (∑ t, y t) = a*U ∧ (∑ t, z t) = V*b ∧
      (∀ t, x t+y t ≤ a) ∧ (∀ t, x t+z t ≤ b) ∧
      (∀ t, y t ≤ U) ∧ (∀ t, z t ≤ V) ∧
      ∀ t, x t+y t+z t = profileSize a b U V t := by
  let s := profileSize a b U V
  obtain ⟨h1,h2,h3,h4,h5⟩ := profileSize_supplies a b U V
  obtain ⟨y,z,hy,hz,hcap⟩ := exists_two_supply s (min_le_left a U) (min_le_left b V)
    (fun t => profile_increment_le a b U V t.val) h1 h2 h3 h4 h5
  let x (t : Fin (max (a+V) (b+U))) := s t - (y t + z t)
  have hsum t : x t + y t + z t = s t := by have hh := (hcap t).2.2.1; dsimp [x]; omega
  have hall : (∑ t, x t) + (∑ t, y t) + (∑ t, z t) = a*b+a*U+b*V := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun t _ => hsum t)).trans (profileSize_sum a b U V)
  rw [hy,hz] at hall
  refine ⟨x,y,z,by omega,hy,hz.trans (Nat.mul_comm _ _),?_,?_,?_,?_,hsum⟩
  · intro t; have := (hcap t).2.2.2.1; have := hsum t; omega
  · intro t; have := (hcap t).2.2.2.2; have := hsum t; omega
  · exact fun t => (hcap t).1.trans (min_le_right _ _)
  · exact fun t => (hcap t).2.1.trans (min_le_right _ _)

end FerrersHook

namespace FerrersHook
open OMA.S_mo_203962 OMA.R_mo_203962_R2

/-- Read off an entire natural-number prefix profile from its finite color frequencies. -/
theorem prefix_transfer {D : YoungDiagram} {N : ℕ} (F : ℕ → ℕ) (h0 : F 0 = 0)
    (hmono : Monotone F) (hend : ∀ k, N ≤ k → F k = F N) (c : D.cells → Fin N)
    (hc : ∀ x y : D.cells, x ≠ y → (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) → c x ≠ c y)
    (hsize : ∀ t : Fin N, Nat.card {x : D.cells // c x = t} = F (t.val+1)-F t.val) :
    ∃ color : D.cells → ℕ, Proper color ∧ ∀ k, prefixCount color k = F k := by
  let color (x : D.cells) : ℕ := (c x).val
  refine ⟨color, fun x y hxy hadj heq => hc x y hxy hadj (Fin.ext heq), ?_⟩
  intro k; induction k with
  | zero => simp [prefixCount,color,h0]
  | succ k ih =>
    rw [prefix_step, ih]
    by_cases hk : k < N
    · let t : Fin N := ⟨k,hk⟩
      have eqset : {x : D.cells | color x = k} = {x : D.cells | c x = t} := by
        ext x; change (c x).val = k ↔ c x = t; exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      unfold frequency
      rw [eqset]; change F k + Nat.card {x : D.cells // c x = t} = _
      rw [hsize]; change F k + (F (k+1)-F k) = F (k+1)
      exact Nat.add_sub_of_le (hmono (show k ≤ k+1 by omega))
    · have eqset : {x : D.cells | color x = k} = ∅ := by
        ext x; change (c x).val = k ↔ False
        exact iff_false_intro (ne_of_lt ((c x).isLt.trans_le (Nat.le_of_not_gt hk)))
      simp [frequency,eqset,hend k (by omega), hend (k+1) (by omega)]

end FerrersHook

namespace FerrersHook
open OMA.S_mo_203962

/-- A single proper coloring attains the three-rectangle profile at every cutoff. -/
theorem realize_profile {D : YoungDiagram} {a b U V : ℕ}
    (hD : ∀ i j : ℕ, (i,j) ∈ D ↔ (i<a ∧ j<b+U) ∨ (i<a+V ∧ j<b)) :
    ∃ c : D.cells → ℕ, Proper c ∧ ∀ k, prefixCount c k = profile a b U V k := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyU,hzV,hs⟩ := exists_block_counts a b U V
  obtain ⟨c,hc,hfreq⟩ := exists_outline_coloring hD x y z hx hy hz hxy hxz hyU hzV
  exact prefix_transfer _ (profile_zero a b U V) (profile_mono a b U V)
    (fun k hk => (profile_of_ge a b U V k hk).trans (profile_full a b U V).symm)
    c hc (fun t => (hfreq t).trans (hs t))

end FerrersHook

theorem OMA.solution : OMA.R_mo_203962_R2_H2_R1.H1 := by
  intro D a b U V hD
  exact FerrersHook.realize_profile hD
