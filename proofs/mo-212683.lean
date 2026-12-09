import OMAStatements.S_mo_212683

namespace OMA.S_mo_212683

variable {P : Type*} {n : ℕ}

private def swapPositions (w : Fin n ≃ P) (j k : Fin n) : Fin n ≃ P := (Equiv.swap j k).trans w

@[simp] private theorem swapPositions_left (w : Fin n ≃ P) (j k : Fin n) :
    swapPositions w j k j = w k := by simp [swapPositions]

@[simp] private theorem swapPositions_right (w : Fin n ≃ P) (j k : Fin n) :
    swapPositions w j k k = w j := by simp [swapPositions]

private theorem swapPositions_other (w : Fin n ≃ P) {j k p : Fin n} (hj : p ≠ j) (hk : p ≠ k) :
    swapPositions w j k p = w p := by simp [swapPositions, Equiv.swap_apply_of_ne_of_ne hj hk]

@[simp] private theorem swapPositions_twice (w : Fin n ≃ P) (j k : Fin n) :
    swapPositions (swapPositions w j k) j k = w := by
  ext p
  change w (Equiv.swap j k (Equiv.swap j k p)) = w p
  simp

variable [PartialOrder P]

private def FirstB (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursB w i j k) ∧
    ∀ i p q, OccursB w i p q → k ≤ q ∧ (q = k → j ≤ p)

private def LastA (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursA w i j k) ∧
    ∀ i p q, OccursA w i p q → q ≤ k ∧ (q = k → p ≤ j)

private def OrderedEnds (w : Fin n ≃ P) : Prop :=
  ∀ a b c i j k, OccursA w a b c → OccursB w i j k → c ≤ k

private theorem exists_least_position {f : Fin n → Prop} (h : ∃ t, f t) :
    ∃ t, f t ∧ ∀ s, f s → t ≤ s := by
  classical
  let hasValue (m : ℕ) := ∃ t : Fin n, t.val = m ∧ f t
  have hm : ∃ m, hasValue m := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t.val, t, rfl, ht⟩
  obtain ⟨t, he, ht⟩ := Nat.find_spec hm
  refine ⟨t, ht, ?_⟩
  intro s hs
  change t.val ≤ s.val
  rw [he]
  exact Nat.find_min' hm ⟨s, rfl, hs⟩

private theorem exists_firstB {w : Fin n ≃ P} (h : ∃ i j k, OccursB w i j k) :
    ∃ j k, FirstB w j k := by
  have hEnd : ∃ k, ∃ j i, OccursB w i j k := by
    obtain ⟨i, j, k, hB⟩ := h
    exact ⟨k, j, i, hB⟩
  obtain ⟨k, hMiddle, hk⟩ := exists_least_position hEnd
  obtain ⟨j, hi, hj⟩ := exists_least_position hMiddle
  refine ⟨j, k, hi, ?_⟩
  intro i p q hB
  refine ⟨hk q ⟨p, i, hB⟩, ?_⟩
  rintro rfl
  exact hj p ⟨i, hB⟩

private theorem new_occurrenceA {w : Fin n ≃ P} {i j k : Fin n}
    (h : OccursB w i j k) : OccursA (swapPositions w j k) i j k := by
  rcases h with ⟨hij, hjk, hui, hx, hInc⟩
  simpa only [OccursA, swapPositions_other w (ne_of_lt hij) (ne_of_lt (hij.trans hjk)),
    swapPositions_left, swapPositions_right] using
    (show i < j ∧ j < k ∧ w i < w k ∧ w j < w k ∧ Incomparable (w i) (w j) from
      ⟨hij, hjk, hui, hx, hInc⟩)

private theorem later_B {w : Fin n ≃ P} {j k a b c : Fin n}
    (hfirst : FirstB w j k) (hnew : OccursB (swapPositions w j k) a b c) :
    k < c ∨ c = k ∧ j < b := by
  obtain ⟨i, hij, hjk, hu, hx, hInc⟩ := hfirst.1
  obtain ⟨hab, hbc, ha, hb, hIn⟩ := hnew
  have no_old_before {a b c : Fin n} (hc : c < k) (h : OccursB w a b c) : False :=
    (not_le_of_gt hc) (hfirst.2 a b c h).1
  by_cases hkc : k < c
  · exact Or.inl hkc
  by_cases hck : c = k
  · subst c
    refine Or.inr ⟨rfl, ?_⟩
    by_contra h
    have hbj := le_of_not_gt h
    rcases lt_or_eq_of_le hbj with hbj | rfl
    · rw [swapPositions_other w (ne_of_lt (hab.trans hbj))
        (ne_of_lt (hab.trans hbc)), swapPositions_right] at ha
      rw [swapPositions_other w (ne_of_lt hbj) (ne_of_lt hbc), swapPositions_right] at hb
      rw [swapPositions_other w (ne_of_lt (hab.trans hbj)) (ne_of_lt (hab.trans hbc)),
        swapPositions_other w (ne_of_lt hbj) (ne_of_lt hbc)] at hIn
      exact (not_le_of_gt hbj) ((hfirst.2 a b k
        ⟨hab, hbc, ha.trans hx, hb.trans hx, hIn⟩).2 rfl)
    · rw [swapPositions_left, swapPositions_right] at hb
      exact lt_asymm hx hb
  have hc : c < k := lt_of_le_of_ne (le_of_not_gt hkc) hck
  have hak := ne_of_lt (hab.trans (hbc.trans hc))
  have hbk := ne_of_lt (hbc.trans hc)
  rcases lt_trichotomy c j with hcj | rfl | hjc
  · rw [swapPositions_other w (ne_of_lt (hab.trans (hbc.trans hcj))) hak,
      swapPositions_other w (ne_of_lt hcj) hck] at ha
    rw [swapPositions_other w (ne_of_lt (hbc.trans hcj)) hbk,
      swapPositions_other w (ne_of_lt hcj) hck] at hb
    rw [swapPositions_other w (ne_of_lt (hab.trans (hbc.trans hcj))) hak,
      swapPositions_other w (ne_of_lt (hbc.trans hcj)) hbk] at hIn
    exact (no_old_before hc ⟨hab, hbc, ha, hb, hIn⟩).elim
  · rw [swapPositions_other w (ne_of_lt (hab.trans hbc)) hak, swapPositions_left] at ha
    rw [swapPositions_other w (ne_of_lt hbc) hbk, swapPositions_left] at hb
    rw [swapPositions_other w (ne_of_lt (hab.trans hbc)) hak,
      swapPositions_other w (ne_of_lt hbc) hbk] at hIn
    exact ((not_le_of_gt hbc) ((hfirst.2 a b k ⟨hab, hbc.trans hjk, ha, hb, hIn⟩).2 rfl)).elim
  · rw [swapPositions_other w (ne_of_gt hjc) hck] at ha hb
    by_cases haj : a = j
    · subst a
      rw [swapPositions_left] at ha
      exact (no_old_before hc ⟨hij, hjc, hu.trans ha, hx.trans ha, hInc⟩).elim
    by_cases hbj : b = j
    · subst b
      rw [swapPositions_left] at hb
      exact (no_old_before hc ⟨hij, hjc, hu.trans hb, hx.trans hb, hInc⟩).elim
    rw [swapPositions_other w haj hak] at ha
    rw [swapPositions_other w hbj hbk] at hb
    rw [swapPositions_other w haj hak, swapPositions_other w hbj hbk] at hIn
    exact (no_old_before hc ⟨hab, hbc, ha, hb, hIn⟩).elim

private theorem no_late_A {w : Fin n ≃ P} {j k p q r : Fin n}
    (hord : OrderedEnds w) (hfirst : FirstB w j k)
    (hnew : OccursA (swapPositions w j k) p q r) : r ≤ k := by
  by_contra hn
  have hkr := lt_of_not_ge hn
  obtain ⟨i, hij, hjk, hu, hx, hInc⟩ := hfirst.1
  have hOldA (a b : Fin n) (h : OccursA w a b r) : False :=
    (not_le_of_gt hkr) (hord a b r i j k h ⟨hij, hjk, hu, hx, hInc⟩)
  obtain ⟨hpq, hqr, hp, hr, hIn⟩ := hnew
  rw [swapPositions_other w (ne_of_gt (hjk.trans hkr)) (ne_of_gt hkr)] at hr hIn
  by_cases hqj : q = j
  · subst q
    have hpOld := swapPositions_other w (ne_of_lt hpq) (ne_of_lt (hpq.trans hjk))
    rw [hpOld, swapPositions_left] at hp
    rw [swapPositions_left] at hr
    rw [hpOld] at hIn
    exact hOldA p k ⟨hpq.trans hjk, hkr, hp, hr, hIn⟩
  by_cases hqk : q = k
  · subst q
    have hpj : p ≠ j := by
      rintro rfl
      rw [swapPositions_left, swapPositions_right] at hp
      exact lt_asymm hx hp
    have hpOld := swapPositions_other w hpj (ne_of_lt hpq)
    rw [hpOld, swapPositions_right] at hp
    rw [swapPositions_right] at hr
    rw [hpOld] at hIn
    exact hOldA p k ⟨hpq, hkr, hp.trans hx, hr.trans hx, hIn⟩
  have hqOld := swapPositions_other w hqj hqk
  rw [hqOld] at hp hr
  by_cases hpk : p = k
  · subst p
    rw [swapPositions_right] at hp hIn
    exact hOldA j q ⟨hjk.trans hpq, hqr, hp, hr, hIn⟩
  by_cases hpj : p = j
  · subst p
    rw [swapPositions_left] at hp hIn
    rcases lt_or_gt_of_ne hqk with hqk | hkq
    · exact (not_le_of_gt hqk) (hfirst.2 i j q ⟨hij, hpq, hu.trans hp, hx.trans hp, hInc⟩).1
    · exact hOldA k q ⟨hkq, hqr, hp, hr, hIn⟩
  rw [swapPositions_other w hpj hpk] at hp hIn
  exact hOldA p q ⟨hpq, hqr, hp, hr, hIn⟩

private theorem last_A_after_swap {w : Fin n ≃ P} {j k : Fin n}
    (hord : OrderedEnds w) (hfirst : FirstB w j k) :
    LastA (swapPositions w j k) j k := by
  obtain ⟨i, hi⟩ := hfirst.1
  refine ⟨⟨i, new_occurrenceA hi⟩, ?_⟩
  intro p q r hA
  refine ⟨no_late_A hord hfirst hA, ?_⟩
  rintro rfl
  by_contra hn
  have hjq : j < q := lt_of_not_ge hn
  obtain ⟨hij, hjk, hu, hx, hInc⟩ := hi
  obtain ⟨hpq, hqk, hp, ht, hIn⟩ := hA
  have hqOld := swapPositions_other w (ne_of_gt hjq) (ne_of_lt hqk)
  rw [hqOld] at hp
  rw [swapPositions_right, hqOld] at ht
  rw [swapPositions_right] at hIn
  have hOldB (a b : Fin n) (h : OccursB w a b q) : False :=
    (not_le_of_gt hqk) (hfirst.2 a b q h).1
  rcases lt_trichotomy p j with hpj | hpj | hjp
  · rw [swapPositions_other w (ne_of_lt hpj) (ne_of_lt (hpq.trans hqk))] at hp hIn
    exact hOldB p j ⟨hpj, hjq, hp, ht, hIn⟩
  · subst p
    rw [swapPositions_left] at hp
    exact hOldB i j ⟨hij, hjq, hu.trans hp, ht, hInc⟩
  · rw [swapPositions_other w (ne_of_gt hjp) (ne_of_lt (hpq.trans hqk))] at hp hIn
    exact hOldB j p ⟨hjp, hpq, ht, hp, hIn.2, hIn.1⟩

private theorem ordered_after_swap {w : Fin n ≃ P} {j k : Fin n}
    (hord : OrderedEnds w) (hfirst : FirstB w j k) :
    OrderedEnds (swapPositions w j k) := by
  intro a b c i p q hA hB
  have hc := no_late_A hord hfirst hA
  rcases later_B hfirst hB with h | ⟨rfl, _⟩
  · exact hc.trans h.le
  · exact hc

private def Step (w v : Fin n ≃ P) : Prop :=
  ∃ j k, OrderedEnds w ∧ FirstB w j k ∧ v = swapPositions w j k

private theorem step_has_A {w v : Fin n ≃ P} (h : Step w v) : ∃ i j k, OccursA v i j k := by
  obtain ⟨j, k, _, hb, rfl⟩ := h
  obtain ⟨i, hi⟩ := hb.1
  exact ⟨i, j, k, new_occurrenceA hi⟩

private theorem step_reverse_unique {w₁ w₂ v : Fin n ≃ P}
    (h₁ : Step w₁ v) (h₂ : Step w₂ v) : w₁ = w₂ := by
  obtain ⟨j, k, ho, hb, rfl⟩ := h₁
  obtain ⟨j', k', ho', hb', he⟩ := h₂
  obtain ⟨⟨i, hi⟩, hm⟩ := last_A_after_swap ho hb
  obtain ⟨⟨i', hi'⟩, hm'⟩ := last_A_after_swap ho' hb'
  rw [← he] at hi' hm'
  have hk : k = k' := le_antisymm (hm' i j k hi).1 (hm i' j' k' hi').1
  subst k'
  have hj : j = j' := le_antisymm ((hm' i j k hi).2 rfl) ((hm i' j' k hi').2 rfl)
  subst j'
  simpa only [swapPositions_twice] using congrArg (fun w => swapPositions w j k) he

private inductive Trail (root : Fin n ≃ P) : (Fin n ≃ P) → Prop
  | start : Trail root root
  | extend {w v} : Trail root w → Step w v → Trail root v

private theorem trail_root_unique {root₁ root₂ v : Fin n ≃ P}
    (ha₁ : ∀ i j k, ¬ OccursA root₁ i j k) (ha₂ : ∀ i j k, ¬ OccursA root₂ i j k)
    (h₁ : Trail root₁ v) (h₂ : Trail root₂ v) : root₁ = root₂ := by
  induction h₁ with
  | start =>
    cases h₂ with
    | start => rfl
    | extend _ hs =>
      obtain ⟨i, j, k, h⟩ := step_has_A hs
      exact (ha₁ i j k h).elim
  | extend hp₁ hs₁ ih =>
    cases h₂ with
    | start =>
      obtain ⟨i, j, k, h⟩ := step_has_A hs₁
      exact (ha₂ i j k h).elim
    | extend hp₂ hs₂ =>
      rw [step_reverse_unique hs₁ hs₂] at ih
      exact ih hp₂

private def positionKey (j k : Fin n) : ℕ := k.val * n + j.val

private theorem positionKey_lt {j k p q : Fin n} (h : k < q ∨ q = k ∧ j < p) :
    positionKey j k < positionKey p q := by
  rcases h with h | ⟨rfl, h⟩
  · change k.val * n + j.val < q.val * n + p.val
    have hEnd : k.val + 1 ≤ q.val := h
    calc
      k.val * n + j.val < k.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (k.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q.val * n := Nat.mul_le_mul_right n hEnd
      _ ≤ q.val * n + p.val := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left h _

private theorem positionKey_lt_bound (j k : Fin n) : positionKey j k < n * n := by
  change k.val * n + j.val < n * n
  calc
    k.val * n + j.val < k.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (k.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n k.isLt

private theorem terminal_exists (m : ℕ) (w : Fin n ≃ P) (ho : OrderedEnds w)
    (hm : ∀ i j k, OccursB w i j k → n * n - positionKey j k ≤ m) :
    ∃ v, Trail w v ∧ ∀ i j k, ¬ OccursB v i j k := by
  classical
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hB : ∃ i j k, OccursB w i j k
    · obtain ⟨j, k, hb⟩ := exists_firstB hB
      obtain ⟨i, hi⟩ := hb.1
      let v := swapPositions w j k
      have hm' : ∀ a b c, OccursB v a b c → n * n - positionKey b c ≤
          n * n - positionKey j k - 1 := by
        intro a b c h
        have hkey := positionKey_lt (later_B hb h)
        omega
      have hBound := positionKey_lt_bound j k
      have hFuel := hm i j k hi
      have hsmaller : n * n - positionKey j k - 1 < m := by omega
      obtain ⟨u, ht, ha⟩ := ih _ hsmaller v (ordered_after_swap ho hb) hm'
      refine ⟨u, ?_, ha⟩
      have hs : Step w v := ⟨j, k, ho, hb, rfl⟩
      clear ha
      induction ht with
      | start => exact Trail.extend Trail.start hs
      | extend _ hstep ih => exact Trail.extend ih hstep
    · exact ⟨w, Trail.start, fun i j k h => hB ⟨i, j, k, h⟩⟩

end OMA.S_mo_212683

open OMA.S_mo_212683 in
theorem OMA.solution : type_of% @OMA.S_mo_212683.main := by
  classical
  intro P _ _
  let AvoidA := {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursA w i j k}
  let AvoidB := {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursB w i j k}
  have hTerminal (w : AvoidA) : ∃ v : AvoidB, Trail w.val v.val := by
    obtain ⟨v, ht, hv⟩ := terminal_exists (Fintype.card P * Fintype.card P) w.val
      (fun a b c _ _ _ ha _ => (w.property a b c ha).elim) (fun _ _ _ _ => Nat.sub_le _ _)
    exact ⟨⟨v, hv⟩, ht⟩
  refine Nat.card_le_card_of_injective (fun w => (hTerminal w).choose) ?_
  intro a b he
  apply Subtype.ext
  have ht := (hTerminal b).choose_spec
  change (hTerminal a).choose = (hTerminal b).choose at he
  rw [← he] at ht
  exact trail_root_unique a.property b.property (hTerminal a).choose_spec ht
