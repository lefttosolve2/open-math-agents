import OMAStatements.S_mo_334560
import Mathlib

namespace OMA.S_mo_334560

theorem swap_le (a b : Room) (t : List Room) (h : priority b ≤ priority a) :
    utility (b :: a :: t) ≤ utility (a :: b :: t) := by
  simp only [utility]
  have key : b.p * a.c ≤ a.p * b.c := by
    have ha := a.p_nonneg; have hb := b.p_nonneg; have hca := a.c_nonneg; have hcb := b.c_nonneg
    rcases (add_nonneg ha hca).eq_or_lt with h1 | h1
    · have e1 : a.p = 0 := by linarith
      have e2 : a.c = 0 := by linarith
      rw [e1, e2]; simp
    rcases (add_nonneg hb hcb).eq_or_lt with h2 | h2
    · have e1 : b.p = 0 := by linarith
      have e2 : b.c = 0 := by linarith
      rw [e1, e2]; simp
    unfold priority at h
    rw [div_le_div_iff₀ h2 h1] at h
    nlinarith
  nlinarith

open Classical in
theorem front_le (a : Room) : ∀ l : List Room, a ∈ l → (∀ x ∈ l, priority x ≤ priority a) →
    utility l ≤ utility (a :: l.erase a) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons b t ih =>
    intro hmem hall
    by_cases hba : b = a
    · subst hba; simp
    · have hat : a ∈ t := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hba
        · exact h
      have hbeq : (b == a) = false := by simpa using hba
      rw [List.erase_cons_tail (by simpa using hba)]
      have ih' := ih hat (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hb1 : 0 ≤ 1 - b.p := by linarith [b.p_le_one]
      calc utility (b :: t) = b.p - b.c + (1 - b.p) * utility t := rfl
        _ ≤ b.p - b.c + (1 - b.p) * utility (a :: t.erase a) := by
          gcongr
        _ = utility (b :: a :: t.erase a) := rfl
        _ ≤ utility (a :: b :: t.erase a) := swap_le a b _ (hall b (by simp))

open Classical in
theorem le_best : ∀ L : List Room, L.Pairwise (fun x y => priority y ≤ priority x) →
    ∀ (k : ℕ) (l : List Room), l.Subperm L → l.length ≤ k → utility l ≤ best L k := by
  intro L
  induction L with
  | nil =>
    intro _ k l hl _
    have : l = [] := List.subperm_nil.mp hl
    subst this
    cases k <;> simp [utility, best]
  | cons a L' ih =>
    intro hs k l hl hlen
    have hs' := List.pairwise_cons.mp hs
    have herase : (l.erase a).Subperm L' := by
      have := hl.erase a
      simpa using this
    by_cases ha : a ∈ l
    · have hlen' := List.length_erase_of_mem ha
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        have : 0 < l.length := List.length_pos_of_mem ha
        exact ⟨k - 1, by omega⟩
      have hall : ∀ x ∈ l, priority x ≤ priority a := by
        intro x hx
        rcases List.mem_cons.mp (hl.subset hx) with h | h
        · rw [h]
        · exact hs'.1 x h
      have h1 := front_le a l ha hall
      have h2 := ih hs'.2 k' (l.erase a) herase (by omega)
      have hb1 : 0 ≤ 1 - a.p := by linarith [a.p_le_one]
      calc utility l ≤ utility (a :: l.erase a) := h1
        _ = a.p - a.c + (1 - a.p) * utility (l.erase a) := rfl
        _ ≤ a.p - a.c + (1 - a.p) * best L' k' := by gcongr
        _ ≤ best (a :: L') (k' + 1) := by simp only [best]; exact le_max_right _ _
    · have hle : l.erase a = l := List.erase_of_not_mem ha
      rw [hle] at herase
      cases k with
      | zero =>
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [utility, best]
      | succ k' =>
        have := ih hs'.2 (k' + 1) l herase hlen
        simp only [best]
        exact this.trans (le_max_left _ _)

theorem exists_plan : ∀ (L : List Room) (k : ℕ), ∃ plan : List Room,
    plan.Sublist L ∧ plan.length ≤ k ∧ utility plan = best L k := by
  intro L
  induction L with
  | nil => intro k; exact ⟨[], List.Sublist.slnil, by simp, by cases k <;> simp [utility, best]⟩
  | cons a L' ih =>
    intro k
    cases k with
    | zero => exact ⟨[], List.nil_sublist _, by simp, by simp [utility, best]⟩
    | succ k' =>
      obtain ⟨p1, h1, l1, u1⟩ := ih (k' + 1)
      obtain ⟨p2, h2, l2, u2⟩ := ih k'
      simp only [best]
      rcases le_total (best L' (k' + 1)) (a.p - a.c + (1 - a.p) * best L' k') with h | h
      · refine ⟨a :: p2, h2.cons_cons a, by simp; omega, ?_⟩
        rw [max_eq_right h, ← u2]; rfl
      · exact ⟨p1, h1.cons a, l1, by rw [max_eq_left h, u1]⟩

end OMA.S_mo_334560

theorem OMA.solution : type_of% @OMA.S_mo_334560.main := by
  intro rooms n
  open OMA.S_mo_334560 in
  obtain ⟨plan, hsub, hlen, hu⟩ := exists_plan (ordered rooms) n
  have hperm : (ordered rooms).Perm rooms := List.mergeSort_perm _ _
  have hsorted : (ordered rooms).Pairwise
      (fun x y => OMA.S_mo_334560.priority y ≤ OMA.S_mo_334560.priority x) := by
    have := List.pairwise_mergeSort (l := rooms)
      (le := fun x y => decide (OMA.S_mo_334560.priority y ≤ OMA.S_mo_334560.priority x))
      (by intro a b c h1 h2; simp at h1 h2 ⊢; linarith)
      (by intro a b; simpa using le_total _ _)
    simpa [OMA.S_mo_334560.ordered] using this
  refine ⟨plan, (hsub.subperm).trans hperm.subperm, hlen, hu, ?_⟩
  intro other hother hlo
  rw [hu]
  exact OMA.S_mo_334560.le_best _ hsorted n other (hother.trans hperm.symm.subperm) hlo
