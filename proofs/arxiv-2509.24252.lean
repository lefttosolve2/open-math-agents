import OMAStatements.S_arxiv_2509_24252
import Mathlib

open OMA.S_arxiv_2509_24252

namespace OMA.P_arxiv_2509_24252

def cLT (f g : ℕ → ℕ) : Prop := ∃ v, f v < g v ∧ ∀ w, v < w → f w = g w

theorem lex_cLT : ∀ (l1 l2 : List ℕ), l1.Pairwise (· ≥ ·) → l2.Pairwise (· ≥ ·) → l1 < l2 →
    cLT (fun v => l1.count v) (fun v => l2.count v) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ h2 h
    cases l2 with
    | nil => exact absurd h (List.lt_irrefl _)
    | cons b l2 =>
      refine ⟨b, by simp, ?_⟩
      intro w hw
      have : w ∉ b :: l2 := by
        intro hm
        rcases List.mem_cons.mp hm with h' | h'
        · omega
        · have := (List.pairwise_cons.mp h2).1 w h'
          omega
      simp [List.count_eq_zero_of_not_mem this]
  | cons a l1 ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨hab, hl⟩
      · refine ⟨b, ?_, ?_⟩
        · have : b ∉ a :: l1 := by
            intro hm
            rcases List.mem_cons.mp hm with h' | h'
            · omega
            · have := h1'.1 b h'
              omega
          simp [List.count_eq_zero_of_not_mem this]
        · intro w hw
          have ha : w ∉ a :: l1 := by
            intro hm
            rcases List.mem_cons.mp hm with h' | h'
            · omega
            · have := h1'.1 w h'
              omega
          have hb : w ∉ b :: l2 := by
            intro hm
            rcases List.mem_cons.mp hm with h' | h'
            · omega
            · have := h2'.1 w h'
              omega
          simp [List.count_eq_zero_of_not_mem ha, List.count_eq_zero_of_not_mem hb]
      · subst hab
        obtain ⟨v, hv, hw⟩ := ih l2 h1'.2 h2'.2 hl
        refine ⟨v, ?_, ?_⟩
        · simp only [List.count_cons] at hv ⊢
          omega
        · intro w hw'
          have := hw w hw'
          simp only [List.count_cons] at this ⊢
          omega

theorem cLT_asymm (f g : ℕ → ℕ) (h1 : cLT f g) (h2 : cLT g f) : False := by
  obtain ⟨v, hv, hw⟩ := h1
  obtain ⟨v', hv', hw'⟩ := h2
  rcases lt_trichotomy v v' with h | h | h
  · have := hw v' h; omega
  · subst h; omega
  · have := hw' v h; omega

theorem cLT_add (f g f' g' : ℕ → ℕ) (h1 : cLT f g) (h2 : cLT f' g' ∨ ∀ w, f' w = g' w) :
    cLT (fun w => f w + f' w) (fun w => g w + g' w) := by
  obtain ⟨v, hv, hw⟩ := h1
  rcases h2 with ⟨v', hv', hw'⟩ | h2
  · rcases lt_trichotomy v v' with h | h | h
    · refine ⟨v', ?_, ?_⟩
      · have := hw v' h
        show f v' + f' v' < g v' + g' v'
        omega
      · intro w hlt
        have := hw w (by omega)
        have := hw' w hlt
        show f w + f' w = g w + g' w
        omega
    · subst h
      refine ⟨v, ?_, ?_⟩
      · show f v + f' v < g v + g' v
        omega
      · intro w hlt
        have := hw w hlt
        have := hw' w hlt
        show f w + f' w = g w + g' w
        omega
    · refine ⟨v, ?_, ?_⟩
      · have := hw' v h
        show f v + f' v < g v + g' v
        omega
      · intro w hlt
        have := hw w hlt
        have := hw' w (by omega)
        show f w + f' w = g w + g' w
        omega
  · refine ⟨v, ?_, ?_⟩
    · have := h2 v
      show f v + f' v < g v + g' v
      omega
    · intro w hlt
      have := hw w hlt
      have := h2 w
      show f w + f' w = g w + g' w
      omega

theorem sorted_sortDesc (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  have : Std.Total (fun a b : ℕ => a ≥ b) := ⟨fun a b => by omega⟩
  have : IsTrans ℕ (fun a b : ℕ => a ≥ b) := ⟨fun a b c h1 h2 => by omega⟩
  exact List.pairwise_insertionSort _ l

theorem count_sortDesc (l : List ℕ) (v : ℕ) : (sortDesc l).count v = l.count v :=
  (List.perm_insertionSort _ l).count_eq v

theorem sort_lt_of_cLT (a b : List ℕ) (h : cLT (fun v => a.count v) (fun v => b.count v)) :
    sortDesc a < sortDesc b := by
  rcases lt_trichotomy (sortDesc a) (sortDesc b) with h' | h' | h'
  · exact h'
  · exfalso
    obtain ⟨v, hv, -⟩ := h
    have e1 := count_sortDesc a v
    have e2 := count_sortDesc b v
    rw [h'] at e1
    have hv' : a.count v < b.count v := hv
    omega
  · exfalso
    have h2 := lex_cLT _ _ (sorted_sortDesc b) (sorted_sortDesc a) h'
    simp only [count_sortDesc] at h2
    exact cLT_asymm _ _ h h2

theorem cLT_of_sort_lt (a b : List ℕ) (h : sortDesc a < sortDesc b) :
    cLT (fun v => a.count v) (fun v => b.count v) := by
  have h2 := lex_cLT _ _ (sorted_sortDesc a) (sorted_sortDesc b) h
  simpa only [count_sortDesc] using h2

theorem sort_eq_of_count (a b : List ℕ) (h : ∀ v, a.count v = b.count v) :
    sortDesc a = sortDesc b := by
  have hp : List.Perm (sortDesc a) (sortDesc b) := by
    rw [List.perm_iff_count]
    intro v
    rw [count_sortDesc, count_sortDesc, h]
  exact List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => by omega) (sorted_sortDesc a) (sorted_sortDesc b) hp

theorem count_of_sort_eq (a b : List ℕ) (h : sortDesc a = sortDesc b) (v : ℕ) :
    a.count v = b.count v := by
  rw [← count_sortDesc a, ← count_sortDesc b, h]

theorem lex_merge {ι : Type} (α β : ι → ℕ) (p : ι → Bool) : ∀ L : List ι,
    ((L.filter p).map α < (L.filter p).map β ∨ (L.filter p).map α = (L.filter p).map β) →
    ((L.filter (fun x => !p x)).map α < (L.filter (fun x => !p x)).map β ∨
      (L.filter (fun x => !p x)).map α = (L.filter (fun x => !p x)).map β) →
    (L.map α < L.map β ∨ L.map α = L.map β) := by
  intro L
  induction L with
  | nil => intro _ _; right; rfl
  | cons i L ih =>
    intro h1 h2
    have key : (α i < β i ∨ α i = β i) ∧ (α i = β i → (L.map α < L.map β ∨ L.map α = L.map β)) := by
      cases hp : p i with
      | true =>
        simp only [List.filter_cons, hp, if_true, List.map_cons, Bool.not_true, Bool.false_eq_true,
          if_false, List.cons_lt_cons_iff, List.cons.injEq] at h1 h2
        constructor
        · rcases h1 with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h.1
          · exact Or.inr h.1
        · intro he
          apply ih _ h2
          rcases h1 with (h | h) | h
          · omega
          · exact Or.inl h.2
          · exact Or.inr h.2
      | false =>
        simp only [List.filter_cons, hp, if_true, List.map_cons, Bool.not_false, Bool.false_eq_true,
          if_false, List.cons_lt_cons_iff, List.cons.injEq] at h1 h2
        constructor
        · rcases h2 with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h.1
          · exact Or.inr h.1
        · intro he
          apply ih h1
          rcases h2 with (h | h) | h
          · omega
          · exact Or.inl h.2
          · exact Or.inr h.2
    simp only [List.map_cons, List.cons_lt_cons_iff, List.cons.injEq]
    rcases key.1 with h | h
    · exact Or.inl (Or.inl h)
    · rcases key.2 h with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr ⟨h, h'⟩

theorem count_split {n : ℕ} (α : Fin n → ℕ) (A : Finset (Fin n)) (v : ℕ) :
    (List.ofFn α).count v = (restr α A).count v + (restr α Aᶜ).count v := by
  have hc : restr α Aᶜ = ((List.finRange n).filter (fun i => !decide (i ∈ A))).map α := by
    unfold restr
    congr 1
    apply List.filter_congr
    intro i _
    simp
  rw [hc, List.ofFn_eq_map]
  unfold restr
  rw [← List.count_append, ← List.map_append]
  exact ((List.filter_append_perm _ _).map α).count_eq v |>.symm

end OMA.P_arxiv_2509_24252

open OMA.P_arxiv_2509_24252 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β h1 h2
  have hc : ∀ γ : Fin n → ℕ, restr γ Aᶜ = ((List.finRange n).filter (fun i => !decide (i ∈ A))).map γ := by
    intro γ
    unfold restr
    congr 1
    apply List.filter_congr
    intro i _
    simp
  have e1 : (fun v => (List.ofFn α).count v) = fun v => (restr α A).count v + (restr α Aᶜ).count v :=
    funext (count_split α A)
  have e2 : (fun v => (List.ofFn β).count v) = fun v => (restr β A).count v + (restr β Aᶜ).count v :=
    funext (count_split β A)
  rcases h1 with h1 | ⟨h1, l1⟩
  · left
    apply sort_lt_of_cLT
    rw [e1, e2]
    apply cLT_add _ _ _ _ (cLT_of_sort_lt _ _ h1)
    rcases h2 with h2 | ⟨h2, -⟩
    · exact Or.inl (cLT_of_sort_lt _ _ h2)
    · exact Or.inr (count_of_sort_eq _ _ h2)
  · rcases h2 with h2 | ⟨h2, l2⟩
    · left
      apply sort_lt_of_cLT
      rw [e1, e2]
      have := cLT_add _ _ _ _ (cLT_of_sort_lt _ _ h2) (Or.inr (count_of_sort_eq _ _ h1))
      obtain ⟨v, hv, hw⟩ := this
      refine ⟨v, by simpa [add_comm] using hv, fun w hlt => ?_⟩
      have := hw w hlt
      simpa [add_comm] using this
    · right
      constructor
      · apply sort_eq_of_count
        intro v
        rw [count_split α A, count_split β A, count_of_sort_eq _ _ h1, count_of_sort_eq _ _ h2]
      · rw [hc] at l2
        rw [hc] at l2
        rw [List.ofFn_eq_map, List.ofFn_eq_map]
        exact lex_merge α β _ _ l1 l2
