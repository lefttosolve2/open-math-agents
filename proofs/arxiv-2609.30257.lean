import OMAStatements.S_arxiv_2609_30257
import Mathlib

namespace OMA.PShuffle

open OMA.S_arxiv_2609_30257

theorem descents_cc (a b : ℕ) (rest : List ℕ) :
    descents (a :: b :: rest) = decide (b ≤ a) :: descents (b :: rest) := by
  rw [descents]

theorem descents_one (a : ℕ) : descents [a] = [] := by
  rw [descents]
  intro x y r h
  cases h

theorem descents_map_add (m : ℕ) : ∀ l : List ℕ, descents (l.map (m + ·)) = descents l
  | [] => by simp [descents]
  | [a] => by simp only [List.map_cons, List.map_nil, descents_one]
  | a :: b :: rest => by
    have ih := descents_map_add m (b :: rest)
    simp only [List.map_cons] at ih ⊢
    rw [descents_cc, descents_cc, ih]
    simp

theorem key (P : ℕ → Bool) (c : Bool)
    (h1 : ∀ x y, P x = false → P y = true → decide (y ≤ x) = c)
    (h2 : ∀ a b, P a = true → P b = false → decide (b ≤ a) = !c) :
    ∀ l : List ℕ, (descents (l.filter P)).Sublist (descents l) ∧
      (∀ x l', l = x :: l' → P x = false → l.filter P ≠ [] →
        (c :: descents (l.filter P)).Sublist (descents l)) := by
  intro l
  induction l with
  | nil =>
    refine ⟨by simp [descents], ?_⟩
    intro x l' hx
    cases hx
  | cons a t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases t with
    | nil =>
      constructor
      · cases h : P a
        · rw [List.filter_cons_of_neg (by simp [h])]
          simp [descents]
        · rw [List.filter_cons_of_pos h]
          simp [descents_one]
      · intro x l' hx hPx hne
        simp only [List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [List.filter_cons_of_neg (by simp [hPx])] at hne
        simp at hne
    | cons b rest =>
      constructor
      · cases ha : P a
        · rw [List.filter_cons_of_neg (by simp [ha]), descents_cc]
          exact List.Sublist.cons _ ih1
        · cases hb : P b
          · have hf : (b :: rest).filter P = rest.filter P :=
              List.filter_cons_of_neg (by simp [hb])
            rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [hb]), descents_cc,
              h2 a b ha hb]
            cases hr : rest.filter P with
            | nil => simp [descents_one]
            | cons y ys =>
              rw [descents_cc]
              by_cases hy : decide (y ≤ a) = c
              · rw [hy]
                apply List.Sublist.cons
                have := ih2 b rest rfl hb (by rw [hf, hr]; simp)
                rw [hf, hr] at this
                exact this
              · have hy' : decide (y ≤ a) = !c := by
                  cases c <;> simp_all
                rw [hy']
                apply List.Sublist.cons_cons
                have := ih1
                rw [hf, hr] at this
                exact this
          · rw [List.filter_cons_of_pos ha, List.filter_cons_of_pos hb, descents_cc, descents_cc]
            apply List.Sublist.cons_cons
            have := ih1
            rw [List.filter_cons_of_pos hb] at this
            exact this
      · intro x l' hx hPx hne
        simp only [List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [List.filter_cons_of_neg (by simp [hPx])] at hne ⊢
        rw [descents_cc]
        cases hb : P b
        · apply List.Sublist.cons
          exact ih2 b rest rfl hb hne
        · rw [h1 _ b hPx hb]
          exact List.Sublist.cons_cons _ ih1

end OMA.PShuffle

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30257.main := by
  intro u v t h
  obtain ⟨m, n, σ, τ, π, hm, hn, hσ, hτ, hπ, hf1, hf2, hu, hv, ht⟩ := h
  subst hu hv ht
  constructor
  · rw [← hf1]
    refine (OMA.PShuffle.key (fun i => decide (i < m)) true ?_ ?_ π).1
    · intro x y hx hy
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at hx hy
      simp only [decide_eq_true_eq]
      omega
    · intro x y hx hy
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at hx hy
      simp only [Bool.not_true, decide_eq_false_iff_not, not_le]
      omega
  · rw [← OMA.PShuffle.descents_map_add m τ, ← hf2]
    refine (OMA.PShuffle.key (fun i => decide (m ≤ i)) false ?_ ?_ π).1
    · intro x y hx hy
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le] at hx hy
      simp only [decide_eq_false_iff_not, not_le]
      omega
    · intro x y hx hy
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le] at hx hy
      simp only [Bool.not_false, decide_eq_true_eq]
      omega
