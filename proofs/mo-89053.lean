import OMAStatements.S_mo_89053
import Mathlib

open OMA.S_mo_89053

/-!
True. Every move lowers the heap sum, so `IsP s` holds iff no move from `s` reaches a P-position.
The moves are symmetric under swapping the heaps, so P-positions are too. Two P-positions in one row
`(n, b)`, `(n, b')` with `b < b'` are impossible (move down the row), so each row has at most one.
Each row `n` has one: otherwise every `(n, b)` moves to a P-position `(r, c)` with `r < n`, where `c`
is the unique P-column of row `r` and `b ≤ c + 2 n`; taking `b` larger than all these bounds fails.
`(n, n)` with `n > 0` moves to the terminal P-position `(0, 0)`, so the P-position of row `n` is
off the diagonal and, after a swap if needed, is an upper one containing `n`. Any upper P-position
containing `n` is `(n, y)` or the swap of one, hence the same one by row uniqueness.
-/

namespace OMA.S_mo_89053

lemma move_lt {s t : ℕ × ℕ} (h : Move s t) : t.1 + t.2 < s.1 + s.2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega

lemma isP_eq (s : ℕ × ℕ) : IsP s ↔ ∀ t, Move s t → ¬ IsP t := by
  unfold IsP
  rw [WellFounded.fix_eq]
  exact ⟨fun H t hm => H t (move_lt hm) hm, fun H t _ hm => H t hm⟩

lemma move_swap {s t : ℕ × ℕ} (h : Move s t) : Move s.swap t.swap := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨k, hk, Or.inl ⟨h2, h1⟩⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inr ⟨h2, h1⟩)⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inl ⟨h2, h1⟩)⟩)

lemma isP_swap : ∀ n : ℕ, ∀ s : ℕ × ℕ, s.1 + s.2 = n → (IsP s.swap ↔ IsP s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rw [isP_eq, isP_eq]
    constructor
    · intro H t hm hp
      have hlt := move_lt hm
      refine H t.swap (move_swap hm) ?_
      exact (ih (t.1 + t.2) (by omega) t rfl).2 hp
    · intro H t hm hp
      have hm' : Move s t.swap := by simpa using move_swap hm
      have hlt := move_lt hm'
      refine H t.swap hm' ?_
      have := (ih (t.swap.1 + t.swap.2) (by simp at hlt ⊢; omega) t.swap rfl).1
      simpa using (ih (t.1 + t.2) (by simp at hlt; omega) t rfl).2 hp

lemma isP_swap' (s : ℕ × ℕ) : IsP s.swap ↔ IsP s := isP_swap _ s rfl

lemma row_unique {n b b' : ℕ} (h : IsP (n, b)) (h' : IsP (n, b')) : b = b' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (isP_eq _).1 h' (n, b) (Or.inr (Or.inl ⟨rfl, hlt⟩)) h
  · exact (isP_eq _).1 h (n, b') (Or.inr (Or.inl ⟨rfl, hlt⟩)) h'

lemma isP_zero : IsP (0, 0) := by
  rw [isP_eq]
  intro t hm
  exfalso
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;>
    simp at h1 h2 <;> omega

lemma not_isP_diag {n : ℕ} (hn : 0 < n) : ¬ IsP (n, n) := by
  rw [isP_eq]
  intro H
  exact H (0, 0) (Or.inr (Or.inr ⟨n, hn, Or.inl ⟨by simp, by simp⟩⟩)) isP_zero

lemma row_exists (n : ℕ) : ∃ b, IsP (n, b) := by
  classical
  by_contra hno
  push Not at hno
  let c : ℕ → ℕ := fun r => if h : ∃ c, IsP (r, c) then h.choose else 0
  have hc : ∀ r c', IsP (r, c') → c' = c r := by
    intro r c' hp
    have h : ∃ c, IsP (r, c) := ⟨c', hp⟩
    simp only [c, dif_pos h]
    exact row_unique hp h.choose_spec
  have hM : ∀ r < n, c r ≤ ∑ i ∈ Finset.range n, c i := fun r hr =>
    Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
  have hb := hno ((∑ i ∈ Finset.range n, c i) + 2 * n + 1)
  rw [isP_eq] at hb
  push Not at hb
  obtain ⟨⟨r, c'⟩, hm, hp⟩ := hb
  have hcr := hc r c' hp
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · simp only at h1 h2
    have := hM r h1
    omega
  · simp only at h1 h2
    exact hno c' (h1 ▸ hp)
  all_goals
    simp only at h1 h2
    have := hM r (by omega)
    omega

end OMA.S_mo_89053

theorem OMA.solution : type_of% @OMA.S_mo_89053.main := by
  intro n hn
  obtain ⟨b, hb⟩ := row_exists n
  have hbn : b ≠ n := fun h => not_isP_diag hn (h ▸ hb)
  have hrow : ∀ y, IsP (n, y) → y = b := fun y hy => row_unique hy hb
  have hcol : ∀ x, IsP (x, n) → x = b := fun x hx =>
    row_unique ((isP_swap' (x, n)).2 hx) hb
  rcases Nat.lt_or_gt_of_ne hbn with hlt | hlt
  · refine ⟨(b, n), ⟨hlt, (isP_swap' (n, b)).2 hb, Or.inr rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hp, hxn | hyn⟩
    · simp only at hxy hxn
      subst hxn
      have := hrow y hp
      omega
    · simp only at hxy hyn
      subst hyn
      rw [hcol x hp]
  · refine ⟨(n, b), ⟨hlt, hb, Or.inl rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hp, hxn | hyn⟩
    · simp only at hxy hxn
      subst hxn
      rw [hrow y hp]
    · simp only at hxy hyn
      subst hyn
      have := hcol x hp
      omega
