import OMAStatements.S_arxiv_1908_02259
import Mathlib

open OMA.S_arxiv_1908_02259

namespace OMA.P_arxiv_1908_02259

abbrev R : ℕ → ℕ → Prop := fun a b => b = a + 1 ∨ a = b + 1
abbrev Q : ℕ → ℕ → Prop := fun a b => b ≤ a + 1

def DPath (a : ℕ) (t : List ℕ) : Prop := (a :: t).IsChain R ∧ (a :: t).getLast? = some 0

theorem path_nil {a : ℕ} : DPath a [] ↔ a = 0 := by
  simp [DPath]

theorem path_cons {a b : ℕ} {t : List ℕ} : DPath a (b :: t) ↔ R a b ∧ DPath b t := by
  simp [DPath, List.isChain_cons_cons, List.getLast?_cons_cons, and_assoc]

theorem up_cons_up (a : ℕ) (t : List ℕ) : upHeights (a :: (a+1) :: t) = (a+1) :: upHeights ((a+1) :: t) := by
  simp [upHeights]

theorem up_cons_down (a : ℕ) (t : List ℕ) : upHeights ((a+1) :: a :: t) = upHeights (a :: t) := by
  have : ¬ a = a + 1 + 1 := by omega
  simp [upHeights, this]

theorem up_single (a : ℕ) : upHeights [a] = [] := by simp [upHeights]

/-- properties of upHeights along a path -/
theorem up_props : ∀ (t : List ℕ) (a : ℕ), DPath a t →
    (a :: upHeights (a :: t)).IsChain Q ∧ (∀ x ∈ upHeights (a :: t), 0 < x) ∧
    (a :: t).length = 2 * (upHeights (a :: t)).length + a + 1 := by
  intro t
  induction t with
  | nil => intro a h; rw [path_nil] at h; subst h; simp [up_single]
  | cons b t ih =>
    intro a h
    rw [path_cons] at h
    obtain ⟨hr, hp⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih b hp
    rcases hr with rfl | rfl
    · rw [up_cons_up]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_cons_cons]; exact ⟨le_refl _, h1⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h2 x hx
      · simp only [List.length_cons] at h3 ⊢; omega
    · rw [up_cons_down]
      refine ⟨?_, h2, ?_⟩
      · cases hu : upHeights (b :: t) with
        | nil => simp
        | cons c u =>
          rw [hu] at h1
          rw [List.isChain_cons_cons] at h1 ⊢
          exact ⟨by have := h1.1; show c ≤ b + 1 + 1; omega, h1.2⟩
      · simp only [List.length_cons] at h3 ⊢; omega

theorem up_inj : ∀ (t t' : List ℕ) (a : ℕ), DPath a t → DPath a t' →
    upHeights (a :: t) = upHeights (a :: t') → t = t' := by
  intro t
  induction t with
  | nil =>
    intro t' a h h' he
    rw [path_nil] at h; subst h
    cases t' with
    | nil => rfl
    | cons b t' =>
      rw [path_cons] at h'
      rcases h'.1 with rfl | hb
      · rw [up_cons_up, up_single] at he; simp at he
      · omega
  | cons b t ih =>
    intro t' a h h' he
    cases t' with
    | nil =>
      rw [path_nil] at h'; subst h'
      rw [path_cons] at h
      rcases h.1 with rfl | hb
      · rw [up_cons_up, up_single] at he; simp at he
      · omega
    | cons b' t' =>
      rw [path_cons] at h h'
      obtain ⟨hr, hp⟩ := h
      obtain ⟨hr', hp'⟩ := h'
      have key : ∀ (c : ℕ) (s : List ℕ), DPath c s → ∀ x, (upHeights (c :: s)).head? = some x →
          x ≤ c + 1 := by
        intro c s hs x hx
        have := (up_props s c hs).1
        cases hu : upHeights (c :: s) with
        | nil => rw [hu] at hx; simp at hx
        | cons y u =>
          rw [hu] at hx this
          simp at hx; subst hx
          rw [List.isChain_cons_cons] at this
          exact this.1
      rcases hr with rfl | rfl
      · rcases hr' with rfl | hb'
        · rw [up_cons_up, up_cons_up] at he
          have := ih t' _ hp hp' (by simpa using he)
          rw [this]
        · subst hb'
          rw [up_cons_up, up_cons_down] at he
          have := key b' t' hp' (b' + 1 + 1) (by rw [← he]; rfl)
          omega
      · rcases hr' with rfl | hb'
        · rw [up_cons_up, up_cons_down] at he
          have := key b t hp (b + 1 + 1) (by rw [he]; rfl)
          omega
        · have hbb : b = b' := by omega
          subst hbb
          rw [up_cons_down, up_cons_down] at he
          rw [ih t' _ hp hp' he]

theorem descend : ∀ (d m : ℕ) (X : List ℕ), (∃ t, DPath m t ∧ upHeights (m :: t) = X) →
    ∃ t, DPath (m + d) t ∧ upHeights ((m + d) :: t) = X := by
  intro d
  induction d with
  | zero => intro m X h; simpa using h
  | succ d ih =>
    intro m X h
    obtain ⟨t, ht, hu⟩ := ih m X h
    refine ⟨(m + d) :: t, ?_, ?_⟩
    · rw [path_cons]; exact ⟨Or.inr (by omega), ht⟩
    · rw [show m + (d + 1) = (m + d) + 1 by omega, up_cons_down]; exact hu

theorem up_surj : ∀ (L : List ℕ) (a : ℕ), (a :: L).IsChain Q → (∀ x ∈ L, 0 < x) →
    ∃ t, DPath a t ∧ upHeights (a :: t) = L := by
  intro L
  induction L with
  | nil =>
    intro a _ _
    have := descend a 0 [] ⟨[], path_nil.2 rfl, up_single 0⟩
    simpa using this
  | cons h L ih =>
    intro a hc hpos
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hq, hc⟩ := hc
    have hh : 0 < h := hpos h (by simp)
    obtain ⟨t, ht, hu⟩ := ih h hc (fun x hx => hpos x (by simp [hx]))
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have h1 : ∃ t, DPath k t ∧ upHeights (k :: t) = (k + 1) :: L :=
      ⟨(k + 1) :: t, path_cons.2 ⟨Or.inl rfl, ht⟩, by rw [up_cons_up, hu]⟩
    have := descend (a - k) k _ h1
    have hak : k + (a - k) = a := by have : k + 1 ≤ a + 1 := hq; omega
    rwa [hak] at this

end OMA.P_arxiv_1908_02259

open OMA.P_arxiv_1908_02259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main :=
    show ∀ n : ℕ, Set.BijOn (fun S => 0 :: upHeights S) (Dyck n) (HSet n) by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨hl, hh, hlast, hc⟩
    cases S with
    | nil => simp at hh
    | cons a t =>
      simp at hh; subst hh
      obtain ⟨h1, h2, h3⟩ := up_props t 0 ⟨hc, hlast⟩
      refine ⟨?_, rfl, h1, ?_⟩
      · simp only [List.length_cons] at h3 hl ⊢; omega
      · simpa using h2
  · rintro S ⟨hl, hh, hlast, hc⟩ S' ⟨hl', hh', hlast', hc'⟩ he
    cases S with
    | nil => simp at hh
    | cons a t =>
      cases S' with
      | nil => simp at hh'
      | cons a' t' =>
        simp at hh hh'; subst hh; subst hh'
        have := up_inj t t' 0 ⟨hc, hlast⟩ ⟨hc', hlast'⟩ (by simpa using he)
        rw [this]
  · rintro H ⟨hl, hh, hc, hpos⟩
    cases H with
    | nil => simp at hh
    | cons a L =>
      simp at hh; subst hh
      obtain ⟨t, ht, hu⟩ := up_surj L 0 hc (by simpa using hpos)
      refine ⟨0 :: t, ⟨?_, rfl, ht.2, ht.1⟩, by simp [hu]⟩
      have h3 := (up_props t 0 ht).2.2
      rw [hu] at h3
      simp only [List.length_cons] at h3 hl ⊢; omega
