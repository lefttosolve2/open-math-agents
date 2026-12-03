import OMAStatements.S_arxiv_1908_02259
import Mathlib

namespace OMA.P02259

open OMA.S_arxiv_1908_02259

/-- Rebuild the tail of a path from its current height and its list of up-heights. -/
def bld : ℕ → List ℕ → List ℕ
  | 0, [] => []
  | c + 1, [] => c :: bld c []
  | 0, h :: t => if h = 1 then h :: bld h t else []
  | c + 1, h :: t => if h = c + 2 then h :: bld h t else c :: bld c (h :: t)
termination_by c l => (l.length, c)

def PM (L : List ℕ) : Prop := L.IsChain (fun a b => b = a + 1 ∨ a = b + 1)

lemma up_up (a : ℕ) (t : List ℕ) : upHeights (a :: (a + 1) :: t) = (a + 1) :: upHeights ((a + 1) :: t) := by
  simp [upHeights]

lemma up_down (b : ℕ) (t : List ℕ) : upHeights ((b + 1) :: b :: t) = upHeights (b :: t) := by
  rw [upHeights, if_neg (by omega)]

lemma head_le (t : List ℕ) : ∀ b, PM (b :: t) → ∀ x ∈ (upHeights (b :: t)).head?, x ≤ b + 1 := by
  induction t with
  | nil => intro b _ x hx; simp [upHeights] at hx
  | cons c t ih =>
    intro b hb x hx
    rw [PM, List.isChain_cons_cons] at hb
    rcases hb.1 with h | h
    · subst h; rw [up_up] at hx; simp at hx; omega
    · subst h; rw [up_down] at hx; have := ih c hb.2 x hx; omega

lemma bld_succ (b : ℕ) (U : List ℕ) (hU : ∀ x ∈ U.head?, x ≤ b + 1) :
    bld (b + 1) U = b :: bld b U := by
  cases U with
  | nil => simp [bld]
  | cons h t =>
    simp at hU
    rw [bld, if_neg (by omega)]

lemma recon (S : List ℕ) : ∀ a, PM (a :: S) → (a :: S).getLast? = some 0 →
    bld a (upHeights (a :: S)) = S := by
  induction S with
  | nil =>
    intro a _ h
    simp at h; subst h; simp [upHeights, bld]
  | cons b t ih =>
    intro a hP hl
    rw [PM, List.isChain_cons_cons] at hP
    rw [List.getLast?_cons_cons] at hl
    have ih' := ih b hP.2 hl
    rcases hP.1 with h | h
    · subst h; rw [up_up]
      cases a with
      | zero => simp [bld, ih']
      | succ c => rw [bld, if_pos rfl, ih']
    · subst h; rw [up_down, bld_succ _ _ (head_le t b hP.2), ih']

lemma chainH (t : List ℕ) : ∀ a, PM (a :: t) →
    (a :: upHeights (a :: t)).IsChain (fun x y => y ≤ x + 1) := by
  induction t with
  | nil => intro a _; simp [upHeights]
  | cons b t ih =>
    intro a hP
    rw [PM, List.isChain_cons_cons] at hP
    have ih' := ih b hP.2
    rcases hP.1 with h | h
    · subst h; rw [up_up, List.isChain_cons_cons]; exact ⟨le_refl _, ih'⟩
    · subst h; rw [up_down, List.isChain_cons]
      rw [List.isChain_cons] at ih'
      refine ⟨fun y hy => ?_, ih'.2⟩
      have := ih'.1 y hy; omega

lemma posH (t : List ℕ) : ∀ a, PM (a :: t) → ∀ x ∈ upHeights (a :: t), 0 < x := by
  induction t with
  | nil => intro a _ x hx; simp [upHeights] at hx
  | cons b t ih =>
    intro a hP x hx
    rw [PM, List.isChain_cons_cons] at hP
    rcases hP.1 with h | h
    · subst h; rw [up_up] at hx; simp at hx
      rcases hx with hx | hx
      · omega
      · exact ih _ hP.2 x hx
    · subst h; rw [up_down] at hx; exact ih _ hP.2 x hx

lemma lenH (t : List ℕ) : ∀ a e, PM (a :: t) → (a :: t).getLast? = some e →
    2 * (upHeights (a :: t)).length + a = t.length + e := by
  induction t with
  | nil => intro a e _ h; simp at h; subst h; simp [upHeights]
  | cons b t ih =>
    intro a e hP hl
    rw [PM, List.isChain_cons_cons] at hP
    rw [List.getLast?_cons_cons] at hl
    have ih' := ih b e hP.2 hl
    rcases hP.1 with h | h
    · subst h; rw [up_up]; simp only [List.length_cons] at ih' ⊢; omega
    · subst h; rw [up_down]; simp only [List.length_cons] at ih' ⊢; omega

lemma bldP (T : List ℕ) : ∀ c, (c :: T).IsChain (fun a b => b ≤ a + 1) → (∀ x ∈ T, 0 < x) →
    PM (c :: bld c T) ∧ (c :: bld c T).getLast? = some 0 ∧ upHeights (c :: bld c T) = T := by
  induction T with
  | nil =>
    intro c _ _
    induction c with
    | zero => simp [bld, PM, upHeights]
    | succ c ihc =>
      obtain ⟨h1, h2, h3⟩ := ihc (List.isChain_singleton _)
      rw [bld]
      refine ⟨?_, ?_, ?_⟩
      · rw [PM, List.isChain_cons_cons]; exact ⟨Or.inr rfl, h1⟩
      · rw [List.getLast?_cons_cons]; exact h2
      · rw [up_down]; exact h3
  | cons h t ih =>
    intro c
    induction c with
    | zero =>
      intro hC hpos
      rw [List.isChain_cons_cons] at hC
      have hpt : ∀ x ∈ t, 0 < x := fun x hx => hpos x (by simp [hx])
      have hh : 0 < h := hpos h (by simp)
      obtain ⟨g1, g2, g3⟩ := ih h hC.2 hpt
      have e : h = 1 := by have := hC.1; omega
      subst e
      rw [bld, if_pos rfl]
      refine ⟨?_, ?_, ?_⟩
      · rw [PM, List.isChain_cons_cons]; exact ⟨Or.inl rfl, g1⟩
      · rw [List.getLast?_cons_cons]; exact g2
      · rw [up_up, g3]
    | succ c ihc =>
      intro hC hpos
      have hC0 := hC
      rw [List.isChain_cons_cons] at hC
      have hpt : ∀ x ∈ t, 0 < x := fun x hx => hpos x (by simp [hx])
      obtain ⟨g1, g2, g3⟩ := ih h hC.2 hpt
      rw [bld]
      split_ifs with e
      · subst e
        refine ⟨?_, ?_, ?_⟩
        · rw [PM, List.isChain_cons_cons]; exact ⟨Or.inl rfl, g1⟩
        · rw [List.getLast?_cons_cons]; exact g2
        · rw [up_up, g3]
      · have hc : h ≤ c + 1 := by have := hC.1; omega
        obtain ⟨k1, k2, k3⟩ := ihc (List.isChain_cons_cons.2 ⟨hc, hC.2⟩) hpos
        refine ⟨?_, ?_, ?_⟩
        · rw [PM, List.isChain_cons_cons]; exact ⟨Or.inr rfl, k1⟩
        · rw [List.getLast?_cons_cons]; exact k2
        · rw [up_down]; exact k3

lemma dyck_cons {n : ℕ} {S : List ℕ} (hS : S ∈ Dyck n) :
    ∃ t, S = 0 :: t ∧ PM (0 :: t) ∧ (0 :: t).getLast? = some 0 ∧ t.length = 2 * n := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  cases S with
  | nil => simp at h2
  | cons a t =>
    simp at h2; subst h2
    simp at h1
    exact ⟨t, rfl, h4, h3, by omega⟩

end OMA.P02259

open OMA.P02259 OMA.S_arxiv_1908_02259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨t, rfl, hP, hl, hlen⟩ := dyck_cons hS
    have := lenH t 0 0 hP hl
    refine ⟨?_, rfl, chainH t 0 hP, ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using posH t 0 hP
  · intro S hS S' hS' heq
    obtain ⟨t, rfl, hP, hl, _⟩ := dyck_cons hS
    obtain ⟨t', rfl, hP', hl', _⟩ := dyck_cons hS'
    simp only [List.cons.injEq, true_and] at heq
    rw [← recon t 0 hP hl, ← recon t' 0 hP' hl', heq]
  · intro H hH
    obtain ⟨h1, h2, h3, h4⟩ := hH
    cases H with
    | nil => simp at h2
    | cons a T =>
      simp at h2; subst h2
      simp at h4
      obtain ⟨g1, g2, g3⟩ := bldP T 0 h3 h4
      refine ⟨0 :: bld 0 T, ⟨?_, rfl, g2, g1⟩, by simp [g3]⟩
      have := lenH (bld 0 T) 0 0 g1 g2
      rw [g3] at this
      simp only [List.length_cons] at h1 ⊢
      omega
