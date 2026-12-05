import OMAStatements.S_arxiv_1904_04628
import Mathlib

theorem OMA.auxProdPos {S G : Type*} [Group G] [LinearOrder G]
    (hinv : ∀ (a : G) {b c : G}, b < c → a * b < a * c) (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] → (∀ w ∈ word, 1 < eval w) →
      1 < eval word.prod := by
  intro word
  induction word with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _ hall
    have ha : 1 < eval a := hall a List.mem_cons_self
    rw [List.prod_cons, map_mul]
    by_cases hl : l = []
    · subst hl
      simpa using ha
    · have hr : 1 < eval l.prod := ih hl (fun w hw => hall w (List.mem_cons_of_mem _ hw))
      have h1 : eval a * 1 < eval a * eval l.prod := hinv (eval a) hr
      rw [mul_one] at h1
      exact lt_trans ha h1

theorem OMA.auxProdNeg {S G : Type*} [Group G] [LinearOrder G]
    (hinv : ∀ (a : G) {b c : G}, b < c → a * b < a * c) (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] → (∀ w ∈ word, eval w < 1) →
      eval word.prod < 1 := by
  intro word
  induction word with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _ hall
    have ha : eval a < 1 := hall a List.mem_cons_self
    rw [List.prod_cons, map_mul]
    by_cases hl : l = []
    · subst hl
      simpa using ha
    · have hr : eval l.prod < 1 := ih hl (fun w hw => hall w (List.mem_cons_of_mem _ hw))
      have h1 : eval a * eval l.prod < eval a * 1 := hinv (eval a) hr
      rw [mul_one] at h1
      exact lt_trans h1 ha

theorem OMA.auxP {S G : Type*} [Group G] [LinearOrder G]
    (hinv : ∀ (a : G) {b c : G}, b < c → a * b < a * c) (eval : FreeGroup S →* G)
    {path : List (FreeGroup S)}
    (h : OMA.S_arxiv_1904_04628.NonorderingSubtree eval path) :
    ¬ ∀ w ∈ path, 1 < eval w := by
  induction h with
  | leaf word hne hon hrel =>
    intro hall
    have key := OMA.auxProdPos hinv eval word hne (fun w hw => hall w (hon w hw))
    rw [hrel] at key
    exact lt_irrefl _ key
  | branch w hw hl hr ihl ihr =>
    intro hall
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · apply ihr
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · rw [hv, map_inv]
        have key := hinv (eval w)⁻¹ hlt
        rwa [inv_mul_cancel, mul_one] at key
      · exact hall v hv
    · apply ihl
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · rw [hv]
        exact hgt
      · exact hall v hv

theorem OMA.auxN {S G : Type*} [Group G] [LinearOrder G]
    (hinv : ∀ (a : G) {b c : G}, b < c → a * b < a * c) (eval : FreeGroup S →* G)
    {path : List (FreeGroup S)}
    (h : OMA.S_arxiv_1904_04628.NonorderingSubtree eval path) :
    ¬ ∀ w ∈ path, eval w < 1 := by
  induction h with
  | leaf word hne hon hrel =>
    intro hall
    have key := OMA.auxProdNeg hinv eval word hne (fun w hw => hall w (hon w hw))
    rw [hrel] at key
    exact lt_irrefl _ key
  | branch w hw hl hr ihl ihr =>
    intro hall
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · apply ihl
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · rw [hv]
        exact hlt
      · exact hall v hv
    · apply ihr
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · rw [hv, map_inv]
        have h1 : (1 : G) < eval w := hgt
        have key := hinv (eval w)⁻¹ h1
        rwa [inv_mul_cancel, mul_one] at key
      · exact hall v hv

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval hex hLO
  obtain ⟨w, hw, htree⟩ := hex
  obtain ⟨order, hinv⟩ := hLO
  letI := order
  have hinv' : ∀ (a : G) {b c : G}, b < c → a * b < a * c := hinv
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · refine OMA.auxN hinv' eval htree (fun v hv => ?_)
    rw [List.mem_singleton.mp hv]
    exact hlt
  · refine OMA.auxP hinv' eval htree (fun v hv => ?_)
    rw [List.mem_singleton.mp hv]
    exact hgt
