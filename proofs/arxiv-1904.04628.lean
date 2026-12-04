import OMAStatements.S_arxiv_1904_04628

namespace OMA.P_arxiv_1904_04628

open OMA.S_arxiv_1904_04628

private lemma one_lt_eval_prod {S G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] →
      (∀ u ∈ word, (1 : G) < eval u) → (1 : G) < eval word.prod
  | [], hne, _ => (hne rfl).elim
  | [x], _, hx => by
    simpa using hx x (List.mem_singleton_self x)
  | x :: y :: rest, _, hall => by
    have hx : (1 : G) < eval x := hall x List.mem_cons_self
    have htail : (1 : G) < eval (y :: rest).prod :=
      one_lt_eval_prod hmul eval (y :: rest) (List.cons_ne_nil y rest)
        (fun u hu => hall u (List.mem_cons_of_mem x hu))
    have hstep : eval x * 1 < eval x * eval (y :: rest).prod := hmul (eval x) htail
    rw [mul_one] at hstep
    rw [List.prod_cons, map_mul]
    exact lt_trans hx hstep

private lemma eval_prod_lt_one {S G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] →
      (∀ u ∈ word, eval u < (1 : G)) → eval word.prod < (1 : G)
  | [], hne, _ => (hne rfl).elim
  | [x], _, hx => by
    simpa using hx x (List.mem_singleton_self x)
  | x :: y :: rest, _, hall => by
    have hx : eval x < (1 : G) := hall x List.mem_cons_self
    have htail : eval (y :: rest).prod < (1 : G) :=
      eval_prod_lt_one hmul eval (y :: rest) (List.cons_ne_nil y rest)
        (fun u hu => hall u (List.mem_cons_of_mem x hu))
    have hstep : eval x * eval (y :: rest).prod < eval x * 1 := hmul (eval x) htail
    rw [mul_one] at hstep
    rw [List.prod_cons, map_mul]
    exact lt_trans hstep hx

private lemma not_all_pos_of_subtree {S G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) {path : List (FreeGroup S)}
    (ht : NonorderingSubtree eval path) :
    ¬ (∀ u ∈ path, (1 : G) < eval u) := by
  induction ht with
  | leaf word hne honPath hrel =>
    intro hpos
    have hlt : (1 : G) < eval word.prod :=
      one_lt_eval_prod hmul eval word hne (fun u hu => hpos u (honPath u hu))
    rw [hrel] at hlt
    exact lt_irrefl 1 hlt
  | branch w hne _ _ ihL ihR =>
    intro hpos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply ihR
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hstep := hmul (eval w)⁻¹ hlt
        rw [inv_mul_cancel, mul_one] at hstep
        simpa [map_inv] using hstep
      · exact hpos u hu'
    · apply ihL
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hgt
      · exact hpos u hu'

private lemma not_all_neg_of_subtree {S G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) {path : List (FreeGroup S)}
    (ht : NonorderingSubtree eval path) :
    ¬ (∀ u ∈ path, eval u < (1 : G)) := by
  induction ht with
  | leaf word hne honPath hrel =>
    intro hneg
    have hlt : eval word.prod < (1 : G) :=
      eval_prod_lt_one hmul eval word hne (fun u hu => hneg u (honPath u hu))
    rw [hrel] at hlt
    exact lt_irrefl 1 hlt
  | branch w hne _ _ ihL ihR =>
    intro hneg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply ihL
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hlt
      · exact hneg u hu'
    · apply ihR
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hstep := hmul (eval w)⁻¹ hgt
        rw [inv_mul_cancel, mul_one] at hstep
        simpa [map_inv] using hstep
      · exact hneg u hu'

theorem solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval ⟨w, hne, htree⟩ ⟨ord, hmul⟩
  let _ : LinearOrder G := ord
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_all_neg_of_subtree hmul eval htree
      (fun u hu => by
        rcases List.mem_singleton.mp hu with rfl
        exact hlt)
  · exact not_all_pos_of_subtree hmul eval htree
      (fun u hu => by
        rcases List.mem_singleton.mp hu with rfl
        exact hgt)

end OMA.P_arxiv_1904_04628

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main :=
  OMA.P_arxiv_1904_04628.solution
