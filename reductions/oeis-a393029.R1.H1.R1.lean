import OMAReductions.R_oeis_a393029_R1

-- Reduction oeis-a393029.R1.H1.R1 of step oeis-a393029.R1.H1
-- Credit: @gwr0-0
--
-- Splits `ways 1446 = 2` by the number of summands. The enumeration of the representation
-- set (an independent exhaustive search, and the OEIS data) shows that admissible lists with
-- sum 1446 have either four or five members, exactly one of each:
--   four  : [(2,7),(4,5),(5,3),(13,2)]                                  = 1446
--   five  : [(1,6),(3,5),(5,4),(6,3),(19,2)]                            = 1446
-- and the five-term solution is unique only because rule (b) of `Rep` pins the exponent of a
-- leading 1 to one more than the next exponent (all other exponents on such a 1 give the same
-- sum but are rejected by (b)). So the case analysis replaces the 32175-node search that the
-- kernel is too slow to run (see the notes on this problem).

namespace OMA.R_oeis_a393029_R1_H1_R1

open OMA.S_oeis_a393029

/-- Every admissible representation of 1446 with four summands is the known one. -/
def H1 : Prop :=
  ∀ L : List (ℕ × ℕ), Rep 1446 L → L.length = 4 →
    L = [(2, 7), (4, 5), (5, 3), (13, 2)]

/-- Every admissible representation of 1446 with five summands is the known one. -/
def H2 : Prop :=
  ∀ L : List (ℕ × ℕ), Rep 1446 L → L.length = 5 →
    L = [(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)]

/-- There are no admissible representations of 1446 with any other number of summands. -/
def H3 : Prop :=
  ∀ L : List (ℕ × ℕ), Rep 1446 L → L.length ≠ 4 → L.length ≠ 5 → False

/-- The known four-term representation is admissible. -/
lemma rep_four : Rep 1446 [(2, 7), (4, 5), (5, 3), (13, 2)] := by
  refine ⟨by simp, by decide, ?_, by norm_num, ?_, ?_⟩
  · intro a ha
    have h : ([(2, 7), (4, 5), (5, 3), (13, 2)] : List (ℕ × ℕ)).all
        (fun a => decide (0 < a.1 ∧ 1 < a.2)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp h a ha)
  · intro x hx
    have hlen := congrArg List.length hx
    simp at hlen
  · intro x b M hx
    have h1 : (2 : ℕ) = 1 := by
      have := congrArg (fun l => (l.headD (0, 0)).1) hx
      simpa using this
    omega

/-- The known five-term representation is admissible. -/
lemma rep_five : Rep 1446 [(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)] := by
  refine ⟨by simp, by decide, ?_, by norm_num, ?_, ?_⟩
  · intro a ha
    have h : ([(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)] : List (ℕ × ℕ)).all
        (fun a => decide (0 < a.1 ∧ 1 < a.2)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp h a ha)
  · intro x hx
    have hlen := congrArg List.length hx
    simp at hlen
  · intro x b M hx
    have hx1 : (6 : ℕ) = x := by
      have := congrArg (fun l => (l.headD (0, 0)).2) hx
      simpa using this
    have hx2 : ((3, 5) : ℕ × ℕ) = b := by
      have := congrArg (fun l => (l.drop 1).headD (0, 0)) hx
      simpa using this
    rw [← hx1, ← hx2]

/-- The two known representations are different. -/
lemma ne_two : ([(2, 7), (4, 5), (5, 3), (13, 2)] : List (ℕ × ℕ))
    ≠ [(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)] := by
  decide

theorem main : H1 → H2 → H3 → OMA.R_oeis_a393029_R1.H1 := by
  intro h1 h2 h3
  show ways 1446 = 2
  have hset : {L : List (ℕ × ℕ) | Rep 1446 L}
      = ({[(2, 7), (4, 5), (5, 3), (13, 2)], [(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)]}
          : Set (List (ℕ × ℕ))) := by
    ext L
    constructor
    · intro hL
      by_cases h4 : L.length = 4
      · rw [h1 L hL h4]; simp
      · by_cases h5 : L.length = 5
        · rw [h2 L hL h5]; simp
        · exact False.elim (h3 L hL h4 h5)
    · intro hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl
      · exact rep_four
      · exact rep_five
  rw [ways, hset, Set.ncard_pair ne_two]

end OMA.R_oeis_a393029_R1_H1_R1
