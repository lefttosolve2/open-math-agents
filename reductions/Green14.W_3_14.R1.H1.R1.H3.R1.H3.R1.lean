import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true →
    ((c 90 = true ∧ c 102 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = false ∧ c 106 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = false ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false ∧ c 110 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false ∧ c 114 = true) ∨ (c 90 = true ∧ c 102 = false ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false ∧ c 114 = false)) →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true →
    ((c 90 = false ∧ c 102 = true ∧ c 88 = true) ∨ (c 90 = false ∧ c 102 = true ∧ c 88 = false ∧ c 86 = true) ∨ (c 90 = false ∧ c 102 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = true) ∨ (c 90 = false ∧ c 102 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = true) ∨ (c 90 = false ∧ c 102 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = false ∧ c 78 = true) ∨ (c 90 = false ∧ c 102 = true ∧ c 88 = false ∧ c 86 = false ∧ c 84 = false ∧ c 82 = false ∧ c 78 = false) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = true ∧ c 104 = true)) →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true →
    ((c 90 = false ∧ c 102 = false ∧ c 84 = true ∧ c 104 = false ∧ c 106 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = true ∧ c 104 = false ∧ c 106 = false ∧ c 108 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = true ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false ∧ c 110 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = true ∧ c 104 = false ∧ c 106 = false ∧ c 108 = false ∧ c 110 = false) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = true ∧ c 88 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = true ∧ c 88 = false ∧ c 86 = true)) →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 101 = true →
    ((c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = true ∧ c 88 = false ∧ c 86 = false ∧ c 82 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = true ∧ c 88 = false ∧ c 86 = false ∧ c 82 = false) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = false ∧ c 87 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = false ∧ c 87 = false ∧ c 105 = true) ∨ (c 90 = false ∧ c 102 = false ∧ c 84 = false ∧ c 108 = false ∧ c 87 = false ∧ c 105 = false)) →
    (∀ q : Nat, 91 < q → q < 101 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c anchor red blue
  cases col90_0 : c 90 with
  | false =>
    cases col102_1 : c 102 with
    | false =>
      cases col84_2 : c 84 with
      | false =>
        cases col108_3 : c 108 with
        | false =>
          cases col87_4 : c 87 with
          | false =>
            cases col105_5 : c 105 with
            | false =>
              exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col102_1, col84_2, col108_3, col87_4, col105_5⟩))))) blue
            | true =>
              exact h4 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col108_3, col87_4, col105_5⟩))))) blue
          | true =>
            exact h4 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col108_3, col87_4⟩)))) blue
        | true =>
          cases col88_6 : c 88 with
          | false =>
            cases col86_7 : c 86 with
            | false =>
              cases col82_8 : c 82 with
              | false =>
                exact h4 c anchor red (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col108_3, col88_6, col86_7, col82_8⟩))) blue
              | true =>
                exact h4 c anchor red (Or.inl (⟨col90_0, col102_1, col84_2, col108_3, col88_6, col86_7, col82_8⟩)) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col102_1, col84_2, col108_3, col88_6, col86_7⟩)))))) blue
          | true =>
            exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col108_3, col88_6⟩)))))) blue
      | true =>
        cases col104_9 : c 104 with
        | false =>
          cases col106_10 : c 106 with
          | false =>
            cases col108_11 : c 108 with
            | false =>
              cases col110_12 : c 110 with
              | false =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col104_9, col106_10, col108_11, col110_12⟩))))) blue
              | true =>
                exact h3 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col104_9, col106_10, col108_11, col110_12⟩)))) blue
            | true =>
              exact h3 c anchor red (Or.inr (Or.inl (⟨col90_0, col102_1, col84_2, col104_9, col106_10, col108_11⟩))) blue
          | true =>
            exact h3 c anchor red (Or.inl (⟨col90_0, col102_1, col84_2, col104_9, col106_10⟩)) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col102_1, col84_2, col104_9⟩))))))) blue
    | true =>
      cases col88_13 : c 88 with
      | false =>
        cases col86_14 : c 86 with
        | false =>
          cases col84_15 : c 84 with
          | false =>
            cases col82_16 : c 82 with
            | false =>
              cases col78_17 : c 78 with
              | false =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col88_13, col86_14, col84_15, col82_16, col78_17⟩))))))) blue
              | true =>
                exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col88_13, col86_14, col84_15, col82_16, col78_17⟩)))))) blue
            | true =>
              exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col88_13, col86_14, col84_15, col82_16⟩))))) blue
          | true =>
            exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_1, col88_13, col86_14, col84_15⟩)))) blue
        | true =>
          exact h2 c anchor red (Or.inr (Or.inl (⟨col90_0, col102_1, col88_13, col86_14⟩))) blue
      | true =>
        exact h2 c anchor red (Or.inl (⟨col90_0, col102_1, col88_13⟩)) blue
  | true =>
    cases col102_18 : c 102 with
    | false =>
      cases col104_19 : c 104 with
      | false =>
        cases col106_20 : c 106 with
        | false =>
          cases col108_21 : c 108 with
          | false =>
            cases col110_22 : c 110 with
            | false =>
              cases col114_23 : c 114 with
              | false =>
                exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨col90_0, col102_18, col104_19, col106_20, col108_21, col110_22, col114_23⟩))))))) blue
              | true =>
                exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_18, col104_19, col106_20, col108_21, col110_22, col114_23⟩))))))) blue
            | true =>
              exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_18, col104_19, col106_20, col108_21, col110_22⟩)))))) blue
          | true =>
            exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_18, col104_19, col106_20, col108_21⟩))))) blue
        | true =>
          exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨col90_0, col102_18, col104_19, col106_20⟩)))) blue
      | true =>
        exact h1 c anchor red (Or.inr (Or.inl (⟨col90_0, col102_18, col104_19⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨col90_0, col102_18⟩)) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1
