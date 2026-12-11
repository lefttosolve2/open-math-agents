import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56=true∧c 100=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=true) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=true∧c 119=true∧c 107=true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=true∧c 119=true∧c 107=false) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=true∧c 119=false) ∨
      (c 56=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=false) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true∧c 99=true∧c 98=true) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true∧c 99=true∧c 98=false∧c 86=true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true∧c 99=true∧c 98=false∧c 86=false) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true∧c 99=false) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false) ∨
      (c 56=true∧c 100=false∧c 94=false∧c 91=false∧c 88=false∧c 85=false) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=true) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=false∧c 136=true∧c 114=true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=false∧c 136=true∧c 114=false) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=true∧c 115=false∧c 118=false∧c 121=false∧c 124=false∧c 127=false∧c 130=false∧c 133=false∧c 136=false) ∨
      (c 56=false∧c 58=false∧c 60=true∧c 100=false∧c 94=false)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c h108 h110 h97 h103 h109 h217 side
  rcases side with h56 | ⟨h56, h58, h60⟩
  · cases h100 : c 100 with
    | false =>
      cases h94 : c 94 with
      | false =>
        cases h91 : c 91 with
        | false =>
          cases h88 : c 88 with
          | false =>
            cases h85 : c 85 with
            | false =>
              exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85⟩))))
            | true =>
              cases h115 : c 115 with
              | false =>
                cases h118 : c 118 with
                | false =>
                  cases h121 : c 121 with
                  | false =>
                    cases h124 : c 124 with
                    | false =>
                      exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118, h121, h124⟩)))
                    | true =>
                      cases h99 : c 99 with
                      | false =>
                        exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118, h121, h124, h99⟩))
                      | true =>
                        cases h98 : c 98 with
                        | false =>
                          cases h86 : c 86 with
                          | false =>
                            exact h3 c h108 h110 h97 h103 h109 h217 (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118, h121, h124, h99, h98, h86⟩)
                          | true =>
                            exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h56, h100, h94, h91, h88, h85, h115, h118, h121, h124, h99, h98, h86⟩))))))))))
                        | true =>
                          exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118, h121, h124, h99, h98⟩)))))))))
                  | true =>
                    exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118, h121⟩))))))))
                | true =>
                  exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115, h118⟩)))))))
              | true =>
                exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88, h85, h115⟩))))))
          | true =>
            exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91, h88⟩)))))
        | true =>
          exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h91⟩))))
      | true =>
        cases h115 : c 115 with
        | false =>
          cases h118 : c 118 with
          | false =>
            cases h121 : c 121 with
            | false =>
              cases h124 : c 124 with
              | false =>
                cases h127 : c 127 with
                | false =>
                  cases h130 : c 130 with
                  | false =>
                    cases h133 : c 133 with
                    | false =>
                      exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124, h127, h130, h133⟩)))
                    | true =>
                      cases h119 : c 119 with
                      | false =>
                        exact h2 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124, h127, h130, h133, h119⟩))
                      | true =>
                        cases h107 : c 107 with
                        | false =>
                          exact h2 c h108 h110 h97 h103 h109 h217 (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124, h127, h130, h133, h119, h107⟩)
                        | true =>
                          exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h56, h100, h94, h115, h118, h121, h124, h127, h130, h133, h119, h107⟩))))))))
                  | true =>
                    exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124, h127, h130⟩)))))))
                | true =>
                  exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124, h127⟩))))))
              | true =>
                exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121, h124⟩)))))
            | true =>
              exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118, h121⟩))))
          | true =>
            exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inl ⟨h56, h100, h94, h115, h118⟩)))
        | true =>
          exact h1 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inl ⟨h56, h100, h94, h115⟩))
    | true =>
      exact h1 c h108 h110 h97 h103 h109 h217 (Or.inl ⟨h56, h100⟩)
  · cases h100 : c 100 with
    | false =>
      cases h94 : c 94 with
      | false =>
        exact h4 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (⟨h56, h58, h60, h100, h94⟩)))
      | true =>
        cases h115 : c 115 with
        | false =>
          cases h118 : c 118 with
          | false =>
            cases h121 : c 121 with
            | false =>
              cases h124 : c 124 with
              | false =>
                cases h127 : c 127 with
                | false =>
                  cases h130 : c 130 with
                  | false =>
                    cases h133 : c 133 with
                    | false =>
                      cases h136 : c 136 with
                      | false =>
                        exact h4 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127, h130, h133, h136⟩))
                      | true =>
                        cases h114 : c 114 with
                        | false =>
                          exact h4 c h108 h110 h97 h103 h109 h217 (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127, h130, h133, h136, h114⟩)
                        | true =>
                          exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127, h130, h133, h136, h114⟩)))))))))))))
                    | true =>
                      exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127, h130, h133⟩))))))))))))
                  | true =>
                    exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127, h130⟩)))))))))))
                | true =>
                  exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124, h127⟩))))))))))
              | true =>
                exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121, h124⟩)))))))))
            | true =>
              exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118, h121⟩))))))))
          | true =>
            exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115, h118⟩)))))))
        | true =>
          exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100, h94, h115⟩))))))
    | true =>
      exact h3 c h108 h110 h97 h103 h109 h217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h56, h58, h60, h100⟩)))))

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
