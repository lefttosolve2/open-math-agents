import OMAStatements.S_mo_339662

-- Reduction mo-339662.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_339662_R1

open OMA.S_mo_339662

def H1 : Prop := (∀ (n h : ℕ) (S : State n),
      (win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T) ∧
      (1 < (viable S).card → win (h+1) S = true →
        ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true) ∧
      (∀ q, win (h+1) S = false →
        let child := step S q (respond h S q)
        win h child = false ∧ 1 < (viable child).card))

def H2 : Prop := (∀ (n h : ℕ) (S : State n),
      (exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T) ∧
      (exactWin (h+1) S = true →
        ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true) ∧
      (∀ q, exactWin (h+1) S = false →
        let child := step S q (!(exactWin h (step S q true)))
        exactWin h child = false ∧ 1 < (viable child).card))

def H3 : Prop := (∀ n : ℕ,
      (∀ h, optimal n ≤ h ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins (initial n) T) ∧
      (optimal n+1) * n ≤ 2 ^ optimal n ∧ optimal n ≤ 4*n.log2+9 ∧
      0 < exactOptimal n ∧ exactOptimal n ≤ 4*n.log2+9 ∧
      exactWin (exactOptimal n) (initial n) = true ∧
      (∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h))

def H4 : Prop := optimal 3 = 5 ∧ optimal 4 = 5

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_339662.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_339662_R1
