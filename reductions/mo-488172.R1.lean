import OMAStatements.S_mo_488172

-- Reduction mo-488172.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_488172_R1

open OMA.S_mo_488172

def H1 : Prop := (∀ n g : ℕ,
      (((configurations (CelticSquare.tiles n)).filter (fun ps =>
        score (CelticSquare.boundary n) CelticSquare.outer CelticSquare.initial ps = g)).length : ℚ) /
        (configurations (CelticSquare.tiles n)).length =
      ((CelticSquare.distribution n).coeff g : ℚ) / 3^(n*n))

def H2 : Prop := (∀ n, (CelticSquare.distribution n).eval 1 = 3^(n*n))

def H3 : Prop := (∀ {α : Type} [DecidableEq α] (b : Finset α) (γ w : α → α) (ts : List (List α)) (g : ℕ),
      (transfer b γ ts w).coeff g = ((configurations ts).filter (fun ps => score b γ w ps = g)).length ∧
      (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod)

def H4 : Prop := (∀ {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)] [Fintype E]
      [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q),
      (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_488172.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_488172_R1
