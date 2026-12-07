import OMAStatements.S_mo_385453

-- Reduction mo-385453.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_385453_R1

open OMA.S_mo_385453

def H1 : Prop := (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V →
      (∀ f : V × V → ℝ, (∀ u : V, f (u, u) ≤ 0) →
        (∀ u v : V, u ≠ v → 0 ≤ walkGenerator G f (u, v)) →
        ∀ u v : V, f (u, v) ≤ 0) ∧
      (∃! h : V × V → ℝ, IsMeetingTime G h) ∧
      (∀ h : V × V → ℝ, IsMeetingTime G h →
        (∀ u v : V, 0 ≤ h (u, v)) ∧
        (∀ u v : V, h (u, v) = h (v, u)) ∧
        (∀ x : V, 1 ≤ returnTime G h x) ∧
        (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x =
          (1 / 2 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ^ 2) ∧
        (∀ d : ℕ, (∀ v : V, G.degree v ≤ d) →
          ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
            (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
              (∑ x : V, (G.degree x : ℝ) ^ 2) ∧
          ∃ x : V, ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤ returnTime G h x)))

def H2 : Prop := (∀ n : ℕ, 3 ≤ n →
      (cycleGraph n).Connected ∧
      (∀ x : Fin n, (cycleGraph n).degree x = 2) ∧
      ∀ h : Fin n × Fin n → ℝ, IsMeetingTime (cycleGraph n) h →
        ∀ x : Fin n, returnTime (cycleGraph n) h x = (n : ℝ) / 2)

def H3 : Prop := (∀ (n : ℕ) (hn : 2 ≤ n),
      (pathGraph n).Connected ∧
      (∀ x : Fin n, (pathGraph n).degree x ≤ 2) ∧
      ∀ h : Fin n × Fin n → ℝ, IsMeetingTime (pathGraph n) h →
        returnTime (pathGraph n) h ⟨0, by omega⟩ ≤ 1 / 2 + (8 / Real.pi) * Real.log (n : ℝ) + 10)

def H4 : Prop := (∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (hn : 2 ≤ n) (h : Fin n × Fin n → ℝ),
        IsMeetingTime (pathGraph n) h ∧
        returnTime (pathGraph n) h ⟨0, by omega⟩ < c * (n : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_385453.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_385453_R1
