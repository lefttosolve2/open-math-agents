import OMAStatements.S_mo_508235

-- Reduction mo-508235.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_508235_R1

open OMA.S_mo_508235

def H1 : Prop := (∀ (f : ℤ ≃ ℤ) (m k : ℤ), k ≠ m →
      c f (g m k) (r f m k) = 2 ∧
      (∀ n : ℤ, n ≠ r f m k → c f (g m k) n ≤ 1) ∧
      (r f m k = 0 ↔ k = f m))

def H2 : Prop := (∀ f h : ℤ ≃ ℤ,
      (∀ m k : ℤ, k ≠ m → r f m k = r h m k) → f = h)

def H3 : Prop := (∃ e : ℕ → ℤ × ℤ,
      (∀ p : ℤ × ℤ, p.2 ≠ p.1 → ∃ n : ℕ, e n = p) ∧
      (∀ f h : ℤ ≃ ℤ,
        (∀ n : ℕ, (e n).2 ≠ (e n).1 →
          r f (e n).1 (e n).2 = r h (e n).1 (e n).2) → f = h))

def H4 : Prop := (∀ f : ℤ ≃ ℤ, ends f f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_508235.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_508235_R1
