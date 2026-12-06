import OMAStatements.S_mo_408788

-- Reduction mo-408788.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_408788_R1

open OMA.S_mo_408788

def H1 : Prop := (∀ (P : OperadData) (b : P.Op 2) (u : P.Op 0),
      P.Models ℤ (· + ·) 0 b u → P.Models ℕ (· + ·) 0 b u)

def H2 : Prop := (¬ ∃ i : ℕ → ℕ, ∀ x, x + i x = 0)

def H3 : Prop := (∀ (Op : ℕ → Type) (V W A : Type) (t : Term Op V) (s : V → Term Op W)
      (a : ∀ n, Op n → (Fin n → A) → A) (x : W → A),
      (t.subst s).eval a x = t.eval a (fun v => (s v).eval a x))

def H4 : Prop := (∀ (M : Type) [Monoid M], (∀ x : M, IsUnit x) ↔ ∃! i : M → M,
      groupPresentation.Satisfies (groupAction i)) ∧ (∀ (M N : Type) [Monoid M] [Monoid N] (f : M →* N) (i : M → M) (j : N → N),
      groupPresentation.Satisfies (groupAction i) →
      groupPresentation.Satisfies (groupAction j) →
      ∀ x, f (i x) = j (f x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_408788.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_408788_R1
