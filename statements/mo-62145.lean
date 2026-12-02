import Mathlib

/- Source: https://mathoverflow.net/questions/62145

A term with indices a, b, c stands for its complex coefficient times
t^a M^c L^b. Lists are finite presentations of elements of the quantum
torus. Equality tests all normal-form coefficients, equivalently all
linear functionals on the monomials. Laurent polynomials in t are
represented by their finitely supported coefficient functions on ℤ.
-/
namespace OMA.S_mo_62145

structure Term where
  a : ℤ
  b : ℤ
  c : ℤ
  coeff : ℂ

abbrev Op := List Term
abbrev Seq := ℤ → ℤ →₀ ℂ

def pair (p : Op) (v : ℤ → ℤ → ℤ → ℂ) : ℂ :=
  (p.map fun m => m.coeff * v m.a m.b m.c).sum

def equal (p q : Op) : Prop := ∀ v, pair p v = pair q v

def prodTerm (m n : Term) : Term :=
  ⟨m.a + n.a + m.b*n.c, m.b+n.b, m.c+n.c, m.coeff*n.coeff⟩

def prod (p q : Op) : Op := p.flatMap fun m => q.map (prodTerm m)

def symmetric (p : Op) : Prop :=
  ∀ v, pair p v = pair p (fun a b c => v a (-b) (-c))

def annihilates (p : Op) (f : Seq) : Prop :=
  ∀ i j, pair p (fun a b c => f (i+b) (j-a-i*c)) = 0

theorem main : ∀ f : Seq, (∀ i, f (-i) = -f i) →
    ∀ p : Op, annihilates p f →
      ∃ terms : List (Op × Op),
        (∀ z ∈ terms, symmetric z.2 ∧ annihilates z.2 f) ∧
        equal p (terms.flatMap fun z => prod z.1 z.2) := by
  sorry

end OMA.S_mo_62145
