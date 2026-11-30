import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius

/-!
# Reflection identities for signed additive representations

Source: https://arxiv.org/abs/2611.29521, equations (2.2) and (2.3), Tian Cao Lin.

The identities apply to each realization of the sign functions. For a
nonvanishing sign function the support weight is one. For a sign function
supported on the squarefree integers the support weight is Möbius squared.
The sign parameters are each either one or minus one.
-/

namespace OMA.S_arxiv_2611_29521

abbrev sign (s : ℤ) : Prop := s = 1 ∨ s = -1

def repCount (f : ℕ → ℤ) (N : ℕ) (s t : ℤ) : ℕ :=
  ((Finset.Ico 1 N).filter fun a => f a = s ∧ f (N-a) = t).card

def reflection (f : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Ico 1 N, f a * f (N-a)

def squarefreeWeight (a : ℕ) : ℤ := (μ a)^2

theorem main : ∀ (N : ℕ) (s t : ℤ), sign s → sign t →
    (∀ f : ℕ → ℤ, (∀ a, sign (f a)) →
      4 * (repCount f N s t : ℤ) = (N-1 : ℕ) +
        (s+t) * (∑ a ∈ Finset.Ico 1 N, f a) + s*t*reflection f N) ∧
    (∀ g : ℕ → ℤ, (∀ a, g a = 0 ∨ sign (g a)) → (∀ a, (g a)^2 = squarefreeWeight a) →
      4 * (repCount g N s t : ℤ) =
        (∑ a ∈ Finset.Ico 1 N, squarefreeWeight a * squarefreeWeight (N-a)) +
        (s+t) * (∑ a ∈ Finset.Ico 1 N, g a * squarefreeWeight (N-a)) +
        s*t*reflection g N) := by
  sorry

end OMA.S_arxiv_2611_29521