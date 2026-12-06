import OMAStatements.S_mo_512936

-- Reduction mo-512936.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_512936_R1

open OMA.S_mo_512936

def H1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2], (∀ (a b c d e f g h : K) (v : V K), a*d-b*c ≠ 0 → e*h-f*g ≠ 0 → act a b c d (act e f g h v) = act (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) v)

def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2], (∀ (s a b c d : K) (v : V K), s ≠ 0 → act (s*a) (s*b) (s*c) (s*d) v = act a b c d v)

def H3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2], (∃ v : V K, v ≠ (0,0,0) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 → (∃ s : K, s ≠ 0 ∧ a^2=s*a ∧ b^2=s*b ∧ c^2=s*c ∧ d^2=s*d) → act a b c d v = v)

def H4 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2], ¬ (∃ v : V K, v ≠ (0,0,0) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 → ∃ s, act a b c d v = scale s v)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_512936.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_512936_R1
