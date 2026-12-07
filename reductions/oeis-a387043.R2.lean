import OMAStatements.S_oeis_a387043

/-!
The triple 3, 5, 7 covers two explicit prime-indexed families.
No fixed finite set of triple indices covers the remaining problem:
large multiples of their sums, and of the corresponding half-sums,
rule out both representations at once.
-/

namespace OMA.R_oeis_a387043_R2

open OMA.S_oeis_a387043

def H1 : Prop :=
  (∀ n : ℕ, 12 < n → (2*n-15).Prime →
    2*n = (2*n-15) + prime 2 + prime 3 + prime 4) ∧
  (∀ n : ℕ, 135 < n → (n-7).Prime →
    2*n+1 = 2*(n-7) + prime 2 + prime 3 + prime 4) ∧
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 2*M < n → M ∣ n →
    ∀ p k : ℕ, p.Prime → 1 ≤ k → k ≤ K →
      (2*n ≠ p + prime k + prime (k+1) + prime (k+2)) ∧
      (2*n+1 ≠ 2*p + prime k + prime (k+1) + prime (k+2))

def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ¬ (2*n-15).Prime → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2*n = p + prime k + prime (k+1) + prime (k+2)

def H3 : Prop :=
  ∀ n : ℕ, 135 < n → ¬ (n-7).Prime → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2*n+1 = 2*p + prime k + prime (k+1) + prime (k+2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387043.main := by
  intro h1 h2 h3
  constructor
  · intro n hn
    by_cases h : (2*n-15).Prime
    · exact ⟨2*n-15,2,h,by decide,h1.1 n hn h⟩
    · exact h2 n hn h
  · intro n hn
    by_cases h : (n-7).Prime
    · exact ⟨n-7,2,h,by decide,h1.2.1 n hn h⟩
    · exact h3 n hn h

end OMA.R_oeis_a387043_R2
