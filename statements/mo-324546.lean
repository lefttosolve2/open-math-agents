import Mathlib

/-!
# Hasse edges for two-row rectangular Young intervals

The interval from the empty partition to (n,n) consists of pairs (a,b)
with n≥a≥b≥0. Its Hasse edges add one box to either row. We count these
edges directly for n=0,...,4 and find n(n+1). This is a finite collection
of examples of the edge-counting problem, not a proof for all n.

Source: https://mathoverflow.net/questions/324546
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_324546

def vertices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)).product (Finset.range (n+1))).filter (fun p => p.2 ≤ p.1)
def edges (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((vertices n).product (vertices n)).filter (fun p =>
    (p.1.1+1=p.2.1 ∧ p.1.2=p.2.2) ∨ (p.1.1=p.2.1 ∧ p.1.2+1=p.2.2))

theorem main : ∀ n : ℕ, n ≤ 4 → (edges n).card = n*(n+1) := by sorry

end OMA.S_mo_324546