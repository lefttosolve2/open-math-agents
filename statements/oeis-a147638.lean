import Mathlib

/-! # A147638: B coordinates of ABC quality records with C a power of two
https://oeis.org/A147638 -/
namespace OMA.S_oeis_a147638

def candidates (k : ℕ) : Finset ℕ := ((Finset.range (2^k)).filter fun b => 2^k-b < b ∧ Nat.Coprime (2^k-b) b)

def r (k b : ℕ) : ℕ := ∏ p ∈ (((2^k-b)*b*2^k).primeFactors), p

noncomputable def quality (k b : ℕ) : ℝ := Real.log (2^k) / Real.log (r k b)

/-- Finite integer-only search returning the record B coordinates at level k. -/
def search (k : ℕ) : Finset ℕ := (candidates k).filter fun b => (∀ d ∈ candidates k, r k b ≤ r k d) ∧ ∀ j ∈ Finset.range k, ∀ d ∈ candidates j, (r k b)^j < (r j d)^k

def recordB (K : ℕ) : List ℕ := (List.range (K+1)).flatMap fun k => (List.range (2^k)).filter (fun b => decide (b ∈ search k))

def isRecord (k b : ℕ) : Prop := b ∈ candidates k ∧ (∀ d ∈ candidates k, quality k d ≤ quality k b) ∧ ∀ j < k, ∀ d ∈ candidates j, quality j d < quality k b

noncomputable def indexedTriples (K : ℕ) : List (ℕ × ℕ × ℕ) := by
  classical
  exact (List.range (K+1)).flatMap fun k => ((List.range (2^k)).filter fun b => decide (isRecord k b)).map fun b => (2^k-b,b,2^k)

theorem main : recordB 6 = [3,7,15,27,63] ∧ ∀ K n : ℕ, (recordB K)[n]? = ((indexedTriples K)[n]?).map (fun t => t.2.1) := by sorry
end OMA.S_oeis_a147638
