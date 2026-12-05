import Mathlib

/-! # Determining the multiple solutions for GF(2) polynomial discrete logarithms
https://mathoverflow.net/questions/287190

Work in the residue field, with g the residue of X. A reusable Zech table
stores the logarithmic codes of 1 + g^d. Code M denotes zero. Starting at
one known logarithm, branching on the missing bits needs only table lookups
and modular arithmetic (not a new discrete log for each completion).
-/
namespace OMA.S_mo_287190

def decode {K : Type*} [Field K] (g : K) (M e : ℕ) : K :=
  if e = M then 0 else g ^ e

def toggle (M : ℕ) (Z : ℕ → ℕ) (j e : ℕ) : ℕ :=
  if e = M then j % M else
    let z := Z ((j + M - e) % M)
    if z = M then M else (e + z) % M

def codes (M : ℕ) (Z : ℕ → ℕ) (e : ℕ) : List ℕ → Finset ℕ
  | [] => {e}
  | j :: js => let s := codes M Z e js; s ∪ s.image (toggle M Z j)

def completions {K : Type*} [Field K] (g b : K) : List ℕ → Set K
  | [] => {b}
  | j :: js => let s := completions g b js; s ∪ (fun y => y + g ^ j) '' s

theorem main : ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (N : ℕ) (_ : 0 < N) (_ : Fintype.card K = 2 ^ N) (g : Kˣ)
    (_ : orderOf g = 2 ^ N - 1),
    let M := 2 ^ N - 1
    ∀ (Z : ℕ → ℕ) (_ : ∀ d < M, Z d ≤ M ∧ decode (g : K) M (Z d) = 1 + (g : K) ^ d)
      (b : K) (e : ℕ) (_ : e < M) (_ : (g : K) ^ e = b)
      (js : List ℕ) (_ : js.Nodup) (_ : ∀ j ∈ js, j < N)
      (lo hi k : ℕ) (_ : lo ≤ hi) (_ : hi < M),
      k ∈ (codes M Z e js).filter (fun t => lo ≤ t ∧ t ≤ hi) ↔
        lo ≤ k ∧ k ≤ hi ∧ (g : K) ^ k ∈ completions (g : K) b js := by sorry

end OMA.S_mo_287190
