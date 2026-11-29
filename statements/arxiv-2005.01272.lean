import Mathlib

/-!
# Variations of Andrews-Beck type congruences

Source: https://arxiv.org/abs/2005.01272
Authors: Song Heng Chan, Renrong Mao, Robert Osburn
Credit: @marcusbuffett

Conjecture 4.1, equations (4.3)–(4.16).
The three power-series identities are stated coefficient by coefficient.
-/

namespace OMA.S_arxiv_2005_01272

/-- Enumerate the nonincreasing partitions of `n` with largest part at most
`bound` and at most `fuel` parts. A positive part decreases the sum by at least one. -/
def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, bound =>
    if n = 0 then [[]] else
      (List.range (min n bound)).flatMap fun j =>
        (partitions fuel (n - (j + 1)) (j + 1)).map ((j + 1) :: ·)

def rank (p : List ℕ) : ℤ := (p.headD 0 : ℤ) - p.length

def crank (p : List ℕ) : ℤ :=
  let ones := p.count 1
  if ones = 0 then p.headD 0 else ((p.filter fun x => ones < x).length : ℤ) - ones

def NT (m k : ℤ) (n : ℕ) : ℤ :=
  (((partitions n n n).filter fun p => rank p % k == m).map List.length).sum

def Mω (m k : ℤ) (n : ℕ) : ℤ :=
  (((partitions n n n).filter fun p => crank p % k == m).map fun p => p.count 1).sum

def rankDifference (m k : ℤ) (n : ℕ) : ℤ := NT m k n - NT (k - m) k n

def crankDifference (m k : ℤ) (n : ℕ) : ℤ := Mω m k n - Mω (k - m) k n

/-- Use the first `n+1` factors of the Pochhammer symbol. In the products
below the remaining factors have degree greater than `n`, so do not affect
the coefficient of degree `n`. -/
noncomputable def poch (n a b : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (a + b*i))

noncomputable def rhsSeven (n powerNum powerDen : ℕ) : ℚ :=
  -7 * PowerSeries.coeff n
    (poch n 7 7 ^ 3 * (poch n 3 7 * poch n 4 7) ^ powerNum *
      (poch n 1 7 * poch n 6 7 * (poch n 2 7 * poch n 5 7) ^ powerDen)⁻¹)

noncomputable def rhsFive (n : ℕ) : ℚ :=
  -5 * PowerSeries.coeff n (poch n 5 5 ^ 4 * (poch n 1 1)⁻¹)

theorem main :
    ∀ n : ℕ,
      let R := rankDifference
      let M := crankDifference
      -- (4.3), (4.4)
      ((R 1 7 (7*n+5) + 3*R 2 7 (7*n+5) : ℤ) : ℚ) = rhsSeven n 1 2 ∧
      ((R 1 7 (7*n+4) + 2*R 3 7 (7*n+4) : ℤ) : ℚ) = rhsSeven n 2 3 ∧
      -- (4.5), (4.6)
      (11 : ℤ) ∣ R 1 11 (11*n+6) + 3*R 2 11 (11*n+6) - 4*R 3 11 (11*n+6) +
        3*R 4 11 (11*n+6) + 3*R 5 11 (11*n+6) ∧
      (11 : ℤ) ∣ R 1 11 (11*n+1) - 3*R 2 11 (11*n+1) + 5*R 3 11 (11*n+1) -
        2*R 4 11 (11*n+1) + 4*R 5 11 (11*n+1) ∧
      -- (4.7), (4.8)
      (13 : ℤ) ∣ R 1 13 (13*n+1) + R 2 13 (13*n+1) + 6*R 3 13 (13*n+1) +
        3*R 6 13 (13*n+1) ∧
      (13 : ℤ) ∣ R 1 13 (13*n+3) + 3*R 2 13 (13*n+3) - 4*R 3 13 (13*n+3) +
        R 4 13 (13*n+3) - 2*R 5 13 (13*n+3) + 2*R 6 13 (13*n+3) ∧
      -- (4.9)–(4.12)
      M 1 5 (5*n+4) = -2*M 2 5 (5*n+4) ∧
      (∀ i : ℕ, i = 0 ∨ i = 4 → (5 : ℤ) ∣ M 1 5 (5*n+i) + 2*R 2 5 (5*n+i)) ∧
      M 1 5 (5*n+2) = -2*R 2 5 (5*n+2) ∧
      (∀ i : ℕ, i = 1 ∨ i = 2 → (5 : ℤ) ∣ R 1 5 (5*n+i) + 2*R 2 5 (5*n+i)) ∧
      -- (4.13), (4.14)
      ((R 1 5 (5*n+4) + 2*R 2 5 (5*n+4) : ℤ) : ℚ) = rhsFive n ∧
      M 1 5 (5*n+4) = -4*R 1 5 (5*n+4) ∧
      -- (4.15), (4.16)
      (∀ i : ℕ, i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 6 →
        (7 : ℤ) ∣ M 1 7 (7*n+i) + 2*M 3 7 (7*n+i)) ∧
      (∀ i : ℕ, i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 →
        (7 : ℤ) ∣ M 2 7 (7*n+i) - 3*M 3 7 (7*n+i)) := by
  sorry

end OMA.S_arxiv_2005_01272
