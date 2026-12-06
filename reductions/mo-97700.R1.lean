import OMAStatements.S_mo_97700

-- Reduction mo-97700.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_97700_R1

open OMA.S_mo_97700

def H1 : Prop := (∀ (d : ℕ) (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ) (r L : ℕ),
      (∀ i, 2 ≤ base i) → (∀ i j, i ≠ j → Nat.Coprime (base i) (base j)) →
      ValidDigitMaps base perm → 0 < L →
      ((∀ i, Nat.Coprime (base i) L) →
        (∀ (a e : Fin d → ℕ), (∀ i, a i < base i ^ e i) →
          let M := ∏ i, base i ^ e i
          ∃ c : Fin M, ∀ k : ℕ,
            InElementaryBox base a e (leaped base perm r L k) ↔ k % M = c.val) ∧
        (∀ (N : ℕ) (e : Fin d → ℕ), 0 < N →
          starDiscrepancy (leaped base perm r L) N ≤
            (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N +
              ∑ i, 1 / (base i : ℝ) ^ e i)) ∧
      (∀ i, ¬ Nat.Coprime (base i) L → ∀ N : ℕ, 0 < N →
        1 / (2 * (base i : ℝ)) ≤ starDiscrepancy (leaped base perm r L) N) ∧
      (Tendsto (starDiscrepancy (leaped base perm r L)) atTop (𝓝 0) ↔
        ∀ i, Nat.Coprime (base i) L))

def H2 : Prop := (∀ (d N : ℕ) (base : Fin d → ℕ) (i j : Fin d),
      (∀ k, 2 ≤ base k) → 0 < N → i ≠ j → N < base i → N < base j →
      (∀ k < N, (base i : ℝ) * ordinary base k i = (base j : ℝ) * ordinary base k j) ∧
      (1 / 4 : ℝ) - 1 / (2 * (N : ℝ)) ≤ starDiscrepancy (ordinary base) N)

def H3 : Prop := (boxCount (ordinary (fun i : Fin 2 => if i = 0 then 41 else 43)) 500
      (fun i => if i = 0 then 3 / 4 else 2 / 5) = 190)

def H4 : Prop := (boxCount (ordinary (fun i : Fin 2 => if i = 0 then 59 else 61)) 1000
      (fun i => if i = 0 then 7 / 10 else 3 / 10) = 297)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_97700.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_97700_R1
