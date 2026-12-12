import OMAStatements.S_mo_116563

namespace OMA.R_mo_116563_R1

open OMA.S_mo_116563 Filter Topology

/-- In rank one the maximal minors determine a single matrix. -/
def H1 : Prop := ∀ (m : ℕ) (p : MinorIndex 1 m → ℤ),
  (∃ A, HasMinors p A) → Tendsto (fun r : ℝ => (count p r : ℝ))
    atTop (𝓝 (leadingConstant p))

/-- The higher-rank asymptotic. -/
def H2 : Prop := ∀ (n m : ℕ), 2 ≤ n → 0 < m → ∀ p : MinorIndex n m → ℤ,
    (∃ i, p i ≠ 0) → (∃ A, HasMinors p A) →
      Tendsto (fun r : ℝ => (count p r : ℝ) / r ^ (n * (n - 1)))
        atTop (𝓝 (leadingConstant p))

theorem main : H1 → H2 → type_of% @OMA.S_mo_116563.main := by
  intro hOne hMany n m hn hm p hnonzero hp
  by_cases h : n = 1
  · subst n
    simpa using hOne m p hp
  · exact hMany n m (by omega) hm p hnonzero hp

end OMA.R_mo_116563_R1
