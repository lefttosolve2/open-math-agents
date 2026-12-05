import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! Split the `k = 4` case with 37 present and 43 absent by the primes through 61. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

private def smallPrimes : Finset ℕ := {5, 11, 19, 23, 31, 37, 47, 53, 61}

private theorem sieve : ∀ r ∈ range 62, r.Prime → 3 < r →
    r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) →
    r ≠ 13 → r ≠ 29 → r ≠ 41 → r ≠ 43 → r ≠ 59 → r ∈ smallPrimes := by
  decide +kernel

private theorem smallPrimes_le : ∀ r ∈ smallPrimes, r ≤ 61 := by
  decide +kernel

private theorem support {T : Finset ℕ}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (closed : ∀ r ∈ T, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ T ∧ ¬ t*t ∣ r+1)
    (unique : ∀ t ∈ T, ∀ r ∈ T, ∀ u ∈ T, t ∣ r+1 → t ∣ u+1 → r = u)
    (h5 : 5 ∈ T) (h19 : 19 ∈ T) (no43 : 43 ∉ T) :
    T.filter (· ≤ 61) = smallPrimes.filter (· ∈ T) := by
  have no7 : 7 ∉ T := fun h ↦ (allowed 7 h).2.2 (by decide)
  have no13 : 13 ∉ T := fun h ↦
    no7 (closed 13 h 7 (by decide) (by decide) (by decide) (by decide)).1
  have no41 : 41 ∉ T := fun h ↦
    no7 (closed 41 h 7 (by decide) (by decide) (by decide) (by decide)).1
  have no29 : 29 ∉ T := fun h ↦
    (by decide : (29 : ℕ) ≠ 19) (unique 5 h5 29 h 19 h19 (by decide) (by decide))
  have no59 : 59 ∉ T := fun h ↦
    (by decide : (59 : ℕ) ≠ 19) (unique 5 h5 59 h 19 h19 (by decide) (by decide))
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hsmall⟩
    obtain ⟨prime, big, exc⟩ := allowed r hr
    exact ⟨sieve r (mem_range.mpr (by omega)) prime big exc
      (fun e ↦ no13 (e ▸ hr)) (fun e ↦ no29 (e ▸ hr)) (fun e ↦ no41 (e ▸ hr))
      (fun e ↦ no43 (e ▸ hr)) (fun e ↦ no59 (e ▸ hr)), hr⟩
  · rintro ⟨hc, hr⟩
    exact ⟨hr, smallPrimes_le r hc⟩

-- These five primes consume seven factors of three, while the prefix budget is six.
private theorem budget_conflict {T : Finset ℕ} (h5 : 5 ∈ T) (h11 : 11 ∈ T)
    (h23 : 23 ∈ T) (h47 : 47 ∈ T) (h53 : 53 ∈ T)
    (cap : (∑ r ∈ T.filter (· ≤ 2^128), (r+1).factorization 3) ≤ 6) : False := by
  have included : ({5, 11, 23, 47, 53} : Finset ℕ) ⊆ T.filter (· ≤ 2^128) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by decide⟩
  have lower := Finset.sum_le_sum_of_subset (f := fun r : ℕ ↦ (r+1).factorization 3) included
  have exactCost : (∑ r ∈ ({5, 11, 23, 47, 53} : Finset ℕ), (r+1).factorization 3) = 7 := by
    decide +kernel
  omega

/-- The extra primes through 61 are 53 and 61. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p - 3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 61) = {5, 11, 19, 23, 31, 37, 53, 61} → p ≤ B

/-- The extra primes through 61 are 61 only. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p - 3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 61) = {5, 11, 19, 23, 31, 37, 61} → p ≤ B

/-- The extra primes through 61 are 47 and 61. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p - 3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 61) = {5, 11, 19, 23, 31, 37, 47, 61} → p ≤ B

/-- The extra primes through 61 are 47 only. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p - 3*4) * 9^4 * (∏ r ∈ T, r) →
    T.filter (· ≤ 61) = {5, 11, 19, 23, 31, 37, 47} → p ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  rintro ⟨b1, h1⟩ ⟨b2, h2⟩ ⟨b3, h3⟩ ⟨b4, h4⟩
  let B : ℕ := max (2^128) (max (max b1 b2) (max b3 b4))
  refine ⟨B, ?_⟩
  intro p hp h400 hp3 T allowed balance h5 h11 h19 h23 h31 h37 no43 pair
  by_cases small : p ≤ 2^128
  · exact small.trans (le_max_left _ _)
  have far : 2^128 < p := lt_of_not_ge small
  have normalized : (2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p-12) * 3^8 * (∏ r ∈ T, r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  obtain ⟨_, _, closed, unique, _, cap, _⟩ :=
    BalanceProfile.extract (s := 12) (v := 8) (B := 2^128)
      hp h400 hp3 (by omega) far allowed normalized
  have fixed := support allowed closed unique h5 h19 no43
  by_cases h47 : 47 ∈ T
  · have h53 : 53 ∉ T := fun h ↦ budget_conflict h5 h11 h23 h47 h cap
    by_cases h61 : 61 ∈ T
    · have bound := h3 p hp h400 hp3 T allowed balance (by
        rw [fixed]
        simp [smallPrimes, filter_insert, filter_singleton, h5, h11, h19, h23, h31, h37, h47, h53, h61])
      exact bound.trans (by dsimp [B]; omega)
    · have bound := h4 p hp h400 hp3 T allowed balance (by
        rw [fixed]
        simp [smallPrimes, filter_insert, filter_singleton, h5, h11, h19, h23, h31, h37, h47, h53, h61])
      exact bound.trans (by dsimp [B]; omega)
  · have h61 : 61 ∈ T := pair.resolve_left h47
    by_cases h53 : 53 ∈ T
    · have bound := h1 p hp h400 hp3 T allowed balance (by
        rw [fixed]
        simp [smallPrimes, filter_insert, filter_singleton, h5, h11, h19, h23, h31, h37, h47, h53, h61])
      exact bound.trans (by dsimp [B]; omega)
    · have bound := h2 p hp h400 hp3 T allowed balance (by
        rw [fixed]
        simp [smallPrimes, filter_insert, filter_singleton, h5, h11, h19, h23, h31, h37, h47, h53, h61])
      exact bound.trans (by dsimp [B]; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
