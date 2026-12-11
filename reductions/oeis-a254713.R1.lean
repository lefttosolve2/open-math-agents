import OMAStatements.S_oeis_a254713

-- Reduction oeis-a254713.R1 of A254713: All numbers k such that the number of distinct parts of all A045917(k) Goldbach partitions of 2k is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a254713_R1

/-- If `3` is a part, there is another partition whose smaller prime is at least `5`. -/
def H1 : Prop := ∀ k : ℕ, 6 < k → ¬ k.Prime → (2 * k - 3).Prime →
  ∃ p : ℕ, 5 ≤ p ∧ p < k ∧ p.Prime ∧ (2 * k - p).Prime

/-- When `3` is absent, each partition has a second partition with a distinct smaller prime. -/
def H2 : Prop := ∀ k : ℕ, 6 < k → ¬ k.Prime → ¬ (2 * k - 3).Prime →
  ∀ p : ℕ, 5 ≤ p → (p < k ∧ p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q ≠ p ∧ q < k ∧ q.Prime ∧ (2 * k - q).Prime

open OMA.S_oeis_a254713 (goldbachParts)

-- The pairing count is the observation in @sarrazola's desk note #485260.
private theorem prime_count_iff_single {k : ℕ} (hk : ¬ k.Prime) :
    (goldbachParts k).Prime ↔ ∃! p : ℕ, p < k ∧ p.Prime ∧ (2 * k - p).Prime := by
  let parts := (Finset.range (2 * k)).filter fun p => p.Prime ∧ (2 * k - p).Prime
  let lower := parts.filter (· < k)
  let upper := parts.filter fun p => ¬ p < k
  have memParts {p : ℕ} : p ∈ parts ↔ p < 2 * k ∧ p.Prime ∧ (2 * k - p).Prime := by
    simp [parts]
  have memLower {p : ℕ} : p ∈ lower ↔ p < k ∧ p.Prime ∧ (2 * k - p).Prime := by
    simp only [lower, Finset.mem_filter, memParts]
    constructor
    · rintro ⟨⟨_, hp, hq⟩, hlt⟩
      exact ⟨hlt, hp, hq⟩
    · rintro ⟨hlt, hp, hq⟩
      exact ⟨⟨by omega, hp, hq⟩, hlt⟩
  have complement {p : ℕ} (hp : p ∈ parts) : 2 * k - p ∈ parts := by
    obtain ⟨hlt, hprime, hcomprime⟩ := memParts.mp hp
    have hpos := hprime.pos
    have hrev : 2 * k - (2 * k - p) = p := by omega
    exact memParts.mpr ⟨by omega, hcomprime, hrev.symm ▸ hprime⟩
  have paired : lower.card = upper.card := by
    refine Finset.card_nbij' (fun p => 2 * k - p) (fun p => 2 * k - p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp (show p ∈ parts.filter (· < k) from hp)
      refine Finset.mem_filter.mpr ⟨complement hmem, ?_⟩
      change ¬ (2 * k - p < k)
      omega
    · intro p hp
      obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp (show p ∈ parts.filter (fun p => ¬ p < k) from hp)
      have hne : p ≠ k := fun eq => hk (eq ▸ (memParts.mp hmem).2.1)
      have hlt := (memParts.mp hmem).1
      refine Finset.mem_filter.mpr ⟨complement hmem, ?_⟩
      change 2 * k - p < k
      omega
    · intro p hp
      change 2 * k - (2 * k - p) = p
      have hlt := (memLower.mp hp).1
      omega
    · intro p hp
      change 2 * k - (2 * k - p) = p
      have hp' : p ∈ parts.filter (fun p => ¬ p < k) := hp
      have hlt := (memParts.mp (Finset.mem_filter.mp hp').1).1
      omega
  have hsum := Finset.card_filter_add_card_filter_not (s := parts) (· < k)
  change lower.card + upper.card = goldbachParts k at hsum
  have hcount : goldbachParts k = 2 * lower.card := by omega
  have hsingle : lower.card = 1 ↔ ∃! p : ℕ, p < k ∧ p.Prime ∧ (2 * k - p).Prime := by
    rw [Finset.card_eq_one_iff_existsUnique]
    simp only [memLower]
  rw [hcount, ← hsingle]
  constructor
  · intro hp
    have htwo : 2 = 2 * lower.card :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_mul_right _ _)
    omega
  · intro h
    simpa only [h, mul_one] using Nat.prime_two

private theorem lower_ge_five {k p : ℕ} (hk : 6 < k)
    (hp : p.Prime) (hq : (2 * k - p).Prime) (h₃ : p ≠ 3) : 5 ≤ p := by
  have h₂ : p ≠ 2 := by
    intro heq
    subst p
    rcases hq.eq_two_or_odd with h | h <;> omega
  have hpOdd := hp.eq_two_or_odd.resolve_left h₂
  have hpMin := hp.two_le
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254713.main := by
  intro h₁ h₂ k hc hk
  by_contra hn
  have honly := (prime_count_iff_single hn).mp hc
  by_cases h3 : (2 * k - 3).Prime
  · obtain ⟨q, hq5, hq⟩ := h₁ k hk hn h3
    have heq := honly.unique (y₁ := 3) ⟨by omega, by decide, h3⟩ hq
    omega
  · obtain ⟨p, hp, hunique⟩ := honly
    have hp3 : p ≠ 3 := fun eq => h3 (eq ▸ hp.2.2)
    obtain ⟨q, hqp, hq⟩ := h₂ k hk hn h3 p (lower_ge_five hk hp.2.1 hp.2.2 hp3) hp
    exact hqp (hunique q hq)

private theorem other_lower_of_target (h : type_of% @OMA.S_oeis_a254713.main)
    {k p : ℕ} (hk : 6 < k) (hn : ¬ k.Prime)
    (hp : p < k ∧ p.Prime ∧ (2 * k - p).Prime) :
    ∃ q : ℕ, q ≠ p ∧ q < k ∧ q.Prime ∧ (2 * k - q).Prime := by
  by_contra! hunique
  have hc := (prime_count_iff_single hn).mpr ⟨p, hp, fun q hq => by
    by_contra hne
    exact hunique q hne hq.1 hq.2.1 hq.2.2⟩
  exact hn (h k hc hk)

/-- The two second-partition hypotheses also follow from the original target. -/
theorem cases_of_target (h : type_of% @OMA.S_oeis_a254713.main) : H1 ∧ H2 := by
  constructor
  · intro k hk hn h3
    obtain ⟨p, hp3, hlt, hp, hq⟩ := other_lower_of_target h hk hn (p := 3) ⟨by omega, by decide, h3⟩
    exact ⟨p, lower_ge_five hk hp hq hp3, hlt, hp, hq⟩
  · intro k hk hn _ p _ hp
    exact other_lower_of_target h hk hn hp

end OMA.R_oeis_a254713_R1
