import OMAStatements.S_oeis_a260803

-- Reduction oeis-a260803.R1 of A260803: Number of ways to write n as n = x*y*z + x + y + z where 1 <= x <= y <= z <= n.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a260803_R1

open OMA.S_oeis_a260803 (a)

/-- There are infinitely many primes `p` for which `2 * p - 3` is also prime. -/
def H1 : Prop := Set.Infinite {p : ℕ | p.Prime ∧ (2 * p - 3).Prime}

/-- At a represented member of the prime-pair family, one can decrease the
number of representations while moving to a larger member of the family. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 3).Prime →
  (∃ x y : ℕ, 3 ≤ x ∧ x ≤ y ∧ x * y * y + x + 2 * y ≤ p ∧
    x * y + 1 ∣ p - x - y) →
    ∃ q : ℕ, p < q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ a q < a p

private theorem repr_pos {p : ℕ} : 0 < a p ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ x * y * z + x + y + z = p := by
  simp only [a, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨x, y, z, ⟨⟨hx, _⟩, _, _⟩, hxy, hyz, heq⟩
    exact ⟨x, y, z, hx, hxy, hyz, heq⟩
  · rintro ⟨x, y, z, hx, hxy, hyz, heq⟩
    exact ⟨x, y, z, ⟨⟨hx, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      hxy, hyz, heq⟩

/-- The factorization behind the criterion, also observed in desk note #1032606. -/
theorem representation_product {p x y z : ℕ} (hp : x * y * z + x + y + z = p) :
    (x * y + 1) * (x * z + 1) = x * p - x ^ 2 + 1 := by
  have h : (x * y + 1) * (x * z + 1) + x ^ 2 = x * p + 1 := by rw [← hp]; ring
  have hle : x ^ 2 ≤ x * p := by
    have hx : x ≤ p := by omega
    simpa only [pow_two] using Nat.mul_le_mul_left x hx
  omega

/-- On the shifted-prime family the two smallest rows are absent, and the
remaining representations are exactly the bounded divisibility witnesses. -/
theorem positive_iff_divisor {p : ℕ} (hp : p.Prime) (hshift : (2 * p - 3).Prime) :
    0 < a p ↔ ∃ x y : ℕ, 3 ≤ x ∧ x ≤ y ∧ x * y * y + x + 2 * y ≤ p ∧
      x * y + 1 ∣ p - x - y := by
  rw [repr_pos]
  constructor
  · rintro ⟨x, y, z, hx, hxy, hyz, heq⟩
    have hx3 : 3 ≤ x := by
      by_contra! h
      interval_cases x
      · have hfac : (y + 1) * (z + 1) = p := by nlinarith only [heq]
        exact Nat.not_prime_of_mul_eq hfac (by omega) (by omega) hp
      · have hfac : (2 * y + 1) * (2 * z + 1) = 2 * p - 3 := by
          have h := representation_product heq
          have hle : 4 ≤ 2 * p := by omega
          omega
        exact Nat.not_prime_of_mul_eq hfac (by omega) (by omega) hshift
    have hmul := Nat.mul_le_mul_left (x * y) hyz
    refine ⟨x, y, hx3, hxy, by omega, z, ?_⟩
    calc
      p - x - y = x * y * z + z := by omega
      _ = (x * y + 1) * z := by ring
  · rintro ⟨x, y, hx3, hxy, hbound, z, hz⟩
    have hsum : (x * y + 1) * z + x + y = p := by omega
    have hmul : (x * y + 1) * y ≤ (x * y + 1) * z := by nlinarith only [hbound, hsum]
    have hyz : y ≤ z := (Nat.mul_le_mul_left_iff (by omega : 0 < x * y + 1)).mp hmul
    exact ⟨x, y, z, by omega, hxy, hyz, by nlinarith only [hsum]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260803.main := by
  intro h₁ h₂
  have reach (c : ℕ) : ∀ p : ℕ, a p = c → p.Prime → (2 * p - 3).Prime →
      ∃ q : ℕ, p ≤ q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ a q = 0 := by
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro p hc hp hp'
      by_cases hz : a p = 0
      · exact ⟨p, le_rfl, hp, hp', hz⟩
      · obtain ⟨q, hpq, hq, hq', hless⟩ := h₂ p hp hp'
          ((positive_iff_divisor hp hp').mp (Nat.pos_of_ne_zero hz))
        obtain ⟨r, hqr, hr, hr', hr0⟩ := ih (a q) (hc ▸ hless) q rfl hq hq'
        exact ⟨r, hpq.le.trans hqr, hr, hr', hr0⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, ⟨hp, hp'⟩, hNp⟩ := h₁.exists_gt N
  obtain ⟨q, hpq, _, _, hq0⟩ := reach (a p) p rfl hp hp'
  exact ⟨q, hq0, hNp.trans_le hpq⟩

end OMA.R_oeis_a260803_R1
