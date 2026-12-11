import OMAStatements.S_oeis_a396203

-- Reduction oeis-a396203.R1 of A396203: Primes p such that the gap to the next prime is floor(log_2(p)).
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a396203_R1

open Finset

/-- Arbitrarily late even binary-logarithm bands contain prime endpoint pairs. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    0 < ((Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))).filter
      (fun p => p.Prime ∧ (p + 2 * k).Prime)).card

/-- Eventually the mean number of interior primes per endpoint pair is at most 1.45. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let pairs := (Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))).filter
      (fun p => p.Prime ∧ (p + 2 * k).Prime)
    100 * (∑ p ∈ pairs, ((Ioo p (p + 2 * k)).filter Nat.Prime).card) ≤ 145 * pairs.card

/-- Eventually the mean number of unordered pairs of interior primes is at least 1.03. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let pairs := (Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))).filter
      (fun p => p.Prime ∧ (p + 2 * k).Prime)
    103 * pairs.card ≤
      100 * (∑ p ∈ pairs, (((Ioo p (p + 2 * k)).filter Nat.Prime).card).choose 2)

/-- Eventually the mean number of unordered triples of interior primes is at most 0.51. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let pairs := (Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))).filter
      (fun p => p.Prime ∧ (p + 2 * k).Prime)
    100 * (∑ p ∈ pairs, (((Ioo p (p + 2 * k)).filter Nat.Prime).card).choose 3) ≤
      51 * pairs.card

/-- The third-order inclusion-exclusion lower bound is nonpositive when the interior is nonempty. -/
private theorem bonferroni_of_pos (n : ℕ) (hn : 0 < n) :
    n.choose 2 + 1 ≤ n + n.choose 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (m + 1).choose 2 + 1 ≤ m + 1 + (m + 1).choose 3
  rw [Nat.choose_succ_succ' m 1, Nat.choose_succ_succ' m 2, Nat.choose_one_right]
  change m + m.choose 2 + 1 ≤ m + 1 + (m.choose 2 + m.choose 3)
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a396203.main := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨K₂, h₂⟩ := h₂
  obtain ⟨K₃, h₃⟩ := h₃
  obtain ⟨K₄, h₄⟩ := h₄
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, hpos⟩ := h₁ (max (B + 1) (max K₂ (max K₃ K₄)))
  have hBk : B < k := lt_of_lt_of_le (Nat.lt_succ_self B) ((le_max_left _ _).trans hk)
  have hK : max K₂ (max K₃ K₄) ≤ k := (le_max_right _ _).trans hk
  specialize h₂ k ((le_max_left _ _).trans hK)
  specialize h₃ k ((le_max_left _ _).trans ((le_max_right _ _).trans hK))
  specialize h₄ k ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  let pairs := (Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))).filter
    (fun p => p.Prime ∧ (p + 2 * k).Prime)
  let interior (p : ℕ) := ((Ioo p (p + 2 * k)).filter Nat.Prime).card
  change 0 < pairs.card at hpos
  change 100 * (∑ p ∈ pairs, interior p) ≤ 145 * pairs.card at h₂
  change 103 * pairs.card ≤ 100 * (∑ p ∈ pairs, (interior p).choose 2) at h₃
  change 100 * (∑ p ∈ pairs, (interior p).choose 3) ≤ 51 * pairs.card at h₄
  have hex : ∃ p ∈ pairs, interior p = 0 := by
    by_contra h
    push Not at h
    have hsum : (∑ p ∈ pairs, ((interior p).choose 2 + 1)) ≤
        ∑ p ∈ pairs, (interior p + (interior p).choose 3) :=
      sum_le_sum fun p hp => bonferroni_of_pos _ (Nat.pos_of_ne_zero (h p hp))
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨p, hp, hempty⟩ := hex
  obtain ⟨hpband, hpprime, hqprime⟩ := mem_filter.mp hp
  have hband := mem_Ico.mp hpband
  have hpow : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
  refine ⟨p, ⟨hpprime, p + 2 * k, hqprime, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · rw [Nat.add_sub_cancel_left, (Nat.log2_eq_iff hpprime.ne_zero).mpr hband]
  · intro r hpr hrq hr
    have hmem : r ∈ (Ioo p (p + 2 * k)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr, hrq⟩, hr⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨r, hmem⟩)) hempty
  · omega

end OMA.R_oeis_a396203_R1
