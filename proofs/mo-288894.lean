import OMAStatements.S_mo_288894
import Mathlib

/-!
The bits of a list bound the sum of the digit lengths of its distinct primes. Among `m` distinct
naturals at most `2^j` are below `2^j`, the others have at least `j + 1` digits, so
`(j + 1) m ≤ (sum of digits) + (j + 1) 2^j`. With `j = 2 C D B` the chain of inequalities forces
`m < 2^(j+1)`, hence `rate n ≤ D B 2^(j+1)` for all large `n`, contradicting unboundedness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hrate hex
  obtain ⟨C, D, B, N, h⟩ := hex
  have hA : ∀ out : List ℕ,
      ∑ p ∈ OMA.S_mo_288894.primes out, OMA.S_mo_288894.digits p ≤ OMA.S_mo_288894.bits out := by
    intro out
    unfold OMA.S_mo_288894.bits
    rw [Finset.sum_list_map_count]
    calc ∑ p ∈ OMA.S_mo_288894.primes out, OMA.S_mo_288894.digits p
        ≤ ∑ p ∈ out.toFinset, OMA.S_mo_288894.digits p :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ p ∈ out.toFinset, out.count p • OMA.S_mo_288894.digits p := by
          apply Finset.sum_le_sum
          intro p hp
          have hc : 0 < out.count p := List.count_pos_iff.mpr (List.mem_toFinset.mp hp)
          rw [smul_eq_mul]
          exact Nat.le_mul_of_pos_left _ hc
  have hB : ∀ (P : Finset ℕ) (j : ℕ),
      (j + 1) * P.card ≤ ∑ p ∈ P, OMA.S_mo_288894.digits p + (j + 1) * 2 ^ j := by
    intro P j
    have h1 : (P.filter (fun p => p < 2 ^ j)).card ≤ 2 ^ j := by
      calc (P.filter (fun p => p < 2 ^ j)).card ≤ (Finset.range (2 ^ j)).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_range]
            exact (Finset.mem_filter.mp hp).2
        _ = 2 ^ j := Finset.card_range _
    have h2 : (j + 1) * (P.filter (fun p => ¬ p < 2 ^ j)).card
        ≤ ∑ p ∈ P, OMA.S_mo_288894.digits p := by
      calc (j + 1) * (P.filter (fun p => ¬ p < 2 ^ j)).card
          = ∑ _p ∈ P.filter (fun p => ¬ p < 2 ^ j), (j + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ p ∈ P.filter (fun p => ¬ p < 2 ^ j), OMA.S_mo_288894.digits p := by
            apply Finset.sum_le_sum
            intro p hp
            have hp2 : 2 ^ j ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
            have := Nat.le_log_of_pow_le (by norm_num) hp2
            unfold OMA.S_mo_288894.digits
            omega
        _ ≤ ∑ p ∈ P, OMA.S_mo_288894.digits p :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 := Finset.card_filter_add_card_filter_not (s := P) (fun p => p < 2 ^ j)
    calc (j + 1) * P.card
        = (j + 1) * (P.filter (fun p => p < 2 ^ j)).card
          + (j + 1) * (P.filter (fun p => ¬ p < 2 ^ j)).card := by rw [← h3, Nat.mul_add]
      _ ≤ (j + 1) * 2 ^ j + ∑ p ∈ P, OMA.S_mo_288894.digits p :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
      _ = ∑ p ∈ P, OMA.S_mo_288894.digits p + (j + 1) * 2 ^ j := Nat.add_comm _ _
  have hC : ∀ out : List ℕ,
      OMA.S_mo_288894.bits out ≤ C * (D * (B * (OMA.S_mo_288894.primes out).card)) →
      (OMA.S_mo_288894.primes out).card < 2 ^ (2 * C * D * B + 1) := by
    intro out hb
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hB (OMA.S_mo_288894.primes out) (2 * C * D * B)
    have h2 := hA out
    generalize (OMA.S_mo_288894.primes out).card = m at *
    generalize ∑ p ∈ OMA.S_mo_288894.primes out, OMA.S_mo_288894.digits p = S at *
    generalize OMA.S_mo_288894.bits out = b at *
    have hpow : 1 ≤ 2 ^ (2 * C * D * B) := Nat.one_le_two_pow
    rw [pow_succ] at hcon
    generalize 2 ^ (2 * C * D * B) = t at *
    have h4 : (2 * C * D * B + 1) * (t * 2) ≤ (2 * C * D * B + 1) * m :=
      Nat.mul_le_mul_left _ hcon
    linarith
  obtain ⟨n, hn, hK⟩ := hrate (D * (B * 2 ^ (2 * C * D * B + 1))) N
  obtain ⟨out, h1, h2, h3⟩ := h n hn
  have h4 : D * out.length ≤ D * (B * (OMA.S_mo_288894.primes out).card) :=
    Nat.mul_le_mul_left _ h3
  have h5 : C * rate n ≤ C * (D * (B * (OMA.S_mo_288894.primes out).card)) :=
    Nat.mul_le_mul_left _ (h2.trans h4)
  have h6 := hC out (h1.trans h5)
  have h7 : D * (B * (OMA.S_mo_288894.primes out).card) ≤ D * (B * 2 ^ (2 * C * D * B + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6.le)
  omega
