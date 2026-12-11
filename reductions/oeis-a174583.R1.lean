import OMAStatements.S_oeis_a174583

-- Reduction oeis-a174583.R1 of A174583: a(k) is the least n such that the concatenation (n - k)"n is a prime number, for k >= 0.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a174583_R1

open Finset OMA.S_oeis_a174583

private theorem decimal_power_even {j : ℕ} (hj : 1 ≤ j) : (10 ^ j : ℕ) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd
    ((show 2 ∣ (10 : ℕ) ^ 1 by decide).trans (Nat.pow_dvd_pow 10 hj))

/-- The smaller prime supplies the first possible candidate for `a (n-1)`. For `a (n-2)`,
the only earlier candidate ends in the positive even suffix `n-1` and is composite. -/
private theorem equal_minima {d n : ℕ} (hn : 2 < n)
    (hlo : 10 ^ d ≤ n) (hhi : n < 10 ^ (d + 1))
    (hp : (10 ^ (d + 1) + n).Prime) (hq : (2 * 10 ^ (d + 1) + n).Prime) :
    a (n - 2) = a (n - 1) := by
  have hlength : (Nat.digits 10 n).length = d + 1 := by
    rw [Nat.digits_len 10 n (by decide) (by omega), Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  have hnodd : n % 2 = 1 := by
    have hD := decimal_power_even (j := d + 1) (by omega)
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hearlier : ¬ (10 ^ (Nat.digits 10 (n - 1)).length + (n - 1)).Prime := by
    intro h
    have hj : 1 ≤ (Nat.digits 10 (n - 1)).length := by
      rw [Nat.digits_len 10 (n - 1) (by decide) (by omega)]
      omega
    have hpow := decimal_power_even hj
    have hpos := Nat.one_le_pow (Nat.digits 10 (n - 1)).length 10 (by decide)
    rcases h.eq_two_or_odd with htwo | hodd <;> omega
  have hleft : a (n - 2) = n := by
    unfold a
    have hmem : n ∈ {m : ℕ | n - 2 < m ∧
        ((m - (n - 2)) * 10 ^ (Nat.digits 10 m).length + m).Prime} := by
      refine ⟨by omega, ?_⟩
      rw [show n - (n - 2) = 2 by omega, hlength]
      exact hq
    have hle := Nat.sInf_le hmem
    obtain ⟨hgt, hprime⟩ := Nat.sInf_mem ⟨n, hmem⟩
    have hne : sInf {m : ℕ | n - 2 < m ∧
        ((m - (n - 2)) * 10 ^ (Nat.digits 10 m).length + m).Prime} ≠ n - 1 := by
      intro heq
      rw [heq, show n - 1 - (n - 2) = 1 by omega, one_mul] at hprime
      exact hearlier hprime
    omega
  have hright : a (n - 1) = n := by
    unfold a
    have hmem : n ∈ {m : ℕ | n - 1 < m ∧
        ((m - (n - 1)) * 10 ^ (Nat.digits 10 m).length + m).Prime} := by
      refine ⟨by omega, ?_⟩
      rw [show n - (n - 1) = 1 by omega, hlength, one_mul]
      exact hp
    have hle := Nat.sInf_le hmem
    obtain ⟨hgt, _⟩ := Nat.sInf_mem ⟨n, hmem⟩
    omega
  exact hleft.trans hright.symm

/-- At arbitrarily large decimal scales, the full residue interval has a substantial
number of prime pairs at distance `D = 10^(d+1)`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ d ≥ K,
    let D : ℕ := 10 ^ (d + 1)
    D < 10 * (d + 1) ^ 2 *
      ((range D).filter fun n => (D + n).Prime ∧ (2 * D + n).Prime).card

/-- Eventually the initial tenth of the residue interval has too few such pairs
to account for the lower bound on the full interval. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ d ≥ K,
    let D : ℕ := 10 ^ (d + 1)
    10 * (d + 1) ^ 2 *
      ((range (10 ^ d)).filter fun n => (D + n).Prime ∧ (2 * D + n).Prime).card ≤ D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174583.main := by
  intro hfull hprefix
  obtain ⟨K, hprefix⟩ := hprefix
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨d, hd, hfull⟩ := hfull (max K (B + 3))
  specialize hprefix d ((le_max_left _ _).trans hd)
  let D : ℕ := 10 ^ (d + 1)
  let pairs (N : ℕ) := (range N).filter fun n => (D + n).Prime ∧ (2 * D + n).Prime
  change D < 10 * (d + 1) ^ 2 * (pairs D).card at hfull
  change 10 * (d + 1) ^ 2 * (pairs (10 ^ d)).card ≤ D at hprefix
  have hsub : ¬ pairs D ⊆ pairs (10 ^ d) := by
    intro h
    exact (Nat.not_le_of_gt hfull) ((Nat.mul_le_mul_left _ (card_le_card h)).trans hprefix)
  rw [Finset.not_subset] at hsub
  obtain ⟨n, hn, hout⟩ := hsub
  obtain ⟨hnD, hp, hq⟩ := mem_filter.mp hn
  have hlo : 10 ^ d ≤ n := by
    by_contra! h
    exact hout (mem_filter.mpr ⟨mem_range.mpr h, hp, hq⟩)
  have hdB := (le_max_right K (B + 3)).trans hd
  have hdn : d < n := (Nat.lt_pow_self (n := d) (a := 10) (by decide)).trans_le hlo
  have hEq := equal_minima (by omega : 2 < n) hlo (mem_range.mp hnD) hp hq
  refine ⟨n - 2, ?_, by omega⟩
  change a (n - 2) = a (n - 2 + 1)
  rwa [show n - 2 + 1 = n - 1 by omega]

end OMA.R_oeis_a174583_R1
