import OMAStatements.S_oeis_a256750

-- Reduction of the arithmetic derivative orbit conjecture to its first-return map on odd terms.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a256750_R1

open Function Filter OMA.S_oeis_a256750

private theorem derivative_odd_of_even {n : ℕ} (heven : Even n) (hfour : ¬ 4 ∣ n) : Odd (D n) := by
  have hn : n ≠ 0 := fun h => hfour (h ▸ dvd_zero 4)
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn⟩
  have hpos : 1 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp (by simpa using htwo)
  have hsmall : ¬ 2 ≤ n.factorization 2 := fun h => hfour
    ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mpr h)
  have hexponent : n.factorization 2 = 1 := by omega
  have hhalf : (n / 2) % 2 = 1 := by
    have h₂ := Nat.dvd_iff_mod_eq_zero.mp htwo
    have h₄ := Nat.dvd_iff_mod_eq_zero.not.mp hfour
    omega
  have hsum : 2 ∣ ∑ q ∈ n.primeFactors.erase 2, n.factorization q * (n / q) := by
    apply Finset.dvd_sum
    intro q hq
    have hne := (Finset.mem_erase.mp hq).1
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
    have hc : 2 ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqdvd]
    have hoddq : ¬ 2 ∣ q := fun h => hne ((hqprime.dvd_iff_eq (by decide)).mp h)
    exact dvd_mul_of_dvd_right ((Nat.prime_two.dvd_mul.mp hc).resolve_left hoddq) _
  have hsum_mod := Nat.dvd_iff_mod_eq_zero.mp hsum
  rw [Nat.odd_iff, D, ← Finset.sum_erase_add _ _ hmem, hexponent, one_mul]
  omega

private theorem oddOrbit {n : ℕ}
    (havoid : ∀ i p : ℕ, p.Prime → ¬ p ^ p ∣ D^[i] n) :
    let f : ℕ → ℕ := fun m => if Odd (D m) then D m else D (D m)
    ∃ m : ℕ, ∀ j : ℕ, Odd (f^[j] m) ∧
      ∀ p : ℕ, p.Prime → (¬ p ^ p ∣ f^[j] m) ∧ (¬ p ^ p ∣ D (f^[j] m)) := by
  intro f
  have hnext (i : ℕ) (h : ¬ Odd (D^[i] n)) : Odd (D^[i + 1] n) := by
    rw [iterate_succ_apply']
    apply derivative_odd_of_even ((Nat.even_or_odd _).resolve_right h)
    exact havoid i 2 Nat.prime_two
  obtain ⟨i, hi⟩ : ∃ i : ℕ, Odd (D^[i] n) := by
    by_cases h : Odd n
    · exact ⟨0, h⟩
    · exact ⟨1, hnext 0 h⟩
  refine ⟨D^[i] n, fun j => ?_⟩
  have hreach (k : ℕ) : ∃ t : ℕ, f^[k] (D^[i] n) = D^[t] n ∧ Odd (D^[t] n) := by
    induction k with
    | zero => exact ⟨i, rfl, hi⟩
    | succ k ih =>
      obtain ⟨t, ht, _⟩ := ih
      rw [iterate_succ_apply', ht]
      change ∃ v : ℕ, (if Odd (D (D^[t] n)) then D (D^[t] n) else D (D (D^[t] n))) =
        D^[v] n ∧ Odd (D^[v] n)
      rw [← iterate_succ_apply' D t n, ← iterate_succ_apply' D (t + 1) n]
      split_ifs with h
      · exact ⟨t + 1, rfl, h⟩
      · exact ⟨t + 1 + 1, rfl, hnext (t + 1) h⟩
  obtain ⟨t, ht, ho⟩ := hreach j
  rw [ht]
  refine ⟨ho, fun p hp => ⟨havoid t p hp, ?_⟩⟩
  rw [← iterate_succ_apply' D t n]
  exact havoid (t + 1) p hp

/-- No cycle of the first-return map stays among the odd states outside the stopping set. -/
def H1 : Prop :=
  let f : ℕ → ℕ := fun m => if Odd (D m) then D m else D (D m)
  ∀ m d : ℕ, 0 < d →
    (∀ j < d, Odd (f^[j] m) ∧
      ∀ p : ℕ, p.Prime → (¬ p ^ p ∣ f^[j] m) ∧ (¬ p ^ p ∣ D (f^[j] m))) →
    f^[d] m ≠ m

/-- No first-return orbit outside the stopping set can tend to infinity. -/
def H2 : Prop :=
  let f : ℕ → ℕ := fun m => if Odd (D m) then D m else D (D m)
  ∀ m : ℕ, (∀ j : ℕ, Odd (f^[j] m) ∧
      ∀ p : ℕ, p.Prime → (¬ p ^ p ∣ f^[j] m) ∧ (¬ p ^ p ∣ D (f^[j] m))) →
    ¬ Tendsto (fun j : ℕ => f^[j] m) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256750.main := by
  intro hcycle hescape n
  let f : ℕ → ℕ := fun m => if Odd (D m) then D m else D (D m)
  by_contra! h
  obtain ⟨m, hm⟩ := oddOrbit (fun i p hp => (h i).2 p hp)
  apply hescape m hm
  apply Injective.nat_tendsto_atTop
  apply Injective.of_lt_imp_ne
  intro i j hij heq
  have hj : j - i + i = j := by omega
  refine hcycle (f^[i] m) (j - i) (by omega) (fun k _ => ?_) ?_
  · rw [← iterate_add_apply]
    exact hm (k + i)
  · rwa [← iterate_add_apply, hj, eq_comm]

end OMA.R_oeis_a256750_R1
