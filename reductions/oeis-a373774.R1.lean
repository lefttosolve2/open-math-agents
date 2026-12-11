import OMAStatements.S_oeis_a373774

-- Reduction oeis-a373774.R1 of A373774: a(n) is the number of terms of A000057 in [10^n].
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373774_R1

open Filter OMA.S_oeis_a373774

/-- Universal divisors are exactly the primes with maximal Fibonacci rank of apparition. -/
def H1 : Prop :=
  ∀ p : ℕ, IsA000057 p ↔ p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
    ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j

open Classical in
/-- Sieve by the prime divisors of the index up to K, then take the limit of the densities. -/
def H2 : Prop :=
  ∃ d : ℕ → ℝ,
    (∀ K : ℕ, Tendsto
      (fun n : ℕ =>
        (((Finset.Icc 1 (10 ^ n)).filter (fun p => p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
          ∀ q : ℕ, q.Prime → q ≤ K → q ∣ p + 1 → ¬ p ∣ Nat.fib ((p + 1) / q))).card : ℝ) /
          (piPow n : ℝ)) atTop (nhds (d K))) ∧
    Tendsto d atTop (nhds ((10 / 19 : ℝ) * artin))

open Classical in
/-- Primes with a large prime obstruction have vanishing relative upper density. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (((Finset.Icc 1 (10 ^ n)).filter (fun p => p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∃ q : ℕ, q.Prime ∧ K < q ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q))).card : ℝ) /
      (piPow n : ℝ) < ε

private theorem prime_obstruction {p j : ℕ} (hj : 0 < j) (hj' : j < p + 1)
    (hp : p ∣ Nat.fib (p + 1)) (hpj : p ∣ Nat.fib j) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q) := by
  have hr : Nat.gcd j (p + 1) < p + 1 :=
    (Nat.le_of_dvd hj (Nat.gcd_dvd_left ..)).trans_lt hj'
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right j (p + 1)
  have ht₁ : t ≠ 1 := by
    intro h
    rw [h, mul_one] at ht
    omega
  obtain ⟨q, hq, w, hw⟩ := Nat.exists_prime_and_dvd ht₁
  have he : p + 1 = q * (Nat.gcd j (p + 1) * w) := calc
    _ = Nat.gcd j (p + 1) * t := ht
    _ = _ := by rw [hw]; ac_rfl
  have hqdvd : q ∣ p + 1 := ⟨_, he⟩
  have hrdvd : Nat.gcd j (p + 1) ∣ (p + 1) / q := by
    refine (Nat.dvd_div_iff_mul_dvd hqdvd).2 ⟨w, ?_⟩
    exact he.trans (by ac_rfl)
  have hpfib : p ∣ Nat.fib (Nat.gcd j (p + 1)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpj hp
  exact ⟨q, hq, hqdvd, hpfib.trans (Nat.fib_dvd _ _ hrdvd)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373774.main := by
  classical
  intro hRank hDensity hTail
  obtain ⟨d, hDensity, hLimit⟩ := hDensity
  let good (n : ℕ) := (Finset.Icc 1 (10 ^ n)).filter IsA000057
  let sifted (K n : ℕ) := (Finset.Icc 1 (10 ^ n)).filter (fun p =>
    p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∀ q : ℕ, q.Prime → q ≤ K → q ∣ p + 1 → ¬ p ∣ Nat.fib ((p + 1) / q))
  let bad (K n : ℕ) := (Finset.Icc 1 (10 ^ n)).filter (fun p =>
    p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∃ q : ℕ, q.Prime ∧ K < q ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q))
  have good_subset (K n : ℕ) : good n ⊆ sifted K n := by
    intro p hp
    have ⟨hpn, hgood⟩ := Finset.mem_filter.mp hp
    have ⟨hPrime, hFib, hMin⟩ := (hRank p).1 hgood
    refine Finset.mem_filter.mpr ⟨hpn, hPrime, hFib, fun q hq _ hqdvd => ?_⟩
    have hpos : 0 < p + 1 := Nat.succ_pos _
    exact hMin _ (Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hq.pos)
      (Nat.div_lt_self hpos hq.one_lt)
  have sifted_sdiff_subset (K n : ℕ) : sifted K n \ good n ⊆ bad K n := by
    intro p hp
    have ⟨hsifted, hngood⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpn, hPrime, hFib, hSift⟩ := Finset.mem_filter.mp hsifted
    have hnotMin : ¬ ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j := by
      intro hMin
      exact hngood (Finset.mem_filter.mpr ⟨hpn, (hRank p).2 ⟨hPrime, hFib, hMin⟩⟩)
    push Not at hnotMin
    obtain ⟨j, hj, hj', hpj⟩ := hnotMin
    obtain ⟨q, hq, hqdvd, hqFib⟩ := prime_obstruction hj hj' hFib hpj
    have hKq : K < q := lt_of_not_ge (fun hqK => hSift q hq hqK hqdvd hqFib)
    exact Finset.mem_filter.mpr ⟨hpn, hPrime, hFib, q, hq, hKq, hqdvd, hqFib⟩
  have lower (K n : ℕ) :
      ((good n).card : ℝ) / (piPow n : ℝ) ≤ ((sifted K n).card : ℝ) / (piPow n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (good_subset K n))
      (Nat.cast_nonneg _)
  have upper (K n : ℕ) : ((sifted K n).card : ℝ) / (piPow n : ℝ) ≤
      ((good n).card : ℝ) / (piPow n : ℝ) + ((bad K n).card : ℝ) / (piPow n : ℝ) := by
    have hcard : (sifted K n).card ≤ (good n).card + (bad K n).card := calc
      _ ≤ (sifted K n \ good n).card + (good n).card := Finset.card_le_card_sdiff_add_card
      _ ≤ _ := by
        rw [add_comm ((good n).card)]
        exact Nat.add_le_add_right (Finset.card_le_card (sifted_sdiff_subset K n)) _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  change Tendsto (fun n => ((good n).card : ℝ) / (piPow n : ℝ)) atTop
    (nhds ((10 / 19 : ℝ) * artin))
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨K, hKd, hKt⟩ :=
    ((Metric.tendsto_nhds.1 hLimit _ hthird).and (hTail _ hthird)).exists
  filter_upwards [Metric.tendsto_nhds.1 (hDensity K) _ hthird, hKt] with n hnd hnt
  change dist (((sifted K n).card : ℝ) / (piPow n : ℝ)) (d K) < ε / 3 at hnd
  change ((bad K n).card : ℝ) / (piPow n : ℝ) < ε / 3 at hnt
  rw [Real.dist_eq] at hKd hnd ⊢
  obtain ⟨hKd₁, hKd₂⟩ := abs_lt.mp hKd
  obtain ⟨hnd₁, hnd₂⟩ := abs_lt.mp hnd
  have hLower := lower K n
  have hUpper := upper K n
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OMA.R_oeis_a373774_R1
