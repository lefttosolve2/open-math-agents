import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Mersenne-shift elimination via quadratic reciprocity and non-Mersenne sources

For a fixed odd powerful core `c`, let `U = ∏_{q ∈ c.primeFactors} (1 + q ^ c.factorization q)`.
For any `a` with `5 ≤ a` and `4 ∣ a` and any prime set `S ⊆ [3, u]` satisfying the balance
equation `u * ∏_{p ∈ S} (1 + p) = (2 * b) * ∏_{p ∈ S} p` with `b = 2 ^ a * c`:

1. Every `p ∈ S` with `ordCompl[2] (1 + p) = 1` satisfies `1 + p = 2 ^ k` (`k ≥ 2`), hence
   `p ≡ 3 (mod 4)`. If `p ≠ 3`, then `k ≥ 3`, so `7 ≤ p` and `p ≡ 7 (mod 8)`.
2. Since `a > 0` and `Odd c`, `u = (2 ^ a + 1) * U`. Because `4 ∣ a` (so `a` is even) and
   `p ≡ 3 (mod 4)`, the first supplement to quadratic reciprocity rules out `p ∣ 2 ^ a + 1`.
3. From the balance equation, every Mersenne prime `p ∈ S` divides `U * ∏_{r ∈ S} (1 + r)`.
   The cases `p = 3` (at most `1` prime) and `p ∣ U` (at most `U.primeFactors.card` primes,
   fixed by `c`) are bounded unconditionally.
4. Every remaining Mersenne prime `p ∈ S` satisfies `7 ≤ p`, `p ≡ 7 (mod 8)`, `¬ p ∣ U`, and
   divides `ordCompl[2] (1 + r)` for some non-Mersenne shift `r ∈ S` (with `ordCompl[2] (1 + r) ≠ 1`),
   split by the residue class of `r` modulo `4` (`r ≡ 1 (mod 4)` in `H1`, `r ≡ 3 (mod 4)` in `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

/-- Bound the number of Mersenne primes `p ≥ 7` in `S` not dividing the fixed odd-core
unitary divisor sum `U = ∏_{q ∣ c} (1 + q^{v_q(c)})` that divide the odd part of `1 + r`
for some non-Mersenne shift `r ∈ S` with `r ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      (S.filter (fun p =>
        ordCompl[2] (1 + p) = 1 ∧ 7 ≤ p ∧ p % 8 = 7 ∧ ¬ p ∣ U ∧
        ∃ r ∈ S, ordCompl[2] (1 + r) ≠ 1 ∧ r % 4 = 1 ∧ p ∣ ordCompl[2] (1 + r))).card ≤ M

/-- Bound the number of Mersenne primes `p ≥ 7` in `S` not dividing the fixed odd-core
unitary divisor sum `U = ∏_{q ∣ c} (1 + q^{v_q(c)})` that divide the odd part of `1 + r`
for some non-Mersenne shift `r ∈ S` with `r ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      (S.filter (fun p =>
        ordCompl[2] (1 + p) = 1 ∧ 7 ≤ p ∧ p % 8 = 7 ∧ ¬ p ∣ U ∧
        ∃ r ∈ S, ordCompl[2] (1 + r) ≠ 1 ∧ r % 4 = 3 ∧ p ∣ ordCompl[2] (1 + r))).card ≤ M

/-- A number `p ≥ 3` whose shift `1 + p` has trivial odd part satisfies `1 + p = 2 ^ k`
with `k ≥ 2`. -/
theorem mersenne_of_ordCompl_two_eq_one {p : ℕ} (hp3 : 3 ≤ p)
    (hord : ordCompl[2] (1 + p) = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ 1 + p = 2 ^ k := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  rw [hord, mul_one] at h
  refine ⟨(1 + p).factorization 2, ?_, h.symm⟩
  by_contra! hlt
  have hle : 2 ^ (1 + p).factorization 2 ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-- Every shift `p ≥ 3` with `ordCompl[2] (1 + p) = 1` and `p ≠ 3` satisfies `7 ≤ p`
and `p ≡ 7 (mod 8)`. -/
theorem ge_seven_and_mod_eight_of_ne_three {p : ℕ} (hp3 : 3 ≤ p) (hne3 : p ≠ 3)
    (hord : ordCompl[2] (1 + p) = 1) :
    7 ≤ p ∧ p % 8 = 7 := by
  obtain ⟨k, hk, hpow⟩ := mersenne_of_ordCompl_two_eq_one hp3 hord
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    have hk2 : k = 2 := by omega
    subst hk2
    omega
  have hge8 : 8 ≤ 1 + p := by
    rw [hpow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  have hdvd8 : 8 ∣ 1 + p := by
    rw [hpow]
    exact Nat.pow_dvd_pow 2 hk3
  exact ⟨by omega, by omega⟩

/-- By the first supplement to quadratic reciprocity, no prime `p ≡ 3 (mod 4)` divides
`2 ^ a + 1` when `a` is even. -/
theorem not_dvd_two_pow_add_one_of_even_of_mod_four_eq_three {a p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (ha : Even a) :
    ¬ p ∣ 2 ^ a + 1 := by
  rcases ha with ⟨m, rfl⟩
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((2 ^ (m + m) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hsq : ((2 : ZMod p) ^ m) ^ 2 = -1 := by
    push_cast at hz
    rw [pow_add, ← sq] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hne3 : p % 4 ≠ 3 :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(2 : ZMod p) ^ m, by rw [← sq]; exact hsq.symm⟩
  exact hne3 hp4

/-- Factor out the `2`-part of the unitary divisor sum of `2 ^ a * c` for odd `c` and `a > 0`. -/
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (q : ℕ) : (2 ^ a * c).factorization q =
      (if 2 = q then a else 0) + c.factorization q := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have he : 2 ≠ q := fun e => h2 (e ▸ hq)
  rw [hfac, if_neg he, zero_add]

/-- Any odd prime dividing `1 + r` divides the odd part `ordCompl[2] (1 + r)`, which is
therefore greater than `1`. -/
theorem dvd_ordCompl_two_of_dvd_one_add {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdvd : p ∣ 1 + r) :
    p ∣ ordCompl[2] (1 + r) ∧ ordCompl[2] (1 + r) ≠ 1 := by
  have hcop2 : p.Coprime 2 := by
    rw [hp.coprime_iff_not_dvd]
    intro h2
    have hle := Nat.le_of_dvd (by decide) h2
    omega
  have hcop : p.Coprime (2 ^ (1 + r).factorization 2) := hcop2.pow_right _
  have hprod : p ∣ 2 ^ (1 + r).factorization 2 * ordCompl[2] (1 + r) := by
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  have hord : p ∣ ordCompl[2] (1 + r) := hcop.dvd_of_dvd_mul_left hprod
  refine ⟨hord, ?_⟩
  intro h1
  rw [h1] at hord
  have hle := Nat.le_of_dvd (by decide) hord
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨M₁, hM₁⟩ := h1 c hc hpow
  obtain ⟨M₂, hM₂⟩ := h2 c hc hpow
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hUpos : 0 < U := Finset.prod_pos (fun q _ => by omega)
  refine ⟨1 + U.primeFactors.card + M₁ + M₂, ?_⟩
  intro a S
  dsimp only
  intro ha hS hIcc hprimes hbal h4
  let P := S.filter (fun p => ordCompl[2] (1 + p) = 1)
  let P1 := S.filter (fun p =>
    ordCompl[2] (1 + p) = 1 ∧ 7 ≤ p ∧ p % 8 = 7 ∧ ¬ p ∣ U ∧
    ∃ r ∈ S, ordCompl[2] (1 + r) ≠ 1 ∧ r % 4 = 1 ∧ p ∣ ordCompl[2] (1 + r))
  let P2 := S.filter (fun p =>
    ordCompl[2] (1 + p) = 1 ∧ 7 ≤ p ∧ p % 8 = 7 ∧ ¬ p ∣ U ∧
    ∃ r ∈ S, ordCompl[2] (1 + r) ≠ 1 ∧ r % 4 = 3 ∧ p ∣ ordCompl[2] (1 + r))
  have hP1 : P1.card ≤ M₁ := hM₁ a S ha hS hIcc hprimes hbal h4
  have hP2 : P2.card ≤ M₂ := hM₂ a S ha hS hIcc hprimes hbal h4
  have ha_even : Even a := by
    rcases h4 with ⟨t, rfl⟩
    exact ⟨2 * t, by ring⟩
  have hu_eq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * U := sigma_power_two_times (by omega) hc
  have hsub : P ⊆ ({3} : Finset ℕ) ∪ U.primeFactors ∪ P1 ∪ P2 := by
    intro p hp
    obtain ⟨hpS, hord⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := (hprimes p hpS).1
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hIcc hpS)).1
    by_cases hp_eq3 : p = 3
    · subst hp_eq3
      simp
    by_cases hpU : p ∣ U
    · have hmemU : p ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpU, hUpos.ne'⟩
      simp [hmemU]
    obtain ⟨hp7, hp8⟩ := ge_seven_and_mod_eight_of_ne_three hp3 hp_eq3 hord
    have hp4 : p % 4 = 3 := by omega
    have hndvd_seed : ¬ p ∣ 2 ^ a + 1 :=
      not_dvd_two_pow_add_one_of_even_of_mod_four_eq_three hp_prime hp4 ha_even
    have hdvd_rhs : p ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
    have hdvd_lhs : p ∣ (2 ^ a + 1) * U * ∏ q ∈ S, (1 + q) := by
      rw [← hu_eq, hbal]
      exact hdvd_rhs
    have hdvd_prod : p ∣ ∏ q ∈ S, (1 + q) := by
      rcases hp_prime.dvd_mul.mp hdvd_lhs with h12 | hprod
      · rcases hp_prime.dvd_mul.mp h12 with hseed | hU
        · exact absurd hseed hndvd_seed
        · exact absurd hU hpU
      · exact hprod
    obtain ⟨r, hrS, hpr⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd_prod
    obtain ⟨hp_ord, hord_r⟩ := dvd_ordCompl_two_of_dvd_one_add hp_prime hp3 hpr
    have hr_prime : r.Prime := (hprimes r hrS).1
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hIcc hrS)).1
    have hr_odd : r % 2 = 1 := by
      rcases hr_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hr4 with hr4_1 | hr4_3
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hpS, hord, hp7, hp8, hpU, r, hrS, hord_r, hr4_1, hp_ord⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hpS, hord, hp7, hp8, hpU, r, hrS, hord_r, hr4_3, hp_ord⟩
  calc
    P.card ≤ (({3} : Finset ℕ) ∪ U.primeFactors ∪ P1 ∪ P2).card := Finset.card_le_card hsub
    _ ≤ (({3} : Finset ℕ) ∪ U.primeFactors ∪ P1).card + P2.card := Finset.card_union_le _ _
    _ ≤ (({3} : Finset ℕ) ∪ U.primeFactors).card + P1.card + P2.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ({3} : Finset ℕ).card + U.primeFactors.card + P1.card + P2.card :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 1 + U.primeFactors.card + M₁ + M₂ := by
      rw [Finset.card_singleton]
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1
