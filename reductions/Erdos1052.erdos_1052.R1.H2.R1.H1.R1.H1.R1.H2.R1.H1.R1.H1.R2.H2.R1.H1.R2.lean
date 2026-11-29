import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2

/-!
Separate the bound into four prime-support exclusions, one for each value of k.
The exact balance gives a weight just below `(9/8)^k` and a divisibility budget
of `2*k-1` factors of 3 for the shifted primes. For large p a seed prime above
the cutoff uses one further factor of 3, leaving at most `2*k-2` below it.
The hypotheses depend only on the support and fixed rational windows.

The seed-prime lemmas are from the merged k = 1 proof by @ptc-prover-bot.
-/

-- uses note #272170
-- uses note #273130
-- uses note #277160

open Finset

/-- The prime-support exclusion for k = 1, with cutoff `2^16`. -/
def H1 : Prop :=
  ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ 1 * (∏ r ∈ T, r) ∧
      (∏ r ∈ T.filter (fun r => r ≤ 2 ^ 16), (r + 1)) ∣
        2 ^ e * 3 ^ 0 * (∏ r ∈ T, r)) →
    (9 / 8 : ℚ) ^ 1 * (2 ^ 16 / (2 ^ 16 + 1)) ≤
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) →
    ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) <
      (9 / 8 : ℚ) ^ 1 → False

/-- The prime-support exclusion for k = 2, with cutoff `2^40`. -/
def H2 : Prop :=
  ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ 3 * (∏ r ∈ T, r) ∧
      (∏ r ∈ T.filter (fun r => r ≤ 2 ^ 40), (r + 1)) ∣
        2 ^ e * 3 ^ 2 * (∏ r ∈ T, r)) →
    (9 / 8 : ℚ) ^ 2 * (2 ^ 40 / (2 ^ 40 + 1)) ≤
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) →
    ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) <
      (9 / 8 : ℚ) ^ 2 → False

/-- The prime-support exclusion for k = 3, with cutoff `2^70`. -/
def H3 : Prop :=
  ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ 5 * (∏ r ∈ T, r) ∧
      (∏ r ∈ T.filter (fun r => r ≤ 2 ^ 70), (r + 1)) ∣
        2 ^ e * 3 ^ 4 * (∏ r ∈ T, r)) →
    (9 / 8 : ℚ) ^ 3 * (2 ^ 70 / (2 ^ 70 + 1)) ≤
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) →
    ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) <
      (9 / 8 : ℚ) ^ 3 → False

/-- The prime-support exclusion for k = 4, with cutoff `2^160`. -/
def H4 : Prop :=
  ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ 7 * (∏ r ∈ T, r) ∧
      (∏ r ∈ T.filter (fun r => r ≤ 2 ^ 160), (r + 1)) ∣
        2 ^ e * 3 ^ 6 * (∏ r ∈ T, r)) →
    (9 / 8 : ℚ) ^ 4 * (2 ^ 160 / (2 ^ 160 + 1)) ≤
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) →
    ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) <
      (9 / 8 : ℚ) ^ 4 → False

theorem exists_prime_mod3_two : ∀ n : ℕ, n % 3 = 2 → ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    have hq := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hq3 : n.minFac % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h
      have : 3 ∣ n := h3.trans ⟨m, hm⟩
      omega
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨n.minFac, hq, ⟨m, hm⟩, h2⟩
    · have h1 : n.minFac % 3 = 1 := by omega
      have hm3 : m % 3 = 2 := by
        have : (n.minFac * m) % 3 = 2 := by rw [← hm]; exact hn
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < n := by
        have h2le := hq.two_le
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hm3; simp at hm3
          · exact h
        rw [hm]; nlinarith
      obtain ⟨q, hqp, hqd, hq2⟩ := ih m hmlt hm3
      exact ⟨q, hqp, hqd.trans (Dvd.intro_left _ hm.symm), hq2⟩

theorem two_pow_add_one_mod_nine (p : ℕ) (hp : p % 6 = 5) : (2 ^ p + 1) % 9 = 6 := by
  have h : p = 6 * (p / 6) + 5 := by omega
  rw [h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem prime_factor_order (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2 ^ p + 1) : 2 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ p = -1 := by linear_combination hz
  have hone : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hm1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne h2
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hone
  have hndp : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro h
    have := (orderOf_dvd_iff_pow_eq_one).mp h
    rw [hneg] at this
    exact hm1 this
  have hpow := pow_orderOf_eq_one (2 : ZMod q)
  have hd2p : orderOf (2 : ZMod q) = 2 * p := by
    obtain ⟨y, z, hy, hz', hyz⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hy with h1 | h1
    · subst h1
      rw [one_mul] at hyz
      exact absurd (hyz ▸ hz') hndp
    · subst h1
      rcases (Nat.dvd_prime hp).mp hz' with h2 | h2
      · subst h2
        exfalso
        rw [← hyz] at hpow
        have h3z : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast
          linear_combination hpow
        rw [ZMod.natCast_eq_zero_iff] at h3z
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3z)
      · rw [← hyz, h2]
  have := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [hd2p] at this
  exact this



lemma remove_threes {a n j P Q : ℕ} (hj : j ≤ n)
    (h : 3 ^ j * P ∣ 2 ^ a * 3 ^ n * Q) : P ∣ 2 ^ a * 3 ^ (n - j) * Q := by
  have hExp : j + (n - j) = n := by omega
  have hPow : (3 : ℕ) ^ n = 3 ^ j * 3 ^ (n - j) := by rw [← pow_add, hExp]
  rw [hPow, show 2 ^ a * (3 ^ j * 3 ^ (n - j)) * Q =
    3 ^ j * (2 ^ a * 3 ^ (n - j) * Q) by ring] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h

lemma balance_divisibility {p k cutoff : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp400 : 400 < p) (hp3 : p % 3 = 2) (hk : 1 ≤ k)
    (hCutoff : cutoff ≤ p) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (balance : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ (2 * k - 1) * (∏ r ∈ T, r) ∧
      (∏ r ∈ T.filter (fun r => r ≤ cutoff), (r + 1)) ∣
        2 ^ e * 3 ^ (2 * k - 2) * (∏ r ∈ T, r) := by
  have hpOdd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp6 : p % 6 = 5 := by omega
  have hSeedMod := two_pow_add_one_mod_nine p hp6
  have hSeed3 : 3 ∣ 2 ^ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hSeedDivMod : (2 ^ p + 1) / 3 % 3 = 2 := by omega
  obtain ⟨q, hq, hqDvd, hqMod⟩ := exists_prime_mod3_two _ hSeedDivMod
  have hqSeed : q ∣ 2 ^ p + 1 := hqDvd.trans (Nat.div_dvd_of_dvd hSeed3)
  have hqNeThree : q ≠ 3 := by omega
  have hqOrder := prime_factor_order p q hp hq hqNeThree hqSeed
  have hqLarge := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hqOrder
  have hqCutoff : cutoff < q := by omega
  have hEq : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 3 * k) * 3 ^ (2 * k) * (∏ r ∈ T, r) := by
    simpa only [pow_mul] using balance
  have hqT : q ∈ T := by
    have hqRhs : q ∣ 2 ^ (p - 3 * k) * 3 ^ (2 * k) * (∏ r ∈ T, r) := by
      rw [← hEq]
      exact dvd_mul_of_dvd_left hqSeed _
    rcases hq.dvd_mul.mp hqRhs with hqPowers | hqProd
    · rcases hq.dvd_mul.mp hqPowers with hqTwo | hqThree
      · have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqTwo)
        omega
      · exact (hqNeThree ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
          (hq.dvd_of_dvd_pow hqThree))).elim
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqProd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hT r hr).1).mp hqr]
  refine ⟨p - 3 * k, ?_, ?_⟩
  · apply remove_threes (n := 2 * k) (j := 1) (by omega)
    rw [← hEq, pow_one]
    exact hSeed3.mul_right _
  · have hprefix : T.filter (fun r => r ≤ cutoff) ⊆ T.erase q := by
      intro r hr
      obtain ⟨hrT, hrCutoff⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨by rintro rfl; omega, hrT⟩
    have hprefixDvd : (∏ r ∈ T.filter (fun r => r ≤ cutoff), (r + 1)) ∣
        ∏ r ∈ T.erase q, (r + 1) := prod_dvd_prod_of_subset _ _ _ hprefix
    have hqShift : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    apply remove_threes (n := 2 * k) (j := 2) (by omega)
    rw [← hEq, ← mul_prod_erase T (fun r => r + 1) hqT, pow_two, mul_assoc]
    exact Nat.mul_dvd_mul hSeed3 (Nat.mul_dvd_mul hqShift hprefixDvd)

lemma balance_weight {p k bits : ℕ} {T : Finset ℕ}
    (hbits : bits ≤ p) (hExponent : 3 * k ≤ p) (hT : ∀ r ∈ T, 0 < r)
    (balance : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    (9 / 8 : ℚ) ^ k * (2 ^ bits / (2 ^ bits + 1)) ≤
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) ∧
    ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) < (9 / 8 : ℚ) ^ k := by
  have hProd : (0 : ℚ) < ((∏ r ∈ T, r : ℕ) : ℚ) := by
    exact_mod_cast (Finset.prod_pos hT)
  have hEq : ((2 : ℚ) ^ p + 1) * ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) =
      2 ^ (p - 3 * k) * 9 ^ k * ((∏ r ∈ T, r : ℕ) : ℚ) := by
    exact_mod_cast balance
  have hScale : (2 : ℚ) ^ (p - 3 * k) * 9 ^ k = (9 / 8 : ℚ) ^ k * 2 ^ p := by
    have hexp : p - 3 * k + 3 * k = p := by omega
    have hEight : (8 : ℚ) ^ k = 2 ^ (3 * k) := by rw [pow_mul]; norm_num
    have hPow : (2 : ℚ) ^ p = 2 ^ (p - 3 * k) * 2 ^ (3 * k) := by
      rw [← pow_add, hexp]
    rw [div_pow, hEight, hPow]
    field_simp <;> ring
  rw [hScale] at hEq
  have hTwoPos (i : ℕ) : (0 : ℚ) < 2 ^ i + 1 := by positivity
  have hRatio : ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) =
      ((9 / 8 : ℚ) ^ k * 2 ^ p) / (2 ^ p + 1) := by
    apply (div_eq_div_iff (ne_of_gt hProd) (ne_of_gt (hTwoPos p))).2
    simpa only [mul_comm ((2 : ℚ) ^ p + 1)] using hEq
  rw [hRatio, mul_div_assoc]
  have hMono : (2 : ℚ) ^ bits ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hbits
  have hFrac : (2 : ℚ) ^ bits / (2 ^ bits + 1) ≤ 2 ^ p / (2 ^ p + 1) := by
    apply (div_le_div_iff₀ (hTwoPos bits) (hTwoPos p)).2
    nlinarith only [hMono]
  have hLt : (2 : ℚ) ^ p / (2 ^ p + 1) < 1 := by
    apply (div_lt_iff₀ (hTwoPos p)).2
    linarith
  exact ⟨mul_le_mul_of_nonneg_left hFrac (by positivity),
    mul_lt_of_lt_one_right (by positivity) hLt⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨2 ^ 160, ?_⟩
  intro p hp hp400 hp3 k hk hk4 T hT balance
  by_contra! hpBig
  have transfer (bits : ℕ) (hBits : bits ≤ 160) :
      (∃ e : ℕ, (∏ r ∈ T, (r + 1)) ∣ 2 ^ e * 3 ^ (2 * k - 1) * (∏ r ∈ T, r) ∧
        (∏ r ∈ T.filter (fun r => r ≤ 2 ^ bits), (r + 1)) ∣
          2 ^ e * 3 ^ (2 * k - 2) * (∏ r ∈ T, r)) ∧
      (9 / 8 : ℚ) ^ k * (2 ^ bits / (2 ^ bits + 1)) ≤
        ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) ∧
      ((∏ r ∈ T, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ T, r : ℕ) : ℚ) < (9 / 8 : ℚ) ^ k := by
    have hCutoff : (2 : ℕ) ^ bits ≤ p :=
      (Nat.pow_le_pow_right (by decide) hBits).trans hpBig.le
    have hbp : bits ≤ p := hBits.trans ((by decide : (160 : ℕ) ≤ 2 ^ 160).trans hpBig.le)
    exact ⟨balance_divisibility hp hp400 hp3 hk hCutoff (fun r hr =>
      ⟨(hT r hr).1, (hT r hr).2.1⟩) balance,
      balance_weight hbp (by omega) (fun r hr => (hT r hr).1.pos) balance⟩
  interval_cases k
  · obtain ⟨hdiv, hlow, hhigh⟩ := transfer 16 (by decide)
    exact h1 T hT hdiv hlow hhigh
  · obtain ⟨hdiv, hlow, hhigh⟩ := transfer 40 (by decide)
    exact h2 T hT hdiv hlow hhigh
  · obtain ⟨hdiv, hlow, hhigh⟩ := transfer 70 (by decide)
    exact h3 T hT hdiv hlow hhigh
  · obtain ⟨hdiv, hlow, hhigh⟩ := transfer 160 (by decide)
    exact h4 T hT hdiv hlow hhigh

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2
