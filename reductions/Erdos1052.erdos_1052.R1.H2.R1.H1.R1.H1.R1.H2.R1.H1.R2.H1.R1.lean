import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
# Prime witnesses for the unbounded odd exponent

Let `a = v₂(n)` on the odd `3¹¹` branch. The parent bounds the number of
prime factors of `a` congruent to 0 or 2 modulo 3, counted with multiplicity,
by six. We exploit that budget asymmetrically. For a prime `q ≡ 2 mod 3`
we only need to find one bounded prime congruent to 2 modulo 3 in
`(2^q+1)/3`. For `q ≡ 1 mod 3` we use the least prime of each successive
quotient `(2^(q^(j+1))+1)/(2^(q^j)+1)`.

Only the prime 3 may have a square dividing `2^a+1`. The geometric quotient
has residue `q` modulo 3, and so every prime in either chosen layer has order
`q^(j+1)` for `-2`. This bounds each prime power of `a` and gives an explicit
factorial multiple of `a`. The converse shows the two conditions are necessary.

Credit: @hkvst. We use @studer's geometric quotient and multiplicity budget
from the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

private theorem repeated_seed_prime {n : ℕ} (hperf : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : 0 < padicValNat 2 n) :
    ∀ p : ℕ, p.Prime → p * p ∣ 2 ^ padicValNat 2 n + 1 → p = 3 := by
  let a := padicValNat 2 n
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (hfac.symm ▸ ha.ne'), hperf.2.ne'⟩
  have hseed : 2 ^ a + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hperf]
    simpa only [hfac, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem)
  have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_one
  intro p hp hsq
  have hpseed : p ∣ 2 ^ a + 1 := (dvd_mul_right _ _).trans hsq
  have hp2 : p ≠ 2 := fun e => hodd.not_two_dvd_nat (e ▸ hpseed)
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hpn : p ^ 2 ∣ n := (hcop.pow_left 2).dvd_of_dvd_mul_left
    (by simpa [pow_two] using hsq.trans hseed)
  exact (hrep p).mp ⟨hp, hp2, hpn⟩

private theorem adjacent {x q j : ℕ} (hq : Odd q) :
    x ^ (q ^ j) + 1 ∣ x ^ (q ^ (j + 1)) + 1 := by
  simpa only [pow_succ q j, pow_mul, one_pow] using
    hq.nat_add_dvd_pow_add_pow (x ^ (q ^ j)) 1

private theorem upper_dvd_seed {x q j m : ℕ} (hm : Odd m) (hd : q ^ (j + 1) ∣ m) :
    x ^ (q ^ (j + 1)) + 1 ∣ x ^ m + 1 := by
  obtain ⟨u, rfl⟩ := hd
  have hu : Odd u := hm.of_dvd_nat (dvd_mul_left _ _)
  simpa only [pow_mul, one_pow] using hu.nat_add_dvd_pow_add_pow (x ^ (q ^ (j + 1))) 1

/-- Each prime of the quotient witnesses the full prime power in its multiplicative group. -/
private theorem layer_order {x m q j p : ℕ} (hm : Odd m) (hsq : ∀ r : ℕ, r.Prime → r * r ∣ x ^ m + 1 → r = 3)
    (hq : q.Prime) (hd : q ^ (j + 1) ∣ m) (hp : p.Prime) (hp3 : p ≠ 3) (hpL : p ∣ ((x ^ (q ^ (j + 1)) + 1) / (x ^ (q ^ j) + 1))) :
    q ^ (j + 1) ∣ p - 1 := by
  have hqodd : Odd q := hm.of_dvd_nat ((dvd_pow_self q (Nat.succ_ne_zero j)).trans hd)
  have hprod : ((x ^ (q ^ (j + 1)) + 1) / (x ^ (q ^ j) + 1)) * (x ^ (q ^ j) + 1) = x ^ (q ^ (j + 1)) + 1 :=
    Nat.div_mul_cancel (adjacent hqodd)
  have hlower : ¬ p ∣ x ^ (q ^ j) + 1 := by
    intro hlow
    apply hp3
    apply hsq p hp
    exact (hprod ▸ Nat.mul_dvd_mul hpL hlow).trans (upper_dvd_seed hm hd)
  have hupper : p ∣ x ^ (q ^ (j + 1)) + 1 := hprod ▸ hpL.mul_right _
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hcast (k : ℕ) (hk : Odd k) : (-(x : ZMod p)) ^ k = 1 ↔ p ∣ x ^ k + 1 := by
    rw [hk.neg_pow, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have hpw := (hcast _ hqodd.pow).mpr hupper
  have hord := orderOf_eq_prime_pow (fun h => hlower ((hcast _ hqodd.pow).mp h)) hpw
  have hnon : -(x : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_pos hq.pos _).ne'] at hpw
    exact zero_ne_one hpw
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hnon

private theorem layer_ne_one {x q : ℕ} (hx : 1 < x) (hq : q.Prime) (ho : Odd q) (j : ℕ) :
    ((x ^ (q ^ (j + 1)) + 1) / (x ^ (q ^ j) + 1)) ≠ 1 := by
  intro h
  have he := Nat.div_mul_cancel (adjacent (x := x) (j := j) ho)
  change ((x ^ (q ^ (j + 1)) + 1) / (x ^ (q ^ j) + 1)) * _ = _ at he
  rw [h, one_mul] at he
  have hlt : q ^ j < q ^ (j + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self j)
  have := Nat.pow_lt_pow_right hx hlt
  omega

private theorem pow_two_mod_three {k : ℕ} (hk : Odd k) : 2 ^ k % 3 = 2 := by
  obtain ⟨u, hu⟩ := hk
  have h4 := (show 4 ≡ 1 [MOD 3] by decide).pow u
  change 4 ^ u % 3 = 1 ^ u % 3 at h4
  simp only [one_pow] at h4
  rw [hu, pow_succ, pow_mul, Nat.mul_mod]
  change (4 ^ u % 3 * (2 % 3)) % 3 = 2
  rw [h4]
  decide

private theorem quotient_residue {q : ℕ} (hq : Odd q) (j : ℕ) :
    ((2 ^ (q ^ (j + 1)) + 1) / (2 ^ (q ^ j) + 1)) % 3 = q % 3 := by
  obtain ⟨c, hc, hmod⟩ := E1052Multiplicity.odd_quotient (2 ^ (q ^ j)) q
    (pow_two_mod_three hq.pow) (Nat.odd_iff.mp hq)
  rw [pow_succ q j, pow_mul, hc, Nat.mul_div_cancel_left _ (by positivity)]
  exact hmod

private theorem power_le_factor {a q j p : ℕ} (ha : Odd a)
    (hsq : ∀ r : ℕ, r.Prime → r * r ∣ 2 ^ a + 1 → r = 3) (hq : q.Prime)
    (hd : q ^ (j + 1) ∣ a) (hp : p.Prime) (hp3 : p ≠ 3)
    (hdp : p ∣ (2 ^ (q ^ (j + 1)) + 1) / (2 ^ (q ^ j) + 1)) : q ^ (j + 1) ≤ p := by
  have h := layer_order ha hsq hq hd hp hp3 hdp
  exact (Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) h).trans (Nat.sub_le _ _)

private theorem exponent_le_six {a q k : ℕ} (ha : a ≠ 0) (hq : q.Prime) (hd : q ^ k ∣ a)
    (hres : q % 3 = 0 ∨ q % 3 = 2)
    (hbudget : (a.primeFactorsList.filter (fun p => p%3=0)).length +
      (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 6) : k ≤ 6 := by
  have hk := (hq.pow_dvd_iff_le_factorization ha).mp hd
  rw [← Nat.primeFactorsList_count_eq] at hk
  rcases hres with h | h
  · have hc := List.count_le_length (a := q) (l := a.primeFactorsList.filter (fun p => p%3=0))
    rw [List.count_filter (by simpa using h)] at hc
    omega
  · have hc := List.count_le_length (a := q) (l := a.primeFactorsList.filter (fun p => p%3=2))
    rw [List.count_filter (by simpa using h)] at hc
    omega

/-- A bounded residue-two prime witness in the first layer for each `q ≡ 2`. -/
def H1 : Prop :=
  ∃ F : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      a % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < a →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), a % (2*d) ≠ d) →
    a % 2 = 1 →
    (a.primeFactorsList.filter (fun p => p%3=0)).length +
      (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 6 →
    (¬ ∀ p ∈ a.primeFactors, p ≤ 1000 ∧ p%3 ≠ 1) →
    ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ a →
      ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ (2 ^ q + 1) / 3 ∧ p ≤ F

/-- Least prime divisors of the higher-order quotients for `q ≡ 1`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      a % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < a →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), a % (2*d) ≠ d) →
    a % 2 = 1 →
    (a.primeFactorsList.filter (fun p => p%3=0)).length +
      (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 6 →
    (¬ ∀ p ∈ a.primeFactors, p ≤ 1000 ∧ p%3 ≠ 1) →
    ∀ q j : ℕ, q.Prime → q % 3 = 1 → q ^ (j + 1) ∣ a →
      ((2 ^ (q ^ (j + 1)) + 1) / (2 ^ (q ^ j) + 1)).minFac ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨F, first⟩ ⟨D, higher⟩
  let C := max ((max F 3) ^ 6) D
  refine ⟨C.factorial, fun n hperf hrep he s₁ s₂ s₃ h5 hlarge s₄ hodd hbudget hres => ?_⟩
  let a := padicValNat 2 n
  have ha : Odd a := Nat.odd_iff.mpr hodd
  have ha0 : 0 < a := by dsimp [a]; omega
  have hs := repeated_seed_prime hperf hrep ha0
  have hF := first n hperf hrep he s₁ s₂ s₃ h5 hlarge s₄ hodd hbudget hres
  have hD := higher n hperf hrep he s₁ s₂ s₃ h5 hlarge s₄ hodd hbudget hres
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hd
  cases k with
  | zero => simp
  | succ j =>
    have hqa := (dvd_pow_self q (Nat.succ_ne_zero j)).trans hd
    have ho := ha.of_dvd_nat hqa
    apply Nat.dvd_factorial (pow_pos hq.pos _)
    by_cases h1 : q % 3 = 1
    · let L := (2 ^ (q ^ (j + 1)) + 1) / (2 ^ (q ^ j) + 1)
      have hl : L % 3 = 1 := (quotient_residue ho j).trans h1
      have hp : L.minFac.Prime := Nat.minFac_prime (layer_ne_one (by decide) hq ho j)
      have hnot : L.minFac ≠ 3 := by
        intro e
        have hz := Nat.mod_eq_zero_of_dvd (e ▸ Nat.minFac_dvd L)
        omega
      exact (power_le_factor ha hs hq hd hp hnot (Nat.minFac_dvd L)).trans
        ((hD q j hq h1 hd).trans (le_max_right _ _))
    · have hmod := Nat.mod_lt q (by decide : 0 < 3)
      have h02 : q % 3 = 0 ∨ q % 3 = 2 := by omega
      have hk := exponent_le_six ha0.ne' hq hd h02 hbudget
      have hqbound : q ≤ max F 3 := by
        rcases h02 with hz | ht
        · have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
          rcases (Nat.dvd_prime hq).mp h3q with h | h
          · omega
          · exact h ▸ le_max_right F 3
        · obtain ⟨p, hp, hr, hpd, hb⟩ := hF q hq ht hqa
          have hpow := power_le_factor (j := 0) ha hs hq (by simpa using hqa) hp
            (by intro e; rw [e] at hr; omega) (by simpa using hpd)
          exact (by simpa using hpow : q ≤ p).trans (hb.trans (le_max_left _ _))
      exact (Nat.pow_le_pow_left hqbound _).trans
        ((Nat.pow_le_pow_right (by have := le_max_right F 3; omega) hk).trans (le_max_left _ _))

/-- Any parent bound gives both witnesses with the common upper bound `2^A+1`. -/
theorem witnesses_of_bound (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := h
  constructor
  · refine ⟨2 ^ A + 1, fun n hp hr he s₁ s₂ s₃ h5 hl s₄ ho hb hres q hq hmod hd => ?_⟩
    have hbound := hA n hp hr he s₁ s₂ s₃ h5 hl s₄ ho hb hres
    have hodd := (Nat.odd_iff.mpr ho).of_dvd_nat hd
    have hcong : ((2 ^ q + 1) / 3) % 3 = 2 := by simpa [hmod] using quotient_residue hodd 0
    obtain ⟨p, hp', hpd, hpr⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ hcong
    have hpos : 0 < (2 ^ q + 1) / 3 :=
      calc
        0 < 2 := by decide
        _ = ((2 ^ q + 1) / 3) % 3 := hcong.symm
        _ ≤ _ := Nat.mod_le _ 3
    have hle := Nat.le_of_dvd hpos hpd
    have hqle := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n) hd
    exact ⟨p, hp', hpr, hpd, hle.trans ((Nat.div_le_self _ _).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (hqle.trans hbound)) 1))⟩
  · refine ⟨2 ^ A + 1, fun n hp hr he s₁ s₂ s₃ h5 hl s₄ ho hb hres q j hq _ hd => ?_⟩
    have hbound := hA n hp hr he s₁ s₂ s₃ h5 hl s₄ ho hb hres
    have hodd := (Nat.odd_iff.mpr ho).of_dvd_nat ((dvd_pow_self q (Nat.succ_ne_zero j)).trans hd)
    have hpos : 0 < (2 ^ (q ^ (j + 1)) + 1) / (2 ^ (q ^ j) + 1) :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) (adjacent hodd)) (by positivity)
    have hqle := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n) hd
    exact (Nat.minFac_le hpos).trans ((Nat.div_le_self _ _).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (hqle.trans hbound)) 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1
