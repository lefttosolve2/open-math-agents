import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2
-- Credit: @Carson1903

/-!
# Fermat kernel forcing and 2-prime kernel sieving for 128 | a in the thick 223-607 family

We reduce step `H3` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1` (the thick
kernel family `5001 / 5000 < ∏ z ∈ S, (1 + 5 / z)` with `2 ≤ S.card` and `128 ∣ a`).

Unconditionally proved below:
1. Fermat kernel forcing for 19 prime factors across the 12 Fermat numbers `F_7, F_8, F_9, F_10,
   F_11, F_12, F_13, F_15, F_16, F_17, F_18, F_19`: whenever `a % 2^(k+1) = 2^k`, every listed
   prime factor `q ∣ F_k` divides `2^a + 1` and cannot be a simple prime (because `q + 1` is
   divisible either by a prime `r ∈ {3, 5, 7}` whose unique simple parent `{5, 19, 223}` is
   already fixed, or by a forbidden prime `r ∈ {67, 113}` not dividing `n`), forcing `q ∈ S`
   (`q ^ 2 ∣ n`).
2. Thick-kernel cardinality exclusion: for `k ∈ {7, 10, 11, 13, 15}` two distinct forced Fermat
   factors `≥ 100000` force `3 ≤ S.card` (since `(1 + 5 / 100000)^2 < 5001 / 5000`), and for
   `k = 12` three distinct forced factors force `4 ≤ S.card`.
3. Consequently, in the `S.card = 2` branch (`H1`), six 2-adic classes `v_2(a) ∈ {7, 10, 11, 12,
   13, 15}` are eliminated (in particular `256 ∣ a`), at least one kernel prime lies below `50003`,
   and the kernel prime dividing `2^a + 1` with `z % 3 = 2` satisfies `z % 1536 = 1025`.
4. The remaining `3 ≤ S.card` branch (`H2`) inherits all 12 Fermat kernel-forcing implications
   (and `4 ≤ S.card` when `a % 8192 = 4096`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2

namespace Erdos1052C18

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

theorem zmod_ne_one {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h3 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem dvd_two_pow_add_one_of_zmod {q c : ℕ} (h : (2 : ZMod q) ^ c + 1 = 0) :
    q ∣ 2 ^ c + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem fermat_dvd_of_mod {q k a : ℕ} (hq : q ∣ 2 ^ (2 ^ k) + 1)
    (ha : a % (2 ^ (k + 1)) = 2 ^ k) : q ∣ 2 ^ a + 1 := by
  have e : a = 2 ^ k * (2 * (a / 2 ^ (k + 1)) + 1) := by
    have hd := Nat.div_add_mod a (2 ^ (k + 1))
    rw [ha] at hd
    conv_lhs => rw [← hd]
    rw [pow_succ]
    ring
  rw [e]
  exact hq.trans (odd_mult ⟨a / 2 ^ (k + 1), rfl⟩)

-- General order congruence: if 256 | a and z is a prime dividing 2^a + 1, then z % 512 = 1.
theorem mod512 {z a : ℕ} (hzp : z.Prime) (hz : 2 < z) (h256 : 256 ∣ a) (hd : z ∣ 2 ^ a + 1) :
    z % 512 = 1 := by
  have hf : Fact z.Prime := ⟨hzp⟩
  obtain ⟨m, rfl⟩ := h256
  have e1 := neg_one_of_dvd hd
  have hx : ((2 : ZMod z) ^ m) ^ 256 = -1 := by rw [← pow_mul, mul_comm]; exact e1
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (8 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 8)
      (by rw [show (2 : ℕ) ^ 8 = 256 by norm_num, hx]; exact neg_one_ne_one hz)
      (by rw [show (2 : ℕ) ^ (8 + 1) = 256 * 2 by norm_num, pow_mul, hx]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := hzp.two_le
  omega

-- Force a prime divisor q of 2^a + 1 into the kernel N when r | q + 1 already has simple parent p0.
theorem force_kernel_parent {m K K' q r p₀ : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ m + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrlt : r < 2100)
    (hp0 : p₀ ∈ P) (hqp0 : q ≠ p₀) (hrq : r ∣ q + 1) (hrp0 : r ∣ p₀ + 1) :
    q ∈ N := by
  obtain ⟨_, S5, S2, _, _, _, _, _⟩ := facts hP hK E
  by_contra hN
  have hqP := S5 q hq hq2 hN hd
  exact hqp0 (S2 r hr hr2 (big_notMem hNb hrlt) q hqP p₀ hp0 hrq hrp0)

-- Force a prime divisor q of 2^a + 1 into the kernel N when r | q + 1 is a prime not in P.
theorem force_kernel_forbid {m K K' q r : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ m + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrlt : r < 2100)
    (hrP : r ∉ P) (hrq : r ∣ q + 1) :
    q ∈ N := by
  obtain ⟨S1, S5, _, _, _, _, _, _⟩ := facts hP hK E
  by_contra hN
  have hqP := S5 q hq hq2 hN hd
  exact hrP (S1 r hr hr2 (big_notMem hNb hrlt) q hqP hrq)

-- Thick-kernel cardinality exclusion: two distinct kernel primes >= 100000 force S.card >= 3.
theorem card_ge_three_of_two_large {S : Finset ℕ} {q₁ q₂ : ℕ}
    (h1 : q₁ ∈ S) (h2 : q₂ ∈ S) (hne : q₁ ≠ q₂)
    (hl1 : 100000 ≤ q₁) (hl2 : 100000 ≤ q₂)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    3 ≤ S.card := by
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  by_contra hlt
  have hcard : S.card = 2 := by omega
  have heq : ({q₁, q₂} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
  rw [← heq, Finset.prod_pair hne] at hthick
  have hq1 : (100000 : ℚ) ≤ q₁ := by exact_mod_cast hl1
  have hq2 : (100000 : ℚ) ≤ q₂ := by exact_mod_cast hl2
  have hb1 : (1 : ℚ) + 5 / q₁ ≤ 1 + 5 / 100000 := by
    gcongr
  have hb2 : (1 : ℚ) + 5 / q₂ ≤ 1 + 5 / 100000 := by
    gcongr
  have hp1 : (0 : ℚ) ≤ 1 + 5 / q₁ := by positivity
  have hp2 : (0 : ℚ) ≤ 1 + 5 / 100000 := by positivity
  have hprod : ((1 : ℚ) + 5 / q₁) * (1 + 5 / q₂) ≤ (1 + 5 / 100000) * (1 + 5 / 100000) :=
    mul_le_mul hb1 hb2 (by positivity) hp2
  linarith

-- Three distinct kernel primes >= 100000 force S.card >= 4.
theorem card_ge_four_of_three_large {S : Finset ℕ} {q₁ q₂ q₃ : ℕ}
    (h1 : q₁ ∈ S) (h2 : q₂ ∈ S) (h3 : q₃ ∈ S)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hl1 : 100000 ≤ q₁) (hl2 : 100000 ≤ q₂) (hl3 : 100000 ≤ q₃)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    4 ≤ S.card := by
  have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hpair : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hcard3 : 3 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [hpair] at this
  by_contra hlt
  have hcard : S.card = 3 := by omega
  have heq : ({q₁, q₂, q₃} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hpair])
  rw [← heq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at hthick
  have hq1 : (100000 : ℚ) ≤ q₁ := by exact_mod_cast hl1
  have hq2 : (100000 : ℚ) ≤ q₂ := by exact_mod_cast hl2
  have hq3 : (100000 : ℚ) ≤ q₃ := by exact_mod_cast hl3
  have hb1 : (1 : ℚ) + 5 / q₁ ≤ 1 + 5 / 100000 := by gcongr
  have hb2 : (1 : ℚ) + 5 / q₂ ≤ 1 + 5 / 100000 := by gcongr
  have hb3 : (1 : ℚ) + 5 / q₃ ≤ 1 + 5 / 100000 := by gcongr
  have h23p : ((1 : ℚ) + 5 / q₂) * (1 + 5 / q₃) ≤ (1 + 5 / 100000) * (1 + 5 / 100000) :=
    mul_le_mul hb2 hb3 (by positivity) (by positivity)
  have h123 : ((1 : ℚ) + 5 / q₁) * (((1 : ℚ) + 5 / q₂) * (1 + 5 / q₃)) ≤
      (1 + 5 / 100000) * ((1 + 5 / 100000) * (1 + 5 / 100000)) :=
    mul_le_mul hb1 h23p (by positivity) (by positivity)
  linarith

-- If S.card = 2 and 5001/5000 < prod (1 + 5/z), at least one prime in S is < 50003.
theorem exists_small_of_card_two {S : Finset ℕ} (hcard : S.card = 2)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z < 50003 := by
  by_contra hall
  push Not at hall
  obtain ⟨z₁, z₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.prod_pair hne] at hthick
  have h1 : (50003 : ℚ) ≤ z₁ := by exact_mod_cast hall z₁ (by simp)
  have h2 : (50003 : ℚ) ≤ z₂ := by exact_mod_cast hall z₂ (by simp)
  have hb1 : (1 : ℚ) + 5 / z₁ ≤ 1 + 5 / 50003 := by gcongr
  have hb2 : (1 : ℚ) + 5 / z₂ ≤ 1 + 5 / 50003 := by gcongr
  have hprod : ((1 : ℚ) + 5 / z₁) * (1 + 5 / z₂) ≤ (1 + 5 / 50003) * (1 + 5 / 50003) :=
    mul_le_mul hb1 hb2 (by positivity) (by positivity)
  have hnum : ((1 : ℚ) + 5 / 50003) * (1 + 5 / 50003) ≤ 5001 / 5000 := by norm_num
  linarith

theorem prime_52673 : Nat.Prime 52673 := by
  refine lucas_primality 52673 (3 : ZMod 52673) ?_ (fun q hq hd => ?_)
  · rw [show 52673 - 1 = 52672 from by norm_num]
    reduce_mod_char
  · have e : 52673 - 1 = [2 ^ 6, 823 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52673 - 1) / 2 = 26336 from by norm_num]
      have h2 : (3 : ZMod 52673) ^ 26336 = ((52672 : ℕ) : ZMod 52673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52673 - 1) / 823 = 64 from by norm_num]
      have h2 : (3 : ZMod 52673) ^ 64 = ((26011 : ℕ) : ZMod 52673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · rw [show 1896229 - 1 = 1896228 from by norm_num]
    reduce_mod_char
  · have e : 1896229 - 1 = [2 ^ 2, 3 ^ 2, 52673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1896229 - 1) / 2 = 948114 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 948114 = ((1896228 : ℕ) : ZMod 1896229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1896229 - 1) / 3 = 632076 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 632076 = ((1634291 : ℕ) : ZMod 1896229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_52673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1896229 - 1) / 52673 = 36 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 36 = ((137776 : ℕ) : ZMod 1896229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]
    reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2424833 : Nat.Prime 2424833 := by
  refine lucas_primality 2424833 (3 : ZMod 2424833) ?_ (fun q hq hd => ?_)
  · rw [show 2424833 - 1 = 2424832 from by norm_num]
    reduce_mod_char
  · have e : 2424833 - 1 = [2 ^ 16, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 2 = 1212416 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 1212416 = ((2424832 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 37 = 65536 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 65536 = ((2139377 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_45592577 : Nat.Prime 45592577 := by
  refine lucas_primality 45592577 (3 : ZMod 45592577) ?_ (fun q hq hd => ?_)
  · rw [show 45592577 - 1 = 45592576 from by norm_num]
    reduce_mod_char
  · have e : 45592577 - 1 = [2 ^ 12, 11131 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 2 = 22796288 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 22796288 = ((45592576 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 11131 = 4096 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 4096 = ((6181419 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6487031809 : Nat.Prime 6487031809 := by
  refine lucas_primality 6487031809 (7 : ZMod 6487031809) ?_ (fun q hq hd => ?_)
  · rw [show 6487031809 - 1 = 6487031808 from by norm_num]
    reduce_mod_char
  · have e : 6487031809 - 1 = [2 ^ 14, 3 ^ 2, 29 ^ 1, 37 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 2 = 3243515904 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 3243515904 = ((6487031808 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 3 = 2162343936 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 2162343936 = ((370700344 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 29 = 223690752 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 223690752 = ((1706837087 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 37 = 175325184 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 175325184 = ((2803872759 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 41 = 158220288 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 158220288 = ((2843121849 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_319489 : Nat.Prime 319489 := by
  refine lucas_primality 319489 (23 : ZMod 319489) ?_ (fun q hq hd => ?_)
  · rw [show 319489 - 1 = 319488 from by norm_num]
    reduce_mod_char
  · have e : 319489 - 1 = [2 ^ 13, 3 ^ 1, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 2 = 159744 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 159744 = ((319488 : ℕ) : ZMod 319489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 3 = 106496 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 106496 = ((288206 : ℕ) : ZMod 319489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 13 = 24576 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 24576 = ((26620 : ℕ) : ZMod 319489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_974849 : Nat.Prime 974849 := by
  refine lucas_primality 974849 (3 : ZMod 974849) ?_ (fun q hq hd => ?_)
  · rw [show 974849 - 1 = 974848 from by norm_num]
    reduce_mod_char
  · have e : 974849 - 1 = [2 ^ 13, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 2 = 487424 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 487424 = ((974848 : ℕ) : ZMod 974849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 7 = 139264 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 139264 = ((487579 : ℕ) : ZMod 974849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 17 = 57344 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 57344 = ((190050 : ℕ) : ZMod 974849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_114689 : Nat.Prime 114689 := by
  refine lucas_primality 114689 (3 : ZMod 114689) ?_ (fun q hq hd => ?_)
  · rw [show 114689 - 1 = 114688 from by norm_num]
    reduce_mod_char
  · have e : 114689 - 1 = [2 ^ 14, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (114689 - 1) / 2 = 57344 from by norm_num]
      have h2 : (3 : ZMod 114689) ^ 57344 = ((114688 : ℕ) : ZMod 114689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (114689 - 1) / 7 = 16384 from by norm_num]
      have h2 : (3 : ZMod 114689) ^ 16384 = ((72185 : ℕ) : ZMod 114689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_26017793 : Nat.Prime 26017793 := by
  refine lucas_primality 26017793 (3 : ZMod 26017793) ?_ (fun q hq hd => ?_)
  · rw [show 26017793 - 1 = 26017792 from by norm_num]
    reduce_mod_char
  · have e : 26017793 - 1 = [2 ^ 16, 397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26017793 - 1) / 2 = 13008896 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 13008896 = ((26017792 : ℕ) : ZMod 26017793) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26017793 - 1) / 397 = 65536 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 65536 = ((6782830 : ℕ) : ZMod 26017793) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_63766529 : Nat.Prime 63766529 := by
  refine lucas_primality 63766529 (13 : ZMod 63766529) ?_ (fun q hq hd => ?_)
  · rw [show 63766529 - 1 = 63766528 from by norm_num]
    reduce_mod_char
  · have e : 63766529 - 1 = [2 ^ 16, 7 ^ 1, 139 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63766529 - 1) / 2 = 31883264 from by norm_num]
      have h2 : (13 : ZMod 63766529) ^ 31883264 = ((63766528 : ℕ) : ZMod 63766529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63766529 - 1) / 7 = 9109504 from by norm_num]
      have h2 : (13 : ZMod 63766529) ^ 9109504 = ((59264981 : ℕ) : ZMod 63766529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63766529 - 1) / 139 = 458752 from by norm_num]
      have h2 : (13 : ZMod 63766529) ^ 458752 = ((36823255 : ℕ) : ZMod 63766529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_752107 : Nat.Prime 752107 := by
  refine lucas_primality 752107 (2 : ZMod 752107) ?_ (fun q hq hd => ?_)
  · rw [show 752107 - 1 = 752106 from by norm_num]
    reduce_mod_char
  · have e : 752107 - 1 = [2 ^ 1, 3 ^ 1, 103 ^ 1, 1217 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (752107 - 1) / 2 = 376053 from by norm_num]
      have h2 : (2 : ZMod 752107) ^ 376053 = ((752106 : ℕ) : ZMod 752107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (752107 - 1) / 3 = 250702 from by norm_num]
      have h2 : (2 : ZMod 752107) ^ 250702 = ((602144 : ℕ) : ZMod 752107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (752107 - 1) / 103 = 7302 from by norm_num]
      have h2 : (2 : ZMod 752107) ^ 7302 = ((10481 : ℕ) : ZMod 752107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (752107 - 1) / 1217 = 618 from by norm_num]
      have h2 : (2 : ZMod 752107) ^ 618 = ((746396 : ℕ) : ZMod 752107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine lucas_primality 2710954639361 (3 : ZMod 2710954639361) ?_ (fun q hq hd => ?_)
  · rw [show 2710954639361 - 1 = 2710954639360 from by norm_num]
    reduce_mod_char
  · have e : 2710954639361 - 1 = [2 ^ 16, 5 ^ 1, 11 ^ 1, 752107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 2 = 1355477319680 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 1355477319680 = ((2710954639360 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 5 = 542190927872 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 542190927872 = ((578004030706 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 11 = 246450421760 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 246450421760 = ((1306675758872 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_752107).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2710954639361 - 1) / 752107 = 3604480 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 3604480 = ((213065350207 : ℕ) : ZMod 2710954639361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1001017 : Nat.Prime 1001017 := by
  refine lucas_primality 1001017 (7 : ZMod 1001017) ?_ (fun q hq hd => ?_)
  · rw [show 1001017 - 1 = 1001016 from by norm_num]
    reduce_mod_char
  · have e : 1001017 - 1 = [2 ^ 3, 3 ^ 2, 13903 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1001017 - 1) / 2 = 500508 from by norm_num]
      have h2 : (7 : ZMod 1001017) ^ 500508 = ((1001016 : ℕ) : ZMod 1001017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1001017 - 1) / 3 = 333672 from by norm_num]
      have h2 : (7 : ZMod 1001017) ^ 333672 = ((841339 : ℕ) : ZMod 1001017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1001017 - 1) / 13903 = 72 from by norm_num]
      have h2 : (7 : ZMod 1001017) ^ 72 = ((731247 : ℕ) : ZMod 1001017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  refine lucas_primality 1069660739759 (17 : ZMod 1069660739759) ?_ (fun q hq hd => ?_)
  · rw [show 1069660739759 - 1 = 1069660739758 from by norm_num]
    reduce_mod_char
  · have e : 1069660739759 - 1 = [2 ^ 1, 13 ^ 1, 73 ^ 1, 563 ^ 1, 1001017 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 2 = 534830369879 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 534830369879 = ((1069660739758 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 13 = 82281595366 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 82281595366 = ((1144950070 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 73 = 14652886846 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 14652886846 = ((1061627935906 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 563 = 1899930266 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1899930266 = ((368040485674 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1001017).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 1001017 = 1068574 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1068574 = ((50491089679 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  refine lucas_primality 2663848877152141313 (3 : ZMod 2663848877152141313) ?_ (fun q hq hd => ?_)
  · rw [show 2663848877152141313 - 1 = 2663848877152141312 from by norm_num]
    reduce_mod_char
  · have e : 2663848877152141313 - 1 = [2 ^ 17, 19 ^ 1, 1069660739759 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 2 = 1331924438576070656 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 1331924438576070656 = ((2663848877152141312 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 19 = 140202572481691648 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 140202572481691648 = ((1712054958658763820 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1069660739759).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 1069660739759 = 2490368 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 2490368 = ((2177351900160986599 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1214251009 : Nat.Prime 1214251009 := by
  refine lucas_primality 1214251009 (7 : ZMod 1214251009) ?_ (fun q hq hd => ?_)
  · rw [show 1214251009 - 1 = 1214251008 from by norm_num]
    reduce_mod_char
  · have e : 1214251009 - 1 = [2 ^ 21, 3 ^ 1, 193 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 2 = 607125504 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 607125504 = ((1214251008 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 3 = 404750336 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 404750336 = ((1178454085 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 193 = 6291456 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 6291456 = ((566651089 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_55921 : Nat.Prime 55921 := by
  refine lucas_primality 55921 (21 : ZMod 55921) ?_ (fun q hq hd => ?_)
  · rw [show 55921 - 1 = 55920 from by norm_num]
    reduce_mod_char
  · have e : 55921 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 233 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55921 - 1) / 2 = 27960 from by norm_num]
      have h2 : (21 : ZMod 55921) ^ 27960 = ((55920 : ℕ) : ZMod 55921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55921 - 1) / 3 = 18640 from by norm_num]
      have h2 : (21 : ZMod 55921) ^ 18640 = ((16497 : ℕ) : ZMod 55921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55921 - 1) / 5 = 11184 from by norm_num]
      have h2 : (21 : ZMod 55921) ^ 11184 = ((45048 : ℕ) : ZMod 55921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55921 - 1) / 233 = 240 from by norm_num]
      have h2 : (21 : ZMod 55921) ^ 240 = ((9753 : ℕ) : ZMod 55921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1230263 : Nat.Prime 1230263 := by
  refine lucas_primality 1230263 (5 : ZMod 1230263) ?_ (fun q hq hd => ?_)
  · rw [show 1230263 - 1 = 1230262 from by norm_num]
    reduce_mod_char
  · have e : 1230263 - 1 = [2 ^ 1, 11 ^ 1, 55921 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1230263 - 1) / 2 = 615131 from by norm_num]
      have h2 : (5 : ZMod 1230263) ^ 615131 = ((1230262 : ℕ) : ZMod 1230263) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1230263 - 1) / 11 = 111842 from by norm_num]
      have h2 : (5 : ZMod 1230263) ^ 111842 = ((822393 : ℕ) : ZMod 1230263) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55921).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1230263 - 1) / 55921 = 22 from by norm_num]
      have h2 : (5 : ZMod 1230263) ^ 22 = ((566634 : ℕ) : ZMod 1230263) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2327042503868417 : Nat.Prime 2327042503868417 := by
  refine lucas_primality 2327042503868417 (3 : ZMod 2327042503868417) ?_ (fun q hq hd => ?_)
  · rw [show 2327042503868417 - 1 = 2327042503868416 from by norm_num]
    reduce_mod_char
  · have e : 2327042503868417 - 1 = [2 ^ 17, 14431 ^ 1, 1230263 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 2 = 1163521251934208 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 1163521251934208 = ((2327042503868416 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 14431 = 161253031936 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 161253031936 = ((1981247777303027 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1230263).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2327042503868417 - 1) / 1230263 = 1891500032 from by norm_num]
      have h2 : (3 : ZMod 2327042503868417) ^ 1891500032 = ((132441633644978 : ℕ) : ZMod 2327042503868417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_825753601 : Nat.Prime 825753601 := by
  refine lucas_primality 825753601 (23 : ZMod 825753601) ?_ (fun q hq hd => ?_)
  · rw [show 825753601 - 1 = 825753600 from by norm_num]
    reduce_mod_char
  · have e : 825753601 - 1 = [2 ^ 19, 3 ^ 2, 5 ^ 2, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 2 = 412876800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 412876800 = ((825753600 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 3 = 275251200 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 275251200 = ((769286199 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 5 = 165150720 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 165150720 = ((50952529 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 7 = 117964800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 117964800 = ((709772069 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2821517 : Nat.Prime 2821517 := by
  refine lucas_primality 2821517 (2 : ZMod 2821517) ?_ (fun q hq hd => ?_)
  · rw [show 2821517 - 1 = 2821516 from by norm_num]
    reduce_mod_char
  · have e : 2821517 - 1 = [2 ^ 2, 449 ^ 1, 1571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2821517 - 1) / 2 = 1410758 from by norm_num]
      have h2 : (2 : ZMod 2821517) ^ 1410758 = ((2821516 : ℕ) : ZMod 2821517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2821517 - 1) / 449 = 6284 from by norm_num]
      have h2 : (2 : ZMod 2821517) ^ 6284 = ((2204251 : ℕ) : ZMod 2821517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2821517 - 1) / 1571 = 1796 from by norm_num]
      have h2 : (2 : ZMod 2821517) ^ 1796 = ((2248667 : ℕ) : ZMod 2821517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  refine lucas_primality 31065037602817 (5 : ZMod 31065037602817) ?_ (fun q hq hd => ?_)
  · rw [show 31065037602817 - 1 = 31065037602816 from by norm_num]
    reduce_mod_char
  · have e : 31065037602817 - 1 = [2 ^ 19, 3 ^ 1, 7 ^ 1, 2821517 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2 = 15532518801408 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 15532518801408 = ((31065037602816 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 3 = 10355012534272 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 10355012534272 = ((8563864821674 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 7 = 4437862514688 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 4437862514688 = ((8857347445025 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2821517).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2821517 = 11010048 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 11010048 = ((23804604093954 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_13631489 : Nat.Prime 13631489 := by
  refine lucas_primality 13631489 (15 : ZMod 13631489) ?_ (fun q hq hd => ?_)
  · rw [show 13631489 - 1 = 13631488 from by norm_num]
    reduce_mod_char
  · have e : 13631489 - 1 = [2 ^ 20, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13631489 - 1) / 2 = 6815744 from by norm_num]
      have h2 : (15 : ZMod 13631489) ^ 6815744 = ((13631488 : ℕ) : ZMod 13631489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13631489 - 1) / 13 = 1048576 from by norm_num]
      have h2 : (15 : ZMod 13631489) ^ 1048576 = ((5216385 : ℕ) : ZMod 13631489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_70525124609 : Nat.Prime 70525124609 := by
  refine lucas_primality 70525124609 (3 : ZMod 70525124609) ?_ (fun q hq hd => ?_)
  · rw [show 70525124609 - 1 = 70525124608 from by norm_num]
    reduce_mod_char
  · have e : 70525124609 - 1 = [2 ^ 21, 33629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 2 = 35262562304 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 35262562304 = ((70525124608 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 33629 = 2097152 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 2097152 = ((41758406289 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem fermat_dvd_7_59649589127497217 : 59649589127497217 ∣ 2 ^ (2 ^ 7) + 1 := by
  rw [show (2 : ℕ) ^ 7 = 128 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_7_5704689200685129054721 : 5704689200685129054721 ∣ 2 ^ (2 ^ 7) + 1 := by
  rw [show (2 : ℕ) ^ 7 = 128 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_8_1238926361552897 : 1238926361552897 ∣ 2 ^ (2 ^ 8) + 1 := by
  rw [show (2 : ℕ) ^ 8 = 256 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_9_2424833 : 2424833 ∣ 2 ^ (2 ^ 9) + 1 := by
  rw [show (2 : ℕ) ^ 9 = 512 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_10_45592577 : 45592577 ∣ 2 ^ (2 ^ 10) + 1 := by
  rw [show (2 : ℕ) ^ 10 = 1024 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_10_6487031809 : 6487031809 ∣ 2 ^ (2 ^ 10) + 1 := by
  rw [show (2 : ℕ) ^ 10 = 1024 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_11_319489 : 319489 ∣ 2 ^ (2 ^ 11) + 1 := by
  rw [show (2 : ℕ) ^ 11 = 2048 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_11_974849 : 974849 ∣ 2 ^ (2 ^ 11) + 1 := by
  rw [show (2 : ℕ) ^ 11 = 2048 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_12_114689 : 114689 ∣ 2 ^ (2 ^ 12) + 1 := by
  rw [show (2 : ℕ) ^ 12 = 4096 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_12_26017793 : 26017793 ∣ 2 ^ (2 ^ 12) + 1 := by
  rw [show (2 : ℕ) ^ 12 = 4096 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_12_63766529 : 63766529 ∣ 2 ^ (2 ^ 12) + 1 := by
  rw [show (2 : ℕ) ^ 12 = 4096 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_13_2710954639361 : 2710954639361 ∣ 2 ^ (2 ^ 13) + 1 := by
  rw [show (2 : ℕ) ^ 13 = 8192 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_13_2663848877152141313 : 2663848877152141313 ∣ 2 ^ (2 ^ 13) + 1 := by
  rw [show (2 : ℕ) ^ 13 = 8192 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_15_1214251009 : 1214251009 ∣ 2 ^ (2 ^ 15) + 1 := by
  rw [show (2 : ℕ) ^ 15 = 32768 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_15_2327042503868417 : 2327042503868417 ∣ 2 ^ (2 ^ 15) + 1 := by
  rw [show (2 : ℕ) ^ 15 = 32768 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_16_825753601 : 825753601 ∣ 2 ^ (2 ^ 16) + 1 := by
  rw [show (2 : ℕ) ^ 16 = 65536 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_17_31065037602817 : 31065037602817 ∣ 2 ^ (2 ^ 17) + 1 := by
  rw [show (2 : ℕ) ^ 17 = 131072 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_18_13631489 : 13631489 ∣ 2 ^ (2 ^ 18) + 1 := by
  rw [show (2 : ℕ) ^ 18 = 262144 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_dvd_19_70525124609 : 70525124609 ∣ 2 ^ (2 ^ 19) + 1 := by
  rw [show (2 : ℕ) ^ 19 = 524288 from by norm_num]
  apply dvd_two_pow_add_one_of_zmod
  reduce_mod_char

theorem fermat_high_kernel {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    (padicValNat 2 n % 256 = 128 → 3 ≤ S.card ∧ 59649589127497217 ^ 2 ∣ n ∧ 5704689200685129054721 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 2048 = 1024 → 3 ≤ S.card ∧ 45592577 ^ 2 ∣ n ∧ 6487031809 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 4096 = 2048 → 3 ≤ S.card ∧ 319489 ^ 2 ∣ n ∧ 974849 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 8192 = 4096 → 4 ≤ S.card ∧ 114689 ^ 2 ∣ n ∧ 26017793 ^ 2 ∣ n ∧ 63766529 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 16384 = 8192 → 3 ≤ S.card ∧ 2710954639361 ^ 2 ∣ n ∧ 2663848877152141313 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 65536 = 32768 → 3 ≤ S.card ∧ 1214251009 ^ 2 ∣ n ∧ 2327042503868417 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 131072 = 65536 → 825753601 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 262144 = 131072 → 31065037602817 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 524288 = 262144 → 13631489 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 1048576 = 524288 → 70525124609 ^ 2 ∣ n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have h67P : 67 ∉ P := fun hx => by
    rcases hl 67 (by norm_num) ((hmem 67).mp hx).2.2.1 (by norm_num) with e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  have h113P : 113 ∉ P := fun hx => by
    rcases hl 113 (by norm_num) ((hmem 113).mp hx).2.2.1 (by norm_num) with e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  have toSq : ∀ q, q ∈ S → q ^ 2 ∣ n := fun q hq => ((hS q).mp hq).2.2

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hq0 : 59649589127497217 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_59649589127497217 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_7_59649589127497217 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 5704689200685129054721 ∈ S := force_kernel_parent (r := 7) hP hK E hNb prime_5704689200685129054721 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_7_5704689200685129054721 hm) (by norm_num) (by norm_num) (by norm_num)
      m223 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_three_of_two_large hq0 hq1 (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1⟩
  · intro hm
    have hq0 : 1238926361552897 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_1238926361552897 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_8_1238926361552897 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact toSq _ hq0
  · intro hm
    have hq0 : 2424833 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_2424833 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_9_2424833 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact toSq _ hq0
  · intro hm
    have hq0 : 45592577 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_45592577 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_10_45592577 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 6487031809 ∈ S := force_kernel_parent (r := 5) hP hK E hNb prime_6487031809 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_10_6487031809 hm) (by norm_num) (by norm_num) (by norm_num)
      m19 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_three_of_two_large hq0 hq1 (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1⟩
  · intro hm
    have hq0 : 319489 ∈ S := force_kernel_parent (r := 5) hP hK E hNb prime_319489 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_11_319489 hm) (by norm_num) (by norm_num) (by norm_num)
      m19 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 974849 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_974849 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_11_974849 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_three_of_two_large hq0 hq1 (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1⟩
  · intro hm
    have hq0 : 114689 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_114689 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_12_114689 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 26017793 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_26017793 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_12_26017793 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    have hq2 : 63766529 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_63766529 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_12_63766529 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_four_of_three_large hq0 hq1 hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1, toSq _ hq2⟩
  · intro hm
    have hq0 : 2710954639361 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_2710954639361 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_13_2710954639361 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 2663848877152141313 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_2663848877152141313 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_13_2663848877152141313 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_three_of_two_large hq0 hq1 (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1⟩
  · intro hm
    have hq0 : 1214251009 ∈ S := force_kernel_parent (r := 5) hP hK E hNb prime_1214251009 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_15_1214251009 hm) (by norm_num) (by norm_num) (by norm_num)
      m19 (by norm_num) (by norm_num) (by norm_num)
    have hq1 : 2327042503868417 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_2327042503868417 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_15_2327042503868417 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨card_ge_three_of_two_large hq0 hq1 (by norm_num) (by norm_num) (by norm_num) hthick, toSq _ hq0, toSq _ hq1⟩
  · intro hm
    have hq0 : 825753601 ∈ S := force_kernel_forbid (r := 113) hP hK E hNb prime_825753601 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_16_825753601 hm) (by norm_num) (by norm_num) (by norm_num)
      h113P (by norm_num)
    exact toSq _ hq0
  · intro hm
    have hq0 : 31065037602817 ∈ S := force_kernel_forbid (r := 67) hP hK E hNb prime_31065037602817 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_17_31065037602817 hm) (by norm_num) (by norm_num) (by norm_num)
      h67P (by norm_num)
    exact toSq _ hq0
  · intro hm
    have hq0 : 13631489 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_13631489 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_18_13631489 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact toSq _ hq0
  · intro hm
    have hq0 : 70525124609 ∈ S := force_kernel_parent (r := 3) hP hK E hNb prime_70525124609 (by norm_num)
      (fermat_dvd_of_mod fermat_dvd_19_70525124609 hm) (by norm_num) (by norm_num) (by norm_num)
      m5 (by norm_num) (by norm_num) (by norm_num)
    exact toSq _ hq0

theorem dvd_256_of_128 {a : ℕ} (h1 : 128 ∣ a) (h2 : a % 256 ≠ 128) : 256 ∣ a := by
  obtain ⟨t, rfl⟩ := h1
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem mod_1536_of_512_3 {z : ℕ} (h1 : z % 512 = 1) (h2 : z % 3 = 2) : z % 1536 = 1025 := by
  omega

theorem not_le_of_eq_two {c k : ℕ} (hc : c = 2) (hk : 3 ≤ k) (hle : k ≤ c) : False := by
  omega

end Erdos1052C18

-- H1: Two-prime thick kernel (S.card = 2) with 256 | a, six Fermat classes eliminated,
-- one prime below 50003, and a kernel prime z | 2^a + 1 with z % 1536 = 1025.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card = 2 → 256 ∣ padicValNat 2 n →
    padicValNat 2 n % 2048 ≠ 1024 →
    padicValNat 2 n % 4096 ≠ 2048 →
    padicValNat 2 n % 8192 ≠ 4096 →
    padicValNat 2 n % 16384 ≠ 8192 →
    padicValNat 2 n % 65536 ≠ 32768 →
    (∃ z ∈ S, z < 50003) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n) →
    (padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n) →
    (padicValNat 2 n % 131072 = 65536 → 825753601 ^ 2 ∣ n) →
    (padicValNat 2 n % 262144 = 131072 → 31065037602817 ^ 2 ∣ n) →
    (padicValNat 2 n % 524288 = 262144 → 13631489 ^ 2 ∣ n) →
    (padicValNat 2 n % 1048576 = 524288 → 70525124609 ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: Thick kernel with at least three primes (3 <= S.card), 128 | a, and all 12 Fermat
-- kernel-forcing constraints.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → 128 ∣ padicValNat 2 n →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n ∧ 5704689200685129054721 ^ 2 ∣ n) →
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n) →
    (padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n) →
    (padicValNat 2 n % 2048 = 1024 → 45592577 ^ 2 ∣ n ∧ 6487031809 ^ 2 ∣ n) →
    (padicValNat 2 n % 4096 = 2048 → 319489 ^ 2 ∣ n ∧ 974849 ^ 2 ∣ n) →
    (padicValNat 2 n % 8192 = 4096 → 4 ≤ S.card ∧ 114689 ^ 2 ∣ n ∧ 26017793 ^ 2 ∣ n ∧ 63766529 ^ 2 ∣ n) →
    (padicValNat 2 n % 16384 = 8192 → 2710954639361 ^ 2 ∣ n ∧ 2663848877152141313 ^ 2 ∣ n) →
    (padicValNat 2 n % 65536 = 32768 → 1214251009 ^ 2 ∣ n ∧ 2327042503868417 ^ 2 ∣ n) →
    (padicValNat 2 n % 131072 = 65536 → 825753601 ^ 2 ∣ n) →
    (padicValNat 2 n % 262144 = 131072 → 31065037602817 ^ 2 ∣ n) →
    (padicValNat 2 n % 524288 = 262144 → 13631489 ^ 2 ∣ n) →
    (padicValNat 2 n % 1048576 = 524288 → 70525124609 ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h607 h48 hk hcard h128 => ?_⟩
  obtain ⟨hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF15, hF16, hF17, hF18, hF19⟩ :=
    Erdos1052C18.fermat_high_kernel h hS hadm1 hadm2 h5 h19 h223 hl h48 hk
  rcases eq_or_lt_of_le hcard with hc2 | hc3
  · have hc2' : S.card = 2 := hc2.symm
    have hnot7 : padicValNat 2 n % 256 ≠ 128 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (le_refl 3) (hF7 hm).1
    have h256 : 256 ∣ padicValNat 2 n := Erdos1052C18.dvd_256_of_128 h128 hnot7
    have hnot10 : padicValNat 2 n % 2048 ≠ 1024 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (le_refl 3) (hF10 hm).1
    have hnot11 : padicValNat 2 n % 4096 ≠ 2048 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (le_refl 3) (hF11 hm).1
    have hnot12 : padicValNat 2 n % 8192 ≠ 4096 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (by decide) (hF12 hm).1
    have hnot13 : padicValNat 2 n % 16384 ≠ 8192 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (le_refl 3) (hF13 hm).1
    have hnot15 : padicValNat 2 n % 65536 ≠ 32768 := fun hm =>
      Erdos1052C18.not_le_of_eq_two hc2' (le_refl 3) (hF15 hm).1
    have hsmall := Erdos1052C18.exists_small_of_card_two hc2' hk
    have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
      ⟨((hS z).mp hz).1, hadm1 z hz⟩
    obtain ⟨z, hzS, hzd, hz3⟩ := (hres S subset_rfl hNS hadm2).1
    have hz1536 : z % 1536 = 1025 := by
      have hzp := ((hS z).mp hzS).1
      have hz2 : 2 < z := lt_of_lt_of_le (by decide) (hadm1 z hzS).1
      exact Erdos1052C18.mod_1536_of_512_3 (Erdos1052C18.mod512 hzp hz2 h256 hzd) hz3
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h607 h48 hk hc2' h256 hnot10 hnot11 hnot12 hnot13 hnot15 hsmall
      ⟨z, hzS, hzd, hz1536⟩ hF8 hF9 hF16 hF17 hF18 hF19).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h607 h48 hk hc3 h128
      (fun hm => (hF7 hm).2) hF8 hF9
      (fun hm => (hF10 hm).2) (fun hm => (hF11 hm).2) hF12
      (fun hm => (hF13 hm).2) (fun hm => (hF15 hm).2)
      hF16 hF17 hF18 hF19).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2
