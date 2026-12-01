import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2

/-!
Reduction of the a % 16 = 8 branch of the three-adic exponent-eleven problem in Erdos 1052.

Proved here without any hypothesis: at least two of the primes 19, 23, 31 divide n.

Method. The nine forced primes F9 = {7, 11, 17, 43, 67, 83, 257, 331, 661} are stripped from the
balance identity, leaving
  (2^a + 1) * 2^18 * prod_Q (q + 1) = 2^(a+1) * (3^6 * 257) * prod_Q q
over the remaining simple primes Q (which contain 5), with kernel primes 3 and 257 and a
three-adic leaf budget of 6.  For each pair of absent primes among 19, 23, 31 an explicit
table of Graham path weights (checked by kernel evaluation) bounds the leaf product by less
than 3^6 * 257 / 2^17, contradicting the master inequality.

Remaining hypotheses (each keeps every premise of the target and adds divisibility data):
  H1: 19 and 23 both divide n.
  H2: 19 and 31 divide n, 23 does not.
  H3: 23 and 31 divide n, 19 does not.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound
  two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2 (std_dec small_leaves_excl)

-- H1: 19 and 23 both divide n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    1000 ^ 6 < padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      (q + 1).factorization 3 ≤ 5 →
    19 ∣ n → 23 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 19 and 31 divide n, 23 does not.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    1000 ^ 6 < padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      (q + 1).factorization 3 ≤ 5 →
    19 ∣ n → ¬ 23 ∣ n → 31 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 23 and 31 divide n, 19 does not.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    1000 ^ 6 < padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      (q + 1).factorization 3 ≤ 5 →
    ¬ 19 ∣ n → 23 ∣ n → 31 ∣ n →
    padicValNat 2 n ≤ A

theorem kernel_primes : ∀ c : ℕ, c.Prime → c ∣ 187353 → c ∈ ({3, 257} : Finset ℕ) := by
  intro c hc hd
  have e : (187353 : ℕ) = 3 ^ 6 * 257 := by norm_num
  rw [e] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · have h3 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)
    simp [h3]
  · have h257 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h
    simp [h257]

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha
  subst hb
  rfl

theorem dec_intro {p : Prop} [Decidable p] (h : p) : decide p = true := by
  simp [h]

theorem strip_nine {a : ℕ} {P : Finset ℕ}
    (hF : ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 262144 * ∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, (p + 1) =
      2 ^ (a + 1) * 187353 * ∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at E
  have hnum : (∏ p ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), (p + 1)) =
      24626369560117248 := by decide +kernel
  have hden : (∏ p ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p) =
      17600441976049009 := by decide +kernel
  rw [hnum, hden] at E
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 16641663035719491 by norm_num)
  calc 16641663035719491 * ((2 ^ a + 1) * 262144 *
          ∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, (p + 1))
      = (2 ^ a + 1) * (1 + 3 ^ 11) *
          ((∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, (p + 1)) * 24626369560117248) := by
        ring
    _ = 2 ^ (a + 1) * 3 ^ 11 *
          ((∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, p) * 17600441976049009) := E
    _ = 16641663035719491 * (2 ^ (a + 1) * 187353 *
          ∏ p ∈ P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, p) := by
        ring

theorem strip_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 187353 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 6 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 187353 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 187353 3 = 6 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

theorem setup {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (hF10 : ∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n)
    (hsat : ∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 17 ∧ q ≠ 43 ∧ q ∣ n) ∧
      (∀ q ∈ Q, ¬ 257 ∣ q + 1) ∧
      (2 ^ padicValNat 2 n + 1) * 262144 * ∏ p ∈ Q, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 187353 * ∏ p ∈ Q, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hPe : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    tauto
  have hmemP : ∀ {r : ℕ}, r ∣ n → r.Prime → r ≠ 2 → r ≠ 3 → r ∈ P := fun hd hp h2 h3 =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩⟩,
      fun h => h3 (Finset.mem_singleton.mp h)⟩
  have hF : ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ⊆ P := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hmemP (hF10 _ (by decide)) (by norm_num) (by decide) (by decide)
  refine ⟨P \ {7, 11, 17, 43, 67, 83, 257, 331, 661}, ?_, ?_, strip_nine hF E⟩
  · intro q hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    have hne : ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), q ≠ r :=
      fun r hr h => hqF (by rw [h]; exact hr)
    have hqe := Finset.mem_filter.mp hqP
    exact ⟨(hP q hqP).1, (hP q hqP).2, fun h => hqe.2 (Finset.mem_singleton.mpr h),
      hne 7 (by decide), hne 11 (by decide), hne 17 (by decide), hne 43 (by decide),
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hqe.1)⟩
  · intro q hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    by_cases h5 : q = 5
    · subst h5
      decide
    · refine hsat q ?_ 257 (by decide)
      rw [hPe]
      refine Finset.mem_sdiff.mpr ⟨hqP, fun hm => ?_⟩
      rw [Finset.mem_insert] at hm
      rcases hm with h | h
      · exact h5 h
      · exact hqF h

theorem small_product_A :
    ∀ S ∈ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ).powerset,
      (∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1)) ≤ 6 →
      (∏ q ∈ S, (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 10065531 / 10000000
        else if q = 383 then 192 / 191
        else 1)) * (201 / 200 : ℚ) ^ (6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1))
        ≤ 13373067 / 10000000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem obstruct_A {a : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 17 ∧ q ≠ 43 ∧ q ≠ 19 ∧ q ≠ 23)
    (hsat : ∀ q ∈ Q, ¬ 257 ∣ q + 1)
    (E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 187353 * ∏ p ∈ Q, p) : False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else
    if p = 5 then 12558141 / 10000000 else
    if p = 29 then 10465117 / 10000000 else
    if p = 31 then 10534981 / 10000000 else
    if p = 47 then 2057143 / 2000000 else
    if p = 53 then 2057143 / 2000000 else
    if p = 61 then 5102881 / 5000000 else
    if p = 71 then 5106383 / 5000000 else
    if p = 127 then 631579 / 625000 else
    if p = 191 then 10065531 / 10000000 else
    ((p : ℚ) + 1) / (p - 1)
  have path_bounds : ∀ {p : ℕ}, p.Prime → p ≠ 3 → p ≠ 7 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / (p - 1) := by
    intro p hp h3 h7
    have lower := one_add_le_B hp.two_le
    by_cases small : p < 192
    · exact (by decide +kernel : ∀ x : Fin 192, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 →
        1 + 1 / (x.val : ℚ) ≤ w x.val ∧ w x.val ≤ ((x.val : ℚ) + 1) / (x.val - 1)) ⟨p, small⟩ hp h3 h7
    have eq : w p = ((p : ℚ) + 1) / (p - 1) := by
      simp [w, show ∀ t < 192, p ≠ t from fun t ht => by omega, *]
    rw [eq]
    exact ⟨lower, le_rfl⟩
  have bk := kernel_primes
  obtain ⟨f1, -, -, -, -, f6, -, -⟩ := facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk E
  have nodiv : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3, 257} : Finset ℕ) → (∀ q ∈ Q, q ≠ c) →
      ∀ p ∈ Q, ¬ c ∣ p + 1 := fun c hc h2 hN hne p hp hd => hne c (f1 c hc h2 hN p hp hd) rfl
  have n7 := nodiv 7 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.1)
  have n11 := nodiv 11 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.1)
  have n17 := nodiv 17 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.1)
  have n43 := nodiv 43 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.1)
  have nt1 := nodiv 19 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.1)
  have nt2 := nodiv 23 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.2)
  have path_step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3, 257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hpQ c hcQ hd hmin changed
    obtain ⟨hp, _, h3p, h7p, _, _, _, ht1p, ht2p⟩ := hQ p hpQ
    obtain ⟨_, _, h3c, h7c, _, _, _, ht1c, ht2c⟩ := hQ c hcQ
    have upper := (path_bounds hp h3p h7p).2
    have d7 := n7 p hpQ
    have d11 := n11 p hpQ
    have d17 := n17 p hpQ
    have d43 := n43 p hpQ
    have dt1 := nt1 p hpQ
    have dt2 := nt2 p hpQ
    have m5 : 5 < c → ¬ 5 ∣ p + 1 := fun hlt h5 => by
      have := hmin 5 (by norm_num) (by decide) (by decide) h5
      omega
    have m13 : 13 < c → ¬ 13 ∣ p + 1 := fun hlt h13 => by
      have := hmin 13 (by norm_num) (by decide) (by decide) h13
      omega
    by_cases hc5 : c = 5
    · subst c
      by_cases large : 49 ≤ p
      · calc (1+1/(5:ℚ))*w p ≤ (1+1/(5:ℚ))*(((49:ℚ)+1)/(49-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 5 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 10 := by omega
        have e : p = 5*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 10,
          (decide (Nat.Prime (5*j.val-1)) && (decide (5*j.val-1 ≠ 19) && (decide (5*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 5*j.val-1+1) && (decide (¬ 11 ∣ 5*j.val-1+1) && (decide (¬ 17 ∣ 5*j.val-1+1) && (decide (¬ 43 ∣ 5*j.val-1+1) && (decide (¬ 19 ∣ 5*j.val-1+1) && (decide (¬ 23 ∣ 5*j.val-1+1) && (decide (¬ 5 * 5 ∣ 5*j.val-1+1))))))))))) = true →
          (1+1/(5:ℚ))*w (5*j.val-1) ≤ w 5) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (dec_intro (f6 5 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))
    by_cases hc29 : c = 29
    · subst c
      by_cases large : 231 ≤ p
      · calc (1+1/(29:ℚ))*w p ≤ (1+1/(29:ℚ))*(((231:ℚ)+1)/(231-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 29 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 29*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (29*j.val-1)) && (decide (29*j.val-1 ≠ 19) && (decide (29*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 29*j.val-1+1) && (decide (¬ 11 ∣ 29*j.val-1+1) && (decide (¬ 17 ∣ 29*j.val-1+1) && (decide (¬ 43 ∣ 29*j.val-1+1) && (decide (¬ 19 ∣ 29*j.val-1+1) && (decide (¬ 23 ∣ 29*j.val-1+1) && (decide (¬ 5 ∣ 29*j.val-1+1) && (decide (¬ 13 ∣ 29*j.val-1+1) && (decide (¬ 29 * 29 ∣ 29*j.val-1+1))))))))))))) = true →
          (1+1/(29:ℚ))*w (29*j.val-1) ≤ w 29) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 29 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc31 : c = 31
    · subst c
      by_cases large : 123 ≤ p
      · calc (1+1/(31:ℚ))*w p ≤ (1+1/(31:ℚ))*(((123:ℚ)+1)/(123-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 31 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 31*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 4,
          (decide (Nat.Prime (31*j.val-1)) && (decide (31*j.val-1 ≠ 19) && (decide (31*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 31*j.val-1+1) && (decide (¬ 11 ∣ 31*j.val-1+1) && (decide (¬ 17 ∣ 31*j.val-1+1) && (decide (¬ 43 ∣ 31*j.val-1+1) && (decide (¬ 19 ∣ 31*j.val-1+1) && (decide (¬ 23 ∣ 31*j.val-1+1) && (decide (¬ 5 ∣ 31*j.val-1+1) && (decide (¬ 13 ∣ 31*j.val-1+1) && (decide (¬ 31 * 31 ∣ 31*j.val-1+1))))))))))))) = true →
          (1+1/(31:ℚ))*w (31*j.val-1) ≤ w 31) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 31 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc47 : c = 47
    · subst c
      by_cases large : 375 ≤ p
      · calc (1+1/(47:ℚ))*w p ≤ (1+1/(47:ℚ))*(((375:ℚ)+1)/(375-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 47 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 47*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (47*j.val-1)) && (decide (47*j.val-1 ≠ 19) && (decide (47*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 47*j.val-1+1) && (decide (¬ 11 ∣ 47*j.val-1+1) && (decide (¬ 17 ∣ 47*j.val-1+1) && (decide (¬ 43 ∣ 47*j.val-1+1) && (decide (¬ 19 ∣ 47*j.val-1+1) && (decide (¬ 23 ∣ 47*j.val-1+1) && (decide (¬ 5 ∣ 47*j.val-1+1) && (decide (¬ 13 ∣ 47*j.val-1+1) && (decide (¬ 47 * 47 ∣ 47*j.val-1+1))))))))))))) = true →
          (1+1/(47:ℚ))*w (47*j.val-1) ≤ w 47) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 47 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc53 : c = 53
    · subst c
      by_cases large : 317 ≤ p
      · calc (1+1/(53:ℚ))*w p ≤ (1+1/(53:ℚ))*(((317:ℚ)+1)/(317-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 53 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 53*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (53*j.val-1)) && (decide (53*j.val-1 ≠ 19) && (decide (53*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 53*j.val-1+1) && (decide (¬ 11 ∣ 53*j.val-1+1) && (decide (¬ 17 ∣ 53*j.val-1+1) && (decide (¬ 43 ∣ 53*j.val-1+1) && (decide (¬ 19 ∣ 53*j.val-1+1) && (decide (¬ 23 ∣ 53*j.val-1+1) && (decide (¬ 5 ∣ 53*j.val-1+1) && (decide (¬ 13 ∣ 53*j.val-1+1) && (decide (¬ 53 * 53 ∣ 53*j.val-1+1))))))))))))) = true →
          (1+1/(53:ℚ))*w (53*j.val-1) ≤ w 53) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 53 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc61 : c = 61
    · subst c
      by_cases large : 609 ≤ p
      · calc (1+1/(61:ℚ))*w p ≤ (1+1/(61:ℚ))*(((609:ℚ)+1)/(609-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 61 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 10 := by omega
        have e : p = 61*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 10,
          (decide (Nat.Prime (61*j.val-1)) && (decide (61*j.val-1 ≠ 19) && (decide (61*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 61*j.val-1+1) && (decide (¬ 11 ∣ 61*j.val-1+1) && (decide (¬ 17 ∣ 61*j.val-1+1) && (decide (¬ 43 ∣ 61*j.val-1+1) && (decide (¬ 19 ∣ 61*j.val-1+1) && (decide (¬ 23 ∣ 61*j.val-1+1) && (decide (¬ 5 ∣ 61*j.val-1+1) && (decide (¬ 13 ∣ 61*j.val-1+1) && (decide (¬ 61 * 61 ∣ 61*j.val-1+1))))))))))))) = true →
          (1+1/(61:ℚ))*w (61*j.val-1) ≤ w 61) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 61 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc71 : c = 71
    · subst c
      by_cases large : 425 ≤ p
      · calc (1+1/(71:ℚ))*w p ≤ (1+1/(71:ℚ))*(((425:ℚ)+1)/(425-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 71 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 71*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (71*j.val-1)) && (decide (71*j.val-1 ≠ 19) && (decide (71*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 71*j.val-1+1) && (decide (¬ 11 ∣ 71*j.val-1+1) && (decide (¬ 17 ∣ 71*j.val-1+1) && (decide (¬ 43 ∣ 71*j.val-1+1) && (decide (¬ 19 ∣ 71*j.val-1+1) && (decide (¬ 23 ∣ 71*j.val-1+1) && (decide (¬ 5 ∣ 71*j.val-1+1) && (decide (¬ 13 ∣ 71*j.val-1+1) && (decide (¬ 71 * 71 ∣ 71*j.val-1+1))))))))))))) = true →
          (1+1/(71:ℚ))*w (71*j.val-1) ≤ w 71) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 71 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc127 : c = 127
    · subst c
      by_cases large : 1015 ≤ p
      · calc (1+1/(127:ℚ))*w p ≤ (1+1/(127:ℚ))*(((1015:ℚ)+1)/(1015-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 127 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 127*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (127*j.val-1)) && (decide (127*j.val-1 ≠ 19) && (decide (127*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 127*j.val-1+1) && (decide (¬ 11 ∣ 127*j.val-1+1) && (decide (¬ 17 ∣ 127*j.val-1+1) && (decide (¬ 43 ∣ 127*j.val-1+1) && (decide (¬ 19 ∣ 127*j.val-1+1) && (decide (¬ 23 ∣ 127*j.val-1+1) && (decide (¬ 5 ∣ 127*j.val-1+1) && (decide (¬ 13 ∣ 127*j.val-1+1) && (decide (¬ 127 * 127 ∣ 127*j.val-1+1))))))))))))) = true →
          (1+1/(127:ℚ))*w (127*j.val-1) ≤ w 127) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 127 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc191 : c = 191
    · subst c
      by_cases large : 1527 ≤ p
      · calc (1+1/(191:ℚ))*w p ≤ (1+1/(191:ℚ))*(((1527:ℚ)+1)/(1527-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 191 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 191*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (191*j.val-1)) && (decide (191*j.val-1 ≠ 19) && (decide (191*j.val-1 ≠ 23) && (decide (¬ 7 ∣ 191*j.val-1+1) && (decide (¬ 11 ∣ 191*j.val-1+1) && (decide (¬ 17 ∣ 191*j.val-1+1) && (decide (¬ 43 ∣ 191*j.val-1+1) && (decide (¬ 19 ∣ 191*j.val-1+1) && (decide (¬ 23 ∣ 191*j.val-1+1) && (decide (¬ 5 ∣ 191*j.val-1+1) && (decide (¬ 13 ∣ 191*j.val-1+1) && (decide (¬ 191 * 191 ∣ 191*j.val-1+1))))))))))))) = true →
          (1+1/(191:ℚ))*w (191*j.val-1) ≤ w 191) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 191 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    exact False.elim (changed (by simp [w, h3c, h7c, hc5, hc29, hc31, hc47, hc53, hc61, hc71, hc127, hc191]))
  have hb : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    obtain ⟨hp', _, h3, h7, _, _, _, _, ht2⟩ := hQ p hp
    exact path_bounds hp' h3 h7
  obtain ⟨L, hL, leaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    bk (by decide) E w hb path_step
  have leaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    have hm := leaf q hq c hc h2 hd
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rfl
    · exact False.elim (hsat q (hL hq) hd)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := by
    intro q hq
    obtain ⟨hql, hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((leaf3 q hql c hcp hc2 hc) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [w])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := strip_budget (fun q h => ⟨(hQ q h).1, (hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q + 1).factorization 3 ≤ 6 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB : ∏ q ∈ T, w q ≤ 13373067 / 10000000 := by
    let S := T.filter (· ≤ 400)
    let R := T \ S
    have hST : S ⊆ T := filter_subset _ _
    have hsmall : S ⊆ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqT, hq400⟩ := mem_filter.mp hq
      obtain ⟨hqp, hq2, _, _, hq11, hq17, _, hqt1, hqt2⟩ := hQ q (sub hqT)
      have h9 := small_leaves_excl hq400 hqp hq2 hq17 (mem_filter.mp hqT).2
        (fun r hr => or_iff_not_imp_left.mpr (fun hr2 =>
          leaf3 q (mem_filter.mp hqT).1 r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)))
      simp only [mem_insert, mem_singleton] at h9 ⊢
      omega
    have hrest : ∀ {q}, q ∈ R → q ∈ T ∧ 400 < q := by
      intro q h
      obtain ⟨ht, hn⟩ := mem_sdiff.mp h
      exact ⟨ht, lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨ht, hle⟩)⟩
    have hcost_eq : ∀ q ∈ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ),
        (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) = (q + 1).factorization 3 := by
      decide +kernel
    have hsumeq : ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) =
        ∑ q ∈ S, (q + 1).factorization 3 :=
      sum_congr rfl fun i hi => hcost_eq i (hsmall hi)
    have hrc : R.card ≤ ∑ q ∈ R, (q + 1).factorization 3 := by
      simpa using sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q + 1).factorization 3)
        (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega)
          (mem_filter.mp (hrest h).1).2)
    have sumsplit := sum_sdiff (f := fun q => (q + 1).factorization 3) hST
    change (∑ q ∈ R, _) + _ = _ at sumsplit
    have hsumcost : R.card + ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) ≤ 6 := by
      omega
    have hnonneg : ∀ q ∈ T, 0 ≤ w q := fun q hq =>
      (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub hq)).1
    have hlhs : ∏ q ∈ R, w q ≤ (201 / 200 : ℚ) ^ R.card := by
      have hle : ∀ q ∈ R, w q ≤ (201 / 200 : ℚ) := fun q hq => by
        have h400 := (hrest hq).2
        have lo : (401 : ℚ) ≤ q := by exact_mod_cast (by omega : 401 ≤ q)
        exact (hb q (sub (hrest hq).1)).2.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
      simpa only [prod_const] using prod_le_prod (fun q hq => hnonneg _ (hrest hq).1) hle
    have hw_cap : ∀ q ∈ S, w q = (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 10065531 / 10000000
        else if q = 383 then 192 / 191
        else 1) := by
      intro q hq
      have hmem := hsmall hq
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [w]
    have hrhs : ∏ q ∈ S, w q = ∏ q ∈ S, (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 10065531 / 10000000
        else if q = 383 then 192 / 191
        else 1) := prod_congr rfl hw_cap
    have hlarge := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 201 / 200)
      (show R.card ≤ 6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) by omega)
    rw [← prod_sdiff (f := w) hST, mul_comm, hrhs]
    exact (mul_le_mul_of_nonneg_left (hlhs.trans hlarge)
      (prod_nonneg fun q hq => by
        rw [← hw_cap q hq]
        exact hnonneg _ (hST hq))).trans
      (small_product_A S (mem_powerset.mpr hsmall) (by omega))
  have eq : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at hmain
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub h)).1)
  have powlb : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1 + 1 / (2 : ℚ) ^ a) * (262144 / 187353) * ((∏ q ∈ T, w q) * (∏ q ∈ M, w q)) ≤
        (4097 / 4096) * (262144 / 187353) * ((13373067 / 10000000) *
          ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047))) := by gcongr
    _ < 2 := by norm_num [w]
  exact (not_lt_of_ge hmain) upper

theorem small_product_B :
    ∀ S ∈ ({5, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ).powerset,
      (∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1)) ≤ 6 →
      (∏ q ∈ S, (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 23 then 2637363 / 2500000
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1)) * (201 / 200 : ℚ) ^ (6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1))
        ≤ 1406309 / 1000000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem obstruct_B {a : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 17 ∧ q ≠ 43 ∧ q ≠ 19 ∧ q ≠ 31)
    (hsat : ∀ q ∈ Q, ¬ 257 ∣ q + 1)
    (E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 187353 * ∏ p ∈ Q, p) : False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else if p = 31 then 1 else
    if p = 5 then 12558141 / 10000000 else
    if p = 23 then 2637363 / 2500000 else
    if p = 29 then 10465117 / 10000000 else
    if p = 47 then 2057143 / 2000000 else
    if p = 53 then 2057143 / 2000000 else
    if p = 71 then 5106383 / 5000000 else
    if p = 127 then 631579 / 625000 else
    if p = 137 then 10109891 / 10000000 else
    ((p : ℚ) + 1) / (p - 1)
  have path_bounds : ∀ {p : ℕ}, p.Prime → p ≠ 3 → p ≠ 7 → p ≠ 31 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / (p - 1) := by
    intro p hp h3 h7 h31
    have lower := one_add_le_B hp.two_le
    by_cases small : p < 138
    · exact (by decide +kernel : ∀ x : Fin 138, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 → x.val ≠ 31 →
        1 + 1 / (x.val : ℚ) ≤ w x.val ∧ w x.val ≤ ((x.val : ℚ) + 1) / (x.val - 1)) ⟨p, small⟩ hp h3 h7 h31
    have eq : w p = ((p : ℚ) + 1) / (p - 1) := by
      simp [w, show ∀ t < 138, p ≠ t from fun t ht => by omega, *]
    rw [eq]
    exact ⟨lower, le_rfl⟩
  have bk := kernel_primes
  obtain ⟨f1, -, -, -, -, f6, -, -⟩ := facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk E
  have nodiv : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3, 257} : Finset ℕ) → (∀ q ∈ Q, q ≠ c) →
      ∀ p ∈ Q, ¬ c ∣ p + 1 := fun c hc h2 hN hne p hp hd => hne c (f1 c hc h2 hN p hp hd) rfl
  have n7 := nodiv 7 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.1)
  have n11 := nodiv 11 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.1)
  have n17 := nodiv 17 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.1)
  have n43 := nodiv 43 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.1)
  have nt1 := nodiv 19 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.1)
  have nt2 := nodiv 31 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.2)
  have path_step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3, 257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hpQ c hcQ hd hmin changed
    obtain ⟨hp, _, h3p, h7p, _, _, _, ht1p, ht2p⟩ := hQ p hpQ
    obtain ⟨_, _, h3c, h7c, _, _, _, ht1c, ht2c⟩ := hQ c hcQ
    have upper := (path_bounds hp h3p h7p ht2p).2
    have d7 := n7 p hpQ
    have d11 := n11 p hpQ
    have d17 := n17 p hpQ
    have d43 := n43 p hpQ
    have dt1 := nt1 p hpQ
    have dt2 := nt2 p hpQ
    have m5 : 5 < c → ¬ 5 ∣ p + 1 := fun hlt h5 => by
      have := hmin 5 (by norm_num) (by decide) (by decide) h5
      omega
    have m13 : 13 < c → ¬ 13 ∣ p + 1 := fun hlt h13 => by
      have := hmin 13 (by norm_num) (by decide) (by decide) h13
      omega
    by_cases hc5 : c = 5
    · subst c
      by_cases large : 49 ≤ p
      · calc (1+1/(5:ℚ))*w p ≤ (1+1/(5:ℚ))*(((49:ℚ)+1)/(49-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 5 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 10 := by omega
        have e : p = 5*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 10,
          (decide (Nat.Prime (5*j.val-1)) && (decide (5*j.val-1 ≠ 19) && (decide (5*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 5*j.val-1+1) && (decide (¬ 11 ∣ 5*j.val-1+1) && (decide (¬ 17 ∣ 5*j.val-1+1) && (decide (¬ 43 ∣ 5*j.val-1+1) && (decide (¬ 19 ∣ 5*j.val-1+1) && (decide (¬ 31 ∣ 5*j.val-1+1) && (decide (¬ 5 * 5 ∣ 5*j.val-1+1))))))))))) = true →
          (1+1/(5:ℚ))*w (5*j.val-1) ≤ w 5) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (dec_intro (f6 5 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))
    by_cases hc23 : c = 23
    · subst c
      by_cases large : 183 ≤ p
      · calc (1+1/(23:ℚ))*w p ≤ (1+1/(23:ℚ))*(((183:ℚ)+1)/(183-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 23 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 23*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (23*j.val-1)) && (decide (23*j.val-1 ≠ 19) && (decide (23*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 23*j.val-1+1) && (decide (¬ 11 ∣ 23*j.val-1+1) && (decide (¬ 17 ∣ 23*j.val-1+1) && (decide (¬ 43 ∣ 23*j.val-1+1) && (decide (¬ 19 ∣ 23*j.val-1+1) && (decide (¬ 31 ∣ 23*j.val-1+1) && (decide (¬ 5 ∣ 23*j.val-1+1) && (decide (¬ 13 ∣ 23*j.val-1+1) && (decide (¬ 23 * 23 ∣ 23*j.val-1+1))))))))))))) = true →
          (1+1/(23:ℚ))*w (23*j.val-1) ≤ w 23) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 23 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc29 : c = 29
    · subst c
      by_cases large : 231 ≤ p
      · calc (1+1/(29:ℚ))*w p ≤ (1+1/(29:ℚ))*(((231:ℚ)+1)/(231-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 29 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 29*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (29*j.val-1)) && (decide (29*j.val-1 ≠ 19) && (decide (29*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 29*j.val-1+1) && (decide (¬ 11 ∣ 29*j.val-1+1) && (decide (¬ 17 ∣ 29*j.val-1+1) && (decide (¬ 43 ∣ 29*j.val-1+1) && (decide (¬ 19 ∣ 29*j.val-1+1) && (decide (¬ 31 ∣ 29*j.val-1+1) && (decide (¬ 5 ∣ 29*j.val-1+1) && (decide (¬ 13 ∣ 29*j.val-1+1) && (decide (¬ 29 * 29 ∣ 29*j.val-1+1))))))))))))) = true →
          (1+1/(29:ℚ))*w (29*j.val-1) ≤ w 29) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 29 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc47 : c = 47
    · subst c
      by_cases large : 375 ≤ p
      · calc (1+1/(47:ℚ))*w p ≤ (1+1/(47:ℚ))*(((375:ℚ)+1)/(375-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 47 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 47*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (47*j.val-1)) && (decide (47*j.val-1 ≠ 19) && (decide (47*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 47*j.val-1+1) && (decide (¬ 11 ∣ 47*j.val-1+1) && (decide (¬ 17 ∣ 47*j.val-1+1) && (decide (¬ 43 ∣ 47*j.val-1+1) && (decide (¬ 19 ∣ 47*j.val-1+1) && (decide (¬ 31 ∣ 47*j.val-1+1) && (decide (¬ 5 ∣ 47*j.val-1+1) && (decide (¬ 13 ∣ 47*j.val-1+1) && (decide (¬ 47 * 47 ∣ 47*j.val-1+1))))))))))))) = true →
          (1+1/(47:ℚ))*w (47*j.val-1) ≤ w 47) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 47 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc53 : c = 53
    · subst c
      by_cases large : 317 ≤ p
      · calc (1+1/(53:ℚ))*w p ≤ (1+1/(53:ℚ))*(((317:ℚ)+1)/(317-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 53 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 53*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (53*j.val-1)) && (decide (53*j.val-1 ≠ 19) && (decide (53*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 53*j.val-1+1) && (decide (¬ 11 ∣ 53*j.val-1+1) && (decide (¬ 17 ∣ 53*j.val-1+1) && (decide (¬ 43 ∣ 53*j.val-1+1) && (decide (¬ 19 ∣ 53*j.val-1+1) && (decide (¬ 31 ∣ 53*j.val-1+1) && (decide (¬ 5 ∣ 53*j.val-1+1) && (decide (¬ 13 ∣ 53*j.val-1+1) && (decide (¬ 53 * 53 ∣ 53*j.val-1+1))))))))))))) = true →
          (1+1/(53:ℚ))*w (53*j.val-1) ≤ w 53) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 53 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc71 : c = 71
    · subst c
      by_cases large : 425 ≤ p
      · calc (1+1/(71:ℚ))*w p ≤ (1+1/(71:ℚ))*(((425:ℚ)+1)/(425-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 71 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 71*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (71*j.val-1)) && (decide (71*j.val-1 ≠ 19) && (decide (71*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 71*j.val-1+1) && (decide (¬ 11 ∣ 71*j.val-1+1) && (decide (¬ 17 ∣ 71*j.val-1+1) && (decide (¬ 43 ∣ 71*j.val-1+1) && (decide (¬ 19 ∣ 71*j.val-1+1) && (decide (¬ 31 ∣ 71*j.val-1+1) && (decide (¬ 5 ∣ 71*j.val-1+1) && (decide (¬ 13 ∣ 71*j.val-1+1) && (decide (¬ 71 * 71 ∣ 71*j.val-1+1))))))))))))) = true →
          (1+1/(71:ℚ))*w (71*j.val-1) ≤ w 71) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 71 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc127 : c = 127
    · subst c
      by_cases large : 1015 ≤ p
      · calc (1+1/(127:ℚ))*w p ≤ (1+1/(127:ℚ))*(((1015:ℚ)+1)/(1015-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 127 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 127*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (127*j.val-1)) && (decide (127*j.val-1 ≠ 19) && (decide (127*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 127*j.val-1+1) && (decide (¬ 11 ∣ 127*j.val-1+1) && (decide (¬ 17 ∣ 127*j.val-1+1) && (decide (¬ 43 ∣ 127*j.val-1+1) && (decide (¬ 19 ∣ 127*j.val-1+1) && (decide (¬ 31 ∣ 127*j.val-1+1) && (decide (¬ 5 ∣ 127*j.val-1+1) && (decide (¬ 13 ∣ 127*j.val-1+1) && (decide (¬ 127 * 127 ∣ 127*j.val-1+1))))))))))))) = true →
          (1+1/(127:ℚ))*w (127*j.val-1) ≤ w 127) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 127 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc137 : c = 137
    · subst c
      by_cases large : 821 ≤ p
      · calc (1+1/(137:ℚ))*w p ≤ (1+1/(137:ℚ))*(((821:ℚ)+1)/(821-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 137 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 137*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (137*j.val-1)) && (decide (137*j.val-1 ≠ 19) && (decide (137*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 137*j.val-1+1) && (decide (¬ 11 ∣ 137*j.val-1+1) && (decide (¬ 17 ∣ 137*j.val-1+1) && (decide (¬ 43 ∣ 137*j.val-1+1) && (decide (¬ 19 ∣ 137*j.val-1+1) && (decide (¬ 31 ∣ 137*j.val-1+1) && (decide (¬ 5 ∣ 137*j.val-1+1) && (decide (¬ 13 ∣ 137*j.val-1+1) && (decide (¬ 137 * 137 ∣ 137*j.val-1+1))))))))))))) = true →
          (1+1/(137:ℚ))*w (137*j.val-1) ≤ w 137) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 137 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    exact False.elim (changed (by simp [w, h3c, h7c, ht2c, hc5, hc23, hc29, hc47, hc53, hc71, hc127, hc137]))
  have hb : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    obtain ⟨hp', _, h3, h7, _, _, _, _, ht2⟩ := hQ p hp
    exact path_bounds hp' h3 h7 ht2
  obtain ⟨L, hL, leaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    bk (by decide) E w hb path_step
  have leaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    have hm := leaf q hq c hc h2 hd
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rfl
    · exact False.elim (hsat q (hL hq) hd)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := by
    intro q hq
    obtain ⟨hql, hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((leaf3 q hql c hcp hc2 hc) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [w])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := strip_budget (fun q h => ⟨(hQ q h).1, (hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q + 1).factorization 3 ≤ 6 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB : ∏ q ∈ T, w q ≤ 1406309 / 1000000 := by
    let S := T.filter (· ≤ 400)
    let R := T \ S
    have hST : S ⊆ T := filter_subset _ _
    have hsmall : S ⊆ ({5, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqT, hq400⟩ := mem_filter.mp hq
      obtain ⟨hqp, hq2, _, _, hq11, hq17, _, hqt1, hqt2⟩ := hQ q (sub hqT)
      have h9 := small_leaves_excl hq400 hqp hq2 hq17 (mem_filter.mp hqT).2
        (fun r hr => or_iff_not_imp_left.mpr (fun hr2 =>
          leaf3 q (mem_filter.mp hqT).1 r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)))
      simp only [mem_insert, mem_singleton] at h9 ⊢
      omega
    have hrest : ∀ {q}, q ∈ R → q ∈ T ∧ 400 < q := by
      intro q h
      obtain ⟨ht, hn⟩ := mem_sdiff.mp h
      exact ⟨ht, lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨ht, hle⟩)⟩
    have hcost_eq : ∀ q ∈ ({5, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ),
        (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) = (q + 1).factorization 3 := by
      decide +kernel
    have hsumeq : ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) =
        ∑ q ∈ S, (q + 1).factorization 3 :=
      sum_congr rfl fun i hi => hcost_eq i (hsmall hi)
    have hrc : R.card ≤ ∑ q ∈ R, (q + 1).factorization 3 := by
      simpa using sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q + 1).factorization 3)
        (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega)
          (mem_filter.mp (hrest h).1).2)
    have sumsplit := sum_sdiff (f := fun q => (q + 1).factorization 3) hST
    change (∑ q ∈ R, _) + _ = _ at sumsplit
    have hsumcost : R.card + ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) ≤ 6 := by
      omega
    have hnonneg : ∀ q ∈ T, 0 ≤ w q := fun q hq =>
      (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub hq)).1
    have hlhs : ∏ q ∈ R, w q ≤ (201 / 200 : ℚ) ^ R.card := by
      have hle : ∀ q ∈ R, w q ≤ (201 / 200 : ℚ) := fun q hq => by
        have h400 := (hrest hq).2
        have lo : (401 : ℚ) ≤ q := by exact_mod_cast (by omega : 401 ≤ q)
        exact (hb q (sub (hrest hq).1)).2.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
      simpa only [prod_const] using prod_le_prod (fun q hq => hnonneg _ (hrest hq).1) hle
    have hw_cap : ∀ q ∈ S, w q = (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 23 then 2637363 / 2500000
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1) := by
      intro q hq
      have hmem := hsmall hq
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [w]
    have hrhs : ∏ q ∈ S, w q = ∏ q ∈ S, (if q = 5 then (12558141 / 10000000 : ℚ)
        else if q = 23 then 2637363 / 2500000
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1) := prod_congr rfl hw_cap
    have hlarge := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 201 / 200)
      (show R.card ≤ 6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) by omega)
    rw [← prod_sdiff (f := w) hST, mul_comm, hrhs]
    exact (mul_le_mul_of_nonneg_left (hlhs.trans hlarge)
      (prod_nonneg fun q hq => by
        rw [← hw_cap q hq]
        exact hnonneg _ (hST hq))).trans
      (small_product_B S (mem_powerset.mpr hsmall) (by omega))
  have eq : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at hmain
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub h)).1)
  have powlb : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1 + 1 / (2 : ℚ) ^ a) * (262144 / 187353) * ((∏ q ∈ T, w q) * (∏ q ∈ M, w q)) ≤
        (4097 / 4096) * (262144 / 187353) * ((1406309 / 1000000) *
          ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047))) := by gcongr
    _ < 2 := by norm_num [w]
  exact (not_lt_of_ge hmain) upper

theorem small_product_C :
    ∀ S ∈ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ).powerset,
      (∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1)) ≤ 6 →
      (∏ q ∈ S, (if q = 5 then (6584363 / 5000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1)) * (201 / 200 : ℚ) ^ (6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1))
        ≤ 14078629 / 10000000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem obstruct_C {a : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 17 ∧ q ≠ 43 ∧ q ≠ 23 ∧ q ≠ 31)
    (hsat : ∀ q ∈ Q, ¬ 257 ∣ q + 1)
    (E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 187353 * ∏ p ∈ Q, p) : False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else if p = 31 then 1 else
    if p = 5 then 6584363 / 5000000 else
    if p = 19 then 5486969 / 5000000 else
    if p = 37 then 10425241 / 10000000 else
    if p = 47 then 2057143 / 2000000 else
    if p = 53 then 2057143 / 2000000 else
    if p = 71 then 5106383 / 5000000 else
    if p = 73 then 2537723 / 2500000 else
    if p = 127 then 631579 / 625000 else
    ((p : ℚ) + 1) / (p - 1)
  have path_bounds : ∀ {p : ℕ}, p.Prime → p ≠ 3 → p ≠ 7 → p ≠ 31 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / (p - 1) := by
    intro p hp h3 h7 h31
    have lower := one_add_le_B hp.two_le
    by_cases small : p < 128
    · exact (by decide +kernel : ∀ x : Fin 128, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 → x.val ≠ 31 →
        1 + 1 / (x.val : ℚ) ≤ w x.val ∧ w x.val ≤ ((x.val : ℚ) + 1) / (x.val - 1)) ⟨p, small⟩ hp h3 h7 h31
    have eq : w p = ((p : ℚ) + 1) / (p - 1) := by
      simp [w, show ∀ t < 128, p ≠ t from fun t ht => by omega, *]
    rw [eq]
    exact ⟨lower, le_rfl⟩
  have bk := kernel_primes
  obtain ⟨f1, -, -, -, -, f6, -, -⟩ := facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk E
  have nodiv : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3, 257} : Finset ℕ) → (∀ q ∈ Q, q ≠ c) →
      ∀ p ∈ Q, ¬ c ∣ p + 1 := fun c hc h2 hN hne p hp hd => hne c (f1 c hc h2 hN p hp hd) rfl
  have n7 := nodiv 7 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.1)
  have n11 := nodiv 11 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.1)
  have n17 := nodiv 17 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.1)
  have n43 := nodiv 43 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.1)
  have nt1 := nodiv 23 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.1)
  have nt2 := nodiv 31 (by norm_num) (by decide) (by decide) (fun q hq => (hQ q hq).2.2.2.2.2.2.2.2)
  have path_step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3, 257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hpQ c hcQ hd hmin changed
    obtain ⟨hp, _, h3p, h7p, _, _, _, ht1p, ht2p⟩ := hQ p hpQ
    obtain ⟨_, _, h3c, h7c, _, _, _, ht1c, ht2c⟩ := hQ c hcQ
    have upper := (path_bounds hp h3p h7p ht2p).2
    have d7 := n7 p hpQ
    have d11 := n11 p hpQ
    have d17 := n17 p hpQ
    have d43 := n43 p hpQ
    have dt1 := nt1 p hpQ
    have dt2 := nt2 p hpQ
    have m5 : 5 < c → ¬ 5 ∣ p + 1 := fun hlt h5 => by
      have := hmin 5 (by norm_num) (by decide) (by decide) h5
      omega
    have m13 : 13 < c → ¬ 13 ∣ p + 1 := fun hlt h13 => by
      have := hmin 13 (by norm_num) (by decide) (by decide) h13
      omega
    by_cases hc5 : c = 5
    · subst c
      by_cases large : 29 ≤ p
      · calc (1+1/(5:ℚ))*w p ≤ (1+1/(5:ℚ))*(((29:ℚ)+1)/(29-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 5 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 5*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (5*j.val-1)) && (decide (5*j.val-1 ≠ 23) && (decide (5*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 5*j.val-1+1) && (decide (¬ 11 ∣ 5*j.val-1+1) && (decide (¬ 17 ∣ 5*j.val-1+1) && (decide (¬ 43 ∣ 5*j.val-1+1) && (decide (¬ 23 ∣ 5*j.val-1+1) && (decide (¬ 31 ∣ 5*j.val-1+1) && (decide (¬ 5 * 5 ∣ 5*j.val-1+1))))))))))) = true →
          (1+1/(5:ℚ))*w (5*j.val-1) ≤ w 5) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (dec_intro (f6 5 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))
    by_cases hc19 : c = 19
    · subst c
      by_cases large : 75 ≤ p
      · calc (1+1/(19:ℚ))*w p ≤ (1+1/(19:ℚ))*(((75:ℚ)+1)/(75-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 19 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 19*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 4,
          (decide (Nat.Prime (19*j.val-1)) && (decide (19*j.val-1 ≠ 23) && (decide (19*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 19*j.val-1+1) && (decide (¬ 11 ∣ 19*j.val-1+1) && (decide (¬ 17 ∣ 19*j.val-1+1) && (decide (¬ 43 ∣ 19*j.val-1+1) && (decide (¬ 23 ∣ 19*j.val-1+1) && (decide (¬ 31 ∣ 19*j.val-1+1) && (decide (¬ 5 ∣ 19*j.val-1+1) && (decide (¬ 13 ∣ 19*j.val-1+1) && (decide (¬ 19 * 19 ∣ 19*j.val-1+1))))))))))))) = true →
          (1+1/(19:ℚ))*w (19*j.val-1) ≤ w 19) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 19 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc37 : c = 37
    · subst c
      by_cases large : 147 ≤ p
      · calc (1+1/(37:ℚ))*w p ≤ (1+1/(37:ℚ))*(((147:ℚ)+1)/(147-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 37 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 37*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 4,
          (decide (Nat.Prime (37*j.val-1)) && (decide (37*j.val-1 ≠ 23) && (decide (37*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 37*j.val-1+1) && (decide (¬ 11 ∣ 37*j.val-1+1) && (decide (¬ 17 ∣ 37*j.val-1+1) && (decide (¬ 43 ∣ 37*j.val-1+1) && (decide (¬ 23 ∣ 37*j.val-1+1) && (decide (¬ 31 ∣ 37*j.val-1+1) && (decide (¬ 5 ∣ 37*j.val-1+1) && (decide (¬ 13 ∣ 37*j.val-1+1) && (decide (¬ 37 * 37 ∣ 37*j.val-1+1))))))))))))) = true →
          (1+1/(37:ℚ))*w (37*j.val-1) ≤ w 37) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 37 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc47 : c = 47
    · subst c
      by_cases large : 375 ≤ p
      · calc (1+1/(47:ℚ))*w p ≤ (1+1/(47:ℚ))*(((375:ℚ)+1)/(375-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 47 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 47*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (47*j.val-1)) && (decide (47*j.val-1 ≠ 23) && (decide (47*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 47*j.val-1+1) && (decide (¬ 11 ∣ 47*j.val-1+1) && (decide (¬ 17 ∣ 47*j.val-1+1) && (decide (¬ 43 ∣ 47*j.val-1+1) && (decide (¬ 23 ∣ 47*j.val-1+1) && (decide (¬ 31 ∣ 47*j.val-1+1) && (decide (¬ 5 ∣ 47*j.val-1+1) && (decide (¬ 13 ∣ 47*j.val-1+1) && (decide (¬ 47 * 47 ∣ 47*j.val-1+1))))))))))))) = true →
          (1+1/(47:ℚ))*w (47*j.val-1) ≤ w 47) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 47 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc53 : c = 53
    · subst c
      by_cases large : 317 ≤ p
      · calc (1+1/(53:ℚ))*w p ≤ (1+1/(53:ℚ))*(((317:ℚ)+1)/(317-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 53 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 53*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (53*j.val-1)) && (decide (53*j.val-1 ≠ 23) && (decide (53*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 53*j.val-1+1) && (decide (¬ 11 ∣ 53*j.val-1+1) && (decide (¬ 17 ∣ 53*j.val-1+1) && (decide (¬ 43 ∣ 53*j.val-1+1) && (decide (¬ 23 ∣ 53*j.val-1+1) && (decide (¬ 31 ∣ 53*j.val-1+1) && (decide (¬ 5 ∣ 53*j.val-1+1) && (decide (¬ 13 ∣ 53*j.val-1+1) && (decide (¬ 53 * 53 ∣ 53*j.val-1+1))))))))))))) = true →
          (1+1/(53:ℚ))*w (53*j.val-1) ≤ w 53) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 53 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc71 : c = 71
    · subst c
      by_cases large : 425 ≤ p
      · calc (1+1/(71:ℚ))*w p ≤ (1+1/(71:ℚ))*(((425:ℚ)+1)/(425-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 71 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 71*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 6,
          (decide (Nat.Prime (71*j.val-1)) && (decide (71*j.val-1 ≠ 23) && (decide (71*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 71*j.val-1+1) && (decide (¬ 11 ∣ 71*j.val-1+1) && (decide (¬ 17 ∣ 71*j.val-1+1) && (decide (¬ 43 ∣ 71*j.val-1+1) && (decide (¬ 23 ∣ 71*j.val-1+1) && (decide (¬ 31 ∣ 71*j.val-1+1) && (decide (¬ 5 ∣ 71*j.val-1+1) && (decide (¬ 13 ∣ 71*j.val-1+1) && (decide (¬ 71 * 71 ∣ 71*j.val-1+1))))))))))))) = true →
          (1+1/(71:ℚ))*w (71*j.val-1) ≤ w 71) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 71 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc73 : c = 73
    · subst c
      by_cases large : 1459 ≤ p
      · calc (1+1/(73:ℚ))*w p ≤ (1+1/(73:ℚ))*(((1459:ℚ)+1)/(1459-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 73 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 20 := by omega
        have e : p = 73*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 20,
          (decide (Nat.Prime (73*j.val-1)) && (decide (73*j.val-1 ≠ 23) && (decide (73*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 73*j.val-1+1) && (decide (¬ 11 ∣ 73*j.val-1+1) && (decide (¬ 17 ∣ 73*j.val-1+1) && (decide (¬ 43 ∣ 73*j.val-1+1) && (decide (¬ 23 ∣ 73*j.val-1+1) && (decide (¬ 31 ∣ 73*j.val-1+1) && (decide (¬ 5 ∣ 73*j.val-1+1) && (decide (¬ 13 ∣ 73*j.val-1+1) && (decide (¬ 73 * 73 ∣ 73*j.val-1+1))))))))))))) = true →
          (1+1/(73:ℚ))*w (73*j.val-1) ≤ w 73) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 73 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    by_cases hc127 : c = 127
    · subst c
      by_cases large : 1015 ≤ p
      · calc (1+1/(127:ℚ))*w p ≤ (1+1/(127:ℚ))*(((1015:ℚ)+1)/(1015-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 127 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 8 := by omega
        have e : p = 127*j-1 := by omega
        subst e
        exact (by decide +kernel : ∀ j : Fin 8,
          (decide (Nat.Prime (127*j.val-1)) && (decide (127*j.val-1 ≠ 23) && (decide (127*j.val-1 ≠ 31) && (decide (¬ 7 ∣ 127*j.val-1+1) && (decide (¬ 11 ∣ 127*j.val-1+1) && (decide (¬ 17 ∣ 127*j.val-1+1) && (decide (¬ 43 ∣ 127*j.val-1+1) && (decide (¬ 23 ∣ 127*j.val-1+1) && (decide (¬ 31 ∣ 127*j.val-1+1) && (decide (¬ 5 ∣ 127*j.val-1+1) && (decide (¬ 13 ∣ 127*j.val-1+1) && (decide (¬ 127 * 127 ∣ 127*j.val-1+1))))))))))))) = true →
          (1+1/(127:ℚ))*w (127*j.val-1) ≤ w 127) ⟨j,jbound⟩
          (band_intro (dec_intro hp) (band_intro (dec_intro ht1p) (band_intro (dec_intro ht2p) (band_intro (dec_intro d7) (band_intro (dec_intro d11) (band_intro (dec_intro d17) (band_intro (dec_intro d43) (band_intro (dec_intro dt1) (band_intro (dec_intro dt2) (band_intro (dec_intro (m5 (by norm_num))) (band_intro (dec_intro (m13 (by norm_num))) (dec_intro (f6 127 (by norm_num) (by decide) (by decide) _ hpQ)))))))))))))
    exact False.elim (changed (by simp [w, h3c, h7c, ht2c, hc5, hc19, hc37, hc47, hc53, hc71, hc73, hc127]))
  have hb : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    obtain ⟨hp', _, h3, h7, _, _, _, _, ht2⟩ := hQ p hp
    exact path_bounds hp' h3 h7 ht2
  obtain ⟨L, hL, leaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    bk (by decide) E w hb path_step
  have leaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    have hm := leaf q hq c hc h2 hd
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rfl
    · exact False.elim (hsat q (hL hq) hd)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := by
    intro q hq
    obtain ⟨hql, hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((leaf3 q hql c hcp hc2 hc) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [w])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := strip_budget (fun q h => ⟨(hQ q h).1, (hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q + 1).factorization 3 ≤ 6 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB : ∏ q ∈ T, w q ≤ 14078629 / 10000000 := by
    let S := T.filter (· ≤ 400)
    let R := T \ S
    have hST : S ⊆ T := filter_subset _ _
    have hsmall : S ⊆ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqT, hq400⟩ := mem_filter.mp hq
      obtain ⟨hqp, hq2, _, _, hq11, hq17, _, hqt1, hqt2⟩ := hQ q (sub hqT)
      have h9 := small_leaves_excl hq400 hqp hq2 hq17 (mem_filter.mp hqT).2
        (fun r hr => or_iff_not_imp_left.mpr (fun hr2 =>
          leaf3 q (mem_filter.mp hqT).1 r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)))
      simp only [mem_insert, mem_singleton] at h9 ⊢
      omega
    have hrest : ∀ {q}, q ∈ R → q ∈ T ∧ 400 < q := by
      intro q h
      obtain ⟨ht, hn⟩ := mem_sdiff.mp h
      exact ⟨ht, lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨ht, hle⟩)⟩
    have hcost_eq : ∀ q ∈ ({5, 47, 53, 71, 107, 191, 383} : Finset ℕ),
        (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) = (q + 1).factorization 3 := by
      decide +kernel
    have hsumeq : ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) =
        ∑ q ∈ S, (q + 1).factorization 3 :=
      sum_congr rfl fun i hi => hcost_eq i (hsmall hi)
    have hrc : R.card ≤ ∑ q ∈ R, (q + 1).factorization 3 := by
      simpa using sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q + 1).factorization 3)
        (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega)
          (mem_filter.mp (hrest h).1).2)
    have sumsplit := sum_sdiff (f := fun q => (q + 1).factorization 3) hST
    change (∑ q ∈ R, _) + _ = _ at sumsplit
    have hsumcost : R.card + ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) ≤ 6 := by
      omega
    have hnonneg : ∀ q ∈ T, 0 ≤ w q := fun q hq =>
      (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub hq)).1
    have hlhs : ∏ q ∈ R, w q ≤ (201 / 200 : ℚ) ^ R.card := by
      have hle : ∀ q ∈ R, w q ≤ (201 / 200 : ℚ) := fun q hq => by
        have h400 := (hrest hq).2
        have lo : (401 : ℚ) ≤ q := by exact_mod_cast (by omega : 401 ≤ q)
        exact (hb q (sub (hrest hq).1)).2.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
      simpa only [prod_const] using prod_le_prod (fun q hq => hnonneg _ (hrest hq).1) hle
    have hw_cap : ∀ q ∈ S, w q = (if q = 5 then (6584363 / 5000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1) := by
      intro q hq
      have hmem := hsmall hq
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [w]
    have hrhs : ∏ q ∈ S, w q = ∏ q ∈ S, (if q = 5 then (6584363 / 5000000 : ℚ)
        else if q = 47 then 2057143 / 2000000
        else if q = 53 then 2057143 / 2000000
        else if q = 71 then 5106383 / 5000000
        else if q = 107 then 54 / 53
        else if q = 191 then 96 / 95
        else if q = 383 then 192 / 191
        else 1) := prod_congr rfl hw_cap
    have hlarge := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 201 / 200)
      (show R.card ≤ 6 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) by omega)
    rw [← prod_sdiff (f := w) hST, mul_comm, hrhs]
    exact (mul_le_mul_of_nonneg_left (hlhs.trans hlarge)
      (prod_nonneg fun q hq => by
        rw [← hw_cap q hq]
        exact hnonneg _ (hST hq))).trans
      (small_product_C S (mem_powerset.mpr hsmall) (by omega))
  have eq : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at hmain
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub h)).1)
  have powlb : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1 + 1 / (2 : ℚ) ^ a) * (262144 / 187353) * ((∏ q ∈ T, w q) * (∏ q ∈ M, w q)) ≤
        (4097 / 4096) * (262144 / 187353) * ((14078629 / 10000000) *
          ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047))) := by gcongr
    _ < 2 := by norm_num [w]
  exact (not_lt_of_ge hmain) upper

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hiff he hmod hbig hF10 hsat hbud => ?_⟩
  by_cases d19 : 19 ∣ n
  · by_cases d23 : 23 ∣ n
    · exact (h1 n hn hiff he hmod hbig hF10 hsat hbud d19 d23).trans (le_max_left _ _)
    · by_cases d31 : 31 ∣ n
      · exact (h2 n hn hiff he hmod hbig hF10 hsat hbud d19 d23 d31).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact False.elim (by
        obtain ⟨Q, hQ, hs, E⟩ := setup hn hiff he hF10 hsat
        exact obstruct_C (le_of_lt (lt_of_le_of_lt (by norm_num) hbig)) (fun q hq => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hQ q hq
          exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h => d23 (h ▸ a8), fun h => d31 (h ▸ a8)⟩) hs E)
  · by_cases d23 : 23 ∣ n
    · by_cases d31 : 31 ∣ n
      · exact (h3 n hn hiff he hmod hbig hF10 hsat hbud d19 d23 d31).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact False.elim (by
        obtain ⟨Q, hQ, hs, E⟩ := setup hn hiff he hF10 hsat
        exact obstruct_B (le_of_lt (lt_of_le_of_lt (by norm_num) hbig)) (fun q hq => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hQ q hq
          exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h => d19 (h ▸ a8), fun h => d31 (h ▸ a8)⟩) hs E)
    · exact False.elim (by
        obtain ⟨Q, hQ, hs, E⟩ := setup hn hiff he hF10 hsat
        exact obstruct_A (le_of_lt (lt_of_le_of_lt (by norm_num) hbig)) (fun q hq => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hQ q hq
          exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h => d19 (h ▸ a8), fun h => d23 (h ▸ a8)⟩) hs E)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H1_R1
