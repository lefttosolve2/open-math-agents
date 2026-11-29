import OMAStatements.S_oeis_a128605
import Mathlib

/-!
# Proof of OEIS A128605

We prove the pointwise identity `srsDiagWidth m = (numMiddleDivisors m : ℤ)` for every
positive integer `m`. Factoring `m = 2 ^ a * u` with `u` odd:
- The odd terms contributing `+1` to `srsDiagWidth m` are in bijection with
  `A = {v ∣ u | v ^ 2 < 2 * m}`.
- The even terms contributing `-1` to `srsDiagWidth m` are in bijection with
  `B = {v ∣ u | 2 * m < v ^ 2}`, via `v ↦ 2 * (m / v)`.
- Under `v ↦ u / v`, `B` has the same cardinality as `B' = {v ∣ u | 2 * m < (u / v) ^ 2} ⊆ A`.
- Taking the odd part `d ↦ Nat.gcd d u` gives a bijection from the middle divisors of `m`
  to `A \ B'`, because for each `v ∣ u` the squares `(2 ^ b * v) ^ 2` grow by factors of `4`
  and at most one falls into `[m / 2, 2 * m)`, with existence iff `v ∈ A \ B'`.

Hence `srsDiagWidth m = A.card - B.card = (A \ B').card = numMiddleDivisors m` for all `m ≥ 1`,
and `a n = a_diag n` follows immediately.
-/

namespace OMA.A128605Proof

open OMA.S_oeis_a128605

private lemma le_srsRowLen_iff {j i : ℕ} : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  unfold srsRowLen
  have h1 : 1 ≤ Nat.sqrt (8 * j + 1) := by
    rw [Nat.le_sqrt]
    omega
  constructor
  · intro h
    have h2 : 2 * i + 1 ≤ Nat.sqrt (8 * j + 1) := by omega
    have h3 : (2 * i + 1) * (2 * i + 1) ≤ 8 * j + 1 := Nat.le_sqrt.mp h2
    nlinarith
  · intro h
    have h3 : (2 * i + 1) * (2 * i + 1) ≤ 8 * j + 1 := by nlinarith
    have h2 : 2 * i + 1 ≤ Nat.sqrt (8 * j + 1) := Nat.le_sqrt.mpr h3
    omega

private lemma exists_two_pow_mul_odd : ∀ m : ℕ, m ≠ 0 → ∃ a u : ℕ, u % 2 = 1 ∧ m = 2 ^ a * u := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hhalf_ne : m / 2 ≠ 0 := by omega
      have hhalf_lt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨a, u, hu, hmu⟩ := ih (m / 2) hhalf_lt hhalf_ne
      refine ⟨a + 1, u, hu, ?_⟩
      rw [pow_succ', mul_assoc, ← hmu]
      omega

private lemma srsDiagWidth_eq_card_sub (m : ℕ) :
    srsDiagWidth m =
      (((Finset.Icc 1 (srsRowLen m)).filter fun i => i % 2 = 1 ∧ i ∣ m).card : ℤ) -
      (((Finset.Icc 1 (srsRowLen m)).filter fun i => i % 2 = 0 ∧ i ∣ (m - i / 2)).card : ℤ) := by
  unfold srsDiagWidth srsLegWidth a237048
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i % 2 = 1
  · simp [h]
  · have h0 : i % 2 = 0 := by omega
    simp [h0]

private lemma odd_dvd_iff {m a u v : ℕ} (hu : u % 2 = 1) (hm : m = 2 ^ a * u) :
    v ∣ m ∧ v % 2 = 1 ↔ v ∣ u := by
  constructor
  · rintro ⟨hvm, hv⟩
    rw [hm] at hvm
    have hcop : Nat.Coprime v (2 ^ a) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right a
    exact hcop.dvd_of_dvd_mul_left hvm
  · intro hvu
    refine ⟨?_, ?_⟩
    · rw [hm]
      exact dvd_mul_of_dvd_right hvu (2 ^ a)
    · by_contra hv
      have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
      have h2u : 2 ∣ u := dvd_trans h2v hvu
      omega

private lemma oddSet_eq {m a u : ℕ} (hm0 : m ≠ 0) (hu : u % 2 = 1) (hm : m = 2 ^ a * u) :
    ((Finset.Icc 1 (srsRowLen m)).filter fun i => i % 2 = 1 ∧ i ∣ m) =
      u.divisors.filter fun v => v ^ 2 < 2 * m := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact hm0 hm
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, le_srsRowLen_iff]
  constructor
  · rintro ⟨⟨hv1, hrow⟩, hvodd, hvm⟩
    have hvu : v ∣ u := (odd_dvd_iff hu hm).mp ⟨hvm, hvodd⟩
    refine ⟨⟨hvu, hu0⟩, ?_⟩
    obtain ⟨q, hq⟩ := hvm
    have hvq : v + 1 ≤ 2 * q := by nlinarith
    nlinarith
  · rintro ⟨⟨hvu, _⟩, hvsq⟩
    have ⟨hvm, hvodd⟩ := (odd_dvd_iff hu hm).mpr hvu
    have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hvu (Nat.pos_of_ne_zero hu0)
    refine ⟨⟨hv1, ?_⟩, hvodd, hvm⟩
    obtain ⟨q, hq⟩ := hvm
    have hvq : v < 2 * q := by nlinarith
    nlinarith

private lemma evenSet_card_eq {m a u : ℕ} (hm0 : m ≠ 0) (hu : u % 2 = 1) (hm : m = 2 ^ a * u) :
    ((Finset.Icc 1 (srsRowLen m)).filter fun i => i % 2 = 0 ∧ i ∣ (m - i / 2)).card =
      (u.divisors.filter fun v => 2 * m < v ^ 2).card := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact hm0 hm
  refine Finset.card_bij (fun i _ => m / (i / 2)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, le_srsRowLen_iff, Nat.mem_divisors] at hi ⊢
    rcases hi with ⟨⟨hi1, hrow⟩, heven, hdvd⟩
    set k := i / 2
    have hi2k : i = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ m := by nlinarith
    obtain ⟨q, hq⟩ := hdvd
    have hmk : m = k * (2 * q + 1) := by
      have hsub : m - k = 2 * k * q := by simpa [hi2k] using hq
      have hadd : m = 2 * k * q + k := by omega
      linarith
    have hdiv : m / k = 2 * q + 1 := by
      rw [hmk, Nat.mul_div_cancel_left _ (by omega)]
    have hvodd : (m / k) % 2 = 1 := by omega
    have hvm : m / k ∣ m := ⟨k, by rw [hdiv, mul_comm]; exact hmk⟩
    have hvu : m / k ∣ u := (odd_dvd_iff hu hm).mp ⟨hvm, hvodd⟩
    refine ⟨⟨hvu, hu0⟩, ?_⟩
    have hlt : 2 * k < 2 * q + 1 := by nlinarith
    rw [hdiv]
    nlinarith
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc, le_srsRowLen_iff] at hi₁ hi₂
    rcases hi₁ with ⟨⟨hi₁1, hrow₁⟩, heven₁, hdvd₁⟩
    rcases hi₂ with ⟨⟨hi₂1, hrow₂⟩, heven₂, hdvd₂⟩
    have hi₁2k : i₁ = 2 * (i₁ / 2) := by omega
    have hi₂2k : i₂ = 2 * (i₂ / 2) := by omega
    have hk₁1 : 1 ≤ i₁ / 2 := by omega
    have hk₂1 : 1 ≤ i₂ / 2 := by omega
    have hk₁_le : i₁ / 2 ≤ m := by nlinarith
    have hk₂_le : i₂ / 2 ≤ m := by nlinarith
    obtain ⟨q₁, hq₁⟩ := hdvd₁
    obtain ⟨q₂, hq₂⟩ := hdvd₂
    have hm₁ : m = (i₁ / 2) * (2 * q₁ + 1) := by
      have hsub : m - i₁ / 2 = 2 * (i₁ / 2) * q₁ := by
        calc m - i₁ / 2 = i₁ * q₁ := hq₁
          _ = 2 * (i₁ / 2) * q₁ := by rw [← hi₁2k]
      have hadd : m = 2 * (i₁ / 2) * q₁ + i₁ / 2 := by omega
      linarith
    have hm₂ : m = (i₂ / 2) * (2 * q₂ + 1) := by
      have hsub : m - i₂ / 2 = 2 * (i₂ / 2) * q₂ := by
        calc m - i₂ / 2 = i₂ * q₂ := hq₂
          _ = 2 * (i₂ / 2) * q₂ := by rw [← hi₂2k]
      have hadd : m = 2 * (i₂ / 2) * q₂ + i₂ / 2 := by omega
      linarith
    have hdiv₁ : m / (i₁ / 2) = 2 * q₁ + 1 := by
      rw [hm₁, Nat.mul_div_cancel_left _ (by omega)]
    have hdiv₂ : m / (i₂ / 2) = 2 * q₂ + 1 := by
      rw [hm₂, Nat.mul_div_cancel_left _ (by omega)]
    have hqeq : 2 * q₁ + 1 = 2 * q₂ + 1 := by rw [← hdiv₁, ← hdiv₂, heq]
    have hkeq : i₁ / 2 = i₂ / 2 := by nlinarith
    omega
  · intro v hv
    simp only [Finset.mem_filter, Nat.mem_divisors] at hv
    rcases hv with ⟨⟨hvu, _⟩, hvsq⟩
    have ⟨hvm, hvodd⟩ := (odd_dvd_iff hu hm).mpr hvu
    have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hvu (Nat.pos_of_ne_zero hu0)
    set k := m / v
    have hkv : k * v = m := Nat.div_mul_cancel hvm
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => hm0 (by rw [← hkv, hk0, zero_mul])
    refine ⟨2 * k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, le_srsRowLen_iff]
      refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩
      · have h2kv : 2 * k < v := by nlinarith
        nlinarith
      · have hhalf : 2 * k / 2 = k := by omega
        rw [hhalf]
        refine ⟨(v - 1) / 2, ?_⟩
        have hv2 : v - 1 = 2 * ((v - 1) / 2) := by omega
        have hsub : m - k = k * (v - 1) := by
          rw [← hkv, Nat.mul_sub_left_distrib, mul_one]
        calc m - k = k * (v - 1) := hsub
          _ = k * (2 * ((v - 1) / 2)) := congrArg (k * ·) hv2
          _ = 2 * k * ((v - 1) / 2) := by ring
    · have hhalf : 2 * k / 2 = k := by omega
      rw [hhalf]
      exact Nat.div_eq_of_eq_mul_right (by omega) hkv.symm

private lemma compl_filter_card_eq {m u : ℕ} (hu0 : u ≠ 0) :
    (u.divisors.filter fun v => 2 * m < (u / v) ^ 2).card =
      (u.divisors.filter fun v => 2 * m < v ^ 2).card := by
  refine Finset.card_bij (fun v _ => u / v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Nat.mem_divisors] at hv ⊢
    exact ⟨⟨Nat.div_dvd_of_dvd hv.1.1, hu0⟩, hv.2⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hv₁ hv₂
    have h1 : v₁ * (u / v₁) = u := Nat.mul_div_cancel' hv₁.1.1
    have h2 : v₂ * (u / v₂) = u := Nat.mul_div_cancel' hv₂.1.1
    have hpos : 0 < u / v₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hv₁.1.1)
      (Nat.pos_of_dvd_of_pos hv₁.1.1 (Nat.pos_of_ne_zero hu0))
    rw [heq] at h1
    nlinarith
  · intro w hw
    simp only [Finset.mem_filter, Nat.mem_divisors] at hw
    have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hw.1.1 (Nat.pos_of_ne_zero hu0)
    have hdiv : u / (u / w) = w := Nat.div_div_self hw.1.1 hu0
    refine ⟨u / w, ?_, hdiv⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.div_dvd_of_dvd hw.1.1, hu0⟩, by rw [hdiv]; exact hw.2⟩

private lemma dvd_two_pow_of_dvd_mul_odd {a u d : ℕ} (hu : u % 2 = 1) (hd : d ∣ 2 ^ a * u) :
    d / Nat.gcd d u ∣ 2 ^ a := by
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hd
    have hu_pos : 0 < u := by omega
    have hpos : 0 < 2 ^ a * u := by positivity
    omega
  set v := Nat.gcd d u
  have hv_pos : 0 < v := Nat.gcd_pos_of_pos_left u (Nat.pos_of_ne_zero hd0)
  have hvd : v ∣ d := Nat.gcd_dvd_left d u
  have hvu : v ∣ u := Nat.gcd_dvd_right d u
  have hcop : Nat.Coprime (d / v) (u / v) := Nat.coprime_div_gcd_div_gcd hv_pos
  have hmul : v * (d / v) ∣ v * (2 ^ a * (u / v)) := by
    rw [Nat.mul_div_cancel' hvd, mul_left_comm, Nat.mul_div_cancel' hvu]
    exact hd
  have hdvd' : d / v ∣ 2 ^ a * (u / v) := (mul_dvd_mul_iff_left (Nat.ne_of_gt hv_pos)).mp hmul
  exact hcop.dvd_of_dvd_mul_right hdvd'

private lemma gcd_two_pow_mul {b u v : ℕ} (hu : u % 2 = 1) (hvu : v ∣ u) :
    Nat.gcd (2 ^ b * v) u = v := by
  have hcop : Nat.Coprime (2 ^ b) u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left b
  rw [hcop.gcd_mul_left_cancel v, Nat.gcd_eq_left hvu]

private lemma numMiddleDivisors_eq_sdiff {m a u : ℕ} (hm0 : m ≠ 0) (hu : u % 2 = 1)
    (hm : m = 2 ^ a * u) :
    numMiddleDivisors m =
      ((u.divisors.filter fun v => v ^ 2 < 2 * m) \
        (u.divisors.filter fun v => 2 * m < (u / v) ^ 2)).card := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact hm0 hm
  unfold numMiddleDivisors
  refine Finset.card_bij (fun d _ => Nat.gcd d u) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdm, _⟩, hlo, hhi⟩
    set v := Nat.gcd d u
    have hvu : v ∣ u := Nat.gcd_dvd_right d u
    have hvd : v ∣ d := Nat.gcd_dvd_left d u
    have hq_dvd : d / v ∣ 2 ^ a := dvd_two_pow_of_dvd_mul_odd hu (hm ▸ hdm)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
    have hv_le_d : v ≤ d := Nat.le_of_dvd hd_pos hvd
    have hq_le : d / v ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hq_dvd
    have hd_le : d ≤ 2 ^ a * v := by
      have : v * (d / v) = d := Nat.mul_div_cancel' hvd
      nlinarith
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨hvu, hu0⟩, ?_⟩, ?_⟩
    · nlinarith
    · intro hbad
      have hbad' : 2 * m < (u / v) ^ 2 := hbad.2
      have hprod : (2 ^ a * v) * (u / v) = m := by
        rw [hm, mul_assoc, Nat.mul_div_cancel' hvu]
      have hmul_le : m ≤ 2 * (2 ^ a * v) ^ 2 := by nlinarith
      have h1 : m * (u / v) ^ 2 ≤ 2 * ((2 ^ a * v) * (u / v)) ^ 2 := by nlinarith
      rw [hprod] at h1
      nlinarith
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    rcases hd₁ with ⟨⟨hdm₁, _⟩, hlo₁, hhi₁⟩
    rcases hd₂ with ⟨⟨hdm₂, _⟩, hlo₂, hhi₂⟩
    set v := Nat.gcd d₁ u
    have hvd₁ : v ∣ d₁ := Nat.gcd_dvd_left d₁ u
    have hvd₂ : v ∣ d₂ := heq ▸ Nat.gcd_dvd_left d₂ u
    have hq₁_dvd : d₁ / v ∣ 2 ^ a := dvd_two_pow_of_dvd_mul_odd hu (hm ▸ hdm₁)
    have hq₂_dvd : d₂ / v ∣ 2 ^ a := heq ▸ dvd_two_pow_of_dvd_mul_odd hu (hm ▸ hdm₂)
    obtain ⟨b₁, -, hb₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq₁_dvd
    obtain ⟨b₂, -, hb₂⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq₂_dvd
    have hd₁_eq : d₁ = 2 ^ b₁ * v := by
      rw [← hb₁, mul_comm, Nat.mul_div_cancel' hvd₁]
    have hd₂_eq : d₂ = 2 ^ b₂ * v := by
      rw [← hb₂, mul_comm, Nat.mul_div_cancel' hvd₂]
    by_contra hne
    rcases lt_or_gt_of_ne (show b₁ ≠ b₂ from fun h => hne (by rw [hd₁_eq, hd₂_eq, h])) with hlt | hlt
    · have hpow : 2 * 2 ^ b₁ ≤ 2 ^ b₂ := by
        calc 2 * 2 ^ b₁ = 2 ^ (b₁ + 1) := by rw [pow_succ']
          _ ≤ 2 ^ b₂ := Nat.pow_le_pow_right (by omega) hlt
      have h2d : 2 * d₁ ≤ d₂ := by rw [hd₁_eq, hd₂_eq]; nlinarith
      nlinarith
    · have hpow : 2 * 2 ^ b₂ ≤ 2 ^ b₁ := by
        calc 2 * 2 ^ b₂ = 2 ^ (b₂ + 1) := by rw [pow_succ']
          _ ≤ 2 ^ b₁ := Nat.pow_le_pow_right (by omega) hlt
      have h2d : 2 * d₂ ≤ d₁ := by rw [hd₁_eq, hd₂_eq]; nlinarith
      nlinarith
  · intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors] at hv
    rcases hv with ⟨⟨⟨hvu, _⟩, hvsq⟩, hnotB⟩
    have hcompl_le : (u / v) ^ 2 ≤ 2 * m := by
      by_contra hgt
      exact hnotB ⟨⟨hvu, hu0⟩, by omega⟩
    set S := (Finset.range (a + 1)).filter fun b => (2 ^ b * v) ^ 2 < 2 * m
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa using hvsq⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    set b := S.max' hSne
    have hbS : b ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hbS
    rcases hbS with ⟨hb_lt, hb_sq⟩
    refine ⟨2 ^ b * v, ?_, gcd_two_pow_mul hu hvu⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hm0⟩, ?_, hb_sq⟩
    · rw [hm]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hvu
    · by_cases hba : b = a
      · rw [hba]
        have hprod : (2 ^ a * v) * (u / v) = m := by
          rw [hm, mul_assoc, Nat.mul_div_cancel' hvu]
        have h1 : (2 ^ a * v) ^ 2 * (u / v) ^ 2 = m ^ 2 := by
          rw [← mul_pow, hprod]
        have h2 : m ^ 2 ≤ (2 ^ a * v) ^ 2 * (2 * m) := by nlinarith
        nlinarith
      · have hsucc_not : b + 1 ∉ S := by
          intro hmem
          have hle : b + 1 ≤ b := Finset.le_max' S (b + 1) hmem
          omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hsucc_not
        have hge : 2 * m ≤ (2 ^ (b + 1) * v) ^ 2 := hsucc_not (by omega)
        have h4 : (2 ^ (b + 1) * v) ^ 2 = 4 * (2 ^ b * v) ^ 2 := by
          rw [pow_succ']
          ring
        omega

private lemma srsDiagWidth_eq_numMiddleDivisors {m : ℕ} (hm1 : 1 ≤ m) :
    srsDiagWidth m = (numMiddleDivisors m : ℤ) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a, u, hu, hm⟩ := exists_two_pow_mul_odd m hm0
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact hm0 hm
  set A := u.divisors.filter fun v => v ^ 2 < 2 * m
  set B := u.divisors.filter fun v => 2 * m < v ^ 2
  set B' := u.divisors.filter fun v => 2 * m < (u / v) ^ 2
  have hsub : B' ⊆ A := by
    intro v hv
    simp only [A, B', Finset.mem_filter, Nat.mem_divisors] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have hvu_eq : v * (u / v) = u := Nat.mul_div_cancel' hv.1.1
    have hu_le : u ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_left u (by positivity)
    have hsq : v ^ 2 * (u / v) ^ 2 ≤ m ^ 2 := by
      rw [← mul_pow, hvu_eq]
      exact Nat.pow_le_pow_left hu_le 2
    nlinarith
  have hB'_card : B'.card = B.card := compl_filter_card_eq hu0
  have hM : numMiddleDivisors m = (A \ B').card := numMiddleDivisors_eq_sdiff hm0 hu hm
  have hcard_sdiff : (A \ B').card = A.card - B'.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hle : B.card ≤ A.card := by
    rw [← hB'_card]
    exact Finset.card_le_card hsub
  rw [srsDiagWidth_eq_card_sub, oddSet_eq hm0 hu hm, evenSet_card_eq hm0 hu hm, hM, hcard_sdiff,
    hB'_card, Nat.cast_sub hle]

theorem main_proof : ∀ n : ℕ, a n = a_diag n := by
  intro n
  unfold a a_diag
  congr 1
  ext m
  constructor
  · rintro ⟨hm1, hmn⟩
    exact ⟨hm1, by rw [srsDiagWidth_eq_numMiddleDivisors hm1, hmn]⟩
  · rintro ⟨hm1, hmn⟩
    refine ⟨hm1, ?_⟩
    rw [srsDiagWidth_eq_numMiddleDivisors hm1] at hmn
    exact Int.ofNat.inj hmn

end OMA.A128605Proof

open OMA.A128605Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a128605.main :=
  main_proof
