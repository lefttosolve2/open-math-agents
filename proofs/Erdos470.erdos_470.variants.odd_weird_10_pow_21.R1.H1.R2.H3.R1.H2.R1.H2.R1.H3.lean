import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Direct proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.H3`:
every odd primitive abundant number `n < 10^21` with `n.primeFactors.sort = [3, 7, p, q, r, s, t]`,
`n.factorization 3 = 2`, `n.factorization 7 ≤ 16`, and `(p, q)` in the stated 20 pairs is
pseudoperfect.

Architecture:
1. Subset-sum interval covering (`Covers S L 3`, `L ≤ 79`):
   - Verified on the 7 base moduli (`9*7*11`, `9*7*13`, `9*49*17`, `9*49*19`, and `9*7*p*q` for
     `(p, q) ∈ {(17,19),(17,23),(19,23)}`) via bitmasks (`decide +kernel`), together with the
     small missing sets `bad(9*7*p*q)` below `79`.
   - Extended analytically to all `9 * 7^e7 * p^ep` (and `9 * 7 * p^ep * q^eq` when `e7 = 1, p ≥ 17`)
     by unified inductions, then to `r^er, s^es, t^et` via `covers_mul_prime_pow`.
2. All 7 pairs with `p = 13` or `q = 13` are eliminated purely analytically via `13 = σ(9) ∣ σ(n)`
   and `13 ∣ n ⇒ 13 ∣ E = σ(n) - 2n` (with no element of `bad` divisible by `13`).
3. For the remaining 13 `(p, q)` pairs, a prime-free fuel-recursive `decide +kernel` search uses
   `gcd(σ(m), 2m)` + `mod 4` pruning, an `O(1)` remainder check for `e_t = 1`, and an `O(1)`
   unique-`t` theorem (`t = σ(m_5) / D_5 + 1`) for `e_t ≥ 2` to certify both the `Covers` step
   bounds (`D_3 ≥ 34`, `D_4 ≥ 23`, `D_5 ≥ 12` below the analytic caps) and `E ∉ bad(9*7*p*q)`.
-/

namespace OMA.OddWeirdSevenThreeSq

open Finset

/-! ### Section 1: Subset-sum interval covering theory -/

private def SubsetSum (S : Finset ℕ) (t : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = t

private def Covers (S : Finset ℕ) (L g : ℕ) : Prop :=
  let P := ∑ d ∈ S, d
  2 * L ≤ P ∧
  (∀ t, L ≤ t → t ≤ P - L → SubsetSum S t) ∧
  (∀ t, t ≤ P → ∃ s ≤ t, t ≤ s + g ∧ SubsetSum S s)

private lemma subsetSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {t : ℕ}
    (ht : SubsetSum S₁ t) : SubsetSum S₂ t := by
  obtain ⟨T, hT, hsum⟩ := ht
  exact ⟨T, hT.trans h, hsum⟩

private lemma subsetSum_self (S : Finset ℕ) : SubsetSum S (∑ d ∈ S, d) :=
  ⟨S, Subset.rfl, rfl⟩

private lemma subsetSum_zero (S : Finset ℕ) : SubsetSum S 0 :=
  ⟨∅, empty_subset _, sum_empty⟩

private lemma covers_insert {S : Finset ℕ} {L g d : ℕ} (hL : 1 ≤ L)
    (hC : Covers S L g) (hd : d ∉ S) (hle : d ≤ (∑ x ∈ S, x) - 2 * L + 1) :
    Covers (insert d S) L g := by
  unfold Covers at hC ⊢
  set P := ∑ x ∈ S, x
  obtain ⟨hP, hmid, hgap⟩ := hC
  change 2 * L ≤ P at hP
  change d ≤ P - 2 * L + 1 at hle
  have hP' : ∑ x ∈ insert d S, x = P + d := by rw [sum_insert hd]; ring
  have hdP : d ≤ P := by omega
  have hLP : L ≤ P := by omega
  refine ⟨by rw [hP']; omega, ?_, ?_⟩
  · intro t ht1 ht2
    rw [hP'] at ht2
    by_cases hleP : t ≤ P - L
    · exact subsetSum_mono (subset_insert d S) (hmid t ht1 hleP)
    · have hsub1 : L ≤ t - d := by omega
      have hsub2 : t - d ≤ P - L := by omega
      obtain ⟨T, hTS, hTsum⟩ := hmid (t - d) hsub1 hsub2
      refine ⟨insert d T, insert_subset_insert d hTS, ?_⟩
      rw [sum_insert (fun hmem => hd (hTS hmem)), hTsum]
      omega
  · intro t ht
    rw [hP'] at ht
    by_cases hleP : t ≤ P
    · obtain ⟨s, hs1, hs2, hs3⟩ := hgap t hleP
      exact ⟨s, hs1, hs2, subsetSum_mono (subset_insert d S) hs3⟩
    · by_cases hmid' : t ≤ P + d - L
      · have hsub1 : L ≤ t - d := by omega
        have hsub2 : t - d ≤ P - L := by omega
        obtain ⟨T, hTS, hTsum⟩ := hmid (t - d) hsub1 hsub2
        refine ⟨t, le_rfl, Nat.le_add_right t g, insert d T, insert_subset_insert d hTS, ?_⟩
        rw [sum_insert (fun hmem => hd (hTS hmem)), hTsum]
        omega
      · obtain ⟨s, hs1, hs2, T, hTS, hTsum⟩ := hgap (t - d) (by omega)
        refine ⟨s + d, by omega, by omega, insert d T, insert_subset_insert d hTS, ?_⟩
        rw [sum_insert (fun hmem => hd (hTS hmem)), hTsum]
        ring

private lemma covers_union_mul {S₀ S₁ : Finset ℕ} {L g p : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (h0 : Covers S₀ L g) (h1 : Covers S₁ L g)
    (hdisj : Disjoint S₀ (S₁.image (p * ·)))
    (hpbound : p * (g + 1) ≤ (∑ x ∈ S₀, x) - 2 * L + 1) :
    Covers (S₀ ∪ S₁.image (p * ·)) L g := by
  unfold Covers at h0 h1 ⊢
  set P₀ := ∑ x ∈ S₀, x
  set P₁ := ∑ x ∈ S₁, x
  obtain ⟨hP0, hmid0, hgap0⟩ := h0
  obtain ⟨_, _, hgap1⟩ := h1
  change 2 * L ≤ P₀ at hP0
  change p * (g + 1) ≤ P₀ - 2 * L + 1 at hpbound
  have hinj : Function.Injective (p * ·) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hab
  have himg_sum : ∑ x ∈ S₁.image (p * ·), x = p * P₁ := by
    rw [sum_image (fun a _ b _ h => hinj h), ← mul_sum]
  have hP' : ∑ x ∈ S₀ ∪ S₁.image (p * ·), x = P₀ + p * P₁ := by
    rw [sum_union hdisj, himg_sum]
  have combine : ∀ {v u : ℕ}, SubsetSum S₀ v → SubsetSum S₁ u →
      SubsetSum (S₀ ∪ S₁.image (p * ·)) (v + p * u) := by
    rintro v u ⟨T₀, hT₀, hs₀⟩ ⟨T₁, hT₁, hs₁⟩
    have hdisjT : Disjoint T₀ (T₁.image (p * ·)) :=
      Disjoint.mono hT₀ (image_subset_image hT₁) hdisj
    refine ⟨T₀ ∪ T₁.image (p * ·), union_subset_union hT₀ (image_subset_image hT₁), ?_⟩
    rw [sum_union hdisjT, sum_image (fun a _ b _ h => hinj h), ← mul_sum, hs₀, hs₁]
  have hmid' : ∀ t, L ≤ t → t ≤ P₀ + p * P₁ - L → SubsetSum (S₀ ∪ S₁.image (p * ·)) t := by
    intro t ht1 ht2
    by_cases hle0 : t ≤ P₀ - L
    · exact subsetSum_mono subset_union_left (hmid0 t ht1 hle0)
    · set q := (t - L) / p
      by_cases hq : q ≤ P₁
      · obtain ⟨u, hu1, hu2, hSu⟩ := hgap1 q hq
        have hpu_le : p * u ≤ t - L := by
          have h1' : p * q ≤ t - L := Nat.mul_div_le (t - L) p
          exact (Nat.mul_le_mul_left p hu1).trans h1'
        have htl_lt : t - L < p * q + p := by
          have hdm : p * q + (t - L) % p = t - L := Nat.div_add_mod (t - L) p
          have hml := Nat.mod_lt (t - L) (by omega : 0 < p)
          omega
        have hv1 : L ≤ t - p * u := by omega
        have hv2 : t - p * u ≤ P₀ - L := by
          have h1' : p * q ≤ p * u + p * g := by
            have := Nat.mul_le_mul_left p hu2
            linarith
          have h2' : p * g + p = p * (g + 1) := by ring
          have hLP0 : L ≤ P₀ := by omega
          omega
        have := combine (hmid0 (t - p * u) hv1 hv2) hSu
        rwa [Nat.sub_add_cancel (by omega)] at this
      · have hqgt : P₁ + 1 ≤ q := by omega
        have hpP1 : p * P₁ + p ≤ t - L := by
          have h1' : p * (P₁ + 1) ≤ p * q := Nat.mul_le_mul_left p hqgt
          have h2' : p * q ≤ t - L := Nat.mul_div_le (t - L) p
          linarith
        have hv1 : L ≤ t - p * P₁ := by omega
        have hv2 : t - p * P₁ ≤ P₀ - L := by omega
        have := combine (hmid0 (t - p * P₁) hv1 hv2) (subsetSum_self S₁)
        rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨by rw [hP']; omega, ?_, ?_⟩
  · intro t ht1 ht2
    rw [hP'] at ht2
    exact hmid' t ht1 ht2
  · intro t ht
    rw [hP'] at ht
    by_cases hle0 : t ≤ P₀
    · obtain ⟨s, hs1, hs2, hs3⟩ := hgap0 t hle0
      exact ⟨s, hs1, hs2, subsetSum_mono subset_union_left hs3⟩
    · by_cases hle1 : t ≤ P₀ + p * P₁ - L
      · exact ⟨t, le_rfl, Nat.le_add_right t g, hmid' t (by omega) hle1⟩
      · have htge : p * P₁ ≤ t := by omega
        obtain ⟨s₀, hs1, hs2, hs3⟩ := hgap0 (t - p * P₁) (by omega)
        refine ⟨s₀ + p * P₁, by omega, by omega, combine hs3 (subsetSum_self S₁)⟩

/-! ### Section 2: Proper-divisor sums and prime-power extensions -/

private lemma dvd_mul_decomp {a b x : ℕ} (hcop : Nat.Coprime a b) (h : x ∣ a * b) :
    ∃ u v, u ∣ a ∧ v ∣ b ∧ x = u * v := by
  refine ⟨Nat.gcd x a, Nat.gcd x b, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _, ?_⟩
  have h1 : Nat.gcd x a * Nat.gcd x b = Nat.gcd x (a * b) := (hcop.gcd_mul x).symm
  rw [h1, Nat.gcd_eq_left h]

private lemma dvd_prime_pow_iff {p e x : ℕ} (hp : p.Prime) :
    x ∣ p ^ e ↔ ∃ j ≤ e, x = p ^ j := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact Nat.pow_dvd_pow p hj

private lemma sum_properDivisors_eq (n : ℕ) :
    ∑ d ∈ n.properDivisors, d = (∑ d ∈ n.divisors, d) - n := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

private def mulChain (S₀ : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => S₀
  | k + 1 => S₀ ∪ (mulChain S₀ p k).image (p * ·)

private def insPowChain (S₀ : Finset ℕ) (m p : ℕ) : ℕ → Finset ℕ
  | 0 => S₀
  | r + 1 => insert (m * p ^ r) (insPowChain S₀ m p r)

private lemma covers_mul_prime_pow {m p e L g : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (he : 1 ≤ e)
    (hC : Covers m.properDivisors L g)
    (hpbound : p * (g + 1) ≤ (∑ x ∈ m.properDivisors, x) - 2 * L + 1)
    (hmP : m ≤ 2 * ∑ x ∈ m.properDivisors, x) :
    Covers (m * p ^ e).properDivisors L g := by
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  let S := mulChain m.properDivisors p
  have hS_mem : ∀ k x, x ∈ S k ↔ ∃ j ≤ k, ∃ d ∈ m.properDivisors, x = p ^ j * d := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [S, mulChain]
      constructor
      · intro hx; exact ⟨0, le_rfl, x, hx, by simp⟩
      · rintro ⟨j, hj, d, hd, rfl⟩
        have : j = 0 := Nat.le_zero.mp hj; subst this; simpa using hd
    | succ k ih =>
      intro x
      simp only [S, mulChain, mem_union, mem_image, ih]
      constructor
      · rintro (hx | ⟨y, ⟨j, hj, d, hd, rfl⟩, rfl⟩)
        · exact ⟨0, Nat.zero_le _, x, hx, by simp⟩
        · exact ⟨j + 1, Nat.succ_le_succ hj, d, hd, by rw [pow_succ', mul_assoc]⟩
      · rintro ⟨j, hj, d, hd, rfl⟩
        rcases j with _ | j
        · left; simpa using hd
        · right
          exact ⟨p ^ j * d, ⟨j, Nat.le_of_succ_le_succ hj, d, hd, rfl⟩, by rw [pow_succ', mul_assoc]⟩
  have hS_disj : ∀ k, Disjoint m.properDivisors ((S k).image (p * ·)) := by
    intro k
    rw [disjoint_left]
    intro x hx hy
    rw [mem_image] at hy
    obtain ⟨y, _, rfl⟩ := hy
    have hdvd : p * y ∣ m := (Nat.mem_properDivisors.mp hx).1
    exact hndvd (dvd_trans (dvd_mul_right p y) hdvd)
  have hS_cov : ∀ k, Covers (S k) L g := by
    intro k
    induction k with
    | zero => exact hC
    | succ k ih =>
      exact covers_union_mul hL hp.one_lt.le hC ih (hS_disj k) hpbound
  have hS_sum : ∀ k, ∑ x ∈ S k, x = (∑ j ∈ range (k + 1), p ^ j) * ∑ x ∈ m.properDivisors, x := by
    intro k
    induction k with
    | zero => simp [S, mulChain]
    | succ k ih =>
      have hinj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
      change ∑ x ∈ m.properDivisors ∪ (S k).image (p * ·), x = _
      rw [sum_union (hS_disj k), sum_image (fun a _ b _ h => hinj h), ← mul_sum, ih]
      have hgeom : ∑ j ∈ range (k + 2), p ^ j = 1 + p * ∑ j ∈ range (k + 1), p ^ j := by
        rw [sum_range_succ', pow_zero, add_comm, mul_sum]
        congr 1; apply sum_congr rfl; intro i _; rw [pow_succ']
      rw [hgeom]; ring
  let T := insPowChain (S e) m p
  have hT_mem : ∀ r x, x ∈ T r ↔ x ∈ S e ∨ ∃ j < r, x = m * p ^ j := by
    intro r
    induction r with
    | zero => intro x; simp [T, insPowChain]
    | succ r ih =>
      intro x
      simp only [T, insPowChain, mem_insert, ih]
      constructor
      · rintro (rfl | hx | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨r, Nat.lt_succ_self r, rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · rintro (hx | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl hx)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
          · exact Or.inl rfl
  have hmp_not_S : ∀ j, m * p ^ j ∉ S e := by
    intro j hmem
    rw [hS_mem] at hmem
    obtain ⟨k, _, d, hd, heq⟩ := hmem
    have hcop' : Nat.Coprime m (p ^ k) := hcop.pow_right k
    have hmdvd : m ∣ p ^ k * d := ⟨p ^ j, heq.symm⟩
    have hm_dvd_d : m ∣ d := hcop'.dvd_of_dvd_mul_left hmdvd
    have hdlt : d < m := (Nat.mem_properDivisors.mp hd).2
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hm
    exact not_lt_of_ge (Nat.le_of_dvd hdpos hm_dvd_d) hdlt
  have hmp_not_T : ∀ r, m * p ^ r ∉ T r := by
    intro r hmem
    rw [hT_mem] at hmem
    rcases hmem with hS | ⟨j, hj, heq⟩
    · exact hmp_not_S r hS
    · have hp_eq : p ^ r = p ^ j := Nat.eq_of_mul_eq_mul_left hm heq
      have : r = j := Nat.pow_right_injective hp.two_le hp_eq
      omega
  have hT_sum : ∀ r, ∑ x ∈ T r, x =
      (∑ x ∈ S e, x) + ∑ j ∈ range r, m * p ^ j := by
    intro r
    induction r with
    | zero => simp [T, insPowChain]
    | succ r ih =>
      change ∑ x ∈ insert (m * p ^ r) (T r), x = _
      rw [sum_insert (hmp_not_T r), ih, sum_range_succ]
      ring
  have hT_cov : ∀ r ≤ e, Covers (T r) L g := by
    intro r hr
    induction r with
    | zero => exact hS_cov e
    | succ r ih =>
      have hcov_r := ih (Nat.le_of_succ_le hr)
      change Covers (insert (m * p ^ r) (T r)) L g
      apply covers_insert hL hcov_r (hmp_not_T r)
      rw [hT_sum r, hS_sum e]
      set P := ∑ x ∈ m.properDivisors, x
      have hP0 : 2 * L ≤ P := hC.1
      have hpe_ge : p ^ e + 1 ≤ ∑ j ∈ range (e + 1), p ^ j := by
        have h0 : (0 : ℕ) ∈ range (e + 1) := mem_range.mpr (by omega)
        have he' : e ∈ range (e + 1) := mem_range.mpr (by omega)
        have hne : (0 : ℕ) ≠ e := by omega
        have hsub : ({0, e} : Finset ℕ) ⊆ range (e + 1) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hle := sum_le_sum_of_subset (f := fun j => p ^ j) hsub
        rw [sum_pair hne, pow_zero] at hle
        omega
      have hpr_le : p ^ r * p ≤ p ^ e := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right hp.pos hr
      have h2p : 2 ≤ p := hp.two_le
      have hmp_le : m * p ^ r ≤ p ^ e * P := by
        calc m * p ^ r ≤ (2 * P) * p ^ r := Nat.mul_le_mul_right _ hmP
          _ = P * (2 * p ^ r) := by ring
          _ ≤ P * (p * p ^ r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2p)
          _ = P * (p ^ r * p) := by ring
          _ ≤ P * p ^ e := Nat.mul_le_mul_left _ hpr_le
          _ = p ^ e * P := by ring
      have hSge : p ^ e * P + P ≤ (∑ j ∈ range (e + 1), p ^ j) * P := by
        calc p ^ e * P + P = (p ^ e + 1) * P := by ring
          _ ≤ (∑ j ∈ range (e + 1), p ^ j) * P := Nat.mul_le_mul_right _ hpe_ge
      omega
  have hTeq : T e = (m * p ^ e).properDivisors := by
    ext x
    rw [hT_mem, Nat.mem_properDivisors]
    constructor
    · rintro (hS | ⟨j, hj, rfl⟩)
      · rw [hS_mem] at hS
        obtain ⟨j, hj, d, hd, rfl⟩ := hS
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        refine ⟨?_, ?_⟩
        · rw [mul_comm]
          exact Nat.mul_dvd_mul hd1 (Nat.pow_dvd_pow p hj)
        · calc p ^ j * d = d * p ^ j := mul_comm _ _
            _ < m * p ^ j := Nat.mul_lt_mul_of_pos_right hd2 (pow_pos hp.pos j)
            _ ≤ m * p ^ e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj)
      · refine ⟨Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p hj.le), ?_⟩
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt hj) hm
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨d, q, hddvd, hqdvd, rfl⟩ := dvd_mul_decomp (hcop.pow_right e) hdvd
      obtain ⟨j, hj, rfl⟩ := (dvd_prime_pow_iff hp).mp hqdvd
      have hdle : d ≤ m := Nat.le_of_dvd hm hddvd
      by_cases hdm : d = m
      · subst hdm
        right
        refine ⟨j, ?_, rfl⟩
        by_contra! hje
        have hjeq : j = e := by omega
        subst hjeq
        exact lt_irrefl _ hlt
      · left
        rw [hS_mem]
        exact ⟨j, hj, d, Nat.mem_properDivisors.mpr ⟨hddvd, lt_of_le_of_ne hdle hdm⟩, mul_comm _ _⟩
  rw [← hTeq]
  exact hT_cov e le_rfl


private def reachMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := reachMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit_reachMask {ds : List ℕ} (hnd : ds.Nodup) :
    ∀ t, (reachMask ds).testBit t = true → SubsetSum ds.toFinset t := by
  induction ds with
  | nil =>
    intro t ht
    rcases t with _ | t
    · exact ⟨∅, empty_subset _, sum_empty⟩
    · simp only [reachMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
      omega
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hd_not, hnd'⟩ := hnd
    intro t ht
    simp only [reachMask, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht1 | ht2
    · obtain ⟨T, hT, hsum⟩ := ih hnd' t ht1
      refine ⟨T, hT.trans (fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hx))), hsum⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht2
      obtain ⟨hdt, ht2'⟩ := ht2
      obtain ⟨T, hT, hsum⟩ := ih hnd' (t - d) ht2'
      have hdT : d ∉ T := fun hmem => hd_not (List.mem_toFinset.mp (hT hmem))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hT hx))
      · rw [sum_insert hdT, hsum]; omega


/-! ### Section 4: Analytical induction on `3^e3 * 11^e11 * 17^e17` -/

private lemma geom_sum_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rwa [Nat.sub_add_cancel hp] at h

private lemma sum_divisors_prime_pow' {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = ∑ i ∈ range (e + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, sum_map]
  rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

-- Helper: inserting a list of distinct elements into S when each element satisfies the insertion bound
private lemma covers_foldl_insert {S : Finset ℕ} {L g : ℕ} (hL : 1 ≤ L) (hC : Covers S L g)
    (xs : List ℕ) (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ S)
    (hstep : ∀ i (hi : i < xs.length),
      xs[i] ≤ (∑ y ∈ S, y) + (xs.take i).sum - 2 * L + 1) :
    Covers (S ∪ xs.toFinset) L g := by
  induction xs generalizing S with
  | nil => simpa using hC
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ S := hdisj a (List.mem_cons_self ..)
    have ha_le : a ≤ (∑ y ∈ S, y) - 2 * L + 1 := by
      have h0 := hstep 0 (by simp)
      simpa using h0
    have hC' : Covers (insert a S) L g := covers_insert hL hC ha_not ha_le
    have hdisj' : ∀ x ∈ xs, x ∉ insert a S := by
      intro x hx hmem
      rw [mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem a hx) hmem
    have hstep' : ∀ i (hi : i < xs.length),
        xs[i] ≤ (∑ y ∈ insert a S, y) + (xs.take i).sum - 2 * L + 1 := by
      intro i hi
      have h' := hstep (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [sum_insert ha_not]
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h'
      omega
    have hres := ih hC' hnd.2 hdisj' hstep'
    have heq : insert a S ∪ xs.toFinset = S ∪ (a :: xs).toFinset := by
      ext x; simp [or_comm, or_left_comm]
    rwa [heq] at hres

/- ### Section 2: Bitmask verification of base `Covers` and small missing sets -/

private def divs97p (p : ℕ) : List ℕ :=
  [1, 3, 7, 9, p, 21, 3 * p, 63, 7 * p, 9 * p, 21 * p]

private def divs949p (p : ℕ) : List ℕ :=
  [1, 3, 7, 9, p, 21, 3 * p, 49, 63, 7 * p, 9 * p, 147, 21 * p, 441, 49 * p, 63 * p, 147 * p]

private def divs97pq (p q : ℕ) : List ℕ :=
  [1, 3, 7, 9, p, q, 21, 3 * p, 3 * q, 63, 7 * p, 7 * q, 9 * p, 9 * q, p * q,
   21 * p, 21 * q, 3 * p * q, 63 * p, 63 * q, 7 * p * q, 9 * p * q, 21 * p * q]

private lemma divs97p_eq {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (divs97p p).toFinset = (9 * 7 * p).properDivisors := by
  have hc37 : Nat.Coprime 9 7 := by decide
  have hc63p : Nat.Coprime (9 * 7) p :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  ext x
  simp only [divs97p, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Nat.mem_properDivisors]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, by have := hp.two_le; omega⟩
    · exact ⟨⟨21 * p, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨9 * p, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨7 * p, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨63, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨3 * p, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨21, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨p, by ring⟩, by have := hp.two_le; nlinarith⟩
    · exact ⟨⟨9, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨7, by ring⟩, by have := hp.two_le; omega⟩
    · exact ⟨⟨3, by ring⟩, by have := hp.two_le; omega⟩
  · rintro ⟨hd, hlt⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hc63p hd
    have hu63 : u = 1 ∨ u = 3 ∨ u = 7 ∨ u = 9 ∨ u = 21 ∨ u = 63 := by
      have hle : u ≤ 63 := Nat.le_of_dvd (by decide) hu
      have hchk : ∀ y ≤ 63, y ∣ 63 → y = 1 ∨ y = 3 ∨ y = 7 ∨ y = 9 ∨ y = 21 ∨ y = 63 := by decide
      exact hchk u hle hu
    have hvp : v = 1 ∨ v = p := (Nat.dvd_prime hp).mp hv
    rcases hu63 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hvp with rfl | rfl <;>
      simp_all <;> omega

private lemma divs949p_eq {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (divs949p p).toFinset = (9 * 49 * p).properDivisors := by
  have hc441p : Nat.Coprime (9 * 49) p :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      ((hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm.pow_left 2)
  ext x
  simp only [divs949p, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Nat.mem_properDivisors]
  constructor
  · have hp2 := hp.two_le
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨147 * p, by ring⟩, by omega⟩
    · exact ⟨⟨63 * p, by ring⟩, by omega⟩
    · exact ⟨⟨49 * p, by ring⟩, by omega⟩
    · exact ⟨⟨441, by ring⟩, by omega⟩
    · exact ⟨⟨21 * p, by ring⟩, by omega⟩
    · exact ⟨⟨147, by ring⟩, by omega⟩
    · exact ⟨⟨9 * p, by ring⟩, by omega⟩
    · exact ⟨⟨7 * p, by ring⟩, by omega⟩
    · exact ⟨⟨63, by ring⟩, by omega⟩
    · exact ⟨⟨49, by ring⟩, by omega⟩
    · exact ⟨⟨3 * p, by ring⟩, by omega⟩
    · exact ⟨⟨21, by ring⟩, by omega⟩
    · exact ⟨⟨p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨9, by ring⟩, by omega⟩
    · exact ⟨⟨7, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
  · rintro ⟨hd, hlt⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hc441p hd
    have hu441 : u = 1 ∨ u = 3 ∨ u = 7 ∨ u = 9 ∨ u = 21 ∨ u = 49 ∨ u = 63 ∨ u = 147 ∨ u = 441 := by
      have hle : u ≤ 441 := Nat.le_of_dvd (by decide) hu
      have hchk : ∀ y ≤ 441, y ∣ 441 →
          y = 1 ∨ y = 3 ∨ y = 7 ∨ y = 9 ∨ y = 21 ∨ y = 49 ∨ y = 63 ∨ y = 147 ∨ y = 441 := by decide +kernel
      exact hchk u hle hu
    have hvp : v = 1 ∨ v = p := (Nat.dvd_prime hp).mp hv
    rcases hu441 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hvp with rfl | rfl <;>
      simp_all <;> omega

private lemma divs97pq_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hpq : p ≠ q) :
    (divs97pq p q).toFinset = (9 * 7 * p * q).properDivisors := by
  have hc63p : Nat.Coprime (9 * 7) p :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  have hc63q : Nat.Coprime (9 * 7) q :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)).symm
  have hcpq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hc63pq : Nat.Coprime (9 * 7 * p) q := hc63q.mul_left hcpq
  ext x
  simp only [divs97pq, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Nat.mem_properDivisors]
  constructor
  · have hp2 := hp.two_le; have hq2 := hq.two_le
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, by nlinarith⟩
    · exact ⟨⟨21 * p * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨9 * p * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨7 * p * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨63 * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨63 * p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨3 * p * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨21 * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨21 * p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨p * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨9 * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨9 * p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨7 * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨7 * p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨63, by ring⟩, by nlinarith⟩
    · exact ⟨⟨3 * q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨3 * p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨21, by ring⟩, by nlinarith⟩
    · exact ⟨⟨q, by ring⟩, by nlinarith⟩
    · exact ⟨⟨p, by ring⟩, by nlinarith⟩
    · exact ⟨⟨9, by ring⟩, by nlinarith⟩
    · exact ⟨⟨7, by ring⟩, by nlinarith⟩
    · exact ⟨⟨3, by ring⟩, by nlinarith⟩
  · rintro ⟨hd, hlt⟩
    obtain ⟨u, w, hu, hw, rfl⟩ := dvd_mul_decomp hc63pq hd
    obtain ⟨a, v, ha, hv, rfl⟩ := dvd_mul_decomp hc63p hu
    have ha63 : a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9 ∨ a = 21 ∨ a = 63 := by
      have hle : a ≤ 63 := Nat.le_of_dvd (by decide) ha
      have hchk : ∀ y ≤ 63, y ∣ 63 → y = 1 ∨ y = 3 ∨ y = 7 ∨ y = 9 ∨ y = 21 ∨ y = 63 := by decide
      exact hchk a hle ha
    have hvp : v = 1 ∨ v = p := (Nat.dvd_prime hp).mp hv
    have hwq : w = 1 ∨ w = q := (Nat.dvd_prime hq).mp hw
    rcases ha63 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hvp with rfl | rfl <;> rcases hwq with rfl | rfl <;>
      simp_all <;> omega

private def checkMaskCoversLoop (mask P L : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, t =>
    let midOk := t < L || t > P - L || mask.testBit t
    let gapOk :=
      mask.testBit t ||
      (t >= 1 && mask.testBit (t - 1)) ||
      (t >= 2 && mask.testBit (t - 2)) ||
      (t >= 3 && mask.testBit (t - 3))
    midOk && gapOk && checkMaskCoversLoop mask P L fuel (t + 1)

private def checkCoversBase (ds : List ℕ) (P L : ℕ) : Bool :=
  let mask := reachMask ds
  2 * L <= P && checkMaskCoversLoop mask P L (P + 1) 0

private lemma checkMaskCoversLoop_sound {mask P L : ℕ} :
    ∀ fuel t0, checkMaskCoversLoop mask P L fuel t0 = true →
      ∀ t, t0 ≤ t → t < t0 + fuel →
        (L ≤ t → t ≤ P - L → mask.testBit t = true) ∧
        (∃ k ≤ 3, k ≤ t ∧ mask.testBit (t - k) = true) := by
  intro fuel
  induction fuel with
  | zero => intro t0 _ t h1 h2; omega
  | succ fuel ih =>
    intro t0 hloop t ht1 ht2
    simp only [checkMaskCoversLoop, Bool.and_eq_true] at hloop
    obtain ⟨⟨hmid, hgap⟩, hrest⟩ := hloop
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
    · refine ⟨?_, ?_⟩
      · intro h1 h2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hmid
        rcases hmid with (h | h) | h <;> first | omega | exact h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgap
        rcases hgap with ((h0 | ⟨h1, hb1⟩) | ⟨h2, hb2⟩) | ⟨h3, hb3⟩
        · exact ⟨0, by omega, by omega, by simpa using h0⟩
        · exact ⟨1, by omega, h1, hb1⟩
        · exact ⟨2, by omega, h2, hb2⟩
        · exact ⟨3, by omega, h3, hb3⟩
    · exact ih (t0 + 1) hrest t (by omega) (by omega)

private lemma covers_of_checkCoversBase {ds : List ℕ} {P L : ℕ}
    (hnd : ds.Nodup) (hsum : ∑ d ∈ ds.toFinset, d = P)
    (hchk : checkCoversBase ds P L = true) : Covers ds.toFinset L 3 := by
  simp only [checkCoversBase, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨h2L, hloop⟩ := hchk
  have hall := checkMaskCoversLoop_sound (P + 1) 0 hloop
  refine ⟨by rw [hsum]; exact h2L, ?_, ?_⟩
  · intro t ht1 ht2
    rw [hsum] at ht2
    have hbit := (hall t (by omega) (by omega)).1 ht1 ht2
    exact subsetSum_of_testBit_reachMask hnd t hbit
  · intro t ht
    rw [hsum] at ht
    obtain ⟨k, hk3, hkt, hbit⟩ := (hall t (by omega) (by omega)).2
    exact ⟨t - k, by omega, by omega, subsetSum_of_testBit_reachMask hnd (t - k) hbit⟩

private lemma base693_covers : Covers (9 * 7 * 11 : ℕ).properDivisors 60 3 := by
  rw [← divs97p_eq (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 555) (by decide) (by decide) (by decide +kernel)

private lemma base819_covers : Covers (9 * 7 * 13 : ℕ).properDivisors 79 3 := by
  rw [← divs97p_eq (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 637) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma base7497_covers : Covers (9 * 49 * 17 : ℕ).properDivisors 45 3 := by
  rw [← divs949p_eq (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 5841) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma base8379_covers : Covers (9 * 49 * 19 : ℕ).properDivisors 56 3 := by
  rw [← divs949p_eq (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 6441) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma base20349_covers : Covers (9 * 7 * 17 * 19 : ℕ).properDivisors 16 3 := by
  rw [← divs97pq_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 17091) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma base24633_covers : Covers (9 * 7 * 17 * 23 : ℕ).properDivisors 16 3 := by
  rw [← divs97pq_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 20295) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma base27531_covers : Covers (9 * 7 * 19 * 23 : ℕ).properDivisors 19 3 := by
  rw [← divs97pq_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact covers_of_checkCoversBase (P := 22389) (by decide) (by decide) (by decide +kernel)

private def checkSmall79 (p q : ℕ) (bad : List ℕ) : Bool :=
  let ds := (divs97pq p q).filter (· < 79)
  let mask := reachMask ds
  (List.range 79).all fun t => bad.contains t || mask.testBit t

private lemma small79_subsetSum {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hpq : p ≠ q)
    {bad : List ℕ} (hnd : ((divs97pq p q).filter (· < 79)).Nodup)
    (hchk : checkSmall79 p q bad = true) {t : ℕ} (ht : t < 79) (hnb : t ∉ bad) :
    SubsetSum (9 * 7 * p * q).properDivisors t := by
  simp only [checkSmall79] at hchk
  have hmem := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
  have hbit : (reachMask ((divs97pq p q).filter (· < 79))).testBit t = true :=
    hmem.resolve_left hnb
  have hsub := subsetSum_of_testBit_reachMask hnd t hbit
  rw [← divs97pq_eq hp hq hp3 hp7 hq3 hq7 hpq]
  exact subsetSum_mono (fun x hx => List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hx))) hsub

private def badOf (p q : ℕ) : List ℕ :=
  if p == 11 then
    if q <= 23 then [2, 5, 6] else [2, 5, 6, 26]
  else if p == 13 then
    if q == 17 then [2, 5, 6, 15]
    else if q <= 23 then [2, 5, 6, 15, 18]
    else if q == 29 then [2, 5, 6, 15, 18, 27]
    else [2, 5, 6, 15, 18, 27, 36]
  else if p == 17 then
    if q <= 23 then [2, 5, 6, 14, 15]
    else [2, 5, 6, 14, 15, 23, 35, 43, 44]
  else [2, 5, 6, 14, 15, 18]

private def allValidPairs : List (ℕ × ℕ) :=
  [(11, 13), (11, 17), (11, 19), (11, 23), (11, 29), (11, 31), (11, 37), (11, 41), (11, 43),
   (13, 17), (13, 19), (13, 23), (13, 29), (13, 31), (13, 37),
   (17, 19), (17, 23), (17, 29), (19, 23), (19, 29)]

private lemma all_small79_verified :
    allValidPairs.all (fun pq =>
      checkSmall79 pq.1 pq.2 (badOf pq.1 pq.2) && ((divs97pq pq.1 pq.2).filter (· < 79)).Nodup) = true := by
  decide +kernel

private lemma small79_of_mem {p q : ℕ} (hmem : (p, q) ∈ allValidPairs)
    (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7)
    (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hpq : p ≠ q)
    {t : ℕ} (ht : t < 79) (hnb : t ∉ badOf p q) :
    SubsetSum (9 * 7 * p * q).properDivisors t := by
  have hall := List.all_eq_true.mp all_small79_verified (p, q) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact small79_subsetSum hp hq hp3 hp7 hq3 hq7 hpq hall.2 hall.1 ht hnb


/- ### Section 3: Unified analytical inductions for `Covers` -/

private lemma sum_divisors_mul_ge {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (∑ d ∈ a.divisors, d) * b ≤ (∑ d ∈ (a * b).divisors, d) := by
  rw [sum_divisors_mul_coprime hcop]
  have h1 : b ≤ ∑ d ∈ b.divisors, d :=
    single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hb.ne'⟩)
  exact Nat.mul_le_mul_left _ h1

private lemma sum_properDivisors_mul_ge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (∑ d ∈ a.properDivisors, d) * b ≤ ∑ d ∈ (a * b).properDivisors, d := by
  have h1 := sum_divisors_mul_ge ha hb hcop
  have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := a)
  have h3 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := a * b)
  nlinarith

private lemma prop_ratio_9_pow7_powp {p e7 ep : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7)
    (hp19 : p ≤ 19) (he7 : 1 ≤ e7) (hep : 1 ≤ ep)
    (hcase : p ≤ 13 ∨ 2 ≤ e7) :
    76 * (9 * 7 ^ e7 * p ^ ep) ≤ 100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).properDivisors, d := by
  have hc97 : Nat.Coprime 9 (7 ^ e7) := (by decide : Nat.Coprime 9 7).pow_right e7
  have hc3p : Nat.Coprime 3 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
  have hc7p : Nat.Coprime 7 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  have hc_all : Nat.Coprime (9 * 7 ^ e7) (p ^ ep) :=
    ((hc3p.pow_left 2).mul_left (hc7p.pow_left e7)).pow_right ep
  have hsig : ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d =
      13 * (∑ i ∈ range (e7 + 1), 7 ^ i) * (∑ i ∈ range (ep + 1), p ^ i) := by
    rw [sum_divisors_mul_coprime hc_all, sum_divisors_mul_coprime hc97,
        show (9 : ℕ) = 3 ^ 2 by norm_num, sum_divisors_prime_pow' Nat.prime_three 2,
        sum_divisors_prime_pow' (by decide : Nat.Prime 7) e7, sum_divisors_prime_pow' hp ep]
    have h13 : ∑ i ∈ range 3, 3 ^ i = 13 := by decide
    rw [h13]
  have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 9 * 7 ^ e7 * p ^ ep)
  have hp_ge : p ^ ep * (p + 1) ≤ p * ∑ i ∈ range (ep + 1), p ^ i := by
    have h1 : p ^ (ep - 1) + p ^ ep ≤ ∑ i ∈ range (ep + 1), p ^ i := by
      have hne : ep - 1 ≠ ep := by omega
      have hsub : ({ep - 1, ep} : Finset ℕ) ⊆ range (ep + 1) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
      have := sum_le_sum_of_subset (f := fun i => p ^ i) hsub
      rwa [sum_pair hne] at this
    have hsplit : p * p ^ (ep - 1) = p ^ ep := by
      have : ep = (ep - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc p ^ ep * (p + 1) = p * p ^ (ep - 1) + p * p ^ ep := by rw [hsplit]; ring
      _ = p * (p ^ (ep - 1) + p ^ ep) := by ring
      _ ≤ p * ∑ i ∈ range (ep + 1), p ^ i := Nat.mul_le_mul_left p h1
  rcases hcase with hp13 | he7_2
  · have h7_ge : 8 * 7 ^ e7 ≤ 7 * ∑ i ∈ range (e7 + 1), 7 ^ i := by
      have h1 : 7 ^ (e7 - 1) + 7 ^ e7 ≤ ∑ i ∈ range (e7 + 1), 7 ^ i := by
        have hne : e7 - 1 ≠ e7 := by omega
        have hsub : ({e7 - 1, e7} : Finset ℕ) ⊆ range (e7 + 1) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset (f := fun i => 7 ^ i) hsub
        rwa [sum_pair hne] at this
      have hsplit : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by
        have : e7 = (e7 - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      linarith
    have hmul : (8 * 7 ^ e7) * (p ^ ep * (p + 1)) ≤
        (7 * ∑ i ∈ range (e7 + 1), 7 ^ i) * (p * ∑ i ∈ range (ep + 1), p ^ i) :=
      Nat.mul_le_mul h7_ge hp_ge
    have h176 : 176 * (9 * 7 * p) ≤ 100 * (13 * 8 * (p + 1)) := by omega
    have hpos : 0 < 7 ^ e7 * p ^ ep := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)
    have hstep1 : 176 * (7 * p) * (9 * 7 ^ e7 * p ^ ep) ≤
        100 * (7 * p) * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d := by
      rw [hsig]
      calc 176 * (7 * p) * (9 * 7 ^ e7 * p ^ ep)
          = (176 * (9 * 7 * p)) * (7 ^ e7 * p ^ ep) := by ring
        _ ≤ (100 * (13 * 8 * (p + 1))) * (7 ^ e7 * p ^ ep) := Nat.mul_le_mul_right _ h176
        _ = 100 * 13 * ((8 * 7 ^ e7) * (p ^ ep * (p + 1))) := by ring
        _ ≤ 100 * 13 * ((7 * ∑ i ∈ range (e7 + 1), 7 ^ i) * (p * ∑ i ∈ range (ep + 1), p ^ i)) :=
            Nat.mul_le_mul_left _ hmul
        _ = 100 * (7 * p) * (13 * (∑ i ∈ range (e7 + 1), 7 ^ i) * (∑ i ∈ range (ep + 1), p ^ i)) := by ring
    have hstep2 : 176 * (9 * 7 ^ e7 * p ^ ep) ≤ 100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d := by
      have h7p : 0 < 7 * p := Nat.mul_pos (by decide) hp.pos
      have : (7 * p) * (176 * (9 * 7 ^ e7 * p ^ ep)) ≤ (7 * p) * (100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this h7p
    omega
  · have h7_ge : 57 * 7 ^ e7 ≤ 49 * ∑ i ∈ range (e7 + 1), 7 ^ i := by
      have h1 : 7 ^ (e7 - 2) + 7 ^ (e7 - 1) + 7 ^ e7 ≤ ∑ i ∈ range (e7 + 1), 7 ^ i := by
        have hsub : ({e7 - 2, e7 - 1, e7} : Finset ℕ) ⊆ range (e7 + 1) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
        have := sum_le_sum_of_subset (f := fun i => 7 ^ i) hsub
        rw [sum_insert (by simp; omega), sum_pair (by omega)] at this
        omega
      have hs1 : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by
        have : e7 = (e7 - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have hs2 : 49 * 7 ^ (e7 - 2) = 7 ^ e7 := by
        have : e7 = (e7 - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        norm_num; ring
      linarith
    have hmul : (57 * 7 ^ e7) * (p ^ ep * (p + 1)) ≤
        (49 * ∑ i ∈ range (e7 + 1), 7 ^ i) * (p * ∑ i ∈ range (ep + 1), p ^ i) :=
      Nat.mul_le_mul h7_ge hp_ge
    have h176 : 176 * (9 * 49 * p) ≤ 100 * (13 * 57 * (p + 1)) := by omega
    have hstep1 : 176 * (49 * p) * (9 * 7 ^ e7 * p ^ ep) ≤
        100 * (49 * p) * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d := by
      rw [hsig]
      calc 176 * (49 * p) * (9 * 7 ^ e7 * p ^ ep)
          = (176 * (9 * 49 * p)) * (7 ^ e7 * p ^ ep) := by ring
        _ ≤ (100 * (13 * 57 * (p + 1))) * (7 ^ e7 * p ^ ep) := Nat.mul_le_mul_right _ h176
        _ = 100 * 13 * ((57 * 7 ^ e7) * (p ^ ep * (p + 1))) := by ring
        _ ≤ 100 * 13 * ((49 * ∑ i ∈ range (e7 + 1), 7 ^ i) * (p * ∑ i ∈ range (ep + 1), p ^ i)) :=
            Nat.mul_le_mul_left _ hmul
        _ = 100 * (49 * p) * (13 * (∑ i ∈ range (e7 + 1), 7 ^ i) * (∑ i ∈ range (ep + 1), p ^ i)) := by ring
    have hstep2 : 176 * (9 * 7 ^ e7 * p ^ ep) ≤ 100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d := by
      have h49p : 0 < 49 * p := Nat.mul_pos (by decide) hp.pos
      have : (49 * p) * (176 * (9 * 7 ^ e7 * p ^ ep)) ≤ (49 * p) * (100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep).divisors, d) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this h49p
    omega

private lemma prop_ratio_9_7_powp_powq {p q ep eq_ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hpq : p ≠ q)
    (hp19 : p ≤ 19) (hq23 : q ≤ 23) (hep : 1 ≤ ep) (heq : 1 ≤ eq_) :
    80 * (9 * 7 * p ^ ep * q ^ eq_) ≤ 100 * ∑ d ∈ (9 * 7 * p ^ ep * q ^ eq_).properDivisors, d := by
  have hc3p : Nat.Coprime 3 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
  have hc7p : Nat.Coprime 7 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  have hc3q : Nat.Coprime 3 q :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).symm
  have hc7q : Nat.Coprime 7 q :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)).symm
  have hcpq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hc63p : Nat.Coprime (9 * 7) (p ^ ep) :=
    ((hc3p.pow_left 2).mul_left hc7p).pow_right ep
  have hc_all : Nat.Coprime (9 * 7 * p ^ ep) (q ^ eq_) :=
    (((hc3q.pow_left 2).mul_left hc7q).mul_left (hcpq.pow_left ep)).pow_right eq_
  have hsig : ∑ d ∈ (9 * 7 * p ^ ep * q ^ eq_).divisors, d =
      104 * (∑ i ∈ range (ep + 1), p ^ i) * (∑ i ∈ range (eq_ + 1), q ^ i) := by
    rw [sum_divisors_mul_coprime hc_all, sum_divisors_mul_coprime hc63p,
        sum_divisors_mul_coprime (by decide : Nat.Coprime 9 7),
        show (9 : ℕ) = 3 ^ 2 by norm_num, sum_divisors_prime_pow' Nat.prime_three 2,
        show (7 : ℕ) = 7 ^ 1 by norm_num, sum_divisors_prime_pow' (by decide : Nat.Prime 7) 1,
        sum_divisors_prime_pow' hp ep, sum_divisors_prime_pow' hq eq_]
    have h13 : ∑ i ∈ range 3, 3 ^ i = 13 := by decide
    have h8 : ∑ i ∈ range 2, 7 ^ i = 8 := by decide
    rw [h13, h8]
  have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 9 * 7 * p ^ ep * q ^ eq_)
  have hp_ge : p ^ ep * (p + 1) ≤ p * ∑ i ∈ range (ep + 1), p ^ i := by
    have h1 : p ^ (ep - 1) + p ^ ep ≤ ∑ i ∈ range (ep + 1), p ^ i := by
      have hsub : ({ep - 1, ep} : Finset ℕ) ⊆ range (ep + 1) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
      have := sum_le_sum_of_subset (f := fun i => p ^ i) hsub
      rwa [sum_pair (by omega)] at this
    have hsplit : p * p ^ (ep - 1) = p ^ ep := by
      have : ep = (ep - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc p ^ ep * (p + 1) = p * p ^ (ep - 1) + p * p ^ ep := by rw [hsplit]; ring
      _ = p * (p ^ (ep - 1) + p ^ ep) := by ring
      _ ≤ p * ∑ i ∈ range (ep + 1), p ^ i := Nat.mul_le_mul_left p h1
  have hq_ge : q ^ eq_ * (q + 1) ≤ q * ∑ i ∈ range (eq_ + 1), q ^ i := by
    have h1 : q ^ (eq_ - 1) + q ^ eq_ ≤ ∑ i ∈ range (eq_ + 1), q ^ i := by
      have hsub : ({eq_ - 1, eq_} : Finset ℕ) ⊆ range (eq_ + 1) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
      have := sum_le_sum_of_subset (f := fun i => q ^ i) hsub
      rwa [sum_pair (by omega)] at this
    have hsplit : q * q ^ (eq_ - 1) = q ^ eq_ := by
      have : eq_ = (eq_ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc q ^ eq_ * (q + 1) = q * q ^ (eq_ - 1) + q * q ^ eq_ := by rw [hsplit]; ring
      _ = q * (q ^ (eq_ - 1) + q ^ eq_) := by ring
      _ ≤ q * ∑ i ∈ range (eq_ + 1), q ^ i := Nat.mul_le_mul_left q h1
  have hmul := Nat.mul_le_mul hp_ge hq_ge
  have h180 : 180 * (63 * p * q) ≤ 100 * (104 * (p + 1) * (q + 1)) := by nlinarith
  have hstep1 : 180 * (p * q) * (9 * 7 * p ^ ep * q ^ eq_) ≤
      100 * (p * q) * ∑ d ∈ (9 * 7 * p ^ ep * q ^ eq_).divisors, d := by
    rw [hsig]
    calc 180 * (p * q) * (9 * 7 * p ^ ep * q ^ eq_)
        = (180 * (63 * p * q)) * (p ^ ep * q ^ eq_) := by ring
      _ ≤ (100 * (104 * (p + 1) * (q + 1))) * (p ^ ep * q ^ eq_) := Nat.mul_le_mul_right _ h180
      _ = 100 * 104 * ((p ^ ep * (p + 1)) * (q ^ eq_ * (q + 1))) := by ring
      _ ≤ 100 * 104 * ((p * ∑ i ∈ range (ep + 1), p ^ i) * (q * ∑ i ∈ range (eq_ + 1), q ^ i)) :=
          Nat.mul_le_mul_left _ hmul
      _ = 100 * (p * q) * (104 * (∑ i ∈ range (ep + 1), p ^ i) * (∑ i ∈ range (eq_ + 1), q ^ i)) := by ring
  have hstep2 : 180 * (9 * 7 * p ^ ep * q ^ eq_) ≤ 100 * ∑ d ∈ (9 * 7 * p ^ ep * q ^ eq_).divisors, d := by
    have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have : (p * q) * (180 * (9 * 7 * p ^ ep * q ^ eq_)) ≤ (p * q) * (100 * ∑ d ∈ (9 * 7 * p ^ ep * q ^ eq_).divisors, d) := by
      linarith
    exact Nat.le_of_mul_le_mul_left this hpq_pos
  omega

-- Standalone arithmetic helpers for Section 3 inductions (zero `set`/`let` overhead for `omega`)
private lemma step1_bounds {P m q7 pq7 p L : ℕ}
    (hm : 693 ≤ m) (hL : L ≤ 79) (hp11 : 11 ≤ p) (hp19 : p ≤ 19)
    (hP : 76 * m ≤ 100 * P) (hpq : pq7 = p * q7) (hrel : 9 * pq7 = 7 * m) :
    (q7 ≤ P - 2 * L + 1) ∧
    (3 * q7 ≤ P + q7 - 2 * L + 1) ∧
    (9 * q7 ≤ P + (q7 + 3 * q7) - 2 * L + 1) ∧
    (pq7 ≤ P + (q7 + 3 * q7 + 9 * q7) - 2 * L + 1) ∧
    (m ≤ P + (q7 + 3 * q7 + 9 * q7 + pq7) - 2 * L + 1) ∧
    (3 * pq7 ≤ P + (q7 + 3 * q7 + 9 * q7 + pq7 + m) - 2 * L + 1) := by
  have hq7_lo : 11 * q7 ≤ pq7 := by rw [hpq]; exact Nat.mul_le_mul_right q7 hp11
  have hq7_hi : pq7 ≤ 19 * q7 := by rw [hpq]; exact Nat.mul_le_mul_right q7 hp19
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma step2_head_bounds {P m qp L : ℕ}
    (hm : 693 ≤ m) (hL : L ≤ 79) (hP : 76 * m ≤ 100 * P) (hqpm : 63 * qp ≤ 19 * m)
    (hcase : 63 * qp ≤ 13 * m ∨ 441 * qp ≤ 19 * m) :
    (qp ≤ P - 2 * L + 1) ∧ (3 * qp ≤ P + qp - 2 * L + 1) := by
  rcases hcase with h | h <;> refine ⟨by omega, by omega⟩

private lemma step2_row_bounds {P m qp s r L : ℕ}
    (hm : 693 ≤ m) (hL : L ≤ 79) (hP : 76 * m ≤ 100 * P)
    (hsum : 6 * s + 13 * qp = 37 * r) (hr_ge : qp ≤ r) (hr_le : 441 * r ≤ 19 * m) :
    (7 * r ≤ P + s - 2 * L + 1) ∧
    (9 * r ≤ P + s + 7 * r - 2 * L + 1) ∧
    (21 * r ≤ P + s + 7 * r + 9 * r - 2 * L + 1) := by
  refine ⟨by omega, by omega, by omega⟩

private lemma step2_tail_bounds {P m qp s r L : ℕ}
    (hm : 693 ≤ m) (hL : L ≤ 79) (hP : 76 * m ≤ 100 * P)
    (hsum : 6 * s + 13 * qp = 37 * r) (hr_lo : 11 * m ≤ 63 * r) (hr_hi : 63 * r ≤ 19 * m)
    (hqp_le : qp ≤ r) (hcase : 63 * qp ≤ 13 * m ∨ 7 * qp ≤ r) :
    (m ≤ P + s - 2 * L + 1) ∧
    (7 * r ≤ P + s + m - 2 * L + 1) ∧
    (9 * r ≤ P + s + m + 7 * r - 2 * L + 1) ∧
    (21 * r ≤ P + s + m + 7 * r + 9 * r - 2 * L + 1) := by
  rcases hcase with h | h <;> refine ⟨by omega, by omega, by omega, by omega⟩

-- Family A, Step 1: Covers (9 * 7^e7 * p).properDivisors L 3 for all e7 ≥ e7Min
private lemma covers_9_pow7_p {p e7Min L : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hp19 : p ≤ 19) (hL1 : 1 ≤ L) (hL79 : L ≤ 79)
    (he7Min : 1 ≤ e7Min) (hcase : p ≤ 13 ∨ 2 ≤ e7Min)
    (hbase : Covers (9 * 7 ^ e7Min * p).properDivisors L 3) :
    ∀ e7, e7Min ≤ e7 → Covers (9 * 7 ^ e7 * p).properDivisors L 3 := by
  have hp3 : p ≠ 3 := by omega
  have hp7 : p ≠ 7 := by omega
  have hc7p : Nat.Coprime 7 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  intro e7 he7
  induction e7, he7 using Nat.le_induction with
  | base => exact hbase
  | succ e7 he7 ih =>
    set m := 9 * 7 ^ e7 * p
    set q7 := 7 ^ (e7 + 1)
    set P := ∑ d ∈ m.properDivisors, d
    have hP : 76 * m ≤ 100 * P := by
      have h := prop_ratio_9_pow7_powp hp hp3 hp7 hp19 (by omega : 1 ≤ e7) le_rfl
        (hcase.imp id (fun h => le_trans h he7))
      simpa [m, P] using h
    have h7ge : 7 ≤ 7 ^ e7 := calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) (by omega)
    have hm_ge : 693 ≤ m := by
      have : 9 * 7 * 11 ≤ 9 * 7 ^ e7 * p := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h7ge) hp11
      omega
    have hq7_pos : 0 < q7 := by positivity
    have hrel : 9 * (p * q7) = 7 * m := by simp only [m, q7, pow_succ]; ring
    let xs : List ℕ := [q7, 3 * q7, 9 * q7, p * q7, m, 3 * (p * q7)]
    have h7nd_m : ¬ q7 ∣ m := by
      intro hd
      have hcop : Nat.Coprime q7 (9 * p) :=
        ((by decide : Nat.Coprime 7 9).mul_right hc7p).pow_left _
      have hd' : q7 ∣ 7 ^ e7 := hcop.dvd_of_dvd_mul_left (by
        have : m = (9 * p) * 7 ^ e7 := by simp only [m]; ring
        rwa [← this])
      have hle := Nat.le_of_dvd (by positivity) hd'
      have hq7eq : q7 = 7 * 7 ^ e7 := by simp only [q7, pow_succ]; ring
      omega
    have hnd : xs.Nodup := by
      have hm_not : ∀ c, c * q7 ≠ m := fun c heq => h7nd_m ⟨c, by linarith⟩
      simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩
      · omega
      · omega
      · intro h; nlinarith
      · exact fun h => hm_not 1 (by linarith)
      · intro h; nlinarith
      · omega
      · intro h; nlinarith
      · exact hm_not 3
      · intro h; nlinarith
      · intro h; nlinarith
      · exact hm_not 9
      · intro h; nlinarith
      · exact hm_not p
      · intro h; nlinarith
      · exact fun h => hm_not (3 * p) (by linarith)
    have hdisj : ∀ x ∈ xs, x ∉ m.properDivisors := by
      intro x hx hmem
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hmem
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h7nd_m hd
      · exact h7nd_m (dvd_trans ⟨3, by ring⟩ hd)
      · exact h7nd_m (dvd_trans ⟨9, by ring⟩ hd)
      · exact h7nd_m (dvd_trans ⟨p, by ring⟩ hd)
      · exact lt_irrefl _ hlt
      · exact h7nd_m (dvd_trans ⟨3 * p, by ring⟩ hd)
    have hbds := step1_bounds hm_ge hL79 hp11 hp19 hP rfl hrel
    have hcov : Covers (m.properDivisors ∪ xs.toFinset) L 3 := by
      apply covers_foldl_insert hL1 ih xs hnd hdisj
      intro i hi
      have hi6 : i < 6 := by simpa [xs] using hi
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simp only [xs, List.getElem_cons_zero, List.take_zero, List.sum_nil]; exact hbds.1
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2; omega
      · exact absurd hi6 (Nat.not_lt_of_ge (Nat.le_add_left 6 i))
    have heq : m.properDivisors ∪ xs.toFinset = (9 * 7 ^ (e7 + 1) * p).properDivisors := by
      ext x
      simp only [mem_union, List.mem_toFinset, xs, List.mem_cons, List.not_mem_nil, or_false,
        Nat.mem_properDivisors]
      have hcop7 : Nat.Coprime (9 * p) q7 := (((by decide : Nat.Coprime 9 7).mul_left hc7p.symm)).pow_right _
      have hcop9 : Nat.Coprime 9 p :=
        ((hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm).pow_left 2
      have hmeq : 9 * 7 ^ (e7 + 1) * p = (9 * p) * q7 := by simp only [q7]; ring
      constructor
      · rintro (⟨hd, hlt⟩ | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨dvd_trans hd ⟨7, by simp only [m, pow_succ]; ring⟩,
                 lt_of_lt_of_le hlt (by
                   have : m ≤ m * 7 := Nat.le_mul_of_pos_right m (by decide)
                   calc m ≤ m * 7 := this
                     _ = 9 * 7 ^ (e7 + 1) * p := by simp only [m, pow_succ]; ring)⟩
        · exact ⟨⟨9 * p, by simp only [q7]; ring⟩, by rw [hmeq]; exact lt_mul_of_one_lt_left hq7_pos (by omega)⟩
        · exact ⟨⟨3 * p, by simp only [q7]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq7_pos⟩
        · exact ⟨⟨p, by simp only [q7]⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq7_pos⟩
        · exact ⟨⟨9, by simp only [q7]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq7_pos⟩
        · exact ⟨⟨7, by simp only [m, pow_succ]; ring⟩, by
            calc m < m * 7 := lt_mul_of_one_lt_right (by omega) (by decide)
              _ = 9 * 7 ^ (e7 + 1) * p := by simp only [m, pow_succ]; ring⟩
        · exact ⟨⟨3, by simp only [q7]; ring⟩, by
            rw [hmeq, show 3 * (p * q7) = (3 * p) * q7 by ring]
            exact Nat.mul_lt_mul_of_pos_right (by omega) hq7_pos⟩
      · rintro ⟨hd, hlt⟩
        have hd' : x ∣ (9 * p) * q7 := hmeq ▸ hd
        obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hcop7 hd'
        obtain ⟨j, hj, rfl⟩ := (dvd_prime_pow_iff (by decide : Nat.Prime 7)).mp hv
        by_cases hjle : j ≤ e7
        · have huv : u * 7 ^ j ∣ m := by
            have : m = (9 * p) * 7 ^ e7 := by simp only [m]; ring
            rw [this]; exact Nat.mul_dvd_mul hu (Nat.pow_dvd_pow 7 hjle)
          by_cases heqm : u * 7 ^ j = m
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heqm)))))
          · exact Or.inl ⟨huv, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) huv) heqm⟩
        · have hjeq : j = e7 + 1 := by omega
          subst hjeq
          obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul_decomp hcop9 hu
          have ha9 : a = 1 ∨ a = 3 ∨ a = 9 := by
            have hle : a ≤ 9 := Nat.le_of_dvd (by decide) ha
            have hchk : ∀ y ≤ 9, y ∣ 9 → y = 1 ∨ y = 3 ∨ y = 9 := by decide
            exact hchk a hle ha
          have hbp : b = 1 ∨ b = p := (Nat.dvd_prime hp).mp hb
          rcases ha9 with rfl | rfl | rfl <;> rcases hbp with rfl | rfl
          · exact Or.inr (Or.inl (by simp only [q7]; ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [q7]; ring)))))
          · exact Or.inr (Or.inr (Or.inl (by simp only [q7])))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [q7]; ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [q7]))))
          · exfalso; rw [hmeq] at hlt; simp only [q7] at hlt; linarith
    rwa [← heq]

-- Family A, Step 2: Covers (9 * 7^e7 * p^ep).properDivisors L 3 for all e7 ≥ e7Min, ep ≥ 1
set_option maxHeartbeats 1200000 in
private lemma covers_9_pow7_powp {p e7Min L : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hp19 : p ≤ 19) (hL1 : 1 ≤ L) (hL79 : L ≤ 79)
    (he7Min : 1 ≤ e7Min) (hcase : p ≤ 13 ∨ 2 ≤ e7Min)
    (hbase : Covers (9 * 7 ^ e7Min * p).properDivisors L 3) :
    ∀ e7, e7Min ≤ e7 → ∀ ep, 1 ≤ ep → Covers (9 * 7 ^ e7 * p ^ ep).properDivisors L 3 := by
  have hp3 : p ≠ 3 := by omega
  have hp7 : p ≠ 7 := by omega
  have hc3p : Nat.Coprime 3 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
  have hc7p : Nat.Coprime 7 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  intro e7 he7 ep hep
  induction ep, hep using Nat.le_induction with
  | base => simpa using covers_9_pow7_p hp hp11 hp19 hL1 hL79 he7Min hcase hbase e7 he7
  | succ ep hep ih =>
    set m := 9 * 7 ^ e7 * p ^ ep
    set qp := p ^ (ep + 1)
    set P := ∑ d ∈ m.properDivisors, d
    have hP : 76 * m ≤ 100 * P := by
      have h := prop_ratio_9_pow7_powp hp hp3 hp7 hp19 (by omega : 1 ≤ e7) hep
        (hcase.imp id (fun h => le_trans h he7))
      simpa [m, P] using h
    have h7ge : 7 ≤ 7 ^ e7 := calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpge : p ≤ p ^ ep := Nat.le_self_pow (by omega) p
    have hm_ge : 693 ≤ m := by
      have : 9 * 7 * 11 ≤ 9 * 7 ^ e7 * p ^ ep :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 h7ge) (le_trans hp11 hpge)
      omega
    have hqp_pos : 0 < qp := pow_pos hp.pos _
    have hqp_m_rel : 9 * 7 ^ e7 * qp = p * m := by simp only [m, qp, pow_succ]; ring
    have h7split : 7 ^ e7 = 7 * 7 ^ (e7 - 1) := by
      have : e7 = (e7 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpnd_m : ¬ qp ∣ m := by
      intro hd
      have hcop : Nat.Coprime qp (9 * 7 ^ e7) :=
        (((hc3p.pow_left 2).mul_left (hc7p.pow_left e7)).symm).pow_left _
      have hd' : qp ∣ p ^ ep := hcop.dvd_of_dvd_mul_left hd
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd'
      have : qp = p * p ^ ep := by simp only [qp, pow_succ]; ring
      nlinarith [pow_pos hp.pos ep]
    have hcase_e7 : 63 * qp ≤ 13 * m ∨ 441 * qp ≤ 19 * m := by
      rcases hcase with hp13 | he7_2
      · left
        have h1 : 63 * qp ≤ 9 * 7 ^ e7 * qp := Nat.mul_le_mul_right qp (by nlinarith)
        have h2 : p * m ≤ 13 * m := Nat.mul_le_mul_right m hp13
        omega
      · right
        have h49 : 49 ≤ 7 ^ e7 := calc 49 = 7 ^ 2 := by norm_num
          _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) (le_trans he7_2 he7)
        have h1 : 441 * qp ≤ 9 * 7 ^ e7 * qp := Nat.mul_le_mul_right qp (by nlinarith)
        have h2 : p * m ≤ 19 * m := Nat.mul_le_mul_right m hp19
        omega
    have hqpm : 63 * qp ≤ 19 * m := by rcases hcase_e7 with h | h <;> omega
    -- Head: [qp, 3*qp]
    let headL : List ℕ := [qp, 3 * qp]
    have hnd_head : headL.Nodup := by simp [headL]; omega
    have hdisj_head : ∀ x ∈ headL, x ∉ m.properDivisors := by
      intro x hx hmem
      obtain ⟨hd, _⟩ := Nat.mem_properDivisors.mp hmem
      simp only [headL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hpnd_m hd
      · exact hpnd_m (dvd_trans ⟨3, by ring⟩ hd)
    have hhead_bds := step2_head_bounds hm_ge hL79 hP hqpm hcase_e7
    have hcov_head : Covers (m.properDivisors ∪ headL.toFinset) L 3 := by
      apply covers_foldl_insert hL1 ih headL hnd_head hdisj_head
      intro i hi
      have hi2 : i < 2 := by simpa [headL] using hi
      rcases i with _ | _ | i
      · simp only [headL, List.getElem_cons_zero, List.take_zero, List.sum_nil]; exact hhead_bds.1
      · simp only [headL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hhead_bds.2; omega
      · exact absurd hi2 (Nat.not_lt_of_ge (Nat.le_add_left 2 i))
    have hsum_head : ∑ x ∈ m.properDivisors ∪ headL.toFinset, x = P + 4 * qp := by
      have hdisj' : Disjoint m.properDivisors headL.toFinset :=
        disjoint_right.mpr fun x hx => hdisj_head x (List.mem_toFinset.mp hx)
      rw [sum_union hdisj']
      have hhs : ∑ x ∈ headL.toFinset, x = headL.sum := List.sum_toFinset (fun x : ℕ => x) hnd_head
      rw [hhs]; simp only [headL, List.sum_cons, List.sum_nil]; ring
    -- Rows j = 0 .. e7 - 2: row j = [7 * (qp * 7^j), 9 * (qp * 7^j), 21 * (qp * 7^j)]
    let row (j : ℕ) : List ℕ := [7 * (qp * 7 ^ j), 9 * (qp * 7 ^ j), 21 * (qp * 7 ^ j)]
    let U : ℕ → Finset ℕ := Nat.rec (m.properDivisors ∪ headL.toFinset) (fun j acc => acc ∪ (row j).toFinset)
    have hU_mem : ∀ k x, x ∈ U k ↔
        x ∈ m.properDivisors ∨ x = qp ∨ x = 3 * qp ∨
        ∃ j < k, x = 7 * (qp * 7 ^ j) ∨ x = 9 * (qp * 7 ^ j) ∨ x = 21 * (qp * 7 ^ j) := by
      intro k
      induction k with
      | zero =>
        intro x
        change x ∈ m.properDivisors ∪ headL.toFinset ↔ _
        simp only [mem_union, List.mem_toFinset, headL, List.mem_cons, List.not_mem_nil, or_false,
          Nat.not_lt_zero, false_and, exists_false, or_assoc]
      | succ k ihk =>
        intro x
        change x ∈ U k ∪ (row k).toFinset ↔ _
        simp only [mem_union, ihk, List.mem_toFinset, row, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((hm' | h1 | h3 | ⟨j, hj, h⟩) | hr)
          · exact Or.inl hm'
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, hr⟩))
        · rintro (hm' | h1 | h3 | ⟨j, hj, h⟩)
          · exact Or.inl (Or.inl hm')
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨j, hlt, h⟩)))
            · exact Or.inr h
    have huniq_37 : ∀ a₁ j₁ a₂ j₂ : ℕ, 3 ^ a₁ * 7 ^ j₁ = 3 ^ a₂ * 7 ^ j₂ → a₁ = a₂ ∧ j₁ = j₂ := by
      intro a₁ j₁ a₂ j₂ heq
      have h3 : 3 ^ a₁ = 3 ^ a₂ := Nat.dvd_antisymm
        (((by decide : Nat.Coprime 3 7).pow a₁ j₂).dvd_of_dvd_mul_right ⟨7 ^ j₁, by linarith⟩)
        (((by decide : Nat.Coprime 3 7).pow a₂ j₁).dvd_of_dvd_mul_right ⟨7 ^ j₂, by linarith⟩)
      have ha : a₁ = a₂ := Nat.pow_right_injective (by omega) h3
      subst ha
      have h7 : 7 ^ j₁ = 7 ^ j₂ := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a₁) heq
      exact ⟨rfl, Nat.pow_right_injective (by omega) h7⟩
    have hrow_nd : ∀ j, (row j).Nodup := fun j => by
      have hpos : 0 < qp * 7 ^ j := Nat.mul_pos hqp_pos (pow_pos (by decide) j)
      simp only [row, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      omega
    have hrow_disj : ∀ k, ∀ x ∈ row k, x ∉ U k := by
      intro k x hx hmem
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hU_mem] at hmem
      have hcancel : ∀ a₁ j₁ a₂ j₂ : ℕ, 3 ^ a₁ * 7 ^ j₁ * qp = 3 ^ a₂ * 7 ^ j₂ * qp → a₁ = a₂ ∧ j₁ = j₂ :=
        fun a₁ j₁ a₂ j₂ h => huniq_37 a₁ j₁ a₂ j₂ (Nat.eq_of_mul_eq_mul_right hqp_pos h)
      rcases hmem with hmp | h1 | h3 | ⟨j, hj, hr⟩
      · obtain ⟨hd, _⟩ := Nat.mem_properDivisors.mp hmp
        rcases hx with rfl | rfl | rfl
        · exact hpnd_m (dvd_trans ⟨7 * 7 ^ k, by ring⟩ hd)
        · exact hpnd_m (dvd_trans ⟨9 * 7 ^ k, by ring⟩ hd)
        · exact hpnd_m (dvd_trans ⟨21 * 7 ^ k, by ring⟩ hd)
      · rcases hx with rfl | rfl | rfl
        · have := (hcancel 0 (k + 1) 0 0 (by rw [pow_zero, pow_zero, one_mul, one_mul, pow_succ]; linarith)).2; omega
        · have := (hcancel 2 k 0 0 (by rw [pow_zero, pow_zero, one_mul, one_mul, show (3:ℕ)^2 = 9 by norm_num]; linarith)).1; omega
        · have := (hcancel 1 (k + 1) 0 0 (by
            rw [pow_one, pow_zero, pow_zero, one_mul, one_mul, pow_succ]
            calc 3 * (7 ^ k * 7) * qp = 21 * (qp * 7 ^ k) := by ring
              _ = qp := h1)).1; omega
      · rcases hx with rfl | rfl | rfl
        · have := (hcancel 0 (k + 1) 1 0 (by
            rw [pow_zero, pow_one, pow_zero, one_mul, mul_one, pow_succ]
            calc 7 ^ k * 7 * qp = 7 * (qp * 7 ^ k) := by ring
              _ = 3 * qp := h3)).1; omega
        · have := (hcancel 2 k 1 0 (by
            rw [pow_one, pow_zero, mul_one, show (3:ℕ)^2 = 9 by norm_num]
            calc 9 * 7 ^ k * qp = 9 * (qp * 7 ^ k) := by ring
              _ = 3 * qp := h3)).1; omega
        · have := (hcancel 1 (k + 1) 1 0 (by
            rw [pow_one, pow_zero, mul_one, pow_succ]
            calc 3 * (7 ^ k * 7) * qp = 21 * (qp * 7 ^ k) := by ring
              _ = 3 * qp := h3)).2; omega
      · rcases hx with rfl | rfl | rfl <;> rcases hr with h | h | h
        · have := (hcancel 0 (k + 1) 0 (j + 1) (by
            simp only [pow_zero, one_mul, pow_succ]
            calc 7 ^ k * 7 * qp = 7 * (qp * 7 ^ k) := by ring
              _ = 7 * (qp * 7 ^ j) := h
              _ = 7 ^ j * 7 * qp := by ring)).2; omega
        · have := (hcancel 0 (k + 1) 2 j (by
            simp only [pow_zero, one_mul, pow_succ, show (3:ℕ)^2 = 9 by norm_num]
            calc 7 ^ k * 7 * qp = 7 * (qp * 7 ^ k) := by ring
              _ = 9 * (qp * 7 ^ j) := h
              _ = 9 * 7 ^ j * qp := by ring)).1; omega
        · have := (hcancel 0 (k + 1) 1 (j + 1) (by
            simp only [pow_zero, one_mul, pow_one, pow_succ]
            calc 7 ^ k * 7 * qp = 7 * (qp * 7 ^ k) := by ring
              _ = 21 * (qp * 7 ^ j) := h
              _ = 3 * (7 ^ j * 7) * qp := by ring)).1; omega
        · have := (hcancel 2 k 0 (j + 1) (by
            simp only [pow_zero, one_mul, pow_succ, show (3:ℕ)^2 = 9 by norm_num]
            calc 9 * 7 ^ k * qp = 9 * (qp * 7 ^ k) := by ring
              _ = 7 * (qp * 7 ^ j) := h
              _ = 7 ^ j * 7 * qp := by ring)).1; omega
        · have := (hcancel 2 k 2 j (by
            rw [show (3:ℕ)^2 = 9 by norm_num]
            calc 9 * 7 ^ k * qp = 9 * (qp * 7 ^ k) := by ring
              _ = 9 * (qp * 7 ^ j) := h
              _ = 9 * 7 ^ j * qp := by ring)).2; omega
        · have := (hcancel 2 k 1 (j + 1) (by
            simp only [pow_one, pow_succ, show (3:ℕ)^2 = 9 by norm_num]
            calc 9 * 7 ^ k * qp = 9 * (qp * 7 ^ k) := by ring
              _ = 21 * (qp * 7 ^ j) := h
              _ = 3 * (7 ^ j * 7) * qp := by ring)).1; omega
        · have := (hcancel 1 (k + 1) 0 (j + 1) (by
            rw [pow_zero, one_mul, pow_one, pow_succ, pow_succ]
            calc 3 * (7 ^ k * 7) * qp = 21 * (qp * 7 ^ k) := by ring
              _ = 7 * (qp * 7 ^ j) := h
              _ = 7 ^ j * 7 * qp := by ring)).1; omega
        · have := (hcancel 1 (k + 1) 2 j (by
            rw [pow_one, pow_succ, show (3:ℕ)^2 = 9 by norm_num]
            calc 3 * (7 ^ k * 7) * qp = 21 * (qp * 7 ^ k) := by ring
              _ = 9 * (qp * 7 ^ j) := h
              _ = 9 * 7 ^ j * qp := by ring)).1; omega
        · have := (hcancel 1 (k + 1) 1 (j + 1) (by
            rw [pow_one, pow_succ, pow_succ]
            calc 3 * (7 ^ k * 7) * qp = 21 * (qp * 7 ^ k) := by ring
              _ = 21 * (qp * 7 ^ j) := h
              _ = 3 * (7 ^ j * 7) * qp := by ring)).2; omega
    have hU_sum : ∀ k, 6 * (∑ x ∈ U k, x) + 13 * qp = 6 * P + 37 * (qp * 7 ^ k) := by
      intro k
      induction k with
      | zero =>
        change 6 * (∑ x ∈ m.properDivisors ∪ headL.toFinset, x) + 13 * qp = _
        rw [hsum_head]; ring
      | succ k ihk =>
        have hdisj' : Disjoint (U k) (row k).toFinset :=
          disjoint_right.mpr fun x hx => hrow_disj k x (List.mem_toFinset.mp hx)
        change 6 * (∑ x ∈ U k ∪ (row k).toFinset, x) + 13 * qp = _
        rw [sum_union hdisj']
        have hrs : ∑ x ∈ (row k).toFinset, x = (row k).sum := List.sum_toFinset (fun x : ℕ => x) (hrow_nd k)
        rw [hrs]
        have hsum_r : (row k).sum = 37 * (qp * 7 ^ k) := by simp only [row, List.sum_cons, List.sum_nil]; ring
        rw [hsum_r, pow_succ]; linarith
    have hU_cov : ∀ k ≤ e7 - 1, Covers (U k) L 3 := by
      intro k hk
      induction k with
      | zero => exact hcov_head
      | succ k ihk =>
        have hcov_k := ihk (Nat.le_of_succ_le hk)
        change Covers (U k ∪ (row k).toFinset) L 3
        apply covers_foldl_insert hL1 hcov_k (row k) (hrow_nd k) (hrow_disj k)
        intro i hi
        have hi3 : i < 3 := by simpa [row] using hi
        set sU := (∑ x ∈ U k, x) - P
        have hP_le_U : P ≤ ∑ x ∈ U k, x := by
          have hsub : m.properDivisors ⊆ U k := fun x hx => (hU_mem k x).mpr (Or.inl hx)
          exact sum_le_sum_of_subset hsub
        have hsU_eq : ∑ x ∈ U k, x = P + sU := by omega
        have hsum_k : 6 * sU + 13 * qp = 37 * (qp * 7 ^ k) := by have := hU_sum k; omega
        have hr_ge : qp ≤ qp * 7 ^ k := Nat.le_mul_of_pos_right qp (pow_pos (by decide) k)
        have hr_le : 441 * (qp * 7 ^ k) ≤ 19 * m := by
          have hk2 : k + 2 ≤ e7 := by omega
          have h7le : 49 * 7 ^ k ≤ 7 ^ e7 := by
            calc 49 * 7 ^ k = 7 ^ (k + 2) := by rw [pow_add]; norm_num; ring
              _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) hk2
          calc 441 * (qp * 7 ^ k) = 9 * (49 * 7 ^ k) * qp := by ring
            _ ≤ 9 * 7 ^ e7 * qp := Nat.mul_le_mul_right qp (Nat.mul_le_mul_left 9 h7le)
            _ = p * m := hqp_m_rel
            _ ≤ 19 * m := Nat.mul_le_mul_right m hp19
        have hbds := step2_row_bounds hm_ge hL79 hP hsum_k hr_ge hr_le
        rw [hsU_eq]
        rcases i with _ | _ | _ | i
        · simp only [row, List.getElem_cons_zero, List.take_zero, List.sum_nil]; have := hbds.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2; omega
        · exact absurd hi3 (Nat.not_lt_of_ge (Nat.le_add_left 3 i))
    -- Tail: [m, 7 * r, 9 * r, 21 * r] where r = qp * 7^(e7 - 1)
    set r := qp * 7 ^ (e7 - 1)
    let tailL : List ℕ := [m, 7 * r, 9 * r, 21 * r]
    have hnd_tail : tailL.Nodup := by
      have hm_not : ∀ c, c * r ≠ m := fun c heq => hpnd_m ⟨c * 7 ^ (e7 - 1), by simp only [r] at heq; linarith⟩
      have hr_pos : 0 < r := Nat.mul_pos hqp_pos (pow_pos (by decide) _)
      simp only [tailL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h => hm_not 7 h.symm, fun h => hm_not 9 h.symm, fun h => hm_not 21 h.symm⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hdisj_tail : ∀ x ∈ tailL, x ∉ U (e7 - 1) := by
      intro x hx hmem
      simp only [tailL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hU_mem] at hmem
        rcases hmem with hmp | h1 | h3 | ⟨j, _, h | h | h⟩
        · exact lt_irrefl _ (Nat.mem_properDivisors.mp hmp).2
        · exact hpnd_m ⟨1, by linarith⟩
        · exact hpnd_m ⟨3, by linarith⟩
        · exact hpnd_m ⟨7 * 7 ^ j, by linarith⟩
        · exact hpnd_m ⟨9 * 7 ^ j, by linarith⟩
        · exact hpnd_m ⟨21 * 7 ^ j, by linarith⟩
      · exact hrow_disj (e7 - 1) (7 * r) (by simp [row, r]) hmem
      · exact hrow_disj (e7 - 1) (9 * r) (by simp [row, r]) hmem
      · exact hrow_disj (e7 - 1) (21 * r) (by simp [row, r]) hmem
    have hcov_all : Covers (U (e7 - 1) ∪ tailL.toFinset) L 3 := by
      apply covers_foldl_insert hL1 (hU_cov (e7 - 1) le_rfl) tailL hnd_tail hdisj_tail
      intro i hi
      have hi4 : i < 4 := by simpa [tailL] using hi
      set sU := (∑ x ∈ U (e7 - 1), x) - P
      have hP_le_U : P ≤ ∑ x ∈ U (e7 - 1), x :=
        sum_le_sum_of_subset (fun x hx => (hU_mem (e7 - 1) x).mpr (Or.inl hx))
      have hsU_eq : ∑ x ∈ U (e7 - 1), x = P + sU := by omega
      have hsum_e : 6 * sU + 13 * qp = 37 * r := by have := hU_sum (e7 - 1); omega
      have h63r : 63 * r = p * m := by
        calc 63 * r = 9 * (7 * 7 ^ (e7 - 1)) * qp := by simp only [r]; ring
          _ = 9 * 7 ^ e7 * qp := by rw [← h7split]
          _ = p * m := hqp_m_rel
      have hr_lo : 11 * m ≤ 63 * r := by rw [h63r]; exact Nat.mul_le_mul_right m hp11
      have hr_hi : 63 * r ≤ 19 * m := by rw [h63r]; exact Nat.mul_le_mul_right m hp19
      have hqp_le : qp ≤ r := Nat.le_mul_of_pos_right qp (pow_pos (by decide) _)
      have hcase_tail : 63 * qp ≤ 13 * m ∨ 7 * qp ≤ r := by
        rcases hcase with hp13 | he7_2
        · left
          have h1 : 63 * qp ≤ 63 * r := Nat.mul_le_mul_left 63 hqp_le
          have h2 : p * m ≤ 13 * m := Nat.mul_le_mul_right m hp13
          omega
        · right
          have h7_le : 7 ≤ 7 ^ (e7 - 1) := calc 7 = 7 ^ 1 := by norm_num
            _ ≤ 7 ^ (e7 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          calc 7 * qp = qp * 7 := by ring
            _ ≤ qp * 7 ^ (e7 - 1) := Nat.mul_le_mul_left qp h7_le
      have hbds := step2_tail_bounds hm_ge hL79 hP hsum_e hr_lo hr_hi hqp_le hcase_tail
      rw [hsU_eq]
      rcases i with _ | _ | _ | _ | i
      · simp only [tailL, List.getElem_cons_zero, List.take_zero, List.sum_nil]; have := hbds.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2; omega
      · exact absurd hi4 (Nat.not_lt_of_ge (Nat.le_add_left 4 i))
    have heq : U (e7 - 1) ∪ tailL.toFinset = (9 * 7 ^ e7 * p ^ (ep + 1)).properDivisors := by
      ext x
      simp only [mem_union, hU_mem, List.mem_toFinset, tailL, List.mem_cons, List.not_mem_nil, or_false,
        Nat.mem_properDivisors]
      have hcop_p : Nat.Coprime (9 * 7 ^ e7) qp :=
        ((hc3p.pow_left 2).mul_left (hc7p.pow_left e7)).pow_right _
      have hcop97 : Nat.Coprime 9 (7 ^ e7) := (by decide : Nat.Coprime 9 7).pow_right e7
      constructor
      · rintro ((⟨hd, hlt⟩ | rfl | rfl | ⟨j, hj, rfl | rfl | rfl⟩) | (rfl | rfl | rfl | rfl))
        · exact ⟨dvd_trans hd ⟨p, by simp only [m, pow_succ]; ring⟩,
                 lt_of_lt_of_le hlt (by
                   calc m ≤ m * p := Nat.le_mul_of_pos_right m hp.pos
                     _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [m, pow_succ]; ring)⟩
        · exact ⟨⟨9 * 7 ^ e7, by simp only [qp]; ring⟩, by
            have : 1 < 9 * 7 ^ e7 := by omega
            calc qp < qp * (9 * 7 ^ e7) := lt_mul_of_one_lt_right hqp_pos this
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring⟩
        · exact ⟨⟨3 * 7 ^ e7, by simp only [qp]; ring⟩, by
            have : 3 < 9 * 7 ^ e7 := by omega
            calc 3 * qp < (9 * 7 ^ e7) * qp := Nat.mul_lt_mul_of_pos_right this hqp_pos
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]⟩
        · refine ⟨⟨9 * 7 ^ (e7 - (j + 1)), ?_⟩, ?_⟩
          · have : 7 ^ (j + 1) * 7 ^ (e7 - (j + 1)) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 ^ (j + 1) * 7 ^ (e7 - (j + 1))) * qp := by rw [this]
              _ = 7 * (qp * 7 ^ j) * (9 * 7 ^ (e7 - (j + 1))) := by rw [pow_succ]; ring
          · have h7lt : 7 ^ (j + 1) ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) (by omega)
            have h7q : 0 < 7 ^ e7 * qp := Nat.mul_pos (pow_pos (by decide) e7) hqp_pos
            calc 7 * (qp * 7 ^ j) = 7 ^ (j + 1) * qp := by rw [pow_succ]; ring
              _ ≤ 7 ^ e7 * qp := Nat.mul_le_mul_right qp h7lt
              _ < 9 * (7 ^ e7 * qp) := lt_mul_of_one_lt_left h7q (by decide)
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
        · refine ⟨⟨7 ^ (e7 - j), ?_⟩, ?_⟩
          · have : 7 ^ j * 7 ^ (e7 - j) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 ^ j * 7 ^ (e7 - j)) * qp := by rw [this]
              _ = 9 * (qp * 7 ^ j) * 7 ^ (e7 - j) := by ring
          · have h7lt : 7 ^ j < 7 ^ e7 := Nat.pow_lt_pow_right (by omega) (by omega)
            calc 9 * (qp * 7 ^ j) = (9 * qp) * 7 ^ j := by ring
              _ < (9 * qp) * 7 ^ e7 := Nat.mul_lt_mul_of_pos_left h7lt (by omega)
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
        · refine ⟨⟨3 * 7 ^ (e7 - (j + 1)), ?_⟩, ?_⟩
          · have : 7 ^ (j + 1) * 7 ^ (e7 - (j + 1)) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 ^ (j + 1) * 7 ^ (e7 - (j + 1))) * qp := by rw [this]
              _ = 21 * (qp * 7 ^ j) * (3 * 7 ^ (e7 - (j + 1))) := by rw [pow_succ]; ring
          · have h7le : 7 ^ (j + 1) ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) (by omega)
            have h7q : 0 < 7 ^ e7 * qp := Nat.mul_pos (pow_pos (by decide) e7) hqp_pos
            calc 21 * (qp * 7 ^ j) = 3 * 7 ^ (j + 1) * qp := by rw [pow_succ]; ring
              _ ≤ 3 * (7 ^ e7 * qp) := by
                  rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right qp h7le)
              _ < 9 * (7 ^ e7 * qp) := Nat.mul_lt_mul_of_pos_right (by decide) h7q
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
        · exact ⟨⟨p, by simp only [m, pow_succ]; ring⟩, by
            calc m < m * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [m, pow_succ]; ring⟩
        · refine ⟨⟨9, ?_⟩, ?_⟩
          · calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 * 7 ^ (e7 - 1)) * qp := by rw [← h7split]
              _ = 7 * r * 9 := by simp only [r]; ring
          · have h7q : 0 < 7 ^ e7 * qp := Nat.mul_pos (pow_pos (by decide) e7) hqp_pos
            calc 7 * r = 7 ^ e7 * qp := by rw [h7split]; simp only [r]; ring
              _ < 9 * (7 ^ e7 * qp) := lt_mul_of_one_lt_left h7q (by decide)
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
        · refine ⟨⟨7, ?_⟩, ?_⟩
          · calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 * 7 ^ (e7 - 1)) * qp := by rw [← h7split]
              _ = 9 * r * 7 := by simp only [r]; ring
          · have hlt7 : 7 ^ (e7 - 1) < 7 ^ e7 := Nat.pow_lt_pow_right (by omega) (by omega)
            calc 9 * r = (9 * qp) * 7 ^ (e7 - 1) := by simp only [r]; ring
              _ < (9 * qp) * 7 ^ e7 := Nat.mul_lt_mul_of_pos_left hlt7 (by omega)
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
        · refine ⟨⟨3, ?_⟩, ?_⟩
          · calc 9 * 7 ^ e7 * p ^ (ep + 1) = 9 * (7 * 7 ^ (e7 - 1)) * qp := by rw [← h7split]
              _ = 21 * r * 3 := by simp only [r]; ring
          · have h7q : 0 < 7 ^ e7 * qp := Nat.mul_pos (pow_pos (by decide) e7) hqp_pos
            calc 21 * r = 3 * (7 * 7 ^ (e7 - 1)) * qp := by simp only [r]; ring
              _ = 3 * (7 ^ e7 * qp) := by rw [← h7split]; ring
              _ < 9 * (7 ^ e7 * qp) := Nat.mul_lt_mul_of_pos_right (by decide) h7q
              _ = 9 * 7 ^ e7 * p ^ (ep + 1) := by simp only [qp]; ring
      · rintro ⟨hd, hlt⟩
        obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hcop_p hd
        obtain ⟨k, hk, rfl⟩ := (dvd_prime_pow_iff hp).mp hv
        by_cases hkle : k ≤ ep
        · have huv : u * p ^ k ∣ m := Nat.mul_dvd_mul hu (Nat.pow_dvd_pow p hkle)
          by_cases heqm : u * p ^ k = m
          · exact Or.inr (Or.inl heqm)
          · exact Or.inl (Or.inl ⟨huv, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) huv) heqm⟩)
        · have hkeq : k = ep + 1 := by omega
          subst hkeq
          obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul_decomp hcop97 hu
          have ha9 : a = 1 ∨ a = 3 ∨ a = 9 := by
            have hle : a ≤ 9 := Nat.le_of_dvd (by decide) ha
            have hchk : ∀ y ≤ 9, y ∣ 9 → y = 1 ∨ y = 3 ∨ y = 9 := by decide
            exact hchk a hle ha
          obtain ⟨j, hj, rfl⟩ := (dvd_prime_pow_iff (by decide : Nat.Prime 7)).mp hb
          rcases ha9 with rfl | rfl | rfl
          · rcases j with _ | j
            · exact Or.inl (Or.inr (Or.inl (by simp only [qp]; ring)))
            · by_cases hj' : j < e7 - 1
              · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨j, hj', Or.inl (by simp only [qp, pow_succ]; ring)⟩)))
              · have hjeq : j = e7 - 1 := by omega
                subst hjeq
                exact Or.inr (Or.inr (Or.inl (by simp only [r, qp, pow_succ]; ring)))
          · rcases j with _ | j
            · exact Or.inl (Or.inr (Or.inr (Or.inl (by simp only [qp]; ring))))
            · by_cases hj' : j < e7 - 1
              · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨j, hj', Or.inr (Or.inr (by simp only [qp, pow_succ]; ring))⟩)))
              · have hjeq : j = e7 - 1 := by omega
                subst hjeq
                exact Or.inr (Or.inr (Or.inr (Or.inr (by simp only [r, qp, pow_succ]; ring))))
          · by_cases hj' : j < e7 - 1
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨j, hj', Or.inr (Or.inl (by simp only [qp]; ring))⟩)))
            · by_cases hje : j = e7 - 1
              · subst hje
                exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [r, qp]; ring))))
              · have hjeq : j = e7 := by omega
                subst hjeq
                exact (lt_irrefl _ hlt).elim
    rwa [← heq]

-- Family B (e7 = 1, (p, q) ∈ {(17,19),(17,23),(19,23)}):
-- Standalone arithmetic helpers for Family B
private lemma step3a_bounds {P m qp qqp q L : ℕ}
    (hm : 20349 ≤ m) (hL : L ≤ 19) (hq19 : 19 ≤ q) (hq23 : q ≤ 23)
    (hP : 80 * m ≤ 100 * P) (hqqp : qqp = q * qp) (hlo : 17 * m ≤ 63 * qqp) (hhi : 63 * qqp ≤ 19 * m) :
    (qp ≤ P - 2 * L + 1) ∧
    (3 * qp ≤ P + qp - 2 * L + 1) ∧
    (7 * qp ≤ P + 4 * qp - 2 * L + 1) ∧
    (9 * qp ≤ P + 11 * qp - 2 * L + 1) ∧
    (qqp ≤ P + 20 * qp - 2 * L + 1) ∧
    (21 * qp ≤ P + 20 * qp + qqp - 2 * L + 1) ∧
    (3 * qqp ≤ P + 41 * qp + qqp - 2 * L + 1) ∧
    (63 * qp ≤ P + 41 * qp + 4 * qqp - 2 * L + 1) ∧
    (7 * qqp ≤ P + 104 * qp + 4 * qqp - 2 * L + 1) ∧
    (9 * qqp ≤ P + 104 * qp + 11 * qqp - 2 * L + 1) ∧
    (m ≤ P + 104 * qp + 20 * qqp - 2 * L + 1) ∧
    (21 * qqp ≤ P + 104 * qp + 20 * qqp + m - 2 * L + 1) := by
  have h1 : 19 * qp ≤ qqp := by rw [hqqp]; exact Nat.mul_le_mul_right qp hq19
  have h2 : qqp ≤ 23 * qp := by rw [hqqp]; exact Nat.mul_le_mul_right qp hq23
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma step3b_row_bounds {P m qq s r p L : ℕ}
    (hm : 20349 ≤ m) (hL : L ≤ 19) (hp17 : 17 ≤ p) (hp19 : p ≤ 19)
    (hP : 80 * m ≤ 100 * P) (hsum : (p - 1) * s + 104 * qq = 104 * r)
    (hpr : 63 * (p * r) ≤ 23 * m) (hr_ge : qq ≤ r) :
    (r ≤ P + s - 2 * L + 1) ∧
    (3 * r ≤ P + s + r - 2 * L + 1) ∧
    (7 * r ≤ P + s + 4 * r - 2 * L + 1) ∧
    (9 * r ≤ P + s + 11 * r - 2 * L + 1) ∧
    (21 * r ≤ P + s + 20 * r - 2 * L + 1) ∧
    (63 * r ≤ P + s + 41 * r - 2 * L + 1) := by
  have h1 : 17 * r ≤ p * r := Nat.mul_le_mul_right r hp17
  have h2 : 16 * s + 104 * qq ≤ 104 * r := by
    have : 16 * s ≤ (p - 1) * s := Nat.mul_le_mul_right s (by omega)
    omega
  have h3 : 104 * r ≤ 18 * s + 104 * qq := by
    have : (p - 1) * s ≤ 18 * s := Nat.mul_le_mul_right s (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma step3b_tail_bounds {P m qq s r p L : ℕ}
    (hm : 20349 ≤ m) (hL : L ≤ 19) (hp17 : 17 ≤ p) (hp19 : p ≤ 19)
    (hP : 80 * m ≤ 100 * P) (hsum : (p - 1) * s + 104 * qq = 104 * r)
    (hr_lo : 19 * m ≤ 63 * r) (hr_hi : 63 * r ≤ 23 * m) (hqq_le : 17 * qq ≤ r) :
    (r ≤ P + s - 2 * L + 1) ∧
    (3 * r ≤ P + s + r - 2 * L + 1) ∧
    (7 * r ≤ P + s + 4 * r - 2 * L + 1) ∧
    (9 * r ≤ P + s + 11 * r - 2 * L + 1) ∧
    (m ≤ P + s + 20 * r - 2 * L + 1) ∧
    (21 * r ≤ P + s + 20 * r + m - 2 * L + 1) := by
  have h2 : 16 * s + 104 * qq ≤ 104 * r := by
    have : 16 * s ≤ (p - 1) * s := Nat.mul_le_mul_right s (by omega)
    omega
  have h3 : 104 * r ≤ 18 * s + 104 * qq := by
    have : (p - 1) * s ≤ 18 * s := Nat.mul_le_mul_right s (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

-- Family B, Step 1: Covers (9 * 7 * p^ep * q).properDivisors L 3 for all ep ≥ 1
set_option maxHeartbeats 1200000 in
private lemma covers_9_7_powp_q {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp17 : 17 ≤ p) (hp19 : p ≤ 19) (hq19 : 19 ≤ q) (hq23 : q ≤ 23) (hpq : p < q)
    (hL1 : 1 ≤ L) (hL19 : L ≤ 19)
    (hbase : Covers (9 * 7 * p * q).properDivisors L 3) :
    ∀ ep, 1 ≤ ep → Covers (9 * 7 * p ^ ep * q).properDivisors L 3 := by
  have hp3 : p ≠ 3 := by omega
  have hp7 : p ≠ 7 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq7 : q ≠ 7 := by omega
  have hpq_ne : p ≠ q := by omega
  have hc3p : Nat.Coprime 3 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
  have hc7p : Nat.Coprime 7 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  have hcpq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hc63q : Nat.Coprime (9 * 7) q :=
    (((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)).symm)
  intro ep hep
  induction ep, hep using Nat.le_induction with
  | base => simpa using hbase
  | succ ep hep ih =>
    set m := 9 * 7 * p ^ ep * q
    set qp := p ^ (ep + 1)
    set qqp := q * qp
    set P := ∑ d ∈ m.properDivisors, d
    have hP : 80 * m ≤ 100 * P := by
      have h := prop_ratio_9_7_powp_powq hp hq hp3 hp7 hq3 hq7 hpq_ne hp19 hq23 hep le_rfl
      simpa [m, P] using h
    have hpge : 17 ≤ p ^ ep := le_trans hp17 (Nat.le_self_pow (by omega) p)
    have hm_ge : 20349 ≤ m := by
      have : 9 * 7 * 17 * 19 ≤ 9 * 7 * p ^ ep * q :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 63 hpge) hq19
      omega
    have hqp_pos : 0 < qp := pow_pos hp.pos _
    have hrel : 63 * qqp = p * m := by simp only [m, qqp, qp, pow_succ]; ring
    have hlo : 17 * m ≤ 63 * qqp := by rw [hrel]; exact Nat.mul_le_mul_right m hp17
    have hhi : 63 * qqp ≤ 19 * m := by rw [hrel]; exact Nat.mul_le_mul_right m hp19
    have hpnd_m : ¬ qp ∣ m := by
      intro hd
      have hcop : Nat.Coprime qp (9 * 7 * q) :=
        ((((hc3p.pow_left 2).mul_left hc7p).symm).mul_right hcpq).pow_left _
      have hd' : qp ∣ p ^ ep := hcop.dvd_of_dvd_mul_left (by
        have : m = (9 * 7 * q) * p ^ ep := by simp only [m]; ring
        rwa [← this])
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd'
      have : qp = p * p ^ ep := by simp only [qp, pow_succ]; ring
      nlinarith [pow_pos hp.pos ep]
    let xs : List ℕ :=
      [qp, 3 * qp, 7 * qp, 9 * qp, qqp, 21 * qp, 3 * qqp, 63 * qp, 7 * qqp, 9 * qqp, m, 21 * qqp]
    have hnd : xs.Nodup := by
      have hq_nd : ∀ c : ℕ, c ≠ 0 → c < q → ∀ d : ℕ, c * qp ≠ d * qqp := by
        intro c hc1 hc2 d heq
        have h1 : c = d * q := by
          have : c * qp = (d * q) * qp := by simp only [qqp] at heq; linarith
          exact Nat.eq_of_mul_eq_mul_right hqp_pos this
        rcases d with _ | d
        · omega
        · nlinarith
      have hm_not : ∀ c, c * qp ≠ m := fun c heq => hpnd_m ⟨c, by linarith⟩
      have hm_not_q : ∀ c, c * qqp ≠ m := fun c heq => hpnd_m ⟨c * q, by simp only [qqp] at heq; linarith⟩
      have hqqp_pos : 0 < qqp := Nat.mul_pos hq.pos hqp_pos
      have h63_nd : ∀ c ∈ ([1, 3, 7, 9, 21, 63] : List ℕ), ∀ d, c * qp ≠ d * qqp := by
        intro c hc d heq
        have h1 : c = d * q := by
          have : c * qp = (d * q) * qp := by simp only [qqp] at heq; linarith
          exact Nat.eq_of_mul_eq_mul_right hqp_pos this
        have hq21 : q ≠ 21 := fun h => absurd (h ▸ hq) (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (
          rcases d with _ | _ | _ | _ | d
          · omega
          · omega
          · omega
          · omega
          · have h4q : 4 * q ≤ (d + 4) * q := Nat.mul_le_mul_right q (by omega)
            linarith)
      simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨by omega, by omega, by omega, fun h => h63_nd 1 (by simp) 1 (by linarith),
        by omega, fun h => h63_nd 1 (by simp) 3 (by linarith), by omega,
        fun h => h63_nd 1 (by simp) 7 (by linarith), fun h => h63_nd 1 (by simp) 9 (by linarith),
        fun h => hm_not 1 (by linarith), fun h => h63_nd 1 (by simp) 21 (by linarith)⟩,
        ⟨⟨by omega, by omega, fun h => h63_nd 3 (by simp) 1 (by linarith),
          by omega, fun h => h63_nd 3 (by simp) 3 (by linarith), by omega,
          fun h => h63_nd 3 (by simp) 7 (by linarith), fun h => h63_nd 3 (by simp) 9 (by linarith),
          hm_not 3, fun h => h63_nd 3 (by simp) 21 (by linarith)⟩,
        ⟨⟨by omega, fun h => h63_nd 7 (by simp) 1 (by linarith),
          by omega, fun h => h63_nd 7 (by simp) 3 (by linarith), by omega,
          fun h => h63_nd 7 (by simp) 7 (by linarith), fun h => h63_nd 7 (by simp) 9 (by linarith),
          hm_not 7, fun h => h63_nd 7 (by simp) 21 (by linarith)⟩,
        ⟨⟨fun h => h63_nd 9 (by simp) 1 (by linarith),
          by omega, fun h => h63_nd 9 (by simp) 3 (by linarith), by omega,
          fun h => h63_nd 9 (by simp) 7 (by linarith), fun h => h63_nd 9 (by simp) 9 (by linarith),
          hm_not 9, fun h => h63_nd 9 (by simp) 21 (by linarith)⟩,
        ⟨⟨fun h => h63_nd 21 (by simp) 1 (by linarith), by omega,
          fun h => h63_nd 63 (by simp) 1 (by linarith), by omega, by omega,
          fun h => hm_not_q 1 (by linarith), by omega⟩,
        ⟨⟨fun h => h63_nd 21 (by simp) 3 (by linarith), by omega,
          fun h => h63_nd 21 (by simp) 7 (by linarith), fun h => h63_nd 21 (by simp) 9 (by linarith),
          hm_not 21, fun h => h63_nd 21 (by simp) 21 (by linarith)⟩,
        ⟨⟨fun h => h63_nd 63 (by simp) 3 (by linarith), by omega, by omega,
          hm_not_q 3, by omega⟩,
        ⟨⟨fun h => h63_nd 63 (by simp) 7 (by linarith), fun h => h63_nd 63 (by simp) 9 (by linarith),
          hm_not 63, fun h => h63_nd 63 (by simp) 21 (by linarith)⟩,
        ⟨⟨by omega, hm_not_q 7, by omega⟩,
        ⟨⟨hm_not_q 9, by omega⟩, fun h => hm_not_q 21 h.symm⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hdisj : ∀ x ∈ xs, x ∉ m.properDivisors := by
      intro x hx hmem
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hmem
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpnd_m hd
      · exact hpnd_m (dvd_trans ⟨3, by ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨7, by ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨9, by ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨q, by simp only [qqp]; ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨21, by ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨3 * q, by simp only [qqp]; ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨63, by ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨7 * q, by simp only [qqp]; ring⟩ hd)
      · exact hpnd_m (dvd_trans ⟨9 * q, by simp only [qqp]; ring⟩ hd)
      · exact lt_irrefl _ hlt
      · exact hpnd_m (dvd_trans ⟨21 * q, by simp only [qqp]; ring⟩ hd)
    have hbds := step3a_bounds hm_ge hL19 hq19 hq23 hP rfl hlo hhi
    have hcov : Covers (m.properDivisors ∪ xs.toFinset) L 3 := by
      apply covers_foldl_insert hL1 ih xs hnd hdisj
      intro i hi
      have hi12 : i < 12 := by simpa [xs] using hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
      · simp only [xs, List.getElem_cons_zero, List.take_zero, List.sum_nil]; exact hbds.1
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.2.2.2.2.1; omega
      · simp only [xs, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2.2.2.2.2.2.2; omega
      · exact absurd hi12 (Nat.not_lt_of_ge (Nat.le_add_left 12 i))
    have heq : m.properDivisors ∪ xs.toFinset = (9 * 7 * p ^ (ep + 1) * q).properDivisors := by
      ext x
      simp only [mem_union, List.mem_toFinset, xs, List.mem_cons, List.not_mem_nil, or_false,
        Nat.mem_properDivisors]
      have hcop_p : Nat.Coprime (9 * 7 * q) qp :=
        ((((hc3p.pow_left 2).mul_left hc7p).mul_left hcpq.symm)).pow_right _
      have hmeq : 9 * 7 * p ^ (ep + 1) * q = (9 * 7 * q) * qp := by simp only [qp]; ring
      constructor
      · rintro (⟨hd, hlt⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨dvd_trans hd ⟨p, by simp only [m, pow_succ]; ring⟩,
                 lt_of_lt_of_le hlt (by
                   calc m ≤ m * p := Nat.le_mul_of_pos_right m hp.pos
                     _ = 9 * 7 * p ^ (ep + 1) * q := by simp only [m, pow_succ]; ring)⟩
        · exact ⟨⟨63 * q, by simp only [qp]; ring⟩, by rw [hmeq]; exact lt_mul_of_one_lt_left hqp_pos (by omega)⟩
        · exact ⟨⟨21 * q, by simp only [qp]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨9 * q, by simp only [qp]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨7 * q, by simp only [qp]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨63, by simp only [qqp, qp]; ring⟩, by rw [hmeq]; simp only [qqp]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨3 * q, by simp only [qp]; ring⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨21, by simp only [qqp, qp]; ring⟩, by rw [hmeq]; rw [show 3 * qqp = (3 * q) * qp by simp only [qqp]; ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨q, by simp only [qp]⟩, by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨9, by simp only [qqp, qp]; ring⟩, by rw [hmeq]; rw [show 7 * qqp = (7 * q) * qp by simp only [qqp]; ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨7, by simp only [qqp, qp]; ring⟩, by rw [hmeq]; rw [show 9 * qqp = (9 * q) * qp by simp only [qqp]; ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
        · exact ⟨⟨p, by simp only [m, pow_succ]; ring⟩, by
            calc m < m * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
              _ = 9 * 7 * p ^ (ep + 1) * q := by simp only [m, pow_succ]; ring⟩
        · exact ⟨⟨3, by simp only [qqp, qp]; ring⟩, by rw [hmeq]; rw [show 21 * qqp = (21 * q) * qp by simp only [qqp]; ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqp_pos⟩
      · rintro ⟨hd, hlt⟩
        have hd' : x ∣ (9 * 7 * q) * qp := hmeq ▸ hd
        obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hcop_p hd'
        obtain ⟨k, hk, rfl⟩ := (dvd_prime_pow_iff hp).mp hv
        by_cases hkle : k ≤ ep
        · have huv : u * p ^ k ∣ m := by
            have : m = (9 * 7 * q) * p ^ ep := by simp only [m]; ring
            rw [this]; exact Nat.mul_dvd_mul hu (Nat.pow_dvd_pow p hkle)
          by_cases heqm : u * p ^ k = m
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heqm)))))))))))
          · exact Or.inl ⟨huv, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) huv) heqm⟩
        · have hkeq : k = ep + 1 := by omega
          subst hkeq
          obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul_decomp hc63q hu
          have ha63 : a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9 ∨ a = 21 ∨ a = 63 := by
            have hle : a ≤ 63 := Nat.le_of_dvd (by decide) ha
            have hchk : ∀ y ≤ 63, y ∣ 63 → y = 1 ∨ y = 3 ∨ y = 7 ∨ y = 9 ∨ y = 21 ∨ y = 63 := by decide
            exact hchk a hle ha
          have hbq : b = 1 ∨ b = q := (Nat.dvd_prime hq).mp hb
          rcases ha63 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hbq with rfl | rfl
          · exact Or.inr (Or.inl (by simp only [qp]; ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qqp, qp]; ring))))))
          · exact Or.inr (Or.inr (Or.inl (by simp only [qp])))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qqp, qp]; ring))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qp]))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qqp, qp]; ring))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qp])))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qqp, qp]; ring)))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qp])))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [qqp, qp]; ring))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [qp])))))))))
          · exfalso; rw [hmeq] at hlt; simp only [qp] at hlt; linarith
    rwa [← heq]

-- Family B, Step 2: Covers (9 * 7 * p^ep * q^eq).properDivisors L 3 for all ep ≥ 1, eq ≥ 1
set_option maxHeartbeats 800000 in
private lemma covers_9_7_powp_powq {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp17 : 17 ≤ p) (hp19 : p ≤ 19) (hq19 : 19 ≤ q) (hq23 : q ≤ 23) (hpq : p < q)
    (hL1 : 1 ≤ L) (hL19 : L ≤ 19)
    (hbase : Covers (9 * 7 * p * q).properDivisors L 3) :
    ∀ ep, 1 ≤ ep → ∀ eq_, 1 ≤ eq_ → Covers (9 * 7 * p ^ ep * q ^ eq_).properDivisors L 3 := by
  have hp3 : p ≠ 3 := by omega
  have hp7 : p ≠ 7 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq7 : q ≠ 7 := by omega
  have hpq_ne : p ≠ q := by omega
  have hc3q : Nat.Coprime 3 q :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).symm
  have hc7q : Nat.Coprime 7 q :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)).symm
  have hcpq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hc63p : Nat.Coprime (9 * 7) p :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm.pow_left 2).mul_left
      (hp.coprime_iff_not_dvd.mpr fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).symm
  intro ep hep eq_ heq_
  induction eq_, heq_ using Nat.le_induction with
  | base => simpa using covers_9_7_powp_q hp hq hp17 hp19 hq19 hq23 hpq hL1 hL19 hbase ep hep
  | succ eq_ heq_ ih =>
    set m := 9 * 7 * p ^ ep * q ^ eq_
    set qq := q ^ (eq_ + 1)
    set P := ∑ d ∈ m.properDivisors, d
    have hP : 80 * m ≤ 100 * P := by
      have h := prop_ratio_9_7_powp_powq hp hq hp3 hp7 hq3 hq7 hpq_ne hp19 hq23 hep heq_
      simpa [m, P] using h
    have hpge : 17 ≤ p ^ ep := le_trans hp17 (Nat.le_self_pow (by omega) p)
    have hqge : 19 ≤ q ^ eq_ := le_trans hq19 (Nat.le_self_pow (by omega) q)
    have hm_ge : 20349 ≤ m := by
      have : 9 * 7 * 17 * 19 ≤ 9 * 7 * p ^ ep * q ^ eq_ :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 63 hpge) hqge
      omega
    have hqq_pos : 0 < qq := pow_pos hq.pos _
    have hrel : 63 * (qq * p ^ ep) = q * m := by simp only [m, qq, pow_succ]; ring
    have hqnd_m : ¬ qq ∣ m := by
      intro hd
      have hcop : Nat.Coprime qq (9 * 7 * p ^ ep) :=
        (((hc3q.pow_left 2).mul_left hc7q).mul_left (hcpq.pow_left ep)).symm.pow_left _
      have hd' : qq ∣ q ^ eq_ := hcop.dvd_of_dvd_mul_left hd
      have hle := Nat.le_of_dvd (pow_pos hq.pos _) hd'
      have : qq = q * q ^ eq_ := by simp only [qq, pow_succ]; ring
      nlinarith [pow_pos hq.pos eq_]
    let row (j : ℕ) : List ℕ :=
      let b := qq * p ^ j
      [b, 3 * b, 7 * b, 9 * b, 21 * b, 63 * b]
    let U : ℕ → Finset ℕ := Nat.rec m.properDivisors (fun j acc => acc ∪ (row j).toFinset)
    have hU_mem : ∀ k x, x ∈ U k ↔
        x ∈ m.properDivisors ∨ ∃ j < k, ∃ c ∈ ([1, 3, 7, 9, 21, 63] : List ℕ), x = c * (qq * p ^ j) := by
      intro k
      induction k with
      | zero => intro x; change x ∈ m.properDivisors ↔ _; simp only [Nat.not_lt_zero, false_and, exists_false, or_false]
      | succ k ihk =>
        intro x
        change x ∈ U k ∪ (row k).toFinset ↔ _
        simp only [mem_union, ihk, List.mem_toFinset, row, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((hm' | ⟨j, hj, c, hc, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl))
          · exact Or.inl hm'
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, c, hc, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 1, by simp, by ring⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 3, by simp, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 7, by simp, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 9, by simp, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 21, by simp, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, 63, by simp, rfl⟩
        · rintro (hm' | ⟨j, hj, c, hc, rfl⟩)
          · exact Or.inl (Or.inl hm')
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl (Or.inr ⟨j, hlt, c, hc, rfl⟩)
            · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl (by ring))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have huniq_cp : ∀ c₁ j₁ c₂ j₂, c₁ ∈ ([1, 3, 7, 9, 21, 63] : List ℕ) →
        c₂ ∈ ([1, 3, 7, 9, 21, 63] : List ℕ) →
        c₁ * (qq * p ^ j₁) = c₂ * (qq * p ^ j₂) → c₁ = c₂ ∧ j₁ = j₂ := by
      intro c₁ j₁ c₂ j₂ hc1 hc2 heq
      have h1 : c₁ * p ^ j₁ = c₂ * p ^ j₂ := by
        have : qq * (c₁ * p ^ j₁) = qq * (c₂ * p ^ j₂) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hqq_pos this
      have hc1_cop : Nat.Coprime c₁ p := by
        have hd : c₁ ∣ 63 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
          rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact Nat.Coprime.coprime_dvd_left hd hc63p
      have hc2_cop : Nat.Coprime c₂ p := by
        have hd : c₂ ∣ 63 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact Nat.Coprime.coprime_dvd_left hd hc63p
      have hp_eq : p ^ j₁ = p ^ j₂ := Nat.dvd_antisymm
        ((hc2_cop.pow_right j₁).symm.dvd_of_dvd_mul_left ⟨c₁, by linarith⟩)
        ((hc1_cop.pow_right j₂).symm.dvd_of_dvd_mul_left ⟨c₂, by linarith⟩)
      have hj : j₁ = j₂ := Nat.pow_right_injective hp.two_le hp_eq
      subst hj
      exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j₁) h1, rfl⟩
    have hrow_nd : ∀ j, (row j).Nodup := fun j => by
      have hpos : 0 < qq * p ^ j := Nat.mul_pos hqq_pos (pow_pos hp.pos j)
      simp only [row, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      omega
    have hrow_disj : ∀ k, ∀ x ∈ row k, x ∉ U k := by
      intro k x hx hmem
      have hx' : ∃ c ∈ ([1, 3, 7, 9, 21, 63] : List ℕ), x = c * (qq * p ^ k) := by
        simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by simp, by ring⟩
        · exact ⟨3, by simp, rfl⟩
        · exact ⟨7, by simp, rfl⟩
        · exact ⟨9, by simp, rfl⟩
        · exact ⟨21, by simp, rfl⟩
        · exact ⟨63, by simp, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hx'
      rw [hU_mem] at hmem
      rcases hmem with hmp | ⟨j, hj, c', hc', heq⟩
      · exact hqnd_m (dvd_trans ⟨c * p ^ k, by ring⟩ (Nat.mem_properDivisors.mp hmp).1)
      · have := (huniq_cp c k c' j hc hc' heq).2; omega
    have hU_sum : ∀ k, (p - 1) * (∑ x ∈ U k, x) + 104 * qq = (p - 1) * P + 104 * (qq * p ^ k) := by
      intro k
      induction k with
      | zero => simp [U, P]
      | succ k ihk =>
        have hdisj' : Disjoint (U k) (row k).toFinset :=
          disjoint_right.mpr fun x hx => hrow_disj k x (List.mem_toFinset.mp hx)
        change (p - 1) * (∑ x ∈ U k ∪ (row k).toFinset, x) + 104 * qq = _
        rw [sum_union hdisj']
        have hrs : ∑ x ∈ (row k).toFinset, x = (row k).sum := List.sum_toFinset (fun x : ℕ => x) (hrow_nd k)
        rw [hrs]
        have hsum_r : (row k).sum = 104 * (qq * p ^ k) := by simp only [row, List.sum_cons, List.sum_nil]; ring
        rw [hsum_r, mul_add]
        have hstep : (p - 1) * (104 * (qq * p ^ k)) + 104 * (qq * p ^ k) = 104 * (qq * p ^ (k + 1)) := by
          have hp1 : (p - 1) + 1 = p := by omega
          calc (p - 1) * (104 * (qq * p ^ k)) + 104 * (qq * p ^ k)
              = ((p - 1) + 1) * (104 * (qq * p ^ k)) := by ring
            _ = p * (104 * (qq * p ^ k)) := by rw [hp1]
            _ = 104 * (qq * p ^ (k + 1)) := by rw [pow_succ]; ring
        linarith
    have hU_cov : ∀ k ≤ ep, Covers (U k) L 3 := by
      intro k hk
      induction k with
      | zero => exact ih
      | succ k ihk =>
        have hcov_k := ihk (Nat.le_of_succ_le hk)
        change Covers (U k ∪ (row k).toFinset) L 3
        apply covers_foldl_insert hL1 hcov_k (row k) (hrow_nd k) (hrow_disj k)
        intro i hi
        have hi6 : i < 6 := by simpa [row] using hi
        set sU := (∑ x ∈ U k, x) - P
        have hP_le_U : P ≤ ∑ x ∈ U k, x :=
          sum_le_sum_of_subset (fun x hx => (hU_mem k x).mpr (Or.inl hx))
        have hsU_eq : ∑ x ∈ U k, x = P + sU := by omega
        have hsum_k : (p - 1) * sU + 104 * qq = 104 * (qq * p ^ k) := by
          have h1 := hU_sum k
          rw [hsU_eq] at h1
          have h2 : (p - 1) * (P + sU) = (p - 1) * P + (p - 1) * sU := by ring
          linarith
        have hpr : 63 * (p * (qq * p ^ k)) ≤ 23 * m := by
          have hple : p ^ (k + 1) ≤ p ^ ep := Nat.pow_le_pow_right hp.pos hk
          calc 63 * (p * (qq * p ^ k)) = 63 * (qq * p ^ (k + 1)) := by rw [pow_succ]; ring
            _ ≤ 63 * (qq * p ^ ep) := Nat.mul_le_mul_left 63 (Nat.mul_le_mul_left qq hple)
            _ = q * m := hrel
            _ ≤ 23 * m := Nat.mul_le_mul_right m hq23
        have hr_ge : qq ≤ qq * p ^ k := Nat.le_mul_of_pos_right qq (pow_pos hp.pos k)
        have hbds := step3b_row_bounds hm_ge hL19 hp17 hp19 hP hsum_k hpr hr_ge
        rw [hsU_eq]
        rcases i with _ | _ | _ | _ | _ | _ | i
        · simp only [row, List.getElem_cons_zero, List.take_zero, List.sum_nil]; have := hbds.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.1; omega
        · simp only [row, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2; omega
        · exact absurd hi6 (Nat.not_lt_of_ge (Nat.le_add_left 6 i))
    -- Tail: [r, 3*r, 7*r, 9*r, m, 21*r] where r = qq * p^ep
    set r := qq * p ^ ep
    let tailL : List ℕ := [r, 3 * r, 7 * r, 9 * r, m, 21 * r]
    have hnd_tail : tailL.Nodup := by
      have hm_not : ∀ c, c * r ≠ m := fun c heq => hqnd_m ⟨c * p ^ ep, by simp only [r] at heq; linarith⟩
      have hr_pos : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _)
      simp only [tailL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨by omega, by omega, by omega, fun h => hm_not 1 (by linarith), by omega⟩,
        ⟨⟨by omega, by omega, hm_not 3, by omega⟩,
        ⟨⟨by omega, hm_not 7, by omega⟩,
        ⟨⟨hm_not 9, by omega⟩, fun h => hm_not 21 h.symm⟩⟩⟩⟩
    have hdisj_tail : ∀ x ∈ tailL, x ∉ U ep := by
      intro x hx hmem
      simp only [tailL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrow_disj ep r (by simp [row, r]) hmem
      · exact hrow_disj ep (3 * r) (by simp [row, r]) hmem
      · exact hrow_disj ep (7 * r) (by simp [row, r]) hmem
      · exact hrow_disj ep (9 * r) (by simp [row, r]) hmem
      · rw [hU_mem] at hmem
        rcases hmem with hmp | ⟨j, _, c, _, heq⟩
        · exact lt_irrefl _ (Nat.mem_properDivisors.mp hmp).2
        · exact hqnd_m ⟨c * p ^ j, by linarith⟩
      · exact hrow_disj ep (21 * r) (by simp [row, r]) hmem
    have hcov_all : Covers (U ep ∪ tailL.toFinset) L 3 := by
      apply covers_foldl_insert hL1 (hU_cov ep le_rfl) tailL hnd_tail hdisj_tail
      intro i hi
      have hi6 : i < 6 := by simpa [tailL] using hi
      set sU := (∑ x ∈ U ep, x) - P
      have hP_le_U : P ≤ ∑ x ∈ U ep, x :=
        sum_le_sum_of_subset (fun x hx => (hU_mem ep x).mpr (Or.inl hx))
      have hsU_eq : ∑ x ∈ U ep, x = P + sU := by omega
      have hsum_e : (p - 1) * sU + 104 * qq = 104 * r := by
        have h1 := hU_sum ep
        rw [hsU_eq] at h1
        change (p - 1) * (P + sU) + 104 * qq = (p - 1) * P + 104 * r at h1
        have h2 : (p - 1) * (P + sU) = (p - 1) * P + (p - 1) * sU := by ring
        linarith
      have hr_lo : 19 * m ≤ 63 * r := by rw [hrel]; exact Nat.mul_le_mul_right m hq19
      have hr_hi : 63 * r ≤ 23 * m := by rw [hrel]; exact Nat.mul_le_mul_right m hq23
      have hqq_le : 17 * qq ≤ r := by
        calc 17 * qq = qq * 17 := by ring
          _ ≤ qq * p ^ ep := Nat.mul_le_mul_left qq hpge
      have hbds := step3b_tail_bounds hm_ge hL19 hp17 hp19 hP hsum_e hr_lo hr_hi hqq_le
      rw [hsU_eq]
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simp only [tailL, List.getElem_cons_zero, List.take_zero, List.sum_nil]; have := hbds.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.1; omega
      · simp only [tailL, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.sum_cons, List.sum_nil]; have := hbds.2.2.2.2.2; omega
      · exact absurd hi6 (Nat.not_lt_of_ge (Nat.le_add_left 6 i))
    have heq : U ep ∪ tailL.toFinset = (9 * 7 * p ^ ep * q ^ (eq_ + 1)).properDivisors := by
      ext x
      simp only [mem_union, hU_mem, List.mem_toFinset, tailL, List.mem_cons, List.not_mem_nil, or_false,
        Nat.mem_properDivisors]
      have hcop_q : Nat.Coprime (9 * 7 * p ^ ep) qq :=
        (((hc3q.pow_left 2).mul_left hc7q).mul_left (hcpq.pow_left ep)).pow_right _
      have hcop63p : Nat.Coprime (9 * 7) (p ^ ep) := hc63p.pow_right ep
      have hmeq : 9 * 7 * p ^ ep * q ^ (eq_ + 1) = 63 * r := by simp only [r, qq]; ring
      constructor
      · rintro ((⟨hd, hlt⟩ | ⟨j, hj, c, hc, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl))
        · exact ⟨dvd_trans hd ⟨q, by simp only [m, pow_succ]; ring⟩,
                 lt_of_lt_of_le hlt (by
                   calc m ≤ m * q := Nat.le_mul_of_pos_right m hq.pos
                     _ = 9 * 7 * p ^ ep * q ^ (eq_ + 1) := by simp only [m, pow_succ]; ring)⟩
        · have hcdvd : c ∣ 63 := by
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hcle : c ≤ 63 := Nat.le_of_dvd (by decide) hcdvd
          obtain ⟨d, hd63⟩ := hcdvd
          refine ⟨⟨d * p ^ (ep - j), ?_⟩, ?_⟩
          · have : p ^ j * p ^ (ep - j) = p ^ ep := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
            calc 9 * 7 * p ^ ep * q ^ (eq_ + 1) = 63 * p ^ ep * qq := by simp only [qq]
              _ = (c * d) * (p ^ j * p ^ (ep - j)) * qq := by rw [← hd63, this]
              _ = c * (qq * p ^ j) * (d * p ^ (ep - j)) := by ring
          · have hplt : p ^ j < p ^ ep := Nat.pow_lt_pow_right hp.one_lt hj
            calc c * (qq * p ^ j) ≤ 63 * (qq * p ^ j) := Nat.mul_le_mul_right _ hcle
              _ = (63 * qq) * p ^ j := by ring
              _ < (63 * qq) * p ^ ep := Nat.mul_lt_mul_of_pos_left hplt (by omega)
              _ = 9 * 7 * p ^ ep * q ^ (eq_ + 1) := by simp only [qq]; ring
        · exact ⟨⟨63, by rw [hmeq]; ring⟩, by rw [hmeq]; have : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _); omega⟩
        · exact ⟨⟨21, by rw [hmeq]; ring⟩, by rw [hmeq]; have : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _); omega⟩
        · exact ⟨⟨9, by rw [hmeq]; ring⟩, by rw [hmeq]; have : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _); omega⟩
        · exact ⟨⟨7, by rw [hmeq]; ring⟩, by rw [hmeq]; have : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _); omega⟩
        · exact ⟨⟨q, by simp only [m, pow_succ]; ring⟩, by
            calc m < m * q := lt_mul_of_one_lt_right (by omega) hq.one_lt
              _ = 9 * 7 * p ^ ep * q ^ (eq_ + 1) := by simp only [m, pow_succ]; ring⟩
        · exact ⟨⟨3, by rw [hmeq]; ring⟩, by rw [hmeq]; have : 0 < r := Nat.mul_pos hqq_pos (pow_pos hp.pos _); omega⟩
      · rintro ⟨hd, hlt⟩
        obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul_decomp hcop_q hd
        obtain ⟨k, hk, rfl⟩ := (dvd_prime_pow_iff hq).mp hv
        by_cases hkle : k ≤ eq_
        · have huv : u * q ^ k ∣ m := Nat.mul_dvd_mul hu (Nat.pow_dvd_pow q hkle)
          by_cases heqm : u * q ^ k = m
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heqm)))))
          · exact Or.inl (Or.inl ⟨huv, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) huv) heqm⟩)
        · have hkeq : k = eq_ + 1 := by omega
          subst hkeq
          obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul_decomp hcop63p hu
          have ha63 : a ∈ ([1, 3, 7, 9, 21, 63] : List ℕ) := by
            have hle : a ≤ 63 := Nat.le_of_dvd (by decide) ha
            have hchk : ∀ y ≤ 63, y ∣ 63 → y ∈ ([1, 3, 7, 9, 21, 63] : List ℕ) := by decide
            exact hchk a hle ha
          obtain ⟨j, hj, rfl⟩ := (dvd_prime_pow_iff hp).mp hb
          by_cases hjlt : j < ep
          · exact Or.inl (Or.inr ⟨j, hjlt, a, by simpa using ha63, by simp only [qq]; ring⟩)
          · have hjeq : j = ep := by omega
            subst hjeq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha63
            rcases ha63 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (by simp only [r, qq]; ring))
            · exact Or.inr (Or.inr (Or.inl (by simp only [r, qq]; ring)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [r, qq]; ring))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [r, qq]; ring)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [r, qq]; ring))))))
            · exfalso; rw [hmeq] at hlt; simp only [r, qq] at hlt; linarith
    rwa [← heq]

/- ### Section 4: Analytic `Covers` step bounds, `13 ∣ n` elimination, and unique-`t` theorem -/

private def limit21 : ℕ := 10 ^ 21
private def cap3 : ℕ := 650000
private def cap4 : ℕ := 35000000
private def cap5 : ℕ := 75000000000

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih]
    conv_rhs => rw [sum_range_succ']
    rw [pow_zero, sum_mul]
    congr 1

private lemma powerSum_step (p e : ℕ) : powerSum p (e + 1) = powerSum p e * p + 1 := rfl

private lemma powerSum_mul_pred_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) ≤ p ^ e * p := by
  rw [powerSum_eq_sum]
  have h := geom_sum_mul_pred p e (by omega)
  rw [pow_succ] at h
  omega

private lemma powerSum_ge_pow (p e : ℕ) : p ^ e ≤ powerSum p e := by
  rw [powerSum_eq_sum]
  exact single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self e))

private lemma abund_q_bound {val sig q e : ℕ} (hdef : sig < 2 * val) (hq2 : 2 ≤ q)
    (hab : sig * powerSum q e > 2 * (val * q ^ e)) :
    (2 * val - sig) * q < 2 * val := by
  have hps := powerSum_mul_pred_le hq2 e
  have h1 : 2 * (val * q ^ e) * (q - 1) < sig * powerSum q e * (q - 1) :=
    Nat.mul_lt_mul_of_pos_right hab (by omega)
  have h2 : sig * powerSum q e * (q - 1) ≤ sig * (q ^ e * q) := by
    calc sig * powerSum q e * (q - 1) = sig * (powerSum q e * (q - 1)) := by ring
      _ ≤ sig * (q ^ e * q) := Nat.mul_le_mul_left sig hps
  have h3 : q ^ e * (2 * val * (q - 1)) < q ^ e * (sig * q) := by linarith
  have h4 : 2 * val * (q - 1) < sig * q := Nat.lt_of_mul_lt_mul_left h3
  have h5 : 2 * val * (q - 1) + 2 * val = 2 * val * q := by
    calc 2 * val * (q - 1) + 2 * val = 2 * val * (q - 1 + 1) := by ring
      _ = 2 * val * q := by rw [Nat.sub_add_cancel (by omega)]
  have h6 : (2 * val - sig) * q + sig * q = 2 * val * q := by
    have : (2 * val - sig) + sig = 2 * val := by omega
    nlinarith
  omega

-- O(1) Unique-t Theorem: if m is deficient, m * t is deficient, and m * t^e is abundant (e ≥ 2),
-- then D = 2*m - σ(m) does not divide σ(m) and t = σ(m) / D + 1!
private lemma unique_t_of_e_ge_2 {val sig t e : ℕ} (hdef : sig < 2 * val) (ht2 : 2 ≤ t)
    (hdef_t : sig * (t + 1) < 2 * (val * t))
    (hab : sig * powerSum t e > 2 * (val * t ^ e)) :
    let D := 2 * val - sig
    sig % D ≠ 0 ∧ t = sig / D + 1 := by
  set D := 2 * val - sig
  have hD_pos : 0 < D := by omega
  have hlo : sig < D * t := by
    have h1 : D * t + sig * t = 2 * val * t := by
      have : D + sig = 2 * val := by omega
      nlinarith
    have h2 : sig * (t + 1) = sig * t + sig := by ring
    have h3 : 2 * (val * t) = 2 * val * t := by ring
    omega
  have hhi : D * t < 2 * val := abund_q_bound hdef ht2 hab
  have hdm : D * (sig / D) + sig % D = sig := Nat.div_add_mod sig D
  have hml : sig % D < D := Nat.mod_lt sig hD_pos
  have hhi' : D * t ≤ sig + D - 1 := by omega
  constructor
  · intro h0
    have h1 : D * (sig / D) = sig := by omega
    have h2 : D * (sig / D) < D * t := by omega
    have h3 : sig / D < t := Nat.lt_of_mul_lt_mul_left h2
    have h4 : D * (sig / D + 1) ≤ D * t := Nat.mul_le_mul_left D h3
    have h5 : D * (sig / D + 1) = sig + D := by linarith
    omega
  · have h1 : D * (sig / D) < D * t := by omega
    have h2 : sig / D + 1 ≤ t := Nat.lt_of_mul_lt_mul_left h1
    have h3 : D * t < D * (sig / D + 2) := by
      have : D * (sig / D + 2) = D * (sig / D) + 2 * D := by ring
      omega
    have h4 : t < sig / D + 2 := Nat.lt_of_mul_lt_mul_left h3
    omega

-- Step-bound helpers for r (m3), s (m4), t (m5):
private lemma cover_bound_r {m3 P3 sig3 r s t er es et L : ℕ}
    (hm3 : 9009 ≤ m3) (hL : L ≤ 79) (hP3 : 76 * m3 ≤ 100 * P3)
    (hdef3 : sig3 < 2 * m3) (hsp3 : sig3 = P3 + m3)
    (hr2 : 2 ≤ r) (hrs : r < s) (hst : s < t) (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et)
    (hn : m3 * r ^ er * s ^ es * t ^ et < limit21)
    (hab : sig3 * powerSum r er * powerSum s es * powerSum t et > 2 * (m3 * r ^ er * s ^ es * t ^ et))
    (hguard : cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - sig3) :
    r * (3 + 1) ≤ P3 - 2 * L + 1 := by
  rcases hguard with hbig | hD34
  · unfold cap3 at hbig
    have hr_le : r ≤ r ^ er := Nat.le_self_pow (by omega) r
    have hs_le : r ≤ s ^ es := le_trans hrs.le (Nat.le_self_pow (by omega) s)
    have ht_le : r ≤ t ^ et := le_trans (le_trans hrs.le hst.le) (Nat.le_self_pow (by omega) t)
    have hcube : m3 * r ^ 3 < limit21 := by
      have h1 : m3 * r ^ 3 ≤ m3 * r ^ er * s ^ es * t ^ et := by
        calc m3 * r ^ 3 = m3 * r * r * r := by ring
          _ ≤ m3 * r ^ er * s ^ es * t ^ et :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 hr_le) hs_le) ht_le
      exact lt_of_le_of_lt h1 hn
    have hP_lo : 75 * m3 ≤ 100 * (P3 - 2 * L + 1) := by omega
    by_contra! hgt
    have h1 : 75 * m3 < 100 * (4 * r) := by omega
    have h2 : (75 * m3) ^ 3 < (400 * r) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    have h3 : (400 * r) ^ 3 * m3 = 64000000 * (m3 * r ^ 3) := by ring
    have h4 : (75 * m3) ^ 3 * m3 < 64000000 * limit21 := by
      have hm_pos : 0 < m3 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right h2 hm_pos
      have hlim := Nat.mul_lt_mul_of_pos_left hcube (by decide : 0 < 64000000)
      linarith
    have h5 : (75 * 650000) ^ 3 * 650000 ≤ (75 * m3) ^ 3 * m3 := by
      have hA : 75 * 650000 ≤ 75 * m3 := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hA 3) hbig
    have h6 : 64000000 * limit21 ≤ (75 * 650000) ^ 3 * 650000 := by norm_num [limit21]
    omega
  · -- From D3 ≥ 34 and abundancy: sig3 * (r/(r-1))^3 > 2 * m3
    have hr_pred : 1 ≤ r - 1 := by omega
    have hps_r := powerSum_mul_pred_le hr2 er
    have hps_s := powerSum_mul_pred_le (by omega : 2 ≤ s) es
    have hps_t := powerSum_mul_pred_le (by omega : 2 ≤ t) et
    have hrat_s : s * (r - 1) ≤ (s - 1) * r := by
      have h1 : s * (r - 1) + s = s * r := by
        calc s * (r - 1) + s = s * (r - 1 + 1) := by ring
          _ = s * r := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (s - 1) * r + r = s * r := by
        calc (s - 1) * r + r = (s - 1 + 1) * r := by ring
          _ = s * r := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hrat_t : t * (r - 1) ≤ (t - 1) * r := by
      have h1 : t * (r - 1) + t = t * r := by
        calc t * (r - 1) + t = t * (r - 1 + 1) := by ring
          _ = t * r := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (t - 1) * r + r = t * r := by
        calc (t - 1) * r + r = (t - 1 + 1) * r := by ring
          _ = t * r := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hmul_pos : 0 < (r - 1) * (s - 1) * (t - 1) * (r - 1) * (r - 1) := by
      have : 0 < r - 1 := by omega
      have : 0 < s - 1 := by omega
      have : 0 < t - 1 := by omega
      positivity
    have hc1 : 2 * (m3 * r ^ er * s ^ es * t ^ et) * ((r - 1) * (s - 1) * (t - 1) * (r - 1) * (r - 1)) <
        (sig3 * powerSum r er * powerSum s es * powerSum t et) * ((r - 1) * (s - 1) * (t - 1) * (r - 1) * (r - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab hmul_pos
    have hfac1 : (powerSum r er * (r - 1)) * (powerSum s es * (s - 1)) * (powerSum t et * (t - 1)) ≤
        (r ^ er * r) * (s ^ es * s) * (t ^ et * t) :=
      Nat.mul_le_mul (Nat.mul_le_mul hps_r hps_s) hps_t
    have hc2 : (sig3 * powerSum r er * powerSum s es * powerSum t et) * ((r - 1) * (s - 1) * (t - 1) * (r - 1) * (r - 1)) ≤
        sig3 * (r ^ er * s ^ es * t ^ et) * (r * (s * (r - 1)) * (t * (r - 1))) := by
      calc _ = sig3 * ((powerSum r er * (r - 1)) * (powerSum s es * (s - 1)) * (powerSum t et * (t - 1))) *
                 ((r - 1) * (r - 1)) := by ring
        _ ≤ sig3 * ((r ^ er * r) * (s ^ es * s) * (t ^ et * t)) * ((r - 1) * (r - 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left sig3 hfac1)
        _ = _ := by ring
    have hc3 : sig3 * (r ^ er * s ^ es * t ^ et) * (r * (s * (r - 1)) * (t * (r - 1))) ≤
        sig3 * (r ^ er * s ^ es * t ^ et) * (r * ((s - 1) * r) * ((t - 1) * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left r hrat_s) hrat_t)
    have hprod_pos : 0 < (r ^ er * s ^ es * t ^ et) * ((s - 1) * (t - 1)) := by
      have : 0 < r := by omega
      have : 0 < s := by omega
      have : 0 < t := by omega
      have : 0 < s - 1 := by omega
      have : 0 < t - 1 := by omega
      positivity
    have hc4 : ((r ^ er * s ^ es * t ^ et) * ((s - 1) * (t - 1))) * (2 * m3 * (r - 1) ^ 3) <
        ((r ^ er * s ^ es * t ^ et) * ((s - 1) * (t - 1))) * (sig3 * r ^ 3) := by linarith
    have hcube_ab : 2 * m3 * (r - 1) ^ 3 < sig3 * r ^ 3 := Nat.lt_of_mul_lt_mul_left hc4
    have hr3_ge : r ^ 3 ≤ (r - 1) ^ 3 + 3 * r ^ 2 := by
      have h1 : r = (r - 1) + 1 := by omega
      set u := r - 1
      rw [h1]
      have h2 : (u + 1) ^ 3 = u ^ 3 + 3 * u ^ 2 + 3 * u + 1 := by ring
      have h3 : u ^ 3 + 3 * (u + 1) ^ 2 = u ^ 3 + 3 * u ^ 2 + 6 * u + 3 := by ring
      omega
    have h34r : 34 * r ^ 3 < 6 * m3 * r ^ 2 := by
      have h1 : 2 * m3 * r ^ 3 ≤ 2 * m3 * ((r - 1) ^ 3 + 3 * r ^ 2) := Nat.mul_le_mul_left _ hr3_ge
      have h2 : (sig3 + 34) * r ^ 3 ≤ 2 * m3 * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * m3 * ((r - 1) ^ 3 + 3 * r ^ 2) = 2 * m3 * (r - 1) ^ 3 + 6 * m3 * r ^ 2 := by ring
      have h4 : (sig3 + 34) * r ^ 3 = sig3 * r ^ 3 + 34 * r ^ 3 := by ring
      omega
    have h34r' : r ^ 2 * (34 * r) < r ^ 2 * (6 * m3) := by linarith
    have hr_lin : 34 * r < 6 * m3 := Nat.lt_of_mul_lt_mul_left h34r'
    omega

private lemma cover_bound_s {m4 P4 sig4 s t es et L : ℕ}
    (hm4 : 9009 ≤ m4) (hL : L ≤ 79) (hP4 : 76 * m4 ≤ 100 * P4)
    (hdef4 : sig4 < 2 * m4) (hsp4 : sig4 = P4 + m4)
    (hs2 : 2 ≤ s) (hst : s < t) (hes : 1 ≤ es) (het : 1 ≤ et)
    (hn : m4 * s ^ es * t ^ et < limit21)
    (hab : sig4 * powerSum s es * powerSum t et > 2 * (m4 * s ^ es * t ^ et))
    (hguard : cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - sig4) :
    s * (3 + 1) ≤ P4 - 2 * L + 1 := by
  rcases hguard with hbig | hD23
  · unfold cap4 at hbig
    have hs_le : s ≤ s ^ es := Nat.le_self_pow (by omega) s
    have ht_le : s ≤ t ^ et := le_trans hst.le (Nat.le_self_pow (by omega) t)
    have hsq : m4 * s ^ 2 < limit21 := by
      have h1 : m4 * s ^ 2 ≤ m4 * s ^ es * t ^ et := by
        calc m4 * s ^ 2 = m4 * s * s := by ring
          _ ≤ m4 * s ^ es * t ^ et := Nat.mul_le_mul (Nat.mul_le_mul_left m4 hs_le) ht_le
      exact lt_of_le_of_lt h1 hn
    have hP_lo : 75 * m4 ≤ 100 * (P4 - 2 * L + 1) := by omega
    by_contra! hgt
    have h1 : 75 * m4 < 100 * (4 * s) := by omega
    have h2 : (75 * m4) ^ 2 < (400 * s) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have h3 : (400 * s) ^ 2 * m4 = 160000 * (m4 * s ^ 2) := by ring
    have h4 : (75 * m4) ^ 2 * m4 < 160000 * limit21 := by
      have hm_pos : 0 < m4 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right h2 hm_pos
      have hlim := Nat.mul_lt_mul_of_pos_left hsq (by decide : 0 < 160000)
      linarith
    have h5 : (75 * 35000000) ^ 2 * 35000000 ≤ (75 * m4) ^ 2 * m4 := by
      have hA : 75 * 35000000 ≤ 75 * m4 := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) hbig
    have h6 : 160000 * limit21 ≤ (75 * 35000000) ^ 2 * 35000000 := by norm_num [limit21]
    omega
  · have hps_s := powerSum_mul_pred_le hs2 es
    have hps_t := powerSum_mul_pred_le (by omega : 2 ≤ t) et
    have hrat_t : t * (s - 1) ≤ (t - 1) * s := by
      have h1 : t * (s - 1) + t = t * s := by
        calc t * (s - 1) + t = t * (s - 1 + 1) := by ring
          _ = t * s := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (t - 1) * s + s = t * s := by
        calc (t - 1) * s + s = (t - 1 + 1) * s := by ring
          _ = t * s := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hmul_pos : 0 < (s - 1) * (t - 1) * (s - 1) := by
      have : 0 < s - 1 := by omega
      have : 0 < t - 1 := by omega
      positivity
    have hc1 : 2 * (m4 * s ^ es * t ^ et) * ((s - 1) * (t - 1) * (s - 1)) <
        (sig4 * powerSum s es * powerSum t et) * ((s - 1) * (t - 1) * (s - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab hmul_pos
    have hfac1 : (powerSum s es * (s - 1)) * (powerSum t et * (t - 1)) ≤ (s ^ es * s) * (t ^ et * t) :=
      Nat.mul_le_mul hps_s hps_t
    have hc2 : (sig4 * powerSum s es * powerSum t et) * ((s - 1) * (t - 1) * (s - 1)) ≤
        sig4 * (s ^ es * t ^ et) * (s * (t * (s - 1))) := by
      calc _ = sig4 * ((powerSum s es * (s - 1)) * (powerSum t et * (t - 1))) * (s - 1) := by ring
        _ ≤ sig4 * ((s ^ es * s) * (t ^ et * t)) * (s - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left sig4 hfac1)
        _ = _ := by ring
    have hc3 : sig4 * (s ^ es * t ^ et) * (s * (t * (s - 1))) ≤
        sig4 * (s ^ es * t ^ et) * (s * ((t - 1) * s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hrat_t)
    have hprod_pos : 0 < (s ^ es * t ^ et) * (t - 1) := by
      have : 0 < s := by omega
      have : 0 < t := by omega
      have : 0 < t - 1 := by omega
      positivity
    have hc4 : ((s ^ es * t ^ et) * (t - 1)) * (2 * m4 * (s - 1) ^ 2) <
        ((s ^ es * t ^ et) * (t - 1)) * (sig4 * s ^ 2) := by linarith
    have hsq_ab : 2 * m4 * (s - 1) ^ 2 < sig4 * s ^ 2 := Nat.lt_of_mul_lt_mul_left hc4
    have hs2_ge : s ^ 2 ≤ (s - 1) ^ 2 + 2 * s := by
      have h1 : s = (s - 1) + 1 := by omega
      set u := s - 1
      rw [h1]
      have h2 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
      omega
    have h23s : 23 * s ^ 2 < 4 * m4 * s := by
      have h1 : 2 * m4 * s ^ 2 ≤ 2 * m4 * ((s - 1) ^ 2 + 2 * s) := Nat.mul_le_mul_left _ hs2_ge
      have h2 : (sig4 + 23) * s ^ 2 ≤ 2 * m4 * s ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * m4 * ((s - 1) ^ 2 + 2 * s) = 2 * m4 * (s - 1) ^ 2 + 4 * m4 * s := by ring
      have h4 : (sig4 + 23) * s ^ 2 = sig4 * s ^ 2 + 23 * s ^ 2 := by ring
      omega
    have h23s' : s * (23 * s) < s * (4 * m4) := by linarith
    have hs_lin : 23 * s < 4 * m4 := Nat.lt_of_mul_lt_mul_left h23s'
    omega

private lemma cover_bound_t {m5 P5 sig5 t et L : ℕ}
    (hm5 : 9009 ≤ m5) (hL : L ≤ 79) (hP5 : 76 * m5 ≤ 100 * P5)
    (hdef5 : sig5 < 2 * m5) (hsp5 : sig5 = P5 + m5)
    (ht2 : 2 ≤ t) (het : 1 ≤ et)
    (hn : m5 * t ^ et < limit21)
    (hab : sig5 * powerSum t et > 2 * (m5 * t ^ et))
    (hguard : cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - sig5) :
    t * (3 + 1) ≤ P5 - 2 * L + 1 := by
  rcases hguard with hbig | hD12
  · unfold cap5 at hbig
    have ht_le : m5 * t < limit21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m5 (Nat.le_self_pow (by omega) t)) hn
    have hP_lo : 75 * m5 ≤ 100 * (P5 - 2 * L + 1) := by omega
    by_contra! hgt
    have h1 : 75 * m5 < 400 * t := by omega
    have h2 : 75 * m5 * m5 < 400 * (m5 * t) := by nlinarith
    have h3 : 75 * 75000000000 * 75000000000 ≤ 75 * m5 * m5 := by
      calc 75 * 75000000000 * 75000000000 = (75 * 75000000000) * 75000000000 := by ring
        _ ≤ (75 * m5) * m5 := Nat.mul_le_mul (Nat.mul_le_mul_left 75 hbig) hbig
    have h4 : 400 * limit21 ≤ 75 * 75000000000 * 75000000000 := by norm_num [limit21]
    omega
  · have hDq := abund_q_bound hdef5 ht2 hab
    have h12t : 12 * t < 2 * m5 := by
      have : 12 * t ≤ (2 * m5 - sig5) * t := Nat.mul_le_mul_right t hD12
      omega
    omega

-- Tiny check for m3 < 650,000 when 13 ∈ {p, q} (only 24 numbers!):
private def checkSmallM3_13_eq (vp sp q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spq =>
    if vp * pe >= cap3 then true
    else
      let vq := vp * pe
      let sq := sp * spq
      if sq >= 2 * vq then true
      else decide (2 * vq - sq >= 34) && checkSmallM3_13_eq vp sp q fuel (pe * q) (spq * q + 1)

private def checkSmallM3_13_ep (v7 s7 p q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spp =>
    if v7 * pe * q >= cap3 then true
    else
      let vp := v7 * pe
      let sp := s7 * spp
      if sp >= 2 * vp then true
      else checkSmallM3_13_eq vp sp q 20 q (q + 1) && checkSmallM3_13_ep v7 s7 p q fuel (pe * p) (spp * p + 1)

private def checkSmallM3_13_e7 (p q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pe, sp7 =>
    let v7 := 9 * pe
    let s7 := 13 * sp7
    if v7 * p * q >= cap3 then true
    else if s7 >= 2 * v7 then true
    else checkSmallM3_13_ep v7 s7 p q 20 p (p + 1) && checkSmallM3_13_e7 p q fuel (pe * 7) (sp7 * 7 + 1)

private def pairs13 : List (ℕ × ℕ) :=
  [(11, 13), (13, 17), (13, 19), (13, 23), (13, 29), (13, 31), (13, 37)]

private lemma smallM3_13_verified :
    pairs13.all (fun pq => checkSmallM3_13_e7 pq.1 pq.2 16 7 8) = true := by decide +kernel

private lemma bad_pairs13_not_dvd13 :
    pairs13.all (fun pq => (badOf pq.1 pq.2).all (fun b => b % 13 != 0)) = true := by decide

private lemma smallM3_13_sound {p q e7 ep eq_ : ℕ}
    (hmem : (p, q) ∈ pairs13) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (he7_1 : 1 ≤ e7) (he7_16 : e7 ≤ 16) (hep : 1 ≤ ep) (heq : 1 ≤ eq_)
    (hcap : 9 * 7 ^ e7 * p ^ ep * q ^ eq_ < cap3)
    (hdef : 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ < 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_)) :
    34 ≤ 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) - 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ := by
  have hchk := List.all_eq_true.mp smallM3_13_verified (p, q) hmem
  have hdef7 : 13 * powerSum 7 e7 < 2 * (9 * 7 ^ e7) := by
    have h1 := powerSum_ge_pow p ep
    have h2 := powerSum_ge_pow q eq_
    have hpos : 0 < p ^ ep * q ^ eq_ := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hmul : (13 * powerSum 7 e7) * (p ^ ep * q ^ eq_) < (2 * (9 * 7 ^ e7)) * (p ^ ep * q ^ eq_) := by
      calc (13 * powerSum 7 e7) * (p ^ ep * q ^ eq_)
          ≤ (13 * powerSum 7 e7) * (powerSum p ep * powerSum q eq_) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ := by ring
        _ < 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) := hdef
        _ = (2 * (9 * 7 ^ e7)) * (p ^ ep * q ^ eq_) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hdefp : 13 * powerSum 7 e7 * powerSum p ep < 2 * (9 * 7 ^ e7 * p ^ ep) := by
    have h2 := powerSum_ge_pow q eq_
    have hmul : (13 * powerSum 7 e7 * powerSum p ep) * q ^ eq_ < (2 * (9 * 7 ^ e7 * p ^ ep)) * q ^ eq_ := by
      calc (13 * powerSum 7 e7 * powerSum p ep) * q ^ eq_
          ≤ (13 * powerSum 7 e7 * powerSum p ep) * powerSum q eq_ := Nat.mul_le_mul_left _ h2
        _ < 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) := hdef
        _ = (2 * (9 * 7 ^ e7 * p ^ ep)) * q ^ eq_ := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hwalk_eq : ∀ k pe spq fuel, pe = q ^ k → spq = powerSum q k → k ≤ eq_ →
      checkSmallM3_13_eq (9 * 7 ^ e7 * p ^ ep) (13 * powerSum 7 e7 * powerSum p ep) q fuel pe spq = true →
      34 ≤ 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) - 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ := by
    intro k pe spq fuel
    induction fuel generalizing k pe spq with
    | zero => intro _ _ _ h; simp [checkSmallM3_13_eq] at h
    | succ fuel ih =>
      intro hpe hspq hk hloop
      simp only [checkSmallM3_13_eq] at hloop
      have hpe_le : pe ≤ q ^ eq_ := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : 9 * 7 ^ e7 * p ^ ep * pe < cap3 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hpe_le) hcap
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : 13 * powerSum 7 e7 * powerSum p ep * spq < 2 * (9 * 7 ^ e7 * p ^ ep * pe) := by
        rw [hpe, hspq]
        have h1 : powerSum q k * q ^ (eq_ - k) ≤ powerSum q eq_ := by
          rw [powerSum_eq_sum, powerSum_eq_sum, sum_mul]
          have hsub : (range (k + 1)).image (· + (eq_ - k)) ⊆ range (eq_ + 1) := by
            intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [mem_range] at hi ⊢; omega
          have hle := sum_le_sum_of_subset (f := fun i => q ^ i) hsub
          rw [sum_image (fun a _ b _ h => by omega)] at hle
          have heq_s : ∑ i ∈ range (k + 1), q ^ (i + (eq_ - k)) = ∑ i ∈ range (k + 1), q ^ i * q ^ (eq_ - k) := by
            apply sum_congr rfl; intro i _; rw [pow_add]
          linarith
        have hpow_eq : q ^ k * q ^ (eq_ - k) = q ^ eq_ := by rw [← pow_add, Nat.add_sub_cancel' hk]
        have hmul : (13 * powerSum 7 e7 * powerSum p ep * powerSum q k) * q ^ (eq_ - k) <
            (2 * (9 * 7 ^ e7 * p ^ ep * q ^ k)) * q ^ (eq_ - k) := by
          calc (13 * powerSum 7 e7 * powerSum p ep * powerSum q k) * q ^ (eq_ - k)
              = (13 * powerSum 7 e7 * powerSum p ep) * (powerSum q k * q ^ (eq_ - k)) := by ring
            _ ≤ (13 * powerSum 7 e7 * powerSum p ep) * powerSum q eq_ := Nat.mul_le_mul_left _ h1
            _ < 2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) := hdef
            _ = 2 * (9 * 7 ^ e7 * p ^ ep * (q ^ k * q ^ (eq_ - k))) := by rw [hpow_eq]
            _ = (2 * (9 * 7 ^ e7 * p ^ ep * q ^ k)) * q ^ (eq_ - k) := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [if_neg (not_le_of_gt hdefk), Bool.and_eq_true, decide_eq_true_eq] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hspq] at hloop; exact hloop.1
      · exact ih (k + 1) (pe * q) (spq * q + 1) (by rw [hpe, pow_succ]) (by rw [hspq, powerSum_step]) hlt_k hloop.2
  have hwalk_ep : ∀ k pe spp fuel, pe = p ^ k → spp = powerSum p k → k ≤ ep →
      checkSmallM3_13_ep (9 * 7 ^ e7) (13 * powerSum 7 e7) p q fuel pe spp = true →
      checkSmallM3_13_eq (9 * 7 ^ e7 * p ^ ep) (13 * powerSum 7 e7 * powerSum p ep) q 20 q (q + 1) = true := by
    intro k pe spp fuel
    induction fuel generalizing k pe spp with
    | zero => intro _ _ _ h; simp [checkSmallM3_13_ep] at h
    | succ fuel ih =>
      intro hpe hspp hk hloop
      simp only [checkSmallM3_13_ep] at hloop
      have hpe_le : pe ≤ p ^ ep := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hq_le : q ≤ q ^ eq_ := Nat.le_self_pow (by omega) q
      have hlt : 9 * 7 ^ e7 * pe * q < cap3 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpe_le) hq_le) hcap
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : 13 * powerSum 7 e7 * spp < 2 * (9 * 7 ^ e7 * pe) := by
        rw [hpe, hspp]
        have h1 : powerSum p k * p ^ (ep - k) ≤ powerSum p ep := by
          rw [powerSum_eq_sum, powerSum_eq_sum, sum_mul]
          have hsub : (range (k + 1)).image (· + (ep - k)) ⊆ range (ep + 1) := by
            intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [mem_range] at hi ⊢; omega
          have hle := sum_le_sum_of_subset (f := fun i => p ^ i) hsub
          rw [sum_image (fun a _ b _ h => by omega)] at hle
          have heq_s : ∑ i ∈ range (k + 1), p ^ (i + (ep - k)) = ∑ i ∈ range (k + 1), p ^ i * p ^ (ep - k) := by
            apply sum_congr rfl; intro i _; rw [pow_add]
          linarith
        have hpow_eq : p ^ k * p ^ (ep - k) = p ^ ep := by rw [← pow_add, Nat.add_sub_cancel' hk]
        have hmul : (13 * powerSum 7 e7 * powerSum p k) * p ^ (ep - k) <
            (2 * (9 * 7 ^ e7 * p ^ k)) * p ^ (ep - k) := by
          calc _ = (13 * powerSum 7 e7) * (powerSum p k * p ^ (ep - k)) := by ring
            _ ≤ (13 * powerSum 7 e7) * powerSum p ep := Nat.mul_le_mul_left _ h1
            _ < 2 * (9 * 7 ^ e7 * p ^ ep) := hdefp
            _ = 2 * (9 * 7 ^ e7 * (p ^ k * p ^ (ep - k))) := by rw [hpow_eq]
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [if_neg (not_le_of_gt hdefk), Bool.and_eq_true] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hspp] at hloop; exact hloop.1
      · exact ih (k + 1) (pe * p) (spp * p + 1) (by rw [hpe, pow_succ]) (by rw [hspp, powerSum_step]) hlt_k hloop.2
  have hwalk_e7 : ∀ k pe sp7 fuel, pe = 7 ^ k → sp7 = powerSum 7 k → k ≤ e7 → e7 < k + fuel →
      checkSmallM3_13_e7 p q fuel pe sp7 = true →
      checkSmallM3_13_ep (9 * 7 ^ e7) (13 * powerSum 7 e7) p q 20 p (p + 1) = true := by
    intro k pe sp7 fuel
    induction fuel generalizing k pe sp7 with
    | zero => intro _ _ _ h1 h2; omega
    | succ fuel ih =>
      intro hpe hsp7 hk hltf hloop
      simp only [checkSmallM3_13_e7] at hloop
      have hpe_le : pe ≤ 7 ^ e7 := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hp_le : p ≤ p ^ ep := Nat.le_self_pow (by omega) p
      have hq_le : q ≤ q ^ eq_ := Nat.le_self_pow (by omega) q
      have hlt : 9 * pe * p * q < cap3 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hpe_le) hp_le) hq_le) hcap
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : 13 * sp7 < 2 * (9 * pe) := by
        rw [hpe, hsp7]
        have h1 : powerSum 7 k * 7 ^ (e7 - k) ≤ powerSum 7 e7 := by
          rw [powerSum_eq_sum, powerSum_eq_sum, sum_mul]
          have hsub : (range (k + 1)).image (· + (e7 - k)) ⊆ range (e7 + 1) := by
            intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [mem_range] at hi ⊢; omega
          have hle := sum_le_sum_of_subset (f := fun i => 7 ^ i) hsub
          rw [sum_image (fun a _ b _ h => by omega)] at hle
          have heq_s : ∑ i ∈ range (k + 1), 7 ^ (i + (e7 - k)) = ∑ i ∈ range (k + 1), 7 ^ i * 7 ^ (e7 - k) := by
            apply sum_congr rfl; intro i _; rw [pow_add]
          linarith
        have hpow_eq : 7 ^ k * 7 ^ (e7 - k) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' hk]
        have hmul : (13 * powerSum 7 k) * 7 ^ (e7 - k) < (2 * (9 * 7 ^ k)) * 7 ^ (e7 - k) := by
          calc _ = 13 * (powerSum 7 k * 7 ^ (e7 - k)) := by ring
            _ ≤ 13 * powerSum 7 e7 := Nat.mul_le_mul_left 13 h1
            _ < 2 * (9 * 7 ^ e7) := hdef7
            _ = 2 * (9 * (7 ^ k * 7 ^ (e7 - k))) := by rw [hpow_eq]
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [if_neg (not_le_of_gt hdefk), Bool.and_eq_true] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp7] at hloop; exact hloop.1
      · exact ih (k + 1) (pe * 7) (sp7 * 7 + 1) (by rw [hpe, pow_succ]) (by rw [hsp7, powerSum_step])
          hlt_k (by omega) hloop.2
  have h1 := hwalk_e7 1 7 8 16 (by norm_num) (by decide) he7_1 (by omega) hchk
  have h2 := hwalk_ep 1 p (p + 1) 20 (by ring) (by simp [powerSum]) hep h1
  exact hwalk_eq 1 q (q + 1) 20 (by ring) (by simp [powerSum]) heq h2

-- Even-exponent helper: if p is odd and 2 ∣ powerSum p e fails, then 2 ≤ e (in fact e is even)!
private lemma two_le_of_odd_powerSum {p e : ℕ} (hp : Odd p) (he : 1 ≤ e) (hodd : ¬ 2 ∣ powerSum p e) :
    2 ≤ e := by
  by_contra! hlt
  have he1 : e = 1 := by omega
  subst he1
  have hps : powerSum p 1 = p + 1 := by simp [powerSum]
  obtain ⟨k, rfl⟩ := hp
  exact hodd ⟨k + 1, by omega⟩

/- ### Section 5: Fuel-recursive kernel checker and soundness for the 13 non-13 `(p, q)` pairs -/

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, a, 0 => a
  | k + 1, a, b => gcdFuel k b (a % b)

private lemma gcdFuel_dvd : ∀ k a b, gcdFuel k a b ∣ a ∧ gcdFuel k a b ∣ b := by
  intro k
  induction k with
  | zero => intro a b; exact ⟨one_dvd a, one_dvd b⟩
  | succ k ih =>
    intro a b
    rcases b with _ | b
    · exact ⟨dvd_rfl, dvd_zero a⟩
    · obtain ⟨h1, h2⟩ := ih (b + 1) (a % (b + 1))
      refine ⟨?_, h1⟩
      change gcdFuel k (b + 1) (a % (b + 1)) ∣ a
      have hdm : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
      conv_rhs => rw [← hdm]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

private def badAllOk (g : ℕ) (mod4 : Bool) : List ℕ → Bool
  | [] => true
  | b :: bs =>
    (if mod4 && b % 4 != 2 then true else b % g != 0) && badAllOk g mod4 bs

private lemma badAllOk_sound {g : ℕ} {mod4 : Bool} {bad : List ℕ}
    (hok : badAllOk g mod4 bad = true) {E : ℕ} (hdvd : g ∣ E)
    (hmod4 : mod4 = true → E % 4 = 2) : E ∉ bad := by
  induction bad with
  | nil => simp
  | cons b bs ih =>
    simp only [badAllOk, Bool.and_eq_true] at hok
    intro hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · have h1 := hok.1
      by_cases hm : mod4 = true ∧ (E % 4 != 2) = true
      · exact (by simpa using hm.2 : E % 4 ≠ 2) (hmod4 hm.1)
      · rw [if_neg hm] at h1
        simp only [bne_iff_ne, ne_eq] at h1
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih hok.2 hmem

private def goodState (bad : List ℕ) (val sig : ℕ) : Bool :=
  let g := gcdFuel 120 sig (2 * val)
  badAllOk g (sig % 4 == 0) bad

private def canPrune (bad : List ℕ) (minCap minG val sig : ℕ) : Bool :=
  let g := gcdFuel 120 sig (2 * val)
  (val >= minCap || g >= minG) && badAllOk g (sig % 4 == 0) bad

private lemma goodState_sound {bad : List ℕ} {val sig V S : ℕ}
    (hodd : Odd V) (hv_dvd : val ∣ V) (hs_dvd : sig ∣ S) (hab : 2 * V < S)
    (hgood : goodState bad val sig = true) : S - 2 * V ∉ bad := by
  simp only [goodState] at hgood
  obtain ⟨hd1, hd2⟩ := gcdFuel_dvd 120 sig (2 * val)
  have hS : gcdFuel 120 sig (2 * val) ∣ S := dvd_trans hd1 hs_dvd
  have hV : gcdFuel 120 sig (2 * val) ∣ 2 * V :=
    dvd_trans hd2 (Nat.mul_dvd_mul_left 2 hv_dvd)
  have hE : gcdFuel 120 sig (2 * val) ∣ S - 2 * V := Nat.dvd_sub hS hV
  refine badAllOk_sound hgood hE ?_
  intro h4
  have h4' : 4 ∣ sig := Nat.dvd_of_mod_eq_zero (by simpa using h4)
  have h4S : 4 ∣ S := dvd_trans h4' hs_dvd
  obtain ⟨a, ha⟩ := h4S
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma canPrune_def_ge {bad : List ℕ} {minCap minG val sig V S : ℕ}
    (hv_le : val ≤ V) (hv_dvd : val ∣ V) (hs_dvd : sig ∣ S) (hdef : S < 2 * V)
    (hpr : canPrune bad minCap minG val sig = true) :
    minCap ≤ V ∨ minG ≤ 2 * V - S := by
  simp only [canPrune, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpr
  rcases hpr.1 with hcap | hg
  · exact Or.inl (le_trans hcap hv_le)
  · right
    obtain ⟨hd1, hd2⟩ := gcdFuel_dvd 120 sig (2 * val)
    have hD : gcdFuel 120 sig (2 * val) ∣ 2 * V - S :=
      Nat.dvd_sub (dvd_trans hd2 (Nat.mul_dvd_mul_left 2 hv_dvd)) (dvd_trans hd1 hs_dvd)
    exact le_trans hg (Nat.le_of_dvd (by omega) hD)

private def checkEtGe2Loop (val sig t maxb : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if val * pe >= limit21 then true
    else if sig * sp > 2 * val * pe then
      decide (sig * sp - 2 * val * pe > maxb)
    else
      checkEtGe2Loop val sig t maxb fuel (pe * t) (sp * t + 1)

private def checkLeaf (bad : List ℕ) (maxb s vs ss : ℕ) : Bool :=
  let Ds := 2 * vs - ss
  if !(vs >= cap5 || Ds >= 12) then false
  else
    let ok1 := (Ds > maxb && (ss % Ds == 0 || ss % Ds > maxb)) || goodState bad vs ss
    if !ok1 then false
    else if ss % Ds == 0 then true
    else
      let t := ss / Ds + 1
      if t < s + 2 || t % 2 == 0 || vs * t * t >= limit21 then true
      else if goodState bad vs ss then true
      else checkEtGe2Loop vs ss t maxb 40 (t * t) (t * t + t + 1)

private def loopEs (bad : List ℕ) (maxb vr sr s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if vr * pe * (s + 2) >= limit21 then true
    else
      let vs := vr * pe
      let ss := sr * sp
      if ss >= 2 * vs then true
      else checkLeaf bad maxb s vs ss && loopEs bad maxb vr sr s fuel (pe * s) (sp * s + 1)

private def loopS (bad : List ℕ) (maxb vr sr : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, s =>
    if vr * s * (s + 2) >= limit21 then true
    else if sr * s * (s + 2) <= 2 * vr * (s - 1) * (s + 1) then true
    else
      let ok :=
        if s % 3 == 0 || s % 5 == 0 || s % 7 == 0 || s % 13 == 0 then true
        else loopEs bad maxb vr sr s 40 s (s + 1)
      ok && loopS bad maxb vr sr fuel (s + 2)

private def loopEr (bad : List ℕ) (maxb vq sq r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if vq * pe * (r + 2) * (r + 4) >= limit21 then true
    else
      let vr := vq * pe
      let sr := sq * sp
      if sr >= 2 * vr then true
      else
        let Dr := 2 * vr - sr
        if !(vr >= cap4 || Dr >= 23) then false
        else if canPrune bad cap5 12 vr sr then
          loopEr bad maxb vq sq r fuel (pe * r) (sp * r + 1)
        else
          let s0 := max (r + 2) (sr / Dr + 1)
          let sLo := if s0 % 2 == 0 then s0 + 1 else s0
          loopS bad maxb vr sr 20000 sLo && loopEr bad maxb vq sq r fuel (pe * r) (sp * r + 1)

private def loopR (bad : List ℕ) (maxb vq sq : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r =>
    if vq * r * (r + 2) * (r + 4) >= limit21 then true
    else if sq * r * (r + 2) * (r + 4) <= 2 * vq * (r - 1) * (r + 1) * (r + 3) then true
    else
      let ok :=
        if r % 3 == 0 || r % 5 == 0 || r % 7 == 0 || r % 13 == 0 then true
        else loopEr bad maxb vq sq r 40 r (r + 1)
      ok && loopR bad maxb vq sq fuel (r + 2)

private def loopEq (bad : List ℕ) (maxb vp sp q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spq =>
    if vp * pe * (q + 2) * (q + 4) * (q + 6) >= limit21 then true
    else
      let vq := vp * pe
      let sq := sp * spq
      if sq >= 2 * vq then true
      else
        let Dq := 2 * vq - sq
        if !(vq >= cap3 || Dq >= 34) then false
        else if canPrune bad cap5 23 vq sq then
          loopEq bad maxb vp sp q fuel (pe * q) (spq * q + 1)
        else
          let r0 := max (q + 2) (sq / Dq + 1)
          let rLo := if r0 % 2 == 0 then r0 + 1 else r0
          loopR bad maxb vq sq 500 rLo && loopEq bad maxb vp sp q fuel (pe * q) (spq * q + 1)

private def loopEp (bad : List ℕ) (maxb v7 s7 p q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spp =>
    if v7 * pe * q * (q + 2) * (q + 4) * (q + 6) >= limit21 then true
    else
      let vp := v7 * pe
      let sp := s7 * spp
      if sp >= 2 * vp then true
      else if canPrune bad cap5 34 vp sp then
        loopEp bad maxb v7 s7 p q fuel (pe * p) (spp * p + 1)
      else
        loopEq bad maxb vp sp q 40 q (q + 1) && loopEp bad maxb v7 s7 p q fuel (pe * p) (spp * p + 1)

private def loopE7 (bad : List ℕ) (maxb p q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pe, sp7 =>
    let v7 := 9 * pe
    let s7 := 13 * sp7
    if v7 * p * q * (q + 2) * (q + 4) * (q + 6) >= limit21 then true
    else if s7 >= 2 * v7 then true
    else if canPrune bad cap5 34 v7 s7 then
      loopE7 bad maxb p q fuel (pe * 7) (sp7 * 7 + 1)
    else
      loopEp bad maxb v7 s7 p q 40 p (p + 1) && loopE7 bad maxb p q fuel (pe * 7) (sp7 * 7 + 1)

private def checkPQ (p q e7Min : ℕ) (bad : List ℕ) (maxb : ℕ) : Bool :=
  if e7Min == 1 then loopE7 bad maxb p q 16 7 8
  else loopE7 bad maxb p q 15 49 57

private lemma powerSum_prefix_mono {p k e : ℕ} (hke : k ≤ e) :
    powerSum p k * p ^ (e - k) ≤ powerSum p e := by
  rw [powerSum_eq_sum, powerSum_eq_sum, sum_mul]
  have hsub : (range (k + 1)).image (· + (e - k)) ⊆ range (e + 1) := by
    intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_range] at hi ⊢; omega
  have hle := sum_le_sum_of_subset (f := fun i => p ^ i) hsub
  rw [sum_image (fun a _ b _ h => by omega)] at hle
  have heq_s : ∑ i ∈ range (k + 1), p ^ (i + (e - k)) = ∑ i ∈ range (k + 1), p ^ i * p ^ (e - k) := by
    apply sum_congr rfl; intro i _; rw [pow_add]
  linarith

private lemma def_of_sub_pow {val sig p k e : ℕ} (hp : 1 ≤ p) (hke : k ≤ e)
    (hdef : sig * powerSum p e < 2 * (val * p ^ e)) :
    sig * powerSum p k < 2 * (val * p ^ k) := by
  have h1 := powerSum_prefix_mono (p := p) hke
  have hpow : p ^ k * p ^ (e - k) = p ^ e := by rw [← pow_add, Nat.add_sub_cancel' hke]
  have hmul : (sig * powerSum p k) * p ^ (e - k) < (2 * (val * p ^ k)) * p ^ (e - k) := by
    calc (sig * powerSum p k) * p ^ (e - k)
        = sig * (powerSum p k * p ^ (e - k)) := by ring
      _ ≤ sig * powerSum p e := Nat.mul_le_mul_left sig h1
      _ < 2 * (val * p ^ e) := hdef
      _ = 2 * (val * (p ^ k * p ^ (e - k))) := by rw [hpow]
      _ = (2 * (val * p ^ k)) * p ^ (e - k) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma def_of_mul_def {val sig a sa : ℕ} (ha : 0 < a) (hge : a ≤ sa)
    (hdef : sig * sa < 2 * (val * a)) : sig < 2 * val := by
  have hmul : sig * a < (2 * val) * a := by
    calc sig * a ≤ sig * sa := Nat.mul_le_mul_left sig hge
      _ < 2 * (val * a) := hdef
      _ = (2 * val) * a := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

-- Ceiling helpers for loopR and loopS:
private lemma ceil_s_strict {vr sr s t es et : ℕ} (hs2 : 2 ≤ s) (hst : s + 2 ≤ t)
    (hab : sr * powerSum s es * powerSum t et > 2 * (vr * s ^ es * t ^ et)) :
    2 * vr * (s - 1) * (s + 1) < sr * s * (s + 2) := by
  have hps_s := powerSum_mul_pred_le hs2 es
  have hps_t := powerSum_mul_pred_le (by omega : 2 ≤ t) et
  have hrat : t * (s + 1) ≤ (t - 1) * (s + 2) := by
    have h1 : t * (s + 1) + t = t * (s + 2) := by ring
    have h2 : (t - 1) * (s + 2) + (s + 2) = t * (s + 2) := by
      calc (t - 1) * (s + 2) + (s + 2) = (t - 1 + 1) * (s + 2) := by ring
        _ = t * (s + 2) := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpos : 0 < (s - 1) * (t - 1) * (s + 1) := by
    have : 0 < s - 1 := by omega
    have : 0 < t - 1 := by omega
    positivity
  have hc1 : 2 * (vr * s ^ es * t ^ et) * ((s - 1) * (t - 1) * (s + 1)) <
      (sr * powerSum s es * powerSum t et) * ((s - 1) * (t - 1) * (s + 1)) :=
    Nat.mul_lt_mul_of_pos_right hab hpos
  have hc2 : (sr * powerSum s es * powerSum t et) * ((s - 1) * (t - 1) * (s + 1)) ≤
      sr * (s ^ es * t ^ et) * (s * (t * (s + 1))) := by
    calc _ = sr * ((powerSum s es * (s - 1)) * (powerSum t et * (t - 1))) * (s + 1) := by ring
      _ ≤ sr * ((s ^ es * s) * (t ^ et * t)) * (s + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left sr (Nat.mul_le_mul hps_s hps_t))
      _ = _ := by ring
  have hc3 : sr * (s ^ es * t ^ et) * (s * (t * (s + 1))) ≤
      sr * (s ^ es * t ^ et) * (s * ((t - 1) * (s + 2))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hrat)
  have hc4 : ((s ^ es * t ^ et) * (t - 1)) * (2 * vr * (s - 1) * (s + 1)) <
      ((s ^ es * t ^ et) * (t - 1)) * (sr * s * (s + 2)) := by linarith
  exact Nat.lt_of_mul_lt_mul_left hc4

private lemma ceil_r_strict {vq sq r s t er es et : ℕ} (hr2 : 2 ≤ r) (hrs : r + 2 ≤ s) (hst : s + 2 ≤ t)
    (hab : sq * powerSum r er * powerSum s es * powerSum t et > 2 * (vq * r ^ er * s ^ es * t ^ et)) :
    2 * vq * (r - 1) * (r + 1) * (r + 3) < sq * r * (r + 2) * (r + 4) := by
  have hps_r := powerSum_mul_pred_le hr2 er
  have hps_s := powerSum_mul_pred_le (by omega : 2 ≤ s) es
  have hps_t := powerSum_mul_pred_le (by omega : 2 ≤ t) et
  have hrat_s : s * (r + 1) ≤ (s - 1) * (r + 2) := by
    have h1 : s * (r + 1) + s = s * (r + 2) := by ring
    have h2 : (s - 1) * (r + 2) + (r + 2) = s * (r + 2) := by
      calc (s - 1) * (r + 2) + (r + 2) = (s - 1 + 1) * (r + 2) := by ring
        _ = s * (r + 2) := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hrat_t : t * (r + 3) ≤ (t - 1) * (r + 4) := by
    have h1 : t * (r + 3) + t = t * (r + 4) := by ring
    have h2 : (t - 1) * (r + 4) + (r + 4) = t * (r + 4) := by
      calc (t - 1) * (r + 4) + (r + 4) = (t - 1 + 1) * (r + 4) := by ring
        _ = t * (r + 4) := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpos : 0 < (r - 1) * (s - 1) * (t - 1) * (r + 1) * (r + 3) := by
    have : 0 < r - 1 := by omega
    have : 0 < s - 1 := by omega
    have : 0 < t - 1 := by omega
    positivity
  have hc1 : 2 * (vq * r ^ er * s ^ es * t ^ et) * ((r - 1) * (s - 1) * (t - 1) * (r + 1) * (r + 3)) <
      (sq * powerSum r er * powerSum s es * powerSum t et) * ((r - 1) * (s - 1) * (t - 1) * (r + 1) * (r + 3)) :=
    Nat.mul_lt_mul_of_pos_right hab hpos
  have hfac := Nat.mul_le_mul (Nat.mul_le_mul hps_r hps_s) hps_t
  have hc2 : (sq * powerSum r er * powerSum s es * powerSum t et) * ((r - 1) * (s - 1) * (t - 1) * (r + 1) * (r + 3)) ≤
      sq * (r ^ er * s ^ es * t ^ et) * (r * (s * (r + 1)) * (t * (r + 3))) := by
    calc _ = sq * ((powerSum r er * (r - 1)) * (powerSum s es * (s - 1)) * (powerSum t et * (t - 1))) *
               ((r + 1) * (r + 3)) := by ring
      _ ≤ sq * ((r ^ er * r) * (s ^ es * s) * (t ^ et * t)) * ((r + 1) * (r + 3)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left sq hfac)
      _ = _ := by ring
  have hc3 : sq * (r ^ er * s ^ es * t ^ et) * (r * (s * (r + 1)) * (t * (r + 3))) ≤
      sq * (r ^ er * s ^ es * t ^ et) * (r * ((s - 1) * (r + 2)) * ((t - 1) * (r + 4))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left r hrat_s) hrat_t)
  have hc4 : ((r ^ er * s ^ es * t ^ et) * ((s - 1) * (t - 1))) * (2 * vq * (r - 1) * (r + 1) * (r + 3)) <
      ((r ^ er * s ^ es * t ^ et) * ((s - 1) * (t - 1))) * (sq * r * (r + 2) * (r + 4)) := by linarith
  exact Nat.lt_of_mul_lt_mul_left hc4

private lemma checkEtGe2Loop_sound {val sig t maxb et : ℕ} (ht2 : 2 ≤ t) (het : 2 ≤ et)
    (hsize : val * t ^ et < limit21)
    (hab : sig * powerSum t et > 2 * (val * t ^ et))
    (hprim : ∀ j, 1 ≤ j → j < et → sig * powerSum t j < 2 * (val * t ^ j)) :
    ∀ k pe sp fuel, pe = t ^ k → sp = powerSum t k → 2 ≤ k → k ≤ et →
      checkEtGe2Loop val sig t maxb fuel pe sp = true →
      sig * powerSum t et - 2 * (val * t ^ et) > maxb := by
  intro k pe sp fuel
  induction fuel generalizing k pe sp with
  | zero => intro _ _ _ _ h; simp [checkEtGe2Loop] at h
  | succ fuel ih =>
    intro hpe hsp hk2 hkle hloop
    simp only [checkEtGe2Loop] at hloop
    have hpe_le : pe ≤ t ^ et := hpe ▸ Nat.pow_le_pow_right (by omega) hkle
    have hlt_lim : val * pe < limit21 := lt_of_le_of_lt (Nat.mul_le_mul_left val hpe_le) hsize
    rw [if_neg (not_le_of_gt hlt_lim)] at hloop
    rcases Nat.eq_or_lt_of_le hkle with rfl | hlt_k
    · rw [hpe, hsp] at hloop
      have hab' : sig * powerSum t k > 2 * val * t ^ k := by linarith
      rw [if_pos hab'] at hloop
      have hdec := of_decide_eq_true hloop
      rw [mul_assoc] at hdec
      exact hdec
    · have hdef := hprim k (by omega) hlt_k
      rw [hpe, hsp] at hloop
      have hnot : ¬ sig * powerSum t k > 2 * val * t ^ k := by linarith
      rw [if_neg hnot] at hloop
      exact ih (k + 1) (t ^ k * t) (powerSum t k * t + 1) (by rw [pow_succ]) (by rw [powerSum_step])
        (by omega) hlt_k hloop

private lemma checkLeaf_sound {bad : List ℕ} {maxb s vs ss t et : ℕ}
    (hmaxb : ∀ b ∈ bad, b ≤ maxb) (hodd_n : Odd (vs * t ^ et))
    (ht_odd : Odd t) (ht_gt : s + 2 ≤ t) (ht2 : 2 ≤ t) (het : 1 ≤ et)
    (hsize : vs * t ^ et < limit21) (hdef : ss < 2 * vs)
    (hab : ss * powerSum t et > 2 * (vs * t ^ et))
    (hprim : ∀ j, 1 ≤ j → j < et → ss * powerSum t j < 2 * (vs * t ^ j))
    (hchk : checkLeaf bad maxb s vs ss = true) :
    (cap5 ≤ vs ∨ 12 ≤ 2 * vs - ss) ∧ ss * powerSum t et - 2 * (vs * t ^ et) ∉ bad := by
  simp only [checkLeaf] at hchk
  set Ds := 2 * vs - ss
  have hguard : cap5 ≤ vs ∨ 12 ≤ Ds := by
    by_contra! h
    have hf : (!(decide (vs ≥ cap5) || decide (Ds ≥ 12))) = true := by
      simp [Nat.not_le.mpr h.1, Nat.not_le.mpr h.2]
    rw [if_pos hf] at hchk; simp at hchk
  have hf : (!(decide (vs ≥ cap5) || decide (Ds ≥ 12))) = false := by
    rcases hguard with h | h <;> simp [h]
  rw [if_neg (by simp [hf])] at hchk
  refine ⟨hguard, ?_⟩
  by_cases he1 : et = 1
  · subst he1
    have hok1 : ((Ds > maxb && (ss % Ds == 0 || ss % Ds > maxb)) || goodState bad vs ss) = true := by
      by_contra! h
      have hf1 : (!((decide (Ds > maxb) && (ss % Ds == 0 || decide (ss % Ds > maxb))) || goodState bad vs ss)) = true := by
        simp_all
      rw [if_pos hf1] at hchk; simp at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok1
    rcases hok1 with ⟨hDgt, hrem⟩ | hgood
    · simp only [powerSum, zero_add, pow_one] at hab ⊢
      have hEeq : ss * (1 * t + 1) - 2 * (vs * t) = ss - Ds * t := by
        have h1 : Ds * t + ss * t = 2 * vs * t := by
          have : Ds + ss = 2 * vs := by omega
          nlinarith
        have h2 : ss * (1 * t + 1) = ss + ss * t := by ring
        have h3 : 2 * (vs * t) = 2 * vs * t := by ring
        omega
      have hDq_lt : Ds * t < ss := by
        have h1 : Ds * t + ss * t = 2 * vs * t := by
          have : Ds + ss = 2 * vs := by omega
          nlinarith
        have h2 : ss * (1 * t + 1) = ss + ss * t := by ring
        have h3 : 2 * (vs * t) = 2 * vs * t := by ring
        omega
      have hmod : (ss - Ds * t) % Ds = ss % Ds := by
        have h1 : ss = (ss - Ds * t) + Ds * t := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
      have hEgt : maxb < ss - Ds * t := by
        rcases hrem with h0 | hgt
        · have hdvd : Ds ∣ ss - Ds * t := Nat.dvd_of_mod_eq_zero (by rw [hmod, h0])
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hle := Nat.mod_le (ss - Ds * t) Ds
          omega
      rw [hEeq]
      intro hmem; have := hmaxb _ hmem; omega
    · exact goodState_sound hodd_n (dvd_mul_right vs _) (dvd_mul_right ss _) hab hgood
  · have het2 : 2 ≤ et := by omega
    have hok1_neg : (!((decide (Ds > maxb) && (ss % Ds == 0 || decide (ss % Ds > maxb))) || goodState bad vs ss)) = false := by
      by_contra! h
      rw [if_pos (by simpa using h)] at hchk; simp at hchk
    rw [if_neg (by simp [hok1_neg])] at hchk
    have hdef_t : ss * (t + 1) < 2 * (vs * t) := by
      have h1 := hprim 1 le_rfl (by omega)
      simpa [powerSum, mul_comm] using h1
    obtain ⟨hmod_ne, ht_eq⟩ := unique_t_of_e_ge_2 hdef ht2 hdef_t hab
    rw [if_neg (by simpa [Ds] using hmod_ne)] at hchk
    have ht_eq' : ss / Ds + 1 = t := ht_eq.symm
    have ht_size : vs * t * t < limit21 := by
      have hsq : t * t ≤ t ^ et := by
        calc t * t = t ^ 2 := by ring
          _ ≤ t ^ et := Nat.pow_le_pow_right (by omega) het2
      calc vs * t * t = vs * (t * t) := by ring
        _ ≤ vs * t ^ et := Nat.mul_le_mul_left vs hsq
        _ < limit21 := hsize
    have ht_mod2 : t % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := ht_odd; omega
    have hcond_f : ¬ (ss / Ds + 1 < s + 2 ∨ (ss / Ds + 1) % 2 = 0 ∨
        vs * (ss / Ds + 1) * (ss / Ds + 1) ≥ limit21) := by
      rw [ht_eq']; omega
    have hif_f : ((decide (ss / Ds + 1 < s + 2) || (ss / Ds + 1) % 2 == 0 ||
        decide (vs * (ss / Ds + 1) * (ss / Ds + 1) ≥ limit21)) = true) → False := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      intro h; exact hcond_f (by tauto)
    rw [if_neg hif_f] at hchk
    by_cases hg : goodState bad vs ss = true
    · exact goodState_sound hodd_n (dvd_mul_right vs _) (dvd_mul_right ss _) hab hg
    · rw [if_neg (by simp [hg])] at hchk
      rw [ht_eq'] at hchk
      have hgt := checkEtGe2Loop_sound ht2 het2 hsize hab hprim 2 (t * t) (t * t + t + 1) 40
        (by ring) (by simp [powerSum]; ring) le_rfl het2 hchk
      intro hmem; have := hmaxb _ hmem; omega

private lemma ceil_s_mono {m4 s4 sCur s : ℕ} (hodd_c : Odd sCur) (hle : sCur ≤ s)
    (hceil_s : 2 * m4 * (s - 1) * (s + 1) < s4 * s * (s + 2)) :
    2 * m4 * (sCur - 1) * (sCur + 1) < s4 * sCur * (sCur + 2) := by
  have hs1 : sCur ≥ 1 := by obtain ⟨k, rfl⟩ := hodd_c; omega
  have hA : (sCur - 1) * s ≤ (s - 1) * sCur := by
    have h1 : (sCur - 1) * s + s = sCur * s := by
      calc (sCur - 1) * s + s = (sCur - 1 + 1) * s := by ring
        _ = sCur * s := by rw [Nat.sub_add_cancel hs1]
    have h2 : (s - 1) * sCur + sCur = s * sCur := by
      calc (s - 1) * sCur + sCur = (s - 1 + 1) * sCur := by ring
        _ = s * sCur := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hB : (sCur + 1) * (s + 2) ≤ (s + 1) * (sCur + 2) := by nlinarith
  have hmono : (sCur - 1) * (sCur + 1) * (s * (s + 2)) ≤ (s - 1) * (s + 1) * (sCur * (sCur + 2)) := by
    have hAB := Nat.mul_le_mul hA hB; linarith
  have h1 : (s * (s + 2)) * (2 * m4 * (sCur - 1) * (sCur + 1)) ≤
      (sCur * (sCur + 2)) * (2 * m4 * (s - 1) * (s + 1)) := by
    have := Nat.mul_le_mul_left (2 * m4) hmono; linarith
  have h2 : (sCur * (sCur + 2)) * (2 * m4 * (s - 1) * (s + 1)) <
      (sCur * (sCur + 2)) * (s4 * s * (s + 2)) :=
    Nat.mul_lt_mul_of_pos_left hceil_s (by positivity)
  have h3 : (s * (s + 2)) * (2 * m4 * (sCur - 1) * (sCur + 1)) <
      (s * (s + 2)) * (s4 * sCur * (sCur + 2)) := by linarith
  exact Nat.lt_of_mul_lt_mul_left h3

private lemma ceil_r_mono {m3 s3 rCur r : ℕ} (hodd_c : Odd rCur) (hle : rCur ≤ r)
    (hceil_r : 2 * m3 * (r - 1) * (r + 1) * (r + 3) < s3 * r * (r + 2) * (r + 4)) :
    2 * m3 * (rCur - 1) * (rCur + 1) * (rCur + 3) < s3 * rCur * (rCur + 2) * (rCur + 4) := by
  have hr1 : rCur ≥ 1 := by obtain ⟨k, rfl⟩ := hodd_c; omega
  have hA : (rCur - 1) * r ≤ (r - 1) * rCur := by
    have h1 : (rCur - 1) * r + r = rCur * r := by
      calc (rCur - 1) * r + r = (rCur - 1 + 1) * r := by ring
        _ = rCur * r := by rw [Nat.sub_add_cancel hr1]
    have h2 : (r - 1) * rCur + rCur = r * rCur := by
      calc (r - 1) * rCur + rCur = (r - 1 + 1) * rCur := by ring
        _ = r * rCur := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hB : (rCur + 1) * (r + 2) ≤ (r + 1) * (rCur + 2) := by nlinarith
  have hC : (rCur + 3) * (r + 4) ≤ (r + 3) * (rCur + 4) := by nlinarith
  have hmono : ((rCur - 1) * (rCur + 1) * (rCur + 3)) * (r * (r + 2) * (r + 4)) ≤
      ((r - 1) * (r + 1) * (r + 3)) * (rCur * (rCur + 2) * (rCur + 4)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC; linarith
  have h1 : (r * (r + 2) * (r + 4)) * (2 * m3 * (rCur - 1) * (rCur + 1) * (rCur + 3)) ≤
      (rCur * (rCur + 2) * (rCur + 4)) * (2 * m3 * (r - 1) * (r + 1) * (r + 3)) := by
    have := Nat.mul_le_mul_left (2 * m3) hmono; linarith
  have h2 : (rCur * (rCur + 2) * (rCur + 4)) * (2 * m3 * (r - 1) * (r + 1) * (r + 3)) <
      (rCur * (rCur + 2) * (rCur + 4)) * (s3 * r * (r + 2) * (r + 4)) :=
    Nat.mul_lt_mul_of_pos_left hceil_r (by positivity)
  have h3 : (r * (r + 2) * (r + 4)) * (2 * m3 * (rCur - 1) * (rCur + 1) * (rCur + 3)) <
      (r * (r + 2) * (r + 4)) * (s3 * rCur * (rCur + 2) * (rCur + 4)) := by linarith
  exact Nat.lt_of_mul_lt_mul_left h3

-- Main soundness theorem for checkPQ!
set_option maxHeartbeats 1200000 in
private lemma checkPQ_sound {p q e7Min maxb e7 ep eq_ r er s es t et : ℕ} {bad : List ℕ}
    (hmaxb : ∀ b ∈ bad, b ≤ maxb)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hr2 : 2 ≤ r) (hs2 : 2 ≤ s) (ht2 : 2 ≤ t)
    (hr_odd : Odd r) (hs_odd : Odd s) (ht_odd : Odd t)
    (hodd_n : Odd (9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et))
    (hr_gt : q + 2 ≤ r) (hs_gt : r + 2 ≤ s) (ht_gt : s + 2 ≤ t)
    (hr_nd : r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 ∧ r % 13 ≠ 0)
    (hs_nd : s % 3 ≠ 0 ∧ s % 5 ≠ 0 ∧ s % 7 ≠ 0 ∧ s % 13 ≠ 0)
    (he7_min : e7Min ≤ e7) (he7_16 : e7 ≤ 16) (he7_case : e7Min = 1 ∨ e7Min = 2)
    (hep : 1 ≤ ep) (heq : 1 ≤ eq_) (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et)
    (hsize : 9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et < limit21)
    (hdef5 : 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ * powerSum r er * powerSum s es <
        2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es))
    (hab : 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ * powerSum r er * powerSum s es * powerSum t et >
        2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et))
    (hprim_t : ∀ j, 1 ≤ j → j < et →
        13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_ * powerSum r er * powerSum s es * powerSum t j <
        2 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ j))
    (hchk : checkPQ p q e7Min bad maxb = true) :
    let m3 := 9 * 7 ^ e7 * p ^ ep * q ^ eq_
    let s3 := 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_
    let m4 := m3 * r ^ er
    let s4 := s3 * powerSum r er
    let m5 := m4 * s ^ es
    let s5 := s4 * powerSum s es
    (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧
    (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
    (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧
    (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
  set v7 := 9 * 7 ^ e7
  set s7 := 13 * powerSum 7 e7
  set vp := v7 * p ^ ep
  set sp := s7 * powerSum p ep
  set m3 := vp * q ^ eq_
  set s3 := sp * powerSum q eq_
  set m4 := m3 * r ^ er
  set s4 := s3 * powerSum r er
  set m5 := m4 * s ^ es
  set s5 := s4 * powerSum s es
  have hdef4 : s4 < 2 * m4 := def_of_mul_def (pow_pos (by omega) _) (powerSum_ge_pow s es) hdef5
  have hdef3 : s3 < 2 * m3 := def_of_mul_def (pow_pos (by omega) _) (powerSum_ge_pow r er) hdef4
  have hdefp : sp < 2 * vp := def_of_mul_def (pow_pos (by omega) _) (powerSum_ge_pow q eq_) hdef3
  have hdef7 : s7 < 2 * v7 := def_of_mul_def (pow_pos (by omega) _) (powerSum_ge_pow p ep) hdefp
  have hp_le : p ≤ p ^ ep := Nat.le_self_pow (by omega) p
  have hq_le : q ≤ q ^ eq_ := Nat.le_self_pow (by omega) q
  have hr_le : r ≤ r ^ er := Nat.le_self_pow (by omega) r
  have hs_le : s ≤ s ^ es := Nat.le_self_pow (by omega) s
  have ht_le : t ≤ t ^ et := Nat.le_self_pow (by omega) t
  -- Helper: from canPrune at any ancestor (v, sv) dividing (m3, s3), (m4, s4), (m5, s5), (n, σ(n))
  have prune_all : ∀ {v sv minG : ℕ}, 34 ≤ minG → v ≤ m3 → v ∣ m3 → sv ∣ s3 →
      canPrune bad cap5 minG v sv = true →
      (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧ (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro v sv minG hG hv_le hv_dvd hs_dvd hpr
    have hm3_le_m4 : m3 ≤ m4 := Nat.le_mul_of_pos_right m3 (pow_pos (by omega) _)
    have hm4_le_m5 : m4 ≤ m5 := Nat.le_mul_of_pos_right m4 (pow_pos (by omega) _)
    have h1 := canPrune_def_ge hv_le hv_dvd hs_dvd hdef3 hpr
    have h2 := canPrune_def_ge (le_trans hv_le hm3_le_m4) (dvd_trans hv_dvd (dvd_mul_right _ _))
      (dvd_trans hs_dvd (dvd_mul_right _ _)) hdef4 hpr
    have h3 := canPrune_def_ge (le_trans hv_le (le_trans hm3_le_m4 hm4_le_m5))
      (dvd_trans hv_dvd (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)))
      (dvd_trans hs_dvd (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))) hdef5 hpr
    have hgood : goodState bad v sv = true := by
      simp only [canPrune, Bool.and_eq_true] at hpr; exact hpr.2
    have h4 := goodState_sound hodd_n
      (dvd_trans hv_dvd (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))))
      (dvd_trans hs_dvd (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))))
      hab hgood
    refine ⟨?_, ?_, ?_, h4⟩
    · rcases h1 with h | h
      · exact Or.inl (by unfold cap3 cap5 at *; omega)
      · exact Or.inr (le_trans (by omega) h)
    · rcases h2 with h | h
      · exact Or.inl (by unfold cap4 cap5 at *; omega)
      · exact Or.inr (le_trans (by omega) h)
    · rcases h3 with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans (by omega) h)
  -- Walk loopEs:
  have walk_es : ∀ k pe sp_s fuel, pe = s ^ k → sp_s = powerSum s k → k ≤ es →
      loopEs bad maxb m4 s4 s fuel pe sp_s = true →
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro k pe sp_s fuel
    induction fuel generalizing k pe sp_s with
    | zero => intro _ _ _ h; simp [loopEs] at h
    | succ fuel ih =>
      intro hpe hsp hk hloop
      simp only [loopEs] at hloop
      have hpe_le : pe ≤ s ^ es := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : m4 * pe * (s + 2) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m4 hpe_le) (le_trans ht_gt ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : s4 * sp_s < 2 * (m4 * pe) := hpe ▸ hsp ▸ def_of_sub_pow (by omega) hk hdef5
      rw [if_neg (not_le_of_gt hdefk), Bool.and_eq_true] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp] at hloop
        exact checkLeaf_sound hmaxb hodd_n ht_odd ht_gt ht2 het hsize hdef5 hab hprim_t hloop.1
      · exact ih (k + 1) (pe * s) (sp_s * s + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop.2
  -- Walk loopS:
  have walk_s : ∀ sCur fuel, Odd sCur → sCur ≤ s →
      loopS bad maxb m4 s4 fuel sCur = true →
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro sCur fuel
    induction fuel generalizing sCur with
    | zero => intro _ _ h; simp [loopS] at h
    | succ fuel ih =>
      intro hodd_c hle hloop
      simp only [loopS] at hloop
      have hlt : m4 * sCur * (sCur + 2) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m4 (le_trans hle hs_le))
          (le_trans (by omega : sCur + 2 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hceil_c := ceil_s_mono hodd_c hle (ceil_s_strict hs2 ht_gt hab)
      rw [if_neg (not_le_of_gt hceil_c), Bool.and_eq_true] at hloop
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt_c
      · have hskip_f : (sCur % 3 == 0 || sCur % 5 == 0 || sCur % 7 == 0 || sCur % 13 == 0) = false := by
          simp [hs_nd.1, hs_nd.2.1, hs_nd.2.2.1, hs_nd.2.2.2]
        have h1 := hloop.1
        rw [if_neg (by simp [hskip_f])] at h1
        exact walk_es 1 sCur (sCur + 1) 40 (by ring) (by simp [powerSum]) hes h1
      · have hle2 : sCur + 2 ≤ s := by
          obtain ⟨a, ha⟩ := hodd_c; obtain ⟨b, hb⟩ := hs_odd; omega
        exact ih (sCur + 2) (by obtain ⟨a, rfl⟩ := hodd_c; exact ⟨a + 1, by omega⟩) hle2 hloop.2
  -- Walk loopEr:
  have walk_er : ∀ k pe sp_r fuel, pe = r ^ k → sp_r = powerSum r k → k ≤ er →
      loopEr bad maxb m3 s3 r fuel pe sp_r = true →
      (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧ (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧
      (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro k pe sp_r fuel
    induction fuel generalizing k pe sp_r with
    | zero => intro _ _ _ h; simp [loopEr] at h
    | succ fuel ih =>
      intro hpe hsp hk hloop
      simp only [loopEr] at hloop
      have hpe_le : pe ≤ r ^ er := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : m3 * pe * (r + 2) * (r + 4) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 hpe_le)
          (le_trans hs_gt hs_le)) (le_trans (by omega : r + 4 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : s3 * sp_r < 2 * (m3 * pe) := hpe ▸ hsp ▸ def_of_sub_pow (by omega) hk hdef4
      rw [if_neg (not_le_of_gt hdefk)] at hloop
      have hguard4 : cap4 ≤ m3 * pe ∨ 23 ≤ 2 * (m3 * pe) - s3 * sp_r := by
        by_contra! h
        have hf : (!(decide (m3 * pe ≥ cap4) || decide (2 * (m3 * pe) - s3 * sp_r ≥ 23))) = true := by
          simp [Nat.not_le.mpr h.1, Nat.not_le.mpr h.2]
        rw [if_pos hf] at hloop; simp at hloop
      have hf4 : (!(decide (m3 * pe ≥ cap4) || decide (2 * (m3 * pe) - s3 * sp_r ≥ 23))) = false := by
        rcases hguard4 with h | h <;> simp [h]
      rw [if_neg (by simp [hf4])] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp] at hloop hguard4
        refine ⟨hguard4, ?_⟩
        by_cases hpr : canPrune bad cap5 12 m4 s4 = true
        · have h5 := canPrune_def_ge (Nat.le_mul_of_pos_right m4 (pow_pos (by omega) _))
            (dvd_mul_right _ _) (dvd_mul_right _ _) hdef5 hpr
          have hgood : goodState bad m4 s4 = true := by
            simp only [canPrune, Bool.and_eq_true] at hpr; exact hpr.2
          have hE := goodState_sound hodd_n
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hab hgood
          exact ⟨h5, hE⟩
        · rw [if_neg (by simpa [m4, s4] using hpr), Bool.and_eq_true] at hloop
          set Dr := 2 * m4 - s4
          have hs_lo1 : s4 / Dr + 1 ≤ s := by
            have hdef_s1 : s4 * (s + 1) < 2 * (m4 * s) := by
              have h1 := def_of_sub_pow (by omega) hes hdef5
              simpa [powerSum, mul_comm] using h1
            have h1 : Dr * s + s4 * s = 2 * m4 * s := by
              have : Dr + s4 = 2 * m4 := by omega
              nlinarith
            have h2 : s4 * (s + 1) = s4 * s + s4 := by ring
            have h3 : 2 * (m4 * s) = 2 * m4 * s := by ring
            have hlt_s : s4 < Dr * s := by omega
            have hdm := Nat.div_add_mod s4 Dr
            have hle_mul : Dr * (s4 / Dr) < Dr * s := by omega
            exact Nat.lt_of_mul_lt_mul_left hle_mul
          set s0 := max (r + 2) (s4 / Dr + 1)
          have hs0_le : s0 ≤ s := max_le hs_gt hs_lo1
          set sLo := if s0 % 2 == 0 then s0 + 1 else s0
          have hsLo_odd : Odd sLo := by
            dsimp only [sLo]
            split_ifs with h
            · have h2 : s0 % 2 = 0 := by simpa using h
              exact ⟨s0 / 2, by omega⟩
            · have h2 : s0 % 2 ≠ 0 := by simpa using h
              exact ⟨s0 / 2, by omega⟩
          have hsLo_le : sLo ≤ s := by
            dsimp only [sLo]
            split_ifs with h
            · have h2 : s0 % 2 = 0 := by simpa using h
              obtain ⟨k, hk⟩ := hs_odd; omega
            · exact hs0_le
          exact walk_s sLo 20000 hsLo_odd hsLo_le hloop.1
      · by_cases hpr : canPrune bad cap5 12 (m3 * pe) (s3 * sp_r) = true
        · rw [if_pos hpr] at hloop
          exact ih (k + 1) (pe * r) (sp_r * r + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop
        · rw [if_neg (by simp [hpr]), Bool.and_eq_true] at hloop
          exact ih (k + 1) (pe * r) (sp_r * r + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop.2
  -- Walk loopR:
  have walk_r : ∀ rCur fuel, Odd rCur → rCur ≤ r →
      loopR bad maxb m3 s3 fuel rCur = true →
      (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧ (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧
      (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro rCur fuel
    induction fuel generalizing rCur with
    | zero => intro _ _ h; simp [loopR] at h
    | succ fuel ih =>
      intro hodd_c hle hloop
      simp only [loopR] at hloop
      have hlt : m3 * rCur * (rCur + 2) * (rCur + 4) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 (le_trans hle hr_le))
          (le_trans (by omega : rCur + 2 ≤ s) hs_le)) (le_trans (by omega : rCur + 4 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hceil_c := ceil_r_mono hodd_c hle (ceil_r_strict hr2 hs_gt ht_gt hab)
      rw [if_neg (not_le_of_gt hceil_c), Bool.and_eq_true] at hloop
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt_c
      · have hskip_f : (rCur % 3 == 0 || rCur % 5 == 0 || rCur % 7 == 0 || rCur % 13 == 0) = false := by
          simp [hr_nd.1, hr_nd.2.1, hr_nd.2.2.1, hr_nd.2.2.2]
        have h1 := hloop.1
        rw [if_neg (by simp [hskip_f])] at h1
        exact walk_er 1 rCur (rCur + 1) 40 (by ring) (by simp [powerSum]) her h1
      · have hle2 : rCur + 2 ≤ r := by
          obtain ⟨a, ha⟩ := hodd_c; obtain ⟨b, hb⟩ := hr_odd; omega
        exact ih (rCur + 2) (by obtain ⟨a, rfl⟩ := hodd_c; exact ⟨a + 1, by omega⟩) hle2 hloop.2
  -- Walk loopEq:
  have walk_eq : ∀ k pe spq fuel, pe = q ^ k → spq = powerSum q k → k ≤ eq_ →
      loopEq bad maxb vp sp q fuel pe spq = true →
      (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧ (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro k pe spq fuel
    induction fuel generalizing k pe spq with
    | zero => intro _ _ _ h; simp [loopEq] at h
    | succ fuel ih =>
      intro hpe hsp hk hloop
      simp only [loopEq] at hloop
      have hpe_le : pe ≤ q ^ eq_ := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : vp * pe * (q + 2) * (q + 4) * (q + 6) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left vp hpe_le)
          (le_trans hr_gt hr_le)) (le_trans (by omega : q + 4 ≤ s) hs_le))
          (le_trans (by omega : q + 6 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : sp * spq < 2 * (vp * pe) := hpe ▸ hsp ▸ def_of_sub_pow (by omega) hk hdef3
      rw [if_neg (not_le_of_gt hdefk)] at hloop
      have hguard3 : cap3 ≤ vp * pe ∨ 34 ≤ 2 * (vp * pe) - sp * spq := by
        by_contra! h
        have hf : (!(decide (vp * pe ≥ cap3) || decide (2 * (vp * pe) - sp * spq ≥ 34))) = true := by
          simp [Nat.not_le.mpr h.1, Nat.not_le.mpr h.2]
        rw [if_pos hf] at hloop; simp at hloop
      have hf3 : (!(decide (vp * pe ≥ cap3) || decide (2 * (vp * pe) - sp * spq ≥ 34))) = false := by
        rcases hguard3 with h | h <;> simp [h]
      rw [if_neg (by simp [hf3])] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp] at hloop hguard3
        refine ⟨hguard3, ?_⟩
        by_cases hpr : canPrune bad cap5 23 m3 s3 = true
        · have h4 := canPrune_def_ge (Nat.le_mul_of_pos_right m3 (pow_pos (by omega) _))
            (dvd_mul_right _ _) (dvd_mul_right _ _) hdef4 hpr
          have h5 := canPrune_def_ge (le_trans (Nat.le_mul_of_pos_right m3 (pow_pos (by omega) _))
              (Nat.le_mul_of_pos_right m4 (pow_pos (by omega) _)))
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdef5 hpr
          have hgood : goodState bad m3 s3 = true := by
            simp only [canPrune, Bool.and_eq_true] at hpr; exact hpr.2
          have hE := goodState_sound hodd_n
            (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)))
            (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))) hab hgood
          refine ⟨?_, ?_, hE⟩
          · rcases h4 with h | h
            · exact Or.inl (by unfold cap4 cap5 at *; omega)
            · exact Or.inr h
          · rcases h5 with h | h
            · exact Or.inl h
            · exact Or.inr (le_trans (by omega) h)
        · rw [if_neg (by simpa [m3, s3] using hpr), Bool.and_eq_true] at hloop
          set Dq := 2 * m3 - s3
          have hr_lo1 : s3 / Dq + 1 ≤ r := by
            have hdef_r1 : s3 * (r + 1) < 2 * (m3 * r) := by
              have h1 := def_of_sub_pow (by omega) her hdef4
              simpa [powerSum, mul_comm] using h1
            have h1 : Dq * r + s3 * r = 2 * m3 * r := by
              have : Dq + s3 = 2 * m3 := by omega
              nlinarith
            have h2 : s3 * (r + 1) = s3 * r + s3 := by ring
            have h3 : 2 * (m3 * r) = 2 * m3 * r := by ring
            have hlt_r : s3 < Dq * r := by omega
            have hdm := Nat.div_add_mod s3 Dq
            have hle_mul : Dq * (s3 / Dq) < Dq * r := by omega
            exact Nat.lt_of_mul_lt_mul_left hle_mul
          set r0 := max (q + 2) (s3 / Dq + 1)
          have hr0_le : r0 ≤ r := max_le hr_gt hr_lo1
          set rLo := if r0 % 2 == 0 then r0 + 1 else r0
          have hrLo_odd : Odd rLo := by
            dsimp only [rLo]
            split_ifs with h
            · have h2 : r0 % 2 = 0 := by simpa using h
              exact ⟨r0 / 2, by omega⟩
            · have h2 : r0 % 2 ≠ 0 := by simpa using h
              exact ⟨r0 / 2, by omega⟩
          have hrLo_le : rLo ≤ r := by
            dsimp only [rLo]
            split_ifs with h
            · have h2 : r0 % 2 = 0 := by simpa using h
              obtain ⟨k, hk⟩ := hr_odd; omega
            · exact hr0_le
          exact walk_r rLo 500 hrLo_odd hrLo_le hloop.1
      · by_cases hpr : canPrune bad cap5 23 (vp * pe) (sp * spq) = true
        · rw [if_pos hpr] at hloop
          exact ih (k + 1) (pe * q) (spq * q + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop
        · rw [if_neg (by simp [hpr]), Bool.and_eq_true] at hloop
          exact ih (k + 1) (pe * q) (spq * q + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop.2
  -- Walk loopEp:
  have walk_ep : ∀ k pe spp fuel, pe = p ^ k → spp = powerSum p k → k ≤ ep →
      loopEp bad maxb v7 s7 p q fuel pe spp = true →
      (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧ (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro k pe spp fuel
    induction fuel generalizing k pe spp with
    | zero => intro _ _ _ h; simp [loopEp] at h
    | succ fuel ih =>
      intro hpe hsp hk hloop
      simp only [loopEp] at hloop
      have hpe_le : pe ≤ p ^ ep := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : v7 * pe * q * (q + 2) * (q + 4) * (q + 6) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left v7 hpe_le) hq_le) (le_trans hr_gt hr_le))
          (le_trans (by omega : q + 4 ≤ s) hs_le)) (le_trans (by omega : q + 6 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : s7 * spp < 2 * (v7 * pe) := hpe ▸ hsp ▸ def_of_sub_pow (by omega) hk hdefp
      rw [if_neg (not_le_of_gt hdefk)] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp] at hloop
        by_cases hpr : canPrune bad cap5 34 vp sp = true
        · exact prune_all le_rfl (Nat.le_mul_of_pos_right vp (pow_pos (by omega) _))
            (dvd_mul_right _ _) (dvd_mul_right _ _) hpr
        · rw [if_neg (by simpa [vp, sp] using hpr), Bool.and_eq_true] at hloop
          exact walk_eq 1 q (q + 1) 40 (by ring) (by simp [powerSum]) heq hloop.1
      · by_cases hpr : canPrune bad cap5 34 (v7 * pe) (s7 * spp) = true
        · rw [if_pos hpr] at hloop
          exact ih (k + 1) (pe * p) (spp * p + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop
        · rw [if_neg (by simp [hpr]), Bool.and_eq_true] at hloop
          exact ih (k + 1) (pe * p) (spp * p + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step]) hlt_k hloop.2
  -- Walk loopE7:
  have walk_e7 : ∀ k pe sp7 fuel, pe = 7 ^ k → sp7 = powerSum 7 k → k ≤ e7 → e7 < k + fuel →
      loopE7 bad maxb p q fuel pe sp7 = true →
      (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧ (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧ (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ bad) := by
    intro k pe sp7 fuel
    induction fuel generalizing k pe sp7 with
    | zero => intro _ _ _ h1 h2; omega
    | succ fuel ih =>
      intro hpe hsp hk hltf hloop
      simp only [loopE7] at hloop
      have hpe_le : pe ≤ 7 ^ e7 := hpe ▸ Nat.pow_le_pow_right (by omega) hk
      have hlt : 9 * pe * p * q * (q + 2) * (q + 4) * (q + 6) < limit21 :=
        lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 9 hpe_le) hp_le) hq_le) (le_trans hr_gt hr_le))
          (le_trans (by omega : q + 4 ≤ s) hs_le)) (le_trans (by omega : q + 6 ≤ t) ht_le)) hsize
      rw [if_neg (not_le_of_gt hlt)] at hloop
      have hdefk : 13 * sp7 < 2 * (9 * pe) := hpe ▸ hsp ▸ def_of_sub_pow (by omega) hk hdef7
      rw [if_neg (not_le_of_gt hdefk)] at hloop
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt_k
      · rw [hpe, hsp] at hloop
        by_cases hpr : canPrune bad cap5 34 v7 s7 = true
        · exact prune_all le_rfl
            (le_trans (Nat.le_mul_of_pos_right v7 (pow_pos (by omega) _))
              (Nat.le_mul_of_pos_right vp (pow_pos (by omega) _)))
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
            (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hpr
        · rw [if_neg (by simpa [v7, s7] using hpr), Bool.and_eq_true] at hloop
          exact walk_ep 1 p (p + 1) 40 (by ring) (by simp [powerSum]) hep hloop.1
      · by_cases hpr : canPrune bad cap5 34 (9 * pe) (13 * sp7) = true
        · rw [if_pos hpr] at hloop
          exact ih (k + 1) (pe * 7) (sp7 * 7 + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step])
            hlt_k (by omega) hloop
        · rw [if_neg (by simp [hpr]), Bool.and_eq_true] at hloop
          exact ih (k + 1) (pe * 7) (sp7 * 7 + 1) (by rw [hpe, pow_succ]) (by rw [hsp, powerSum_step])
            hlt_k (by omega) hloop.2
  simp only [checkPQ] at hchk
  rcases he7_case with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hchk
    exact walk_e7 1 7 8 16 (by norm_num) (by decide) he7_min (by omega) hchk
  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
    exact walk_e7 2 49 57 15 (by norm_num) (by decide) he7_min (by omega) hchk

private lemma pseudoperfect_of_covers_and_excess {n p q L : ℕ}
    (hmem : (p, q) ∈ allValidPairs) (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hpq : p ≠ q)
    (hdvd : 9 * 7 * p * q ∣ n) (ha : n.Abundant)
    (hL : L ≤ 79) (hC : Covers n.properDivisors L 3)
    (hnb : (∑ d ∈ n.divisors, d) - 2 * n ∉ badOf p q) : n.Pseudoperfect := by
  set E := (∑ d ∈ n.divisors, d) - 2 * n
  have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hsubE : SubsetSum n.properDivisors E := by
    by_cases hlt : E < L
    · have hsub : (9 * 7 * p * q).properDivisors ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd1 hdvd, lt_of_lt_of_le hd2 (Nat.le_of_dvd ha.pos hdvd)⟩
      exact subsetSum_mono hsub (small79_of_mem hmem hp hq hp3 hp7 hq3 hq7 hpq (by omega) hnb)
    · have h2L := hC.1
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hn_ge : 79 ≤ n := le_trans (by nlinarith) (Nat.le_of_dvd ha.pos hdvd)
      exact hC.2.1 E (by omega) (by omega)
  obtain ⟨T, hT, hTsum⟩ := hsubE
  refine ⟨ha.pos, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hsdiff := sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Section 6: Final assembly and `OMA.solution` -/

private lemma prime_not_dvd_of_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    q % p ≠ 0 := by
  intro h
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero h
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
  omega

private lemma coprime_of_primes_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)

private lemma pq_classify {p q e7 : ℕ} (hq : q.Prime) (hpq : p < q) (he7 : 1 ≤ e7)
    (hcond : (p = 11 ∧ q ≤ if e7 = 1 then 37 else 43) ∨
      (p = 13 ∧ q ≤ if e7 = 1 then 29 else 37) ∨
      (p = 17 ∧ q ≤ if e7 = 1 then 23 else 29) ∨
      (p = 19 ∧ q ≤ if e7 = 1 then 23 else 29)) :
    (p, q) ∈ allValidPairs ∧
    (p = 11 ∧ q = 41 → 2 ≤ e7) ∧ (p = 11 ∧ q = 43 → 2 ≤ e7) ∧
    (p = 17 ∧ q = 29 → 2 ≤ e7) ∧ (p = 19 ∧ q = 29 → 2 ≤ e7) := by
  have hp11 : 11 ≤ p := by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq2 : q % 2 ≠ 0 := prime_not_dvd_of_gt Nat.prime_two hq (by omega)
  have hq3 : q % 3 ≠ 0 := prime_not_dvd_of_gt Nat.prime_three hq (by omega)
  have hq5 : q % 5 ≠ 0 := prime_not_dvd_of_gt (by decide) hq (by omega)
  have hall : ∀ x ∈ List.range 44, 11 < x → x % 2 ≠ 0 → x % 3 ≠ 0 → x % 5 ≠ 0 →
      x = 13 ∨ x = 17 ∨ x = 19 ∨ x = 23 ∨ x = 29 ∨ x = 31 ∨ x = 37 ∨ x = 41 ∨ x = 43 := by decide
  rcases hcond with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
  · have hq43 : q ≤ 43 := by split_ifs at hle <;> omega
    have hcases := hall q (List.mem_range.mpr (by omega)) hpq hq2 hq3 hq5
    refine ⟨?_, ?_, ?_, by omega, by omega⟩
    · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨_, rfl⟩; by_cases h1 : e7 = 1 <;> simp [h1] at hle <;> omega
    · rintro ⟨_, rfl⟩; by_cases h1 : e7 = 1 <;> simp [h1] at hle <;> omega
  · have hq37 : q ≤ 37 := by split_ifs at hle <;> omega
    have hcases := hall q (List.mem_range.mpr (by omega)) (by omega) hq2 hq3 hq5
    refine ⟨?_, by omega, by omega, by omega, by omega⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | omega
  · have hq29 : q ≤ 29 := by split_ifs at hle <;> omega
    have hcases := hall q (List.mem_range.mpr (by omega)) (by omega) hq2 hq3 hq5
    refine ⟨?_, by omega, by omega, ?_, by omega⟩
    · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | omega
    · rintro ⟨_, rfl⟩; by_cases h1 : e7 = 1 <;> simp [h1] at hle <;> omega
  · have hq29 : q ≤ 29 := by split_ifs at hle <;> omega
    have hcases := hall q (List.mem_range.mpr (by omega)) (by omega) hq2 hq3 hq5
    refine ⟨?_, by omega, by omega, by omega, ?_⟩
    · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | omega
    · rintro ⟨_, rfl⟩; by_cases h1 : e7 = 1 <;> simp [h1] at hle <;> omega

set_option maxHeartbeats 1200000 in
private lemma covers_m3_of_valid {p q e7 ep eq_ : ℕ}
    (hmem : (p, q) ∈ allValidPairs) (hp : p.Prime) (hq : q.Prime)
    (he7 : 1 ≤ e7) (hep : 1 ≤ ep) (heq : 1 ≤ eq_)
    (he7_17_29 : p = 17 ∧ q = 29 → 2 ≤ e7) (he7_19_29 : p = 19 ∧ q = 29 → 2 ≤ e7) :
    ∃ L, 1 ≤ L ∧ L ≤ 79 ∧
      Covers (9 * 7 ^ e7 * p ^ ep * q ^ eq_).properDivisors L 3 ∧
      76 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) ≤
        100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep * q ^ eq_).properDivisors, d := by
  have hpq : p < q := by
    simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hq43 : q ≤ 43 := by
    simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hp_cases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hcop_q : Nat.Coprime (9 * 7 ^ e7 * p ^ ep) q := by
    have hc3 := coprime_of_primes_lt Nat.prime_three hq (by omega)
    have hc7 := coprime_of_primes_lt (by decide : Nat.Prime 7) hq (by omega)
    have hcp := coprime_of_primes_lt hp hq hpq
    exact (((hc3.pow_left 2).mul_left (hc7.pow_left e7)).mul_left (hcp.pow_left ep))
  have hq_ndvd : ¬ q ∣ 9 * 7 ^ e7 * p ^ ep := by
    intro hd
    have := Nat.dvd_gcd hd dvd_rfl
    rw [hcop_q.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have hstep_famA : ∀ {L : ℕ}, 1 ≤ L → L ≤ 79 → (p ≤ 13 ∨ 2 ≤ e7) →
      Covers (9 * 7 ^ e7 * p ^ ep).properDivisors L 3 →
      ∃ L', 1 ≤ L' ∧ L' ≤ 79 ∧
        Covers (9 * 7 ^ e7 * p ^ ep * q ^ eq_).properDivisors L' 3 ∧
        76 * (9 * 7 ^ e7 * p ^ ep * q ^ eq_) ≤
          100 * ∑ d ∈ (9 * 7 ^ e7 * p ^ ep * q ^ eq_).properDivisors, d := by
    intro L hL1 hL79 hcase hCvp
    set vp := 9 * 7 ^ e7 * p ^ ep
    have hvp_pos : 0 < vp := by have := hp.pos; positivity
    have h7ge : 7 ≤ 7 ^ e7 := calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hpge : 11 ≤ p ^ ep := le_trans (by omega : 11 ≤ p) (Nat.le_self_pow (by omega) p)
    have hvp_ge : 693 ≤ vp := by
      have : 9 * 7 * 11 ≤ 9 * 7 ^ e7 * p ^ ep := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h7ge) hpge
      omega
    have hrat := prop_ratio_9_pow7_powp hp (by omega) (by omega) (by omega) he7 hep hcase
    have hrat' : 76 * vp ≤ 100 * ∑ d ∈ vp.properDivisors, d := by simpa [vp] using hrat
    have hCm3 : Covers (vp * q ^ eq_).properDivisors L 3 :=
      covers_mul_prime_pow hL1 hvp_pos hq hq_ndvd heq hCvp (by omega) (by omega)
    have hrat_m3 : 76 * (vp * q ^ eq_) ≤ 100 * ∑ d ∈ (vp * q ^ eq_).properDivisors, d := by
      have hm := sum_properDivisors_mul_ge hvp_pos (pow_pos hq.pos eq_) (hcop_q.pow_right eq_)
      calc 76 * (vp * q ^ eq_) = (76 * vp) * q ^ eq_ := by ring
        _ ≤ (100 * ∑ d ∈ vp.properDivisors, d) * q ^ eq_ := Nat.mul_le_mul_right _ hrat'
        _ = 100 * ((∑ d ∈ vp.properDivisors, d) * q ^ eq_) := by ring
        _ ≤ 100 * ∑ d ∈ (vp * q ^ eq_).properDivisors, d := Nat.mul_le_mul_left 100 hm
    exact ⟨L, hL1, hL79, hCm3, hrat_m3⟩
  rcases hp_cases with rfl | rfl | rfl | rfl
  · exact hstep_famA (L := 60) (by omega) (by omega) (Or.inl (by omega))
      (covers_9_pow7_powp hp (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (by simpa using base693_covers) e7 he7 ep hep)
  · exact hstep_famA (L := 79) (by omega) (by omega) (Or.inl (by omega))
      (covers_9_pow7_powp hp (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (by simpa using base819_covers) e7 he7 ep hep)
  · by_cases he7_2 : 2 ≤ e7
    · exact hstep_famA (L := 45) (by omega) (by omega) (Or.inr he7_2)
        (covers_9_pow7_powp hp (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
          (by simpa [show (49 : ℕ) = 7 ^ 2 by norm_num] using base7497_covers) e7 he7_2 ep hep)
    · have he7_1 : e7 = 1 := by omega
      subst he7_1
      have hq_19_23 : q = 19 ∨ q = 23 := by
        have hne29 : q ≠ 29 := fun h => absurd (he7_17_29 ⟨rfl, h⟩) (by omega)
        simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals omega
      rcases hq_19_23 with rfl | rfl
      · refine ⟨16, by omega, by omega, ?_, ?_⟩
        · simpa using covers_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) base20349_covers ep hep eq_ heq
        · have h80 := prop_ratio_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hep heq
          simpa using le_trans (Nat.mul_le_mul_right _ (by decide : 76 ≤ 80)) h80
      · refine ⟨16, by omega, by omega, ?_, ?_⟩
        · simpa using covers_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) base24633_covers ep hep eq_ heq
        · have h80 := prop_ratio_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hep heq
          simpa using le_trans (Nat.mul_le_mul_right _ (by decide : 76 ≤ 80)) h80
  · by_cases he7_2 : 2 ≤ e7
    · exact hstep_famA (L := 56) (by omega) (by omega) (Or.inr he7_2)
        (covers_9_pow7_powp hp (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
          (by simpa [show (49 : ℕ) = 7 ^ 2 by norm_num] using base8379_covers) e7 he7_2 ep hep)
    · have he7_1 : e7 = 1 := by omega
      subst he7_1
      have hq_23 : q = 23 := by
        have hne29 : q ≠ 29 := fun h => absurd (he7_19_29 ⟨rfl, h⟩) (by omega)
        simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        all_goals omega
      subst hq_23
      refine ⟨19, by omega, by omega, ?_, ?_⟩
      · simpa using covers_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) base27531_covers ep hep eq_ heq
      · have h80 := prop_ratio_9_7_powp_powq hp hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hep heq
        simpa using le_trans (Nat.mul_le_mul_right _ (by decide : 76 ≤ 80)) h80

set_option maxHeartbeats 1600000 in
lemma solution_of_pqs
    (hpq_11_43 : checkPQ 11 43 2 [2, 5, 6, 26] 26 = true)
    (hpq_11_41 : checkPQ 11 41 2 [2, 5, 6, 26] 26 = true)
    (hpq_19_29 : checkPQ 19 29 2 [2, 5, 6, 14, 15, 18] 18 = true)
    (hpq_17_29 : checkPQ 17 29 2 [2, 5, 6, 14, 15, 23, 35, 43, 44] 44 = true)
    (hpq_11_37 : checkPQ 11 37 1 [2, 5, 6, 26] 26 = true)
    (hpq_17_23 : checkPQ 17 23 1 [2, 5, 6, 14, 15] 15 = true)
    (hpq_19_23 : checkPQ 19 23 1 [2, 5, 6, 14, 15, 18] 18 = true)
    (hpq_11_31 : checkPQ 11 31 1 [2, 5, 6, 26] 26 = true)
    (hpq_11_29 : checkPQ 11 29 1 [2, 5, 6, 26] 26 = true)
    (hpq_11_23 : checkPQ 11 23 1 [2, 5, 6] 6 = true)
    (hpq_17_19 : checkPQ 17 19 1 [2, 5, 6, 14, 15] 15 = true)
    (hpq_11_17 : checkPQ 11 17 1 [2, 5, 6] 6 = true)
    (hpq_11_19 : checkPQ 11 19 1 [2, 5, 6] 6 = true) :
    ∀ n p q r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.sort = [3, 7, p, q, r, s, t] → n.factorization 3 = 2 →
      n.factorization 7 ≤ 16 →
      ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 37 else 43) ∨
        (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
        (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29) ∨
        (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29)) →
      (p = 11 → q = 13 → (if n.factorization 7 = 1 then 32 else 76) < r) →
      n.Pseudoperfect := by
  intro n p q r s t hsize ho ha hprim hsort he3 he7_16 hpq_cond _
  have hn_pos : 0 < n := ha.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hpair : ([3, 7, p, q, r, s, t] : List ℕ).Pairwise (· < ·) := by
    rw [← hsort]; exact n.primeFactors.sortedLT_sort.pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpair
  have h7p : 7 < p := hpair.2.1.1
  have hpq : p < q := hpair.2.2.1.1
  have hqr : q < r := hpair.2.2.2.1.1
  have hrs : r < s := hpair.2.2.2.2.1.1
  have hst : s < t := hpair.2.2.2.2.2.1
  have hmem_pf : ∀ x ∈ ([3, 7, p, q, r, s, t] : List ℕ), x ∈ n.primeFactors := by
    intro x hx
    rw [← hsort] at hx
    exact (Finset.mem_sort _).mp hx
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p (by simp))
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q (by simp))
  have hr : r.Prime := Nat.prime_of_mem_primeFactors (hmem_pf r (by simp))
  have hs : s.Prime := Nat.prime_of_mem_primeFactors (hmem_pf s (by simp))
  have ht : t.Prime := Nat.prime_of_mem_primeFactors (hmem_pf t (by simp))
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hs_odd : Odd s := hs.odd_of_ne_two (by omega)
  have ht_odd : Odd t := ht.odd_of_ne_two (by omega)
  have hr_gt : q + 2 ≤ r := by obtain ⟨a, rfl⟩ := hq_odd; obtain ⟨b, rfl⟩ := hr_odd; omega
  have hs_gt : r + 2 ≤ s := by obtain ⟨a, rfl⟩ := hr_odd; obtain ⟨b, rfl⟩ := hs_odd; omega
  have ht_gt : s + 2 ≤ t := by obtain ⟨a, rfl⟩ := hs_odd; obtain ⟨b, rfl⟩ := ht_odd; omega
  set e7 := n.factorization 7
  set ep := n.factorization p
  set eq_ := n.factorization q
  set er := n.factorization r
  set es := n.factorization s
  set et := n.factorization t
  have he7_1 : 1 ≤ e7 := (by decide : Nat.Prime 7).factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf 7 (by simp)))
  have hep : 1 ≤ ep := hp.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf p (by simp)))
  have heq : 1 ≤ eq_ := hq.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf q (by simp)))
  have her : 1 ≤ er := hr.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf r (by simp)))
  have hes : 1 ≤ es := hs.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf s (by simp)))
  have het : 1 ≤ et := ht.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors (hmem_pf t (by simp)))
  have hn_eq : n = 9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et := by
    have hprod := Nat.prod_primeFactors_pow_factorization hn_ne
    have hlist : ∏ x ∈ n.primeFactors, x ^ n.factorization x =
        (n.primeFactors.sort.map fun x => x ^ n.factorization x).prod := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rw [hlist, hsort] at hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, he3] at hprod
    conv_lhs => rw [hprod]
    dsimp only [e7, ep, eq_, er, es, et]
    ring
  obtain ⟨hmem_valid, he7_11_41, he7_11_43, he7_17_29, he7_19_29⟩ := pq_classify hq hpq he7_1 hpq_cond
  have hp11 : 11 ≤ p := by
    simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_valid
    rcases hmem_valid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq13 : 13 ≤ q := by obtain ⟨k, rfl⟩ := hq_odd; omega
  have hr_nd : r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 ∧ r % 13 ≠ 0 :=
    ⟨prime_not_dvd_of_gt Nat.prime_three hr (by omega),
     prime_not_dvd_of_gt (by decide) hr (by omega),
     prime_not_dvd_of_gt (by decide) hr (by omega),
     prime_not_dvd_of_gt (by decide) hr (by omega)⟩
  have hs_nd : s % 3 ≠ 0 ∧ s % 5 ≠ 0 ∧ s % 7 ≠ 0 ∧ s % 13 ≠ 0 :=
    ⟨prime_not_dvd_of_gt Nat.prime_three hs (by omega),
     prime_not_dvd_of_gt (by decide) hs (by omega),
     prime_not_dvd_of_gt (by decide) hs (by omega),
     prime_not_dvd_of_gt (by decide) hs (by omega)⟩
  set m3 := 9 * 7 ^ e7 * p ^ ep * q ^ eq_
  set m4 := m3 * r ^ er
  set m5 := m4 * s ^ es
  set s3 := 13 * powerSum 7 e7 * powerSum p ep * powerSum q eq_
  set s4 := s3 * powerSum r er
  set s5 := s4 * powerSum s es
  -- Pairwise coprimality of factors
  have hc_m3_r : Nat.Coprime m3 r := by
    have h1 := coprime_of_primes_lt Nat.prime_three hr (by omega)
    have h2 := coprime_of_primes_lt (by decide : Nat.Prime 7) hr (by omega)
    have h3 := coprime_of_primes_lt hp hr (by omega)
    have h4 := coprime_of_primes_lt hq hr hqr
    exact (((h1.pow_left 2).mul_left (h2.pow_left e7)).mul_left (h3.pow_left ep)).mul_left (h4.pow_left eq_)
  have hc_m4_s : Nat.Coprime m4 s := by
    have h1 := coprime_of_primes_lt Nat.prime_three hs (by omega)
    have h2 := coprime_of_primes_lt (by decide : Nat.Prime 7) hs (by omega)
    have h3 := coprime_of_primes_lt hp hs (by omega)
    have h4 := coprime_of_primes_lt hq hs (by omega)
    have h5 := coprime_of_primes_lt hr hs hrs
    exact ((((h1.pow_left 2).mul_left (h2.pow_left e7)).mul_left (h3.pow_left ep)).mul_left (h4.pow_left eq_)).mul_left (h5.pow_left er)
  have hc_m5_t : Nat.Coprime m5 t := by
    have h1 := coprime_of_primes_lt Nat.prime_three ht (by omega)
    have h2 := coprime_of_primes_lt (by decide : Nat.Prime 7) ht (by omega)
    have h3 := coprime_of_primes_lt hp ht (by omega)
    have h4 := coprime_of_primes_lt hq ht (by omega)
    have h5 := coprime_of_primes_lt hr ht (by omega)
    have h6 := coprime_of_primes_lt hs ht hst
    exact (((((h1.pow_left 2).mul_left (h2.pow_left e7)).mul_left (h3.pow_left ep)).mul_left (h4.pow_left eq_)).mul_left (h5.pow_left er)).mul_left (h6.pow_left es)
  have hsig_m3 : ∑ d ∈ m3.divisors, d = s3 := by
    have hc97 : Nat.Coprime 9 (7 ^ e7) := (by decide : Nat.Coprime 9 7).pow_right e7
    have hc_p : Nat.Coprime (9 * 7 ^ e7) (p ^ ep) :=
      (((coprime_of_primes_lt Nat.prime_three hp (by omega)).pow_left 2).mul_left
        ((coprime_of_primes_lt (by decide : Nat.Prime 7) hp h7p).pow_left e7)).pow_right ep
    have hc_q : Nat.Coprime (9 * 7 ^ e7 * p ^ ep) (q ^ eq_) :=
      ((((coprime_of_primes_lt Nat.prime_three hq (by omega)).pow_left 2).mul_left
        ((coprime_of_primes_lt (by decide : Nat.Prime 7) hq (by omega)).pow_left e7)).mul_left
        ((coprime_of_primes_lt hp hq hpq).pow_left ep)).pow_right eq_
    simp only [m3, s3]
    rw [sum_divisors_mul_coprime hc_q, sum_divisors_mul_coprime hc_p, sum_divisors_mul_coprime hc97,
        show (9 : ℕ) = 3 ^ 2 by norm_num, sum_divisors_prime_pow' Nat.prime_three 2,
        sum_divisors_prime_pow' (by decide : Nat.Prime 7) e7,
        sum_divisors_prime_pow' hp ep, sum_divisors_prime_pow' hq eq_,
        ← powerSum_eq_sum, ← powerSum_eq_sum, ← powerSum_eq_sum, ← powerSum_eq_sum]
    have h13 : powerSum 3 2 = 13 := by decide
    rw [h13]
  have hsig_m4 : ∑ d ∈ m4.divisors, d = s4 := by
    simp only [m4, s4]
    rw [sum_divisors_mul_coprime (hc_m3_r.pow_right er), hsig_m3,
        sum_divisors_prime_pow' hr er, ← powerSum_eq_sum]
  have hsig_m5 : ∑ d ∈ m5.divisors, d = s5 := by
    simp only [m5, s5]
    rw [sum_divisors_mul_coprime (hc_m4_s.pow_right es), hsig_m4,
        sum_divisors_prime_pow' hs es, ← powerSum_eq_sum]
  have hsig_n : ∑ d ∈ n.divisors, d = s5 * powerSum t et := by
    rw [hn_eq]
    change ∑ d ∈ (m5 * t ^ et).divisors, d = s5 * powerSum t et
    rw [sum_divisors_mul_coprime (hc_m5_t.pow_right et), hsig_m5,
        sum_divisors_prime_pow' ht et, ← powerSum_eq_sum]
  -- Deficiency of m5 and m5 * t^j (j < et)
  have hm5_pos : 0 < m5 := by
    have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; positivity
  have hdef5 : s5 < 2 * m5 := by
    have hlt_n : m5 < n := by
      rw [hn_eq]
      change m5 < m5 * t ^ et
      exact lt_mul_of_one_lt_right hm5_pos (one_lt_pow₀ ht.one_lt (by omega))
    have hd_mem : m5 ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨⟨t ^ et, by rw [hn_eq]⟩, hlt_n⟩
    have hdef : ∑ d ∈ m5.properDivisors, d < m5 := hprim m5 hd_mem
    have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m5)
    omega
  have hdef4 : s4 < 2 * m4 := def_of_mul_def (pow_pos hs.pos es) (powerSum_ge_pow s es) hdef5
  have hdef3 : s3 < 2 * m3 := def_of_mul_def (pow_pos hr.pos er) (powerSum_ge_pow r er) hdef4
  have hprim_t : ∀ j, 1 ≤ j → j < et → s5 * powerSum t j < 2 * (m5 * t ^ j) := by
    intro j hj1 hjl
    have hlt_n : m5 * t ^ j < n := by
      rw [hn_eq]
      change m5 * t ^ j < m5 * t ^ et
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right ht.one_lt hjl) hm5_pos
    have hdvd_n : m5 * t ^ j ∣ n := by
      rw [hn_eq]
      exact Nat.mul_dvd_mul_left m5 (Nat.pow_dvd_pow t hjl.le)
    have hdef : ∑ d ∈ (m5 * t ^ j).properDivisors, d < m5 * t ^ j :=
      hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩)
    have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m5 * t ^ j)
    have hsig_j : ∑ d ∈ (m5 * t ^ j).divisors, d = s5 * powerSum t j := by
      rw [sum_divisors_mul_coprime (hc_m5_t.pow_right j), hsig_m5,
          sum_divisors_prime_pow' ht j, ← powerSum_eq_sum]
    omega
  have hab_n : s5 * powerSum t et > 2 * (m5 * t ^ et) := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n] at h1
    rw [hn_eq] at h1
    exact h1
  -- Step 1: Covers and ratio for m3
  obtain ⟨L, hL1, hL79, hCm3, hrat_m3⟩ :=
    covers_m3_of_valid hmem_valid hp hq he7_1 hep heq he7_17_29 he7_19_29
  change Covers m3.properDivisors L 3 at hCm3
  change 76 * m3 ≤ 100 * ∑ d ∈ m3.properDivisors, d at hrat_m3
  -- Step 2: Obtain the 3 guards + excess exclusion (13-branch analytically, 13 non-13 pairs via checkPQ_sound)
  have hguards_and_bad :
      (cap3 ≤ m3 ∨ 34 ≤ 2 * m3 - s3) ∧
      (cap4 ≤ m4 ∨ 23 ≤ 2 * m4 - s4) ∧
      (cap5 ≤ m5 ∨ 12 ≤ 2 * m5 - s5) ∧
      (s5 * powerSum t et - 2 * (m5 * t ^ et) ∉ badOf p q) := by
    by_cases h13 : p = 13 ∨ q = 13
    · have hmem13 : (p, q) ∈ pairs13 := by
        simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_valid
        rcases hmem_valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | decide | (rcases h13 with h | h <;> omega)
      have h13_m3 : 13 ∣ m3 := by
        rcases h13 with rfl | rfl
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _
        · exact dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _
      have h13_m4 : 13 ∣ m4 := dvd_mul_of_dvd_left h13_m3 _
      have h13_m5 : 13 ∣ m5 := dvd_mul_of_dvd_left h13_m4 _
      have h13_s3 : 13 ∣ s3 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 13 _) _) _
      have h13_s4 : 13 ∣ s4 := dvd_mul_of_dvd_left h13_s3 _
      have h13_s5 : 13 ∣ s5 := dvd_mul_of_dvd_left h13_s4 _
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hcap : cap3 ≤ m3
        · exact Or.inl hcap
        · exact Or.inr (smallM3_13_sound hmem13 hp.two_le hq.two_le he7_1 he7_16 hep heq (by omega) hdef3)
      · by_cases hcap : cap4 ≤ m4
        · exact Or.inl hcap
        · right
          have h2_s4 : 2 ∣ s4 := by
            by_contra hodd_s4
            have hno7 : ¬ 2 ∣ powerSum 7 e7 := fun h => hodd_s4 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
            have hnop : ¬ 2 ∣ powerSum p ep := fun h => hodd_s4 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
            have hnoq : ¬ 2 ∣ powerSum q eq_ := fun h => hodd_s4 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
            have hnor : ¬ 2 ∣ powerSum r er := fun h => hodd_s4 (dvd_mul_of_dvd_right h _)
            have he7_2 : 2 ≤ e7 := two_le_of_odd_powerSum (by decide) he7_1 hno7
            have hep_2 : 2 ≤ ep := two_le_of_odd_powerSum hp_odd hep hnop
            have heq_2 : 2 ≤ eq_ := two_le_of_odd_powerSum hq_odd heq hnoq
            have her_2 : 2 ≤ er := two_le_of_odd_powerSum hr_odd her hnor
            have h7sq : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) he7_2
            have hpsq : 11 ^ 2 ≤ p ^ ep := le_trans (Nat.pow_le_pow_left hp11 2) (Nat.pow_le_pow_right hp.pos hep_2)
            have hqsq : 13 ^ 2 ≤ q ^ eq_ := le_trans (Nat.pow_le_pow_left hq13 2) (Nat.pow_le_pow_right hq.pos heq_2)
            have hrsq : 15 ^ 2 ≤ r ^ er := le_trans (Nat.pow_le_pow_left (by omega : 15 ≤ r) 2) (Nat.pow_le_pow_right hr.pos her_2)
            have hm4_big : 9 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 15 ^ 2 ≤ m4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h7sq) hpsq) hqsq) hrsq
            unfold cap4 at hcap
            omega
          have h26_D4 : 26 ∣ 2 * m4 - s4 := by
            have h2D : 2 ∣ 2 * m4 - s4 := Nat.dvd_sub (dvd_mul_right 2 m4) h2_s4
            have h13D : 13 ∣ 2 * m4 - s4 := Nat.dvd_sub (dvd_mul_of_dvd_right h13_m4 2) h13_s4
            exact (by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2D h13D
          have hle := Nat.le_of_dvd (by omega) h26_D4
          omega
      · right
        have h13_D5 : 13 ∣ 2 * m5 - s5 := Nat.dvd_sub (dvd_mul_of_dvd_right h13_m5 2) h13_s5
        have hle := Nat.le_of_dvd (by omega) h13_D5
        omega
      · have h13_E : 13 ∣ s5 * powerSum t et - 2 * (m5 * t ^ et) :=
          Nat.dvd_sub (dvd_mul_of_dvd_left h13_s5 _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h13_m5 _) 2)
        intro hmem_bad
        have hall := List.all_eq_true.mp bad_pairs13_not_dvd13 (p, q) hmem13
        have hne0 := List.all_eq_true.mp hall _ hmem_bad
        simp only [bne_iff_ne, ne_eq] at hne0
        exact hne0 (Nat.mod_eq_zero_of_dvd h13_E)
    · have hsize' : 9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et < limit21 := by
        rw [← hn_eq]; exact hsize
      have hodd' : Odd (9 * 7 ^ e7 * p ^ ep * q ^ eq_ * r ^ er * s ^ es * t ^ et) := by
        rw [← hn_eq]; exact ho
      simp only [allValidPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_valid
      rcases hmem_valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals try (exfalso; exact h13 (by omega))
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_17
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_19
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_23
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_29
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_31
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_37
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd (he7_11_41 ⟨rfl, rfl⟩) he7_16 (Or.inr rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_41
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd (he7_11_43 ⟨rfl, rfl⟩) he7_16 (Or.inr rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_11_43
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_17_19
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_17_23
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd (he7_17_29 ⟨rfl, rfl⟩) he7_16 (Or.inr rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_17_29
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd he7_1 he7_16 (Or.inl rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_19_23
      · exact checkPQ_sound (by decide) hp.two_le hq.two_le hr.two_le hs.two_le ht.two_le hr_odd hs_odd ht_odd
          hodd' hr_gt hs_gt ht_gt hr_nd hs_nd (he7_19_29 ⟨rfl, rfl⟩) he7_16 (Or.inr rfl) hep heq her hes het hsize' hdef5 hab_n hprim_t hpq_19_29
  obtain ⟨hg3, hg4, hg5, hnb_E⟩ := hguards_and_bad
  -- Step 3: Propagate Covers through r^er, s^es, t^et
  have hm3_ge : 9009 ≤ m3 := by
    have h7ge : 7 ≤ 7 ^ e7 := calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) he7_1
    have hpge : 11 ≤ p ^ ep := le_trans hp11 (Nat.le_self_pow (by omega) p)
    have hqge : 13 ≤ q ^ eq_ := le_trans hq13 (Nat.le_self_pow (by omega) q)
    have : 9 * 7 * 11 * 13 ≤ m3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h7ge) hpge) hqge
    omega
  have hm4_ge : 9009 ≤ m4 := le_trans hm3_ge (Nat.le_mul_of_pos_right m3 (pow_pos hr.pos er))
  have hm5_ge : 9009 ≤ m5 := le_trans hm4_ge (Nat.le_mul_of_pos_right m4 (pow_pos hs.pos es))
  have hrat_m4 : 76 * m4 ≤ 100 * ∑ d ∈ m4.properDivisors, d := by
    have hm := sum_properDivisors_mul_ge (by omega : 0 < m3) (pow_pos hr.pos er) (hc_m3_r.pow_right er)
    calc 76 * m4 = (76 * m3) * r ^ er := by ring
      _ ≤ (100 * ∑ d ∈ m3.properDivisors, d) * r ^ er := Nat.mul_le_mul_right _ hrat_m3
      _ = 100 * ((∑ d ∈ m3.properDivisors, d) * r ^ er) := by ring
      _ ≤ 100 * ∑ d ∈ m4.properDivisors, d := Nat.mul_le_mul_left 100 hm
  have hrat_m5 : 76 * m5 ≤ 100 * ∑ d ∈ m5.properDivisors, d := by
    have hm := sum_properDivisors_mul_ge (by omega : 0 < m4) (pow_pos hs.pos es) (hc_m4_s.pow_right es)
    calc 76 * m5 = (76 * m4) * s ^ es := by ring
      _ ≤ (100 * ∑ d ∈ m4.properDivisors, d) * s ^ es := Nat.mul_le_mul_right _ hrat_m4
      _ = 100 * ((∑ d ∈ m4.properDivisors, d) * s ^ es) := by ring
      _ ≤ 100 * ∑ d ∈ m5.properDivisors, d := Nat.mul_le_mul_left 100 hm
  have hsp3 : s3 = (∑ d ∈ m3.properDivisors, d) + m3 := by
    rw [← hsig_m3]; exact Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsp4 : s4 = (∑ d ∈ m4.properDivisors, d) + m4 := by
    rw [← hsig_m4]; exact Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsp5 : s5 = (∑ d ∈ m5.properDivisors, d) + m5 := by
    rw [← hsig_m5]; exact Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hn_lt_r : m3 * r ^ er * s ^ es * t ^ et < limit21 := by rw [← hn_eq]; exact hsize
  have hr_ndvd : ¬ r ∣ m3 := fun hd => by
    have := Nat.dvd_gcd hd dvd_rfl; rw [hc_m3_r.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have hs_ndvd : ¬ s ∣ m4 := fun hd => by
    have := Nat.dvd_gcd hd dvd_rfl; rw [hc_m4_s.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have ht_ndvd : ¬ t ∣ m5 := fun hd => by
    have := Nat.dvd_gcd hd dvd_rfl; rw [hc_m5_t.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have hbd_r := cover_bound_r hm3_ge hL79 hrat_m3 hdef3 hsp3 hr.two_le hrs hst her hes het hn_lt_r hab_n hg3
  have hCm4 : Covers m4.properDivisors L 3 :=
    covers_mul_prime_pow hL1 (by omega) hr hr_ndvd her hCm3 hbd_r (by omega)
  have hbd_s := cover_bound_s hm4_ge hL79 hrat_m4 hdef4 hsp4 hs.two_le hst hes het hn_lt_r hab_n hg4
  have hCm5 : Covers m5.properDivisors L 3 :=
    covers_mul_prime_pow hL1 (by omega) hs hs_ndvd hes hCm4 hbd_s (by omega)
  have hbd_t := cover_bound_t hm5_ge hL79 hrat_m5 hdef5 hsp5 ht.two_le het hn_lt_r hab_n hg5
  have hCn : Covers n.properDivisors L 3 := by
    rw [hn_eq]
    exact covers_mul_prime_pow hL1 hm5_pos ht ht_ndvd het hCm5 hbd_t (by omega)
  -- Step 4: Conclude Pseudoperfect
  have hdvd_base : 9 * 7 * p * q ∣ n := by
    rw [hn_eq]
    have h7d : 7 ∣ 7 ^ e7 := dvd_pow_self 7 (by omega)
    have hpd : p ∣ p ^ ep := dvd_pow_self p (by omega)
    have hqd : q ∣ q ^ eq_ := dvd_pow_self q (by omega)
    have hm3d : 9 * 7 * p * q ∣ m3 :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 h7d) hpd) hqd
    exact dvd_trans hm3d (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)))
  have hnb_n : (∑ d ∈ n.divisors, d) - 2 * n ∉ badOf p q := by
    rw [hsig_n, hn_eq]
    exact hnb_E
  exact pseudoperfect_of_covers_and_excess hmem_valid hp hq (by omega) (by omega) (by omega) (by omega)
    (by omega) hdvd_base ha hL79 hCn hnb_n

private lemma pq_11_43 : checkPQ 11 43 2 [2, 5, 6, 26] 26 = true := by decide +kernel
private lemma pq_11_41 : checkPQ 11 41 2 [2, 5, 6, 26] 26 = true := by decide +kernel
private lemma pq_19_29 : checkPQ 19 29 2 [2, 5, 6, 14, 15, 18] 18 = true := by decide +kernel
private lemma pq_17_29 : checkPQ 17 29 2 [2, 5, 6, 14, 15, 23, 35, 43, 44] 44 = true := by decide +kernel
private lemma pq_11_37 : checkPQ 11 37 1 [2, 5, 6, 26] 26 = true := by decide +kernel
private lemma pq_17_23 : checkPQ 17 23 1 [2, 5, 6, 14, 15] 15 = true := by decide +kernel
private lemma pq_19_23 : checkPQ 19 23 1 [2, 5, 6, 14, 15, 18] 18 = true := by decide +kernel
private lemma pq_11_31 : checkPQ 11 31 1 [2, 5, 6, 26] 26 = true := by decide +kernel
private lemma pq_11_29 : checkPQ 11 29 1 [2, 5, 6, 26] 26 = true := by decide +kernel
private lemma pq_11_23 : checkPQ 11 23 1 [2, 5, 6] 6 = true := by decide +kernel
private lemma pq_17_19 : checkPQ 17 19 1 [2, 5, 6, 14, 15] 15 = true := by decide +kernel
private lemma pq_11_17 : checkPQ 11 17 1 [2, 5, 6] 6 = true := by decide +kernel
private lemma pq_11_19 : checkPQ 11 19 1 [2, 5, 6] 6 = true := by decide +kernel

lemma main_proof :
    ∀ n p q r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.sort = [3, 7, p, q, r, s, t] → n.factorization 3 = 2 →
      n.factorization 7 ≤ 16 →
      ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 37 else 43) ∨
        (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
        (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29) ∨
        (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29)) →
      (p = 11 → q = 13 → (if n.factorization 7 = 1 then 32 else 76) < r) →
      n.Pseudoperfect :=
  solution_of_pqs pq_11_43 pq_11_41 pq_19_29 pq_17_29 pq_11_37 pq_17_23 pq_19_23
    pq_11_31 pq_11_29 pq_11_23 pq_17_19 pq_11_17 pq_11_19

end OMA.OddWeirdSevenThreeSq

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.OddWeirdSevenThreeSq.main_proof
