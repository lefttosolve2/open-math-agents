import OMAStatements.S_oeis_a320051

namespace OMA.A320051Proof

open OMA.S_oeis_a320051

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : k % 2 = 0
    · have hk2 : 1 ≤ k / 2 := by omega
      rcases ih (k / 2) (by omega) hk2 with ⟨m, q, hq, hEq⟩
      exact ⟨m + 1, q, hq, by rw [pow_succ', mul_assoc, ← hEq]; omega⟩
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    let c := srsRowLen j
    c * (c + 1) ≤ 2 * j ∧ 2 * j < (c + 1) * (c + 2) := by
  dsimp only [srsRowLen]
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs_ge3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [this, hs2, hj]
  set c := (s - 1) / 2
  have h1 : 2 * c + 1 ≤ s := by omega
  have h2 : s ≤ 2 * c + 2 := by omega
  have hlow : (2 * c + 1) * (2 * c + 1) ≤ 8 * j + 1 := by
    calc (2 * c + 1) * (2 * c + 1) ≤ s * s := Nat.mul_le_mul h1 h1
      _ ≤ 8 * j + 1 := hs1
  have hhi : 8 * j + 1 < (2 * c + 3) * (2 * c + 3) := by
    have : s + 1 ≤ 2 * c + 3 := by omega
    calc 8 * j + 1 < (s + 1) * (s + 1) := hs2
      _ ≤ (2 * c + 3) * (2 * c + 3) := Nat.mul_le_mul this this
  constructor <;> nlinarith only [hlow, hhi]

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  rw [if_pos hi_odd]
  have hcop : Nat.Coprime i (2 ^ m) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hi_odd
  have hdvd : i ∣ j ↔ i ∣ q := by
    rw [hj]
    exact hcop.dvd_mul_left
  simp [hdvd]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  rw [if_neg (by omega : ¬ i % 2 = 1)]
  set B := 2 ^ (m + 1)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hhalf_le : i / 2 ≤ j := by omega
  have hiff : i ∣ (j - i / 2) ↔ B ∣ i ∧ (i / B) ∣ q := by
    constructor
    · intro hdvd
      rcases hdvd with ⟨t, ht⟩
      have hj_eq : j = i * t + i / 2 := by omega
      have h2j : 2 * j = i * (2 * t + 1) := by
        have hi2 : 2 * (i / 2) = i := by omega
        calc 2 * j = 2 * (i * t + i / 2) := by rw [hj_eq]
          _ = 2 * (i * t) + 2 * (i / 2) := by ring
          _ = 2 * (i * t) + i := by rw [hi2]
          _ = i * (2 * t + 1) := by ring
      have h2j' : 2 * j = B * q := by
        rw [hj]; dsimp only [B]; rw [pow_succ', mul_assoc]
      have hEq : B * q = i * (2 * t + 1) := by linarith
      have hcopB : Nat.Coprime B (2 * t + 1) := by
        dsimp only [B]
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_two_left]
        exact ⟨t, by ring⟩
      have hBi : B ∣ i := by
        have h1 : B ∣ i * (2 * t + 1) := ⟨q, hEq.symm⟩
        exact hcopB.dvd_of_dvd_mul_right h1
      refine ⟨hBi, ?_⟩
      rcases hBi with ⟨r, hr⟩
      have hrq : q = r * (2 * t + 1) := by
        have : B * q = B * (r * (2 * t + 1)) := by
          rw [hEq, hr]; ring
        exact Nat.eq_of_mul_eq_mul_left hB_pos this
      rw [hr, Nat.mul_div_right r hB_pos]
      exact ⟨2 * t + 1, hrq⟩
    · rintro ⟨hBi, hrq⟩
      rcases hBi with ⟨r, hr⟩
      rw [hr, Nat.mul_div_right r hB_pos] at hrq
      rcases hrq with ⟨u, hu⟩
      have hu_odd : Odd u := by
        rcases hq with ⟨w, hw⟩
        by_contra hnu
        rw [Nat.not_odd_iff_even] at hnu
        rcases hnu with ⟨v, hv⟩
        have : (r * u) % 2 = 0 := by
          rw [hv, show r * (v + v) = 2 * (r * v) by ring, Nat.mul_mod_right]
        rw [← hu] at this
        omega
      rcases hu_odd with ⟨t, ht⟩
      have h2j : 2 * j = i * (2 * t + 1) := by
        calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
          _ = B * q := by dsimp only [B]; rw [pow_succ', mul_assoc]
          _ = B * (r * (2 * t + 1)) := by rw [hu, ht]
          _ = (B * r) * (2 * t + 1) := by ring
          _ = i * (2 * t + 1) := by rw [← hr]
      refine ⟨t, ?_⟩
      have hi2 : 2 * (i / 2) = i := by omega
      have h1 : 2 * (j - i / 2) = 2 * (i * t) := by
        have hsub : 2 * (j - i / 2) + i = 2 * j := by omega
        linarith only [hsub, h2j]
      omega
  simp [hiff]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

/-- Helper: `2 * ∑_{i < k} (a + i) = k * (2 * a + k - 1)` for `1 ≤ k`. -/
private lemma two_mul_sum_consec (a k : ℕ) (hk : 1 ≤ k) :
    2 * (∑ i ∈ Finset.range k, (a + i)) = k * (2 * a + k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
      have h1 : 1 ≤ 2 * a + (k + 1) := by omega
      have h2 : 1 ≤ 2 * a + (k + 1 + 1) := by omega
      zify [h1, h2]
      ring

/-- Existence of a partition of `j` into `k` consecutive positive integers is equivalent to
`k ≤ srsRowLen j` and `a237048 j k = 1`. -/
private lemma exists_consec_iff {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) :
    (∃ a, (1 ≤ a ∧ a ≤ j) ∧ ∑ i ∈ Finset.range k, (a + i) = j) ↔
      k ≤ srsRowLen j ∧ a237048 j k = 1 := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hkle_iff : k ≤ c ↔ k * (k + 1) ≤ 2 * j := by
    constructor
    · intro hle
      exact le_trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)) hspec.1
    · intro hmul
      by_contra hgt
      have hge : c + 1 ≤ k := by omega
      have : (c + 1) * (c + 2) ≤ k * (k + 1) :=
        Nat.mul_le_mul hge (by omega)
      omega
  constructor
  · rintro ⟨a, ⟨ha1, _⟩, hsum⟩
    have h2j : 2 * j = k * (2 * a + k - 1) := by
      rw [← hsum, two_mul_sum_consec a k hk1]
    have hmul : k * (k + 1) ≤ 2 * j := by
      rw [h2j]
      exact Nat.mul_le_mul_left k (by omega)
    refine ⟨hkle_iff.mpr hmul, ?_⟩
    unfold a237048
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd]
      have hdvd : k ∣ j := by
        refine ⟨a + k / 2, ?_⟩
        have h1 : 2 * a + k - 1 = 2 * (a + k / 2) := by omega
        rw [h1] at h2j
        have h2 : k * (2 * (a + k / 2)) = 2 * (k * (a + k / 2)) := by ring
        omega
      rw [if_pos hdvd]
    · rw [if_neg hodd]
      have hdvd : k ∣ (j - k / 2) := by
        have hk2 : 2 * (k / 2) = k := by omega
        have hk_le_j : k ≤ j := by nlinarith only [hmul, hk1]
        have h1 : k / 2 ≤ j := by omega
        refine ⟨a + k / 2 - 1, ?_⟩
        have h3 : 2 * (j - k / 2) = 2 * (k * (a + k / 2 - 1)) := by
          have hsub : 2 * (j - k / 2) + k = 2 * j := by omega
          have hmul2 : 2 * (k * (a + k / 2 - 1)) + k = k * (2 * a + k - 1) := by
            have : 2 * (a + k / 2 - 1) + 1 = 2 * a + k - 1 := by omega
            calc 2 * (k * (a + k / 2 - 1)) + k
                = k * (2 * (a + k / 2 - 1) + 1) := by ring
              _ = k * (2 * a + k - 1) := by rw [this]
          omega
        omega
      rw [if_pos hdvd]
  · rintro ⟨hkle, ha237⟩
    have hmul : k * (k + 1) ≤ 2 * j := hkle_iff.mp hkle
    unfold a237048 at ha237
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd] at ha237
      have hdvd : k ∣ j := by
        by_contra hnd; rw [if_neg hnd] at ha237; omega
      rcases hdvd with ⟨q, hq⟩
      have hq_ge : k / 2 + 1 ≤ q := by
        have h1 : k * (k + 1) ≤ k * (2 * q) := by linarith only [hmul, hq]
        have h2 : k + 1 ≤ 2 * q := Nat.le_of_mul_le_mul_left h1 (by omega)
        omega
      have hq_le : q ≤ j := by nlinarith only [hq, hk1]
      refine ⟨q - k / 2, ⟨by omega, by omega⟩, ?_⟩
      have h2 := two_mul_sum_consec (q - k / 2) k hk1
      have h3 : 2 * (q - k / 2) + k - 1 = 2 * q := by omega
      rw [h3] at h2
      have h4 : k * (2 * q) = 2 * (k * q) := by ring
      omega
    · rw [if_neg hodd] at ha237
      have hdvd : k ∣ (j - k / 2) := by
        by_contra hnd; rw [if_neg hnd] at ha237; omega
      rcases hdvd with ⟨q, hq⟩
      have hk2e : 2 * (k / 2) = k := by omega
      have hk_le_j : k ≤ j := by nlinarith only [hmul, hk1]
      have hhalf : k / 2 ≤ j := by omega
      have hj_eq : j = k * q + k / 2 := by omega
      have h2j : 2 * j = k * (2 * q + 1) := by
        calc 2 * j = 2 * (k * q + k / 2) := by rw [hj_eq]
          _ = 2 * (k * q) + 2 * (k / 2) := by ring
          _ = 2 * (k * q) + k := by rw [hk2e]
          _ = k * (2 * q + 1) := by ring
      have hq_ge : k / 2 ≤ q := by
        have : k * (k + 1) ≤ k * (2 * q + 1) := by linarith only [hmul, h2j]
        have : k + 1 ≤ 2 * q + 1 := Nat.le_of_mul_le_mul_left this (by omega)
        omega
      have hk2 : 2 ≤ k := by omega
      have hq1_le : q + 1 ≤ j := by nlinarith only [h2j, hk2]
      refine ⟨q + 1 - k / 2, ⟨by omega, by omega⟩, ?_⟩
      have h2 := two_mul_sum_consec (q + 1 - k / 2) k hk1
      have h3 : 2 * (q + 1 - k / 2) + k - 1 = 2 * q + 1 := by omega
      rw [h3] at h2
      omega

/-- Conjecture 1 + 2 core part 1: the difference between odd and even consecutive-part
partitions of `j` equals `srsDiagWidth j`. -/
private lemma consec_diff_eq_srsDiagWidth {j : ℕ} (hj : 1 ≤ j) :
    (numConsecPartitionsOdd j : ℤ) - (numConsecPartitionsEven j : ℤ) = srsDiagWidth j := by
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc_le : c ≤ j := by
    by_contra hgt
    have hge : j + 1 ≤ c := by omega
    have : (j + 1) * (j + 2) ≤ c * (c + 1) := Nat.mul_le_mul hge (by omega)
    nlinarith only [this, hspec.1, hj]
  have hsplit : srsDiagWidth j =
      (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 0), a237048 j i) := by
    unfold srsDiagWidth srsLegWidth
    have hdisj : Disjoint ((Finset.Icc 1 c).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 c).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 c).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 c).filter (fun i => i % 2 = 0) = Finset.Icc 1 c := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 c, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 c).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  have ha01 : ∀ i, a237048 j i = if a237048 j i = 1 then (1 : ℤ) else 0 := by
    intro i; unfold a237048; split_ifs <;> simp_all
  rw [hsplit]
  congr 1
  · have hsum : ∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 1), a237048 j i =
        (((Finset.Icc 1 c).filter (fun i => i % 2 = 1)).filter (fun i => a237048 j i = 1)).card := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ha01 i
    rw [hsum]
    congr 1
    unfold numConsecPartitionsOdd
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hodd, hex⟩
      have h := (exists_consec_iff hj hk1).mp hex
      exact ⟨⟨⟨hk1, h.1⟩, hodd⟩, h.2⟩
    · rintro ⟨⟨⟨hk1, hkc⟩, hodd⟩, ha⟩
      exact ⟨⟨hk1, le_trans hkc hc_le⟩, hodd, (exists_consec_iff hj hk1).mpr ⟨hkc, ha⟩⟩
  · have hsum : ∑ i ∈ (Finset.Icc 1 c).filter (fun i => i % 2 = 0), a237048 j i =
        (((Finset.Icc 1 c).filter (fun i => i % 2 = 0)).filter (fun i => a237048 j i = 1)).card := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ha01 i
    rw [hsum]
    congr 1
    unfold numConsecPartitionsEven
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, heven, hex⟩
      have h := (exists_consec_iff hj hk1).mp hex
      exact ⟨⟨⟨hk1, h.1⟩, heven⟩, h.2⟩
    · rintro ⟨⟨⟨hk1, hkc⟩, heven⟩, ha⟩
      exact ⟨⟨hk1, le_trans hkc hc_le⟩, heven, (exists_consec_iff hj hk1).mpr ⟨hkc, ha⟩⟩

/-- Core Theorem A: for every positive integer `j`, the width of `SRS(j)` on the main diagonal
equals the number of middle divisors of `j`. -/
private lemma srsDiagWidth_eq_numMiddleDivisors {j : ℕ} (hj : 1 ≤ j) :
    srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hq_pos : 1 ≤ q := by omega
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc_le : c ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ c := by omega
    nlinarith only [hge, hspec.1, hj]
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  -- Step 1: express srsDiagWidth j as card of odd divisors e | q with e ≤ c < B * e
  have hsub : q.divisors.filter (fun e => B * e ≤ c) ⊆ q.divisors.filter (· ≤ c) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hdiff :
      ((q.divisors.filter (· ≤ c)).card : ℤ) - ((q.divisors.filter (fun e => B * e ≤ c)).card : ℤ) =
        ((q.divisors.filter (fun e => e ≤ c ∧ c < B * e)).card : ℤ) := by
    have hsdiff : (q.divisors.filter (· ≤ c)) \ (q.divisors.filter (fun e => B * e ≤ c)) =
        q.divisors.filter (fun e => e ≤ c ∧ c < B * e) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨⟨hd, h1⟩, h2⟩ => ⟨hd, h1, h2 hd⟩, fun ⟨hd, h1, h2⟩ => ⟨⟨hd, h1⟩, fun _ => h2⟩⟩
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hsdiff] at hcard
    have hle := Finset.card_le_card hsub
    omega
  unfold srsDiagWidth
  rw [srsLegWidth_eq_card_sub hq hjeq hc_le, hdiff]
  congr 1
  -- Step 2: bijection between middleDivisors j and {e | q : e ≤ c ∧ c < B * e}
  unfold numMiddleDivisors
  symm
  -- Helper: odd part of any positive integer d
  have hodd_part : ∀ d : ℕ, 1 ≤ d → ∃ a e : ℕ, Odd e ∧ d = 2 ^ a * e := exists_two_pow_mul_odd
  -- Map each middle divisor d to its odd part e = d / 2^(padicValNat 2 d)
  let oddPart : ℕ → ℕ := fun d => d / 2 ^ (padicValNat 2 d)
  have hoddPart_spec : ∀ d : ℕ, 1 ≤ d →
      Odd (oddPart d) ∧ d = 2 ^ (padicValNat 2 d) * oddPart d := by
    intro d hd
    have hne : d ≠ 0 := by omega
    have hdvd : 2 ^ padicValNat 2 d ∣ d := pow_padicValNat_dvd
    have heq : d = 2 ^ padicValNat 2 d * oddPart d := (Nat.mul_div_cancel' hdvd).symm
    have hnot2 : ¬ 2 ∣ oddPart d := by
      intro h2
      have hpow : 2 ^ (padicValNat 2 d + 1) ∣ d := by
        rcases h2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [pow_succ, mul_assoc, ← ht, ← heq]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hle := (padicValNat_dvd_iff_le hne).mp hpow
      omega
    exact ⟨Nat.odd_iff.mpr (by omega), heq⟩
  refine Finset.card_bij (fun d _ => oddPart d) ?_ ?_ ?_
  · -- Well-defined: d ∈ middleDivisors j → oddPart d ∈ {e | q : e ≤ c ∧ c < B * e}
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hdj, _⟩, hlow, hhi⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj (by omega)
    rcases hoddPart_spec d hd1 with ⟨he_odd, hdeq⟩
    set a := padicValNat 2 d
    set e := oddPart d
    have he_pos : 1 ≤ e := by rcases he_odd with ⟨t, ht⟩; omega
    -- e ∣ q and a ≤ m
    have he_dvd_q : e ∣ q := by
      have hed : e ∣ j := dvd_trans ⟨2 ^ a, by rw [mul_comm]; exact hdeq⟩ hdj
      rw [hjeq] at hed
      have hcop : Nat.Coprime e (2 ^ m) :=
        (Nat.coprime_two_right.mpr he_odd).pow_right m
      exact hcop.dvd_mul_left.mp hed
    have ha_le_m : a ≤ m := by
      have h2a_dvd : 2 ^ a ∣ 2 ^ m * q := by
        rw [← hjeq]
        exact dvd_trans ⟨e, hdeq⟩ hdj
      have hcop : Nat.Coprime (2 ^ a) q :=
        (Nat.coprime_two_left.mpr hq).pow_left a
      have h2am : 2 ^ a ∣ 2 ^ m := hcop.dvd_of_dvd_mul_right h2a_dvd
      exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h2am
    -- e ≤ c: since e ≤ d, e^2 < 2*j, and e | j
    have he_le_c : e ≤ c := by
      have he_le_d : e ≤ d := by
        have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        nlinarith only [hdeq, this, he_pos]
      have he2 : e ^ 2 < 2 * j := lt_of_le_of_lt (Nat.pow_le_pow_left he_le_d 2) hhi
      have he_dvd_j : e ∣ j := dvd_trans he_dvd_q ⟨2 ^ m, by rw [mul_comm, hjeq]⟩
      rcases he_dvd_j with ⟨t, ht⟩
      have he_lt_2t : e < 2 * t := by nlinarith only [he2, ht, he_pos]
      have hmul : e * (e + 1) ≤ 2 * j := by nlinarith only [he_lt_2t, ht, he_pos]
      by_contra hgt
      have hge : c + 1 ≤ e := by omega
      have : (c + 1) * (c + 2) ≤ e * (e + 1) := Nat.mul_le_mul hge (by omega)
      omega
    -- c < B * e: since d = 2^a * e ≤ 2^m * e, j ≤ 2 * (2^m * e)^2, so q / e ≤ B * e
    have hc_lt_Be : c < B * e := by
      have h2a_le : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ha_le_m
      have hd_le : d ≤ 2 ^ m * e := by rw [hdeq]; exact Nat.mul_le_mul_right e h2a_le
      have hj_le : j ≤ 2 * (2 ^ m * e) ^ 2 :=
        le_trans hlow (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 2))
      rcases he_dvd_q with ⟨u, hu⟩
      have h2j_eq : 2 * j = (B * e) * u := by
        rw [hjeq, hu]; dsimp only [B]; rw [pow_succ']; ring
      have h2j_le : 2 * j ≤ (B * e) * (B * e) := by
        have h1 : 2 * (2 * (2 ^ m * e) ^ 2) = (B * e) * (B * e) := by
          dsimp only [B]; rw [pow_succ']; ring
        linarith only [hj_le, h1]
      have hBe_pos : 1 ≤ B * e := by nlinarith only [hB2, he_pos]
      have h2j_lt : 2 * j < (B * e) * (B * e + 1) := by nlinarith only [h2j_le, hBe_pos]
      by_contra hle
      have hge : B * e ≤ c := by omega
      have : (B * e) * (B * e + 1) ≤ c * (c + 1) := Nat.mul_le_mul hge (by omega)
      omega
    exact ⟨⟨he_dvd_q, hq0⟩, he_le_c, hc_lt_Be⟩
  · -- Injectivity: two middle divisors with the same odd part must be equal
    intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hd1.1.1 (by omega)
    have h2 : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hd2.1.1 (by omega)
    rcases hoddPart_spec d1 h1 with ⟨_, hd1eq⟩
    rcases hoddPart_spec d2 h2 with ⟨_, hd2eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_lt : padicValNat 2 d1 < padicValNat 2 d2 := by
        by_contra hge
        have hpow : 2 ^ padicValNat 2 d2 ≤ 2 ^ padicValNat 2 d1 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : d2 ≤ d1 := by
          rw [hd1eq, hd2eq, hEq]; exact Nat.mul_le_mul_right _ hpow
        omega
      have h2d1_le : 2 * d1 ≤ d2 := by
        have hpow : 2 * 2 ^ padicValNat 2 d1 ≤ 2 ^ padicValNat 2 d2 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) ha_lt
        rw [hd1eq, hd2eq, hEq, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hpow
      have h4 : 4 * d1 ^ 2 ≤ d2 ^ 2 := by nlinarith only [h2d1_le]
      linarith only [hd1.2.1, hd2.2.2, h4]
    · have ha_lt : padicValNat 2 d2 < padicValNat 2 d1 := by
        by_contra hge
        have hpow : 2 ^ padicValNat 2 d1 ≤ 2 ^ padicValNat 2 d2 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : d1 ≤ d2 := by
          rw [hd1eq, hd2eq, hEq]; exact Nat.mul_le_mul_right _ hpow
        omega
      have h2d2_le : 2 * d2 ≤ d1 := by
        have hpow : 2 * 2 ^ padicValNat 2 d2 ≤ 2 ^ padicValNat 2 d1 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) ha_lt
        rw [hd1eq, hd2eq, hEq, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hpow
      have h4 : 4 * d2 ^ 2 ≤ d1 ^ 2 := by nlinarith only [h2d2_le]
      linarith only [hd2.2.1, hd1.2.2, h4]
  · -- Surjectivity: given e | q with e ≤ c < B * e, find a ≤ m with d = 2^a * e middle
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    rcases he with ⟨⟨heq, _⟩, he_le_c, hc_lt_Be⟩
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heq (by omega)
    have he_odd : Odd e := by
      rcases heq with ⟨u, hu⟩
      rcases hq with ⟨w, hw⟩
      by_contra hne
      rw [Nat.not_odd_iff_even] at hne
      rcases hne with ⟨v, hv⟩
      have : (e * u) % 2 = 0 := by
        rw [hv, show v + v = 2 * v by omega, mul_assoc, Nat.mul_mod_right]
      rw [← hu] at this
      omega
    -- e^2 < 2 * j
    have he2 : e ^ 2 < 2 * j := by
      have h1 : e * (e + 1) ≤ c * (c + 1) := Nat.mul_le_mul he_le_c (by omega)
      nlinarith only [h1, hspec.1, he1]
    -- j ≤ 2 * (2^m * e)^2
    have htop : j ≤ 2 * (2 ^ m * e) ^ 2 := by
      have hge : c + 1 ≤ B * e := by omega
      have h2j_lt : 2 * j < (B * e) * (B * e + 1) := by
        have : (c + 1) * (c + 2) ≤ (B * e) * (B * e + 1) := Nat.mul_le_mul hge (by omega)
        omega
      rcases heq with ⟨u, hu⟩
      have h2j_eq : 2 * j = (B * e) * u := by
        rw [hjeq, hu]; dsimp only [B]; rw [pow_succ']; ring
      have hBe_pos : 0 < B * e := by nlinarith only [hB2, he1]
      have hu_le : u ≤ B * e := by
        by_contra hgt
        have : (B * e) * (B * e + 1) ≤ (B * e) * u := Nat.mul_le_mul_left (B * e) (by omega)
        omega
      have h2j_le : 2 * j ≤ (B * e) * (B * e) := by
        rw [h2j_eq]; exact Nat.mul_le_mul_left (B * e) hu_le
      have h1 : (B * e) * (B * e) = 2 * (2 * (2 ^ m * e) ^ 2) := by
        dsimp only [B]; rw [pow_succ']; ring
      omega
    -- Take maximal a ∈ [0, m] such that (2^a * e)^2 < 2 * j
    set S := (Finset.range (m + 1)).filter (fun a => (2 ^ a * e) ^ 2 < 2 * j)
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa using he2⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    set a := S.max' hSne
    have haS : a ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at haS
    have ha_le : a ≤ m := by omega
    have ha_hi : (2 ^ a * e) ^ 2 < 2 * j := haS.2
    have ha_low : j ≤ 2 * (2 ^ a * e) ^ 2 := by
      by_cases ham : a = m
      · rw [ham]; exact htop
      · have ha1_le : a + 1 ≤ m := by omega
        have hnot : a + 1 ∉ S := by
          intro hmem
          have := Finset.le_max' S (a + 1) hmem
          omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        have hge := hnot (by omega)
        have h4 : (2 ^ (a + 1) * e) ^ 2 = 4 * (2 ^ a * e) ^ 2 := by rw [pow_succ']; ring
        omega
    refine ⟨2 ^ a * e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, by omega⟩, ha_low, ha_hi⟩
      rw [hjeq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha_le) heq
    · -- oddPart (2^a * e) = e
      have hd1 : 1 ≤ 2 ^ a * e := by
        have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        nlinarith only [this, he1]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hval : padicValNat 2 (2 ^ a * e) = a := by
        rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
        have hve : padicValNat 2 e = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          rcases he_odd with ⟨t, rfl⟩; omega
        omega
      dsimp only [oddPart]
      rw [hval, Nat.mul_div_right e (by positivity)]

theorem main_proof :
    ∀ n k : ℕ, 1 ≤ n → T n k = T_consec n k ∧ T n k = T_diag n k := by
  intro n k _
  constructor
  · unfold T T_consec
    congr 1
    funext j
    apply propext
    constructor
    · rintro ⟨hj, hmid⟩
      refine ⟨hj, ?_⟩
      rw [consec_diff_eq_srsDiagWidth hj, srsDiagWidth_eq_numMiddleDivisors hj, hmid]
    · rintro ⟨hj, hcon⟩
      refine ⟨hj, ?_⟩
      rw [consec_diff_eq_srsDiagWidth hj, srsDiagWidth_eq_numMiddleDivisors hj] at hcon
      exact Int.ofNat.inj hcon
  · unfold T T_diag
    congr 1
    funext j
    apply propext
    constructor
    · rintro ⟨hj, hmid⟩
      exact ⟨hj, by rw [srsDiagWidth_eq_numMiddleDivisors hj, hmid]⟩
    · rintro ⟨hj, hdiag⟩
      rw [srsDiagWidth_eq_numMiddleDivisors hj] at hdiag
      exact ⟨hj, Int.ofNat.inj hdiag⟩

end OMA.A320051Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320051.main :=
  OMA.A320051Proof.main_proof
