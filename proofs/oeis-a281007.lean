import OMAStatements.S_oeis_a281007

namespace OMA.A281007Proof

open OMA.S_oeis_a281007

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

private lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

private lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

private lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

private lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

private lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

private lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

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
  -- Split Icc 1 k into odd and even indices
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
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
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
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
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

private lemma srsLegWidth_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ 2 * j) :
    0 ≤ srsLegWidth j k := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  rw [srsLegWidth_eq_card_sub hq hjeq hk]
  have hsub : q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma srsLegWidth_eq_zero_iff {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k = 0 ↔ ∀ d ∈ q.divisors, d ≤ k → 2 ^ (m + 1) * d ≤ k := by
  rw [srsLegWidth_eq_card_sub hq hj hk]
  set S1 := q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)
  set S2 := q.divisors.filter (· ≤ k)
  have hsub : S1 ⊆ S2 := by
    intro e he
    simp only [S1, S2, Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  constructor
  · intro h0 d hd hdk
    have hcard : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : d ∈ S1 := by rw [heq]; exact Finset.mem_filter.mpr ⟨hd, hdk⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : S1 = S2 := by
      ext d
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr h))).2⟩
      · intro h; exact ⟨h.1, hall d h.1 h.2⟩
    rw [heq, sub_self]


/-! ### Part 3: `srsNumParts j = numTwoDenseSublists j` (Andrews-Mercer / Hoft theorem) -/

private lemma countPosRunsAux_append (b : Bool) (l1 l2 : List ℤ) :
    countPosRunsAux b (l1 ++ l2) =
      countPosRunsAux b l1 +
      countPosRunsAux (match l1.getLast? with | none => b | some x => decide (0 < x)) l2 := by
  induction l1 generalizing b with
  | nil => simp [countPosRunsAux]
  | cons x xs ih =>
    simp only [List.cons_append, countPosRunsAux]
    cases xs with
    | nil =>
      by_cases hx : 0 < x <;> simp [countPosRunsAux, hx]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      have hsome : (y :: ys).getLast? = some ((y :: ys).getLast (by simp)) :=
        List.getLast?_eq_getLast_of_ne_nil (by simp)
      rw [hlast]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, ih true, hsome, add_assoc]
      · simp only [hx, ↓reduceIte, ih false, hsome]

private lemma countPosRunsAux_replicate (b : Bool) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    countPosRunsAux b (List.replicate n x) = countPosRunsAux b [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, countPosRunsAux]
    by_cases hx : 0 < x
    · rw [if_pos hx, ih true]; simp [countPosRunsAux, hx]
    · rw [if_neg hx, ih false]; simp [countPosRunsAux, hx]

private lemma countPosRunsAux_flatten_replicate (b : Bool) (L : List (ℕ × ℤ))
    (hpos : ∀ p ∈ L, 1 ≤ p.1) :
    countPosRunsAux b (L.map (fun p => List.replicate p.1 p.2)).flatten =
    countPosRunsAux b (L.map Prod.snd) := by
  induction L generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, countPosRunsAux_append]
    have hp1 : 1 ≤ p.1 := hpos p (by simp)
    rw [countPosRunsAux_replicate b hp1 p.2]
    have hlast : (List.replicate p.1 p.2).getLast? = some p.2 := by
      obtain ⟨m, hm⟩ : ∃ m, p.1 = m + 1 := ⟨p.1 - 1, by omega⟩
      rw [hm, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [hlast]
    have hih := ih (decide (0 < p.2)) (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    rw [hih]
    by_cases h : 0 < p.2 <;> simp [countPosRunsAux, h]

private def countPosToZero : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if 0 < x ∧ y = 0 then 1 else 0) + countPosToZero (y :: rest)

private def countZeroToPos : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = 0 ∧ 0 < y then 1 else 0) + countZeroToPos (y :: rest)

private lemma countPosRunsAux_eq_countZeroToPos_of_nonneg (l : List ℤ)
    (hnn : ∀ x ∈ l, 0 ≤ x) :
    ∀ b : Bool,
      countPosRunsAux b l =
        (match l with
         | [] => 0
         | x :: _ => (if !b ∧ 0 < x then 1 else 0) + countZeroToPos l) := by
  induction l with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    cases xs with
    | nil =>
      simp only [countPosRunsAux, countZeroToPos, add_zero]
      cases b <;> by_cases hx : 0 < x <;> simp [hx]
    | cons y ys =>
      have hnn' : ∀ z ∈ y :: ys, 0 ≤ z := fun z hz => hnn z (List.mem_cons_of_mem x hz)
      have hx0 : 0 ≤ x := hnn x (by simp)
      have hy0 : 0 ≤ y := hnn y (by simp)
      rw [countPosRunsAux, countZeroToPos]
      by_cases hx : 0 < x
      · rw [if_pos hx, ih hnn' true]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hy, show x ≠ 0 by omega]
        all_goals omega
      · have hx_eq0 : x = 0 := by omega
        rw [if_neg hx, ih hnn' false]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hx_eq0, hy]
        all_goals omega

private lemma countZeroToPos_append (l1 l2 : List ℤ) :
    countZeroToPos (l1 ++ l2) =
      countZeroToPos l1 + countZeroToPos l2 +
      match l1.getLast?, l2.head? with
      | some x, some y => if x = 0 ∧ 0 < y then 1 else 0
      | _, _ => 0 := by
  induction l1 with
  | nil => simp [countZeroToPos]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp [countZeroToPos]
      | cons y ys => simp [countZeroToPos]; omega
    | cons z zs =>
      simp only [List.cons_append, countZeroToPos] at ih ⊢
      have hlast : (x :: z :: zs).getLast? = (z :: zs).getLast? := rfl
      rw [hlast, ih]
      omega

private lemma countZeroToPos_reverse (l : List ℤ) :
    countZeroToPos l.reverse = countPosToZero l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, countZeroToPos_append, ih]
    cases xs with
    | nil => simp [countPosToZero, countZeroToPos]
    | cons y ys =>
      have hlast : (y :: ys).reverse.getLast? = some y := by
        rw [List.getLast?_reverse]; rfl
      simp only [hlast, List.head?_cons, countZeroToPos, countPosToZero, add_zero]
      by_cases h1 : 0 < x ∧ y = 0
      · simp [h1.1, h1.2]; omega
      · by_cases h2 : y = 0 ∧ 0 < x
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · simp [h1, h2]

private lemma countZeroToPos_palindrome {W : List ℤ} (hW_ne : W ≠ []) :
    countZeroToPos (W ++ W.reverse.tail) = countPosToZero W + countZeroToPos W := by
  obtain ⟨u, l, hW⟩ : ∃ u l, W = l ++ [u] := by
    refine ⟨W.getLast hW_ne, W.dropLast, (List.dropLast_append_getLast hW_ne).symm⟩
  rw [hW]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  rw [countZeroToPos_append, countZeroToPos_reverse]
  cases l with
  | nil => simp [countZeroToPos, countPosToZero]
  | cons a as =>
    have hlast_lu : ((a :: as) ++ [u]).getLast? = some u := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hhead_rev : (a :: as).reverse.head? = some ((a :: as).getLast (by simp)) := by
      rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil (by simp)]
    rw [hlast_lu, hhead_rev]
    have hpos_app : countPosToZero ((a :: as) ++ [u]) =
        countPosToZero (a :: as) +
        if 0 < (a :: as).getLast (by simp) ∧ u = 0 then 1 else 0 := by
      -- Prove via countZeroToPos_reverse!
      rw [← countZeroToPos_reverse, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      cases hrev : (a :: as).reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
      | cons v vs =>
        have hv : v = (a :: as).getLast (by simp) := by
          have h := List.head?_reverse (l := a :: as)
          rw [hrev, List.getLast?_eq_getLast_of_ne_nil (by simp)] at h
          exact Option.some.inj h
        simp only [countZeroToPos]
        rw [← hrev, countZeroToPos_reverse, hv]
        by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
        · simp [h1.1, h1.2]; omega
        · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
          · exact absurd ⟨h2.2, h2.1⟩ h1
          · simp [h1, h2]
    rw [hpos_app]
    by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
    · simp [h1.1, h1.2]; omega
    · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · simp [h1, h2]; omega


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
    nlinarith only [hge, hspec.2.1, hj]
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
      nlinarith only [h1, hspec.2.1, he1]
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



private lemma countPosToZero_balance :
    ∀ (l : List ℤ) (h : l ≠ []), (∀ x ∈ l, 0 ≤ x) →
      countPosToZero l + (if 0 < l.getLast h then 1 else 0) =
      countZeroToPos l + (if 0 < l.head h then 1 else 0)
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [countPosToZero, countZeroToPos] <;> rfl
  | a :: b :: rest, _, hnn => by
      have hnn_b : ∀ x ∈ b :: rest, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem a hx)
      have ha_nn : 0 ≤ a := hnn a (by simp)
      have hb_nn : 0 ≤ b := hnn b (by simp)
      have ih := countPosToZero_balance (b :: rest) (by simp) hnn_b
      simp only [List.head_cons, List.getLast_cons (by simp : b :: rest ≠ []),
        countPosToZero, countZeroToPos] at ih ⊢
      by_cases ha : 0 < a <;> by_cases hb : 0 < b <;>
        simp [ha, hb, show (a = 0) ↔ ¬ (0 < a) by omega, show (b = 0) ↔ ¬ (0 < b) by omega] at ih ⊢ <;>
        omega

private lemma srsWidthsHalf_head_and_last {j : ℕ} (hj : 1 ≤ j) :
    ∃ hne : srsWidthsHalf j ≠ [],
      0 < (srsWidthsHalf j).head hne ∧
      (srsWidthsHalf j).getLast hne = srsDiagWidth j ∧
      ∀ x ∈ srsWidthsHalf j, 0 ≤ x := by
  have hlen : (srsWidthsHalf j).length = j := srsWidthsHalf_len hj
  have hne : srsWidthsHalf j ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hspec := srsRowLen_spec hj
  set c := srsRowLen j
  have hc1 : 1 ≤ c := hspec.1
  have hc_le : c ≤ 2 * j := by
    by_contra hgt
    have hge : 2 * j + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hj]
  have hnn : ∀ x ∈ srsWidthsHalf j, 0 ≤ x := by
    intro x hx
    unfold srsWidthsHalf at hx
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨_, ⟨idx, hidx, rfl⟩, hxrep⟩
    rw [List.mem_replicate] at hxrep
    rw [hxrep.2]
    exact srsLegWidth_nonneg hj (by omega)
  have hhead : 0 < (srsWidthsHalf j).head hne := by
    have hL1 : 1 ≤ srsLegTail j 1 - srsLegTail j 2 := srsLegTail_sub_pos hj (by omega) hc1
    have hrange : List.range c = 0 :: (List.range (c - 1)).map (· + 1) := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [List.range_succ_eq_map]
    have hflat : srsWidthsHalf j =
        List.replicate (srsLegTail j 1 - srsLegTail j 2) (srsLegWidth j 1) ++
        ((List.range (c - 1)).map fun idx =>
          let k := idx + 1 + 1
          List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten := by
      unfold srsWidthsHalf
      change ((List.range c).map _).flatten = _
      rw [hrange]
      simp only [List.map_cons, List.flatten_cons, List.map_map]
      rfl
    have hrep_ne : List.replicate (srsLegTail j 1 - srsLegTail j 2) (srsLegWidth j 1) ≠ [] := by
      simp; omega
    have hh : (srsWidthsHalf j).head hne = srsLegWidth j 1 := by
      have h1 : (srsWidthsHalf j).head? = some (srsLegWidth j 1) := by
        rw [hflat, List.head?_append_of_ne_nil _ hrep_ne]
        cases hm : srsLegTail j 1 - srsLegTail j 2 with
        | zero => omega
        | succ m => rfl
      rw [List.head?_eq_some_head hne] at h1
      exact Option.some.inj h1
    rw [hh]
    unfold srsLegWidth a237048
    simp
  have hlast : (srsWidthsHalf j).getLast hne = srsDiagWidth j := by
    have hLc : 1 ≤ srsLegTail j c - srsLegTail j (c + 1) := srsLegTail_sub_pos hj hc1 le_rfl
    have hrange : List.range c = List.range (c - 1) ++ [c - 1] := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact List.range_succ
    have hflat : srsWidthsHalf j =
        ((List.range (c - 1)).map fun idx =>
          let k := idx + 1
          List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten ++
        List.replicate (srsLegTail j c - srsLegTail j (c + 1)) (srsLegWidth j c) := by
      unfold srsWidthsHalf
      change ((List.range c).map _).flatten = _
      rw [hrange, List.map_append, List.flatten_append]
      simp [show c - 1 + 1 = c by omega]
    have hrep_ne : List.replicate (srsLegTail j c - srsLegTail j (c + 1)) (srsLegWidth j c) ≠ [] := by
      simp; omega
    have hl : (srsWidthsHalf j).getLast? = some (srsLegWidth j c) := by
      rw [hflat, List.getLast?_append_of_ne_nil _ hrep_ne]
      rw [List.getLast?_replicate, if_neg (by omega)]
    rw [List.getLast?_eq_some_getLast hne] at hl
    exact Option.some.inj hl
  exact ⟨hne, hhead, hlast, hnn⟩

private lemma srsNumParts_odd_iff_diagWidth_pos {j : ℕ} (hj : 1 ≤ j) :
    srsNumParts j % 2 = 1 ↔ 0 < srsDiagWidth j := by
  rcases srsWidthsHalf_head_and_last hj with ⟨hne, hhead, hlast, hnn⟩
  have hfull_ne : srsWidthsFull j ≠ [] := by
    unfold srsWidthsFull
    exact List.append_ne_nil_of_left_ne_nil hne _
  have hfull_nn : ∀ x ∈ srsWidthsFull j, 0 ≤ x := by
    intro x hx
    unfold srsWidthsFull at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hnn x h1
    · exact hnn x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
  have hfull_head : (srsWidthsFull j).head hfull_ne = (srsWidthsHalf j).head hne := by
    unfold srsWidthsFull
    exact List.head_append_of_ne_nil hne
  have hparts : srsNumParts j = 1 + countZeroToPos (srsWidthsFull j) := by
    obtain ⟨a, as, hf⟩ := List.exists_cons_of_ne_nil hfull_ne
    have ha : 0 < a := by
      have : (srsWidthsFull j).head hfull_ne = a := by simp [hf]
      rw [← this, hfull_head]; exact hhead
    unfold srsNumParts
    rw [hf, countPosRunsAux_eq_countZeroToPos_of_nonneg (a :: as) (hf ▸ hfull_nn)]
    simp [ha]
  have hpal : countZeroToPos (srsWidthsFull j) =
      countPosToZero (srsWidthsHalf j) + countZeroToPos (srsWidthsHalf j) :=
    countZeroToPos_palindrome hne
  have hbal := countPosToZero_balance (srsWidthsHalf j) hne hnn
  rw [if_pos hhead, hlast] at hbal
  rw [hparts, hpal]
  by_cases hpos : 0 < srsDiagWidth j
  · simp [hpos] at hbal ⊢; omega
  · simp [hpos] at hbal ⊢; omega

private lemma middleDivisors_infinite :
    Set.Infinite {j : ℕ | 1 ≤ j ∧ 0 < numMiddleDivisors j} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
    (fun a b h => Nat.pow_right_injective (by omega : 2 ≤ 2) h) ?_
  intro k
  refine ⟨Nat.one_le_pow k 2 (by omega), ?_⟩
  unfold numMiddleDivisors
  refine Finset.card_pos.mpr ⟨2 ^ (k / 2), ?_⟩
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Nat.pow_dvd_pow 2 (by omega), by positivity⟩, ?_, ?_⟩
  · have h1 : 2 * (2 ^ (k / 2)) ^ 2 = 2 ^ (2 * (k / 2) + 1) := by
      rw [← pow_mul, mul_comm (k / 2) 2, ← pow_succ']
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have h1 : (2 ^ (k / 2)) ^ 2 = 2 ^ (2 * (k / 2)) := by rw [← pow_mul, mul_comm (k / 2) 2]
    have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    rw [h1, h2]
    exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem main_proof : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = a_srs n := by
  intro n _
  have hpred : (fun j => 1 ≤ j ∧ 0 < numMiddleDivisors j) =
      (fun j => 1 ≤ j ∧ srsNumParts j % 2 = 1) := by
    funext j
    apply propext
    constructor
    · rintro ⟨hj, hpos⟩
      refine ⟨hj, (srsNumParts_odd_iff_diagWidth_pos hj).mpr ?_⟩
      rw [srsDiagWidth_eq_numMiddleDivisors hj]; omega
    · rintro ⟨hj, hodd⟩
      have hpos := (srsNumParts_odd_iff_diagWidth_pos hj).mp hodd
      rw [srsDiagWidth_eq_numMiddleDivisors hj] at hpos
      exact ⟨hj, by omega⟩
  unfold a a_srs
  rw [← hpred]
  have hmem := Nat.nth_mem_of_infinite middleDivisors_infinite (n - 1)
  exact (srsDiagWidth_eq_numMiddleDivisors hmem.1).symm

end OMA.A281007Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a281007.main :=
  OMA.A281007Proof.main_proof
