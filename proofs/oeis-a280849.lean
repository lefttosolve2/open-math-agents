import OMAStatements.S_oeis_a280849

namespace OMA.A280849Proof

open OMA.S_oeis_a280849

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


/-- Core Theorem D: for every positive integer `k`, the number of pairs of equidistant
subparts in `SRS(k)` equals the number of odd divisors of `k` greater than `sqrt(2 * k)`. -/
private lemma srsNumEquidistantSubpartPairs_eq_numOddDivisorsGtSqrt2 {k : ℕ} (hk : 1 ≤ k) :
    srsNumEquidistantSubpartPairs k = numOddDivisorsGtSqrt2 k := by
  rcases exists_two_pow_mul_odd k hk with ⟨m, q, hq, hkeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hspec := srsRowLen_spec hk
  set c := srsRowLen k
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hB_pos : 0 < B := by omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  have hc_le : c ≤ 2 * k := by
    by_contra hgt
    have hge : 2 * k + 1 ≤ c := by omega
    nlinarith only [hge, hspec.1, hk]
  -- Step 1: srsNumEquidistantSubpartPairs k = (q.divisors.filter (fun d => B * d ≤ c)).card
  have hstep1 : srsNumEquidistantSubpartPairs k =
      (q.divisors.filter fun d => B * d ≤ c).card := by
    unfold srsNumEquidistantSubpartPairs
    symm
    refine Finset.card_bij (fun d _ => B * d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
      have hBd_even : (B * d) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      have hBd1 : 1 ≤ B * d := by nlinarith only [hB2, hd1]
      have ha := a237048_even hq hkeq hBd1 hBd_even (le_trans hd.2 hc_le)
      have hdiv : B ∣ B * d ∧ (B * d) / B ∣ q :=
        ⟨⟨d, rfl⟩, by rw [Nat.mul_div_right d hB_pos]; exact hd.1.1⟩
      exact ⟨⟨hBd1, hd.2⟩, hBd_even, by rw [ha, if_pos hdiv]⟩
    · intro d1 _ d2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left hB_pos hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      rcases hi with ⟨⟨hi1, hic⟩, hieven, ha1⟩
      have ha := a237048_even hq hkeq hi1 hieven (le_trans hic hc_le)
      rw [ha] at ha1
      have hcond : B ∣ i ∧ (i / B) ∣ q := by
        by_contra hnot; rw [if_neg hnot] at ha1; omega
      refine ⟨i / B, ⟨⟨hcond.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hcond.1⟩
      rw [Nat.mul_div_cancel' hcond.1]; exact hic
  -- Step 2: bijection d ↦ q / d from {d | q : B * d ≤ c} to {e | k : e odd ∧ 2 * k < e^2}
  rw [hstep1]
  unfold numOddDivisorsGtSqrt2
  refine Finset.card_bij (fun d _ => q / d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hdq, _⟩, hBd_le⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have heq : (q / d) ∣ q := ⟨d, by rw [mul_comm, hmul]⟩
    have hek : (q / d) ∣ k := by rw [hkeq]; exact dvd_mul_of_dvd_right heq (2 ^ m)
    have he_odd : (q / d) % 2 = 1 := by
      rcases hq with ⟨w, hw⟩
      by_contra hne
      have h2 : (q / d) % 2 = 0 := by omega
      have : (d * (q / d)) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
      omega
    have h2k_eq : 2 * k = (B * d) * (q / d) := by
      calc 2 * k = 2 * (2 ^ m * q) := by rw [hkeq]
        _ = B * q := by dsimp only [B]; rw [pow_succ', mul_assoc]
        _ = B * (d * (q / d)) := by rw [hmul]
        _ = (B * d) * (q / d) := by ring
    have hBd_mul : (B * d) * (B * d + 1) ≤ 2 * k :=
      le_trans (Nat.mul_le_mul hBd_le (Nat.add_le_add_right hBd_le 1)) hspec.1
    have hBd_pos : 0 < B * d := Nat.mul_pos hB_pos hd_pos
    have hlt_e : B * d < q / d := by
      have : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hBd_mul, h2k_eq]
      have : B * d + 1 ≤ q / d := Nat.le_of_mul_le_mul_left this hBd_pos
      omega
    have hsq : 2 * k < (q / d) ^ 2 := by
      rw [h2k_eq, sq]
      exact Nat.mul_lt_mul_of_pos_right hlt_e (by omega)
    exact ⟨⟨hek, by omega⟩, he_odd, hsq⟩
  · intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 := Nat.mul_div_cancel' hd1.1.1
    have h2 := Nat.mul_div_cancel' hd2.1.1
    have hpos : 0 < q / d1 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h1; exact hq0 h1.symm
    have hmul_eq : d1 * (q / d1) = d2 * (q / d1) := by rw [h1, hEq, h2]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    rcases he with ⟨⟨hek, _⟩, he_odd, hsq⟩
    have heq : e ∣ q := by
      rw [hkeq] at hek
      exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr he_odd)).pow_right m).dvd_mul_left.mp hek
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos heq (by omega)
    have hmul : e * (q / e) = q := Nat.mul_div_cancel' heq
    have hd_dvd : (q / e) ∣ q := ⟨e, by rw [mul_comm, hmul]⟩
    have h2k_eq : 2 * k = (B * (q / e)) * e := by
      calc 2 * k = 2 * (2 ^ m * q) := by rw [hkeq]
        _ = B * q := by dsimp only [B]; rw [pow_succ', mul_assoc]
        _ = B * (e * (q / e)) := by rw [hmul]
        _ = (B * (q / e)) * e := by ring
    have hlt : B * (q / e) < e := by
      have : (B * (q / e)) * e < e * e := by linarith only [h2k_eq, hsq, show e ^ 2 = e * e by ring]
      exact Nat.lt_of_mul_lt_mul_right this
    have hBd_le : B * (q / e) ≤ c := by
      have hmul_le : (B * (q / e)) * (B * (q / e) + 1) ≤ 2 * k := by
        rw [h2k_eq]; exact Nat.mul_le_mul_left _ (by omega)
      by_contra hgt
      have hge : c + 1 ≤ B * (q / e) := by omega
      have : (c + 1) * (c + 2) ≤ (B * (q / e)) * (B * (q / e) + 1) :=
        Nat.mul_le_mul hge (by omega)
      omega
    refine ⟨q / e, ⟨⟨hd_dvd, hq0⟩, hBd_le⟩, Nat.div_div_self heq hq0⟩

theorem main_proof : ∀ j k : ℕ, 1 ≤ j → T j k = T_srs j k := by
  intro j k _
  unfold T T_srs
  congr 1
  funext n
  apply propext
  constructor
  · rintro ⟨hn, h⟩; exact ⟨hn, by rw [srsNumEquidistantSubpartPairs_eq_numOddDivisorsGtSqrt2 hn, h]⟩
  · rintro ⟨hn, h⟩; exact ⟨hn, by rw [← srsNumEquidistantSubpartPairs_eq_numOddDivisorsGtSqrt2 hn, h]⟩

end OMA.A280849Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280849.main :=
  OMA.A280849Proof.main_proof
