import OMAStatements.S_oeis_a384149
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A384149Proof
open OMA.S_oeis_a384149

/-! ### Section 1: Basic properties of `rowLen`, `dyckDelta`, `srsWidthHalf` -/

private lemma tri_le_iff_le_rowLen {k j : ℕ} :
    j * (j + 1) / 2 ≤ k ↔ j ≤ rowLen k := by
  unfold rowLen
  set s := Nat.sqrt (8 * k + 1)
  have hs1 : s * s ≤ 8 * k + 1 := Nat.sqrt_le (8 * k + 1)
  have hs2 : 8 * k + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * k + 1)
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have heven : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
  rcases heven with ⟨t, ht⟩
  have hdiv : j * (j + 1) / 2 = t := by omega
  rw [hdiv]
  constructor
  · intro h
    have hsq : (2 * j + 1) * (2 * j + 1) ≤ 8 * k + 1 := by nlinarith
    have hle : 2 * j + 1 ≤ s := Nat.le_sqrt.mpr hsq
    omega
  · intro h
    have hle : 2 * j + 1 ≤ s := by omega
    have hsq : (2 * j + 1) * (2 * j + 1) ≤ 8 * k + 1 := by nlinarith
    nlinarith

private lemma rowLen_bounds {n : ℕ} :
    rowLen n * (rowLen n + 1) ≤ 2 * n ∧ 2 * n < (rowLen n + 1) * (rowLen n + 2) := by
  have h1 : rowLen n * (rowLen n + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr (le_refl _)
  have h2 : ¬((rowLen n + 1) * (rowLen n + 2) / 2 ≤ n) := by
    rw [tri_le_iff_le_rowLen]; omega
  have he1 : 2 ∣ rowLen n * (rowLen n + 1) := (Nat.even_mul_succ_self (rowLen n)).two_dvd
  have he2 : 2 ∣ (rowLen n + 1) * (rowLen n + 2) := (Nat.even_mul_succ_self (rowLen n + 1)).two_dvd
  rcases he1 with ⟨t1, ht1⟩
  rcases he2 with ⟨t2, ht2⟩
  omega

private lemma tri_sub_add (j : ℕ) (hj : 1 ≤ j) :
    j * (j - 1) / 2 + j = j * (j + 1) / 2 := by
  have h1 : 2 ∣ j * (j - 1) := by
    cases j with
    | zero => omega
    | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have h2 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
  have h3 : j * (j - 1) + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma nat_div_sub_pred {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) :
    ((a / j : ℕ) : ℤ) - (((a - 1) / j : ℕ) : ℤ) = if j ∣ a then 1 else 0 := by
  have hj0 : 0 < j := by omega
  by_cases hd : j ∣ a
  · rw [if_pos hd]
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq; omega
      · omega
    have h1 : a / j = q := by rw [hq, Nat.mul_div_cancel_left q hj0]
    have h2 : (a - 1) / j = q - 1 := by
      have ha1 : a - 1 = j * (q - 1) + (j - 1) := by
        cases q with
        | zero => omega
        | succ m =>
            rw [hq]
            simp only [Nat.add_sub_cancel]
            have : j * (m + 1) = j * m + j := by ring
            omega
      rw [ha1, Nat.mul_add_div hj0, Nat.div_eq_of_lt (by omega : j - 1 < j), add_zero]
    rw [h1, h2]
    omega
  · rw [if_neg hd]
    have hmod : a % j ≠ 0 := fun hm => hd (Nat.dvd_of_mod_eq_zero hm)
    have hmod_lt : a % j < j := Nat.mod_lt a hj0
    have hdiv : (a - 1) / j = a / j := by
      have ha_eq : a - 1 = j * (a / j) + (a % j - 1) := by
        have hda := Nat.div_add_mod a j
        omega
      rw [ha_eq, Nat.mul_add_div hj0, Nat.div_eq_of_lt (by omega : a % j - 1 < j), add_zero]
    rw [hdiv, sub_self]

private lemma dyckDelta_eq {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ rowLen k) :
    dyckDelta k j = if j ∣ (k - j * (j - 1) / 2) then 1 else 0 := by
  unfold dyckDelta dyckStaircase
  have htri : j * (j + 1) / 2 ≤ k := tri_le_iff_le_rowLen.mpr hj2
  have hnot1 : ¬(j = 0 ∨ k < j * (j + 1) / 2) := by omega
  rw [if_neg hnot1]
  have hts := tri_sub_add j hj1
  by_cases heq : k = j * (j + 1) / 2
  · have hlt : k - 1 < j * (j + 1) / 2 := by omega
    rw [if_pos (Or.inr hlt)]
    have hsub : k - j * (j - 1) / 2 = j := by omega
    rw [hsub, Nat.div_self (by omega : 0 < j), if_pos (dvd_refl j)]
    norm_num
  · have hnot2 : ¬(j = 0 ∨ k - 1 < j * (j + 1) / 2) := by omega
    rw [if_neg hnot2]
    have ha1 : 1 ≤ k - j * (j - 1) / 2 := by omega
    have hpred : k - 1 - j * (j - 1) / 2 = (k - j * (j - 1) / 2) - 1 := by omega
    rw [hpred]
    exact nat_div_sub_pred ha1 hj1

private lemma dyckDelta_odd_iff {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ rowLen k)
    (hodd : Odd j) :
    dyckDelta k j = if j ∣ k then 1 else 0 := by
  rw [dyckDelta_eq hk hj1 hj2]
  have htri : j * (j + 1) / 2 ≤ k := tri_le_iff_le_rowLen.mpr hj2
  have hts := tri_sub_add j hj1
  rcases hodd with ⟨m, rfl⟩
  have hdiv : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
    have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
      simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hdiv]
  have hle : (2 * m + 1) * m ≤ k := by omega
  have hiff : (2 * m + 1) ∣ (k - (2 * m + 1) * m) ↔ (2 * m + 1) ∣ k := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q + m, by rw [Nat.mul_add]; omega⟩
    · rintro ⟨q, hq⟩
      have hmq : m ≤ q := by nlinarith
      exact ⟨q - m, by
        have : (2 * m + 1) * (q - m) + (2 * m + 1) * m = (2 * m + 1) * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hmq]
        omega⟩
  simp [hiff]

private lemma dyckDelta_even_iff {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ rowLen k) :
    dyckDelta k (2 * m) = if m ∣ k ∧ ¬((2 * m) ∣ k) then 1 else 0 := by
  rw [dyckDelta_eq hk (by omega) h2m]
  have htri : (2 * m) * (2 * m + 1) / 2 ≤ k := tri_le_iff_le_rowLen.mpr h2m
  have hdiv : (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    have : (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    omega
  rw [hdiv]
  have hle : m * (2 * m - 1) ≤ k := by
    have hts := tri_sub_add (2 * m) (by omega)
    omega
  have hiff : (2 * m) ∣ (k - m * (2 * m - 1)) ↔ m ∣ k ∧ ¬((2 * m) ∣ k) := by
    constructor
    · rintro ⟨q, hq⟩
      have hk_eq : k = m * (2 * q + 2 * m - 1) := by
        have h1 : m * (2 * m - 1) + 2 * m * q = m * (2 * q + 2 * m - 1) := by
          cases m with
          | zero => omega
          | succ t =>
              have : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
              have : 2 * q + 2 * (t + 1) - 1 = 2 * q + 2 * t + 1 := by omega
              nlinarith
        omega
      refine ⟨⟨2 * q + 2 * m - 1, hk_eq⟩, ?_⟩
      rintro ⟨r, hr⟩
      have hmul : m * (2 * r) = m * (2 * q + 2 * m - 1) := by
        calc m * (2 * r) = 2 * m * r := by ring
          _ = k := hr.symm
          _ = m * (2 * q + 2 * m - 1) := hk_eq
      have hcancel : 2 * r = 2 * q + 2 * m - 1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
      omega
    · rintro ⟨⟨q, hq⟩, hnot⟩
      have hodd_q : Odd q := by
        rcases Nat.even_or_odd q with ⟨r, hr⟩ | ho
        · exfalso; exact hnot ⟨r, by rw [hq, hr]; ring⟩
        · exact ho
      rcases hodd_q with ⟨r, rfl⟩
      have hge : 2 * m - 1 ≤ 2 * r + 1 := by
        have : m * (2 * m - 1) ≤ m * (2 * r + 1) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hmr : m ≤ r + 1 := by omega
      refine ⟨r + 1 - m, ?_⟩
      have h1 : m * (2 * r + 1) - m * (2 * m - 1) = m * (2 * (r + 1 - m)) := by
        rw [← Nat.mul_sub]; congr 1; omega
      rw [hq, h1]; ring
  simp [hiff]

private lemma srsWidthHalf_zero (k : ℕ) : srsWidthHalf k 0 = 0 := by
  simp [srsWidthHalf]

private lemma srsWidthHalf_succ (k j : ℕ) :
    srsWidthHalf k (j + 1) = srsWidthHalf k j + (-1 : ℤ) ^ j * dyckDelta k (j + 1) := by
  unfold srsWidthHalf
  have h : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  simp only [Nat.add_sub_cancel]; ring

private lemma srsWidthHalf_eq_divisors_card {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ rowLen k) :
    srsWidthHalf k j = (((Nat.divisors k).filter fun d => j / 2 < d ∧ d ≤ j).card : ℤ) := by
  induction j with
  | zero =>
      rw [srsWidthHalf_zero]
      have hempty : (Nat.divisors k).filter (fun d => 0 / 2 < d ∧ d ≤ 0) = ∅ := by
        ext d; simp; omega
      rw [hempty]; simp
  | succ j ih =>
      have hj' : j ≤ rowLen k := by omega
      rw [srsWidthHalf_succ, ih hj']
      rcases Nat.even_or_odd (j + 1) with ⟨m, hm⟩ | hodd
      · have h2m : j + 1 = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        have hsign : (-1 : ℤ) ^ j = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
        rw [hsign, h2m, dyckDelta_even_iff hk hm1 (by omega)]
        have hj_eq : j = 2 * m - 1 := by omega
        have hset1 : (Nat.divisors k).filter (fun d => (2 * m) / 2 < d ∧ d ≤ 2 * m) =
            (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m) := by
          congr 1; ext d; simp [Nat.mul_div_cancel_left m (by omega : 0 < 2)]
        have hset0 : (Nat.divisors k).filter (fun d => j / 2 < d ∧ d ≤ j) =
            (Nat.divisors k).filter (fun d => m - 1 < d ∧ d ≤ 2 * m - 1) := by
          congr 1; ext d
          have hdivj : j / 2 = m - 1 := by omega
          rw [hdivj, hj_eq]
        rw [hset1, hset0]
        have hk0 : k ≠ 0 := by omega
        by_cases hm_dvd : m ∣ k
        · by_cases h2m_dvd : (2 * m) ∣ k
          · simp only [hm_dvd, h2m_dvd, not_true_eq_false, and_false, ↓reduceIte, mul_zero, add_zero]
            set S := (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m - 1)
            have hA : (Nat.divisors k).filter (fun d => m - 1 < d ∧ d ≤ 2 * m - 1) = insert m S := by
              ext d; simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, by omega, h2⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨hm_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, by omega, h2⟩
            have hB : (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m) = insert (2 * m) S := by
              ext d; simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = 2 * m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, h1, by omega⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨h2m_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, h1, by omega⟩
            rw [hA, hB, Finset.card_insert_of_notMem (by simp [S]),
              Finset.card_insert_of_notMem (by simp [S]; omega)]
          · simp only [hm_dvd, h2m_dvd, not_false_eq_true, and_self, ↓reduceIte]
            set S := (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m - 1)
            have hA : (Nat.divisors k).filter (fun d => m - 1 < d ∧ d ≤ 2 * m - 1) = insert m S := by
              ext d; simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, by omega, h2⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨hm_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, by omega, h2⟩
            have hB : (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m) = S := by
              ext d; simp only [S, Finset.mem_filter, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                have hne : d ≠ 2 * m := fun h => h2m_dvd (h ▸ hd)
                exact ⟨⟨hd, hk0⟩, h1, by omega⟩
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                exact ⟨⟨hd, hk0⟩, h1, by omega⟩
            rw [hA, hB, Finset.card_insert_of_notMem (by simp [S])]; push_cast; ring
        · have h2m_not_dvd : ¬((2 * m) ∣ k) := fun h => hm_dvd (dvd_trans (dvd_mul_left m 2) h)
          simp only [hm_dvd, false_and, ↓reduceIte, mul_zero, add_zero]
          congr 2; ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ m := fun h => hm_dvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ 2 * m := fun h => h2m_not_dvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
      · have hsign : (-1 : ℤ) ^ j = 1 := by
          rcases hodd with ⟨m, hm⟩; exact Even.neg_one_pow ⟨m, by omega⟩
        rw [hsign, one_mul, dyckDelta_odd_iff hk (by omega) hj hodd]
        rcases hodd with ⟨m, hm⟩
        have hdiv1 : (j + 1) / 2 = m := by omega
        have hdiv0 : j / 2 = m := by omega
        have hk0 : k ≠ 0 := by omega
        by_cases hdvd : (j + 1) ∣ k
        · rw [if_pos hdvd]
          set S := (Nat.divisors k).filter (fun d => j / 2 < d ∧ d ≤ j)
          have hB : (Nat.divisors k).filter (fun d => (j + 1) / 2 < d ∧ d ≤ j + 1) =
              insert (j + 1) S := by
            ext d; simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨hd, _⟩, h1, h2⟩
              by_cases hdj : d = j + 1
              · exact Or.inl hdj
              · exact Or.inr ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
              · exact ⟨⟨hdvd, hk0⟩, by omega, le_refl _⟩
              · exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          rw [hB, Finset.card_insert_of_notMem (by simp [S])]; push_cast; ring
        · rw [if_neg hdvd, add_zero]
          congr 2; ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, h1, h2⟩; exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ j + 1 := fun h => hdvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩

/-! ### Section 2: 2-adic factorization, `sigma`, `sigmaOdd`, `a038712` -/

private lemma odd_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : Odd m) : Odd d := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2d : 2 ∣ d := by omega
  have h2m : 2 ∣ m := dvd_trans h2d hd
  rcases h2m with ⟨t, ht⟩
  rcases hm with ⟨s, hs⟩
  omega

private lemma two_adic_decomp {n : ℕ} (hn : 1 ≤ n) :
    n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) ∧
      Odd (n / 2 ^ n.factorization 2) ∧
      n / 2 ^ n.factorization 2 ≠ 0 := by
  set e := n.factorization 2
  set m := n / 2 ^ e
  have hn0 : n ≠ 0 := by omega
  have hdvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ e * m = n := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by
    intro hm
    have h0 : 2 ^ e * m = 0 := by rw [hm, mul_zero]
    omega
  refine ⟨hmul.symm, ?_, hm0⟩
  rw [Nat.odd_iff]
  by_contra hne
  have h2m : 2 ∣ m := by omega
  have hpow : 2 ^ (e + 1) ∣ n := by
    rcases h2m with ⟨t, ht⟩
    exact ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
  have hle : e + 1 ≤ e :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp hpow
  omega

private lemma geom_sum_two (e : ℕ) :
    (Finset.range (e + 1)).sum (fun j => 2 ^ j) = 2 ^ (e + 1) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (e + 2) = 2 ^ (e + 1) + 2 ^ (e + 1) := by ring
      omega

private lemma divisors_bijection_two_adic {n : ℕ} (hn : 1 ≤ n) :
    Nat.divisors n =
      (Finset.range (n.factorization 2 + 1) ×ˢ Nat.divisors (n / 2 ^ n.factorization 2)).image
        (fun p => 2 ^ p.1 * p.2) := by
  obtain ⟨hnm, hm_odd, hm0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set m := n / 2 ^ e
  have hn0 : n ≠ 0 := by omega
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
    set j := d.factorization 2
    set u := d / 2 ^ j
    have hdu : 2 ^ j * u = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)
    have hj_le : j ≤ e := by
      have : 2 ^ j ∣ n := dvd_trans (Nat.ordProj_dvd d 2) hd
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp this
    have hu_odd : Odd u := (two_adic_decomp (by omega : 1 ≤ d)).2.1
    have hcop : Nat.Coprime u (2 ^ e) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rintro ⟨t, ht⟩; rcases hu_odd with ⟨r, hr⟩; omega)).symm
    have hu_dvd_n : u ∣ 2 ^ e * m := by
      rw [← hnm]; exact dvd_trans ⟨2 ^ j, by rw [mul_comm, hdu]⟩ hd
    have hu_dvd_m : u ∣ m := hcop.dvd_of_dvd_mul_left hu_dvd_n
    exact ⟨j, u, ⟨by omega, hu_dvd_m, hm0⟩, hdu⟩
  · rintro ⟨j, u, ⟨hj, hu_dvd, _⟩, rfl⟩
    refine ⟨?_, hn0⟩
    rw [hnm]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hu_dvd

private lemma two_adic_inj {e m : ℕ} (hm_odd : Odd m) :
    Set.InjOn (fun p : ℕ × ℕ => 2 ^ p.1 * p.2)
      ((Finset.range (e + 1) ×ˢ Nat.divisors m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p1 hp1 p2 hp2 heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp1 hp2
  have hu1_odd : Odd p1.2 := odd_of_dvd_odd hp1.2.1 hm_odd
  have hu2_odd : Odd p2.2 := odd_of_dvd_odd hp2.2.1 hm_odd
  have h1 : p1.1 = p2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : 2 ∣ p1.2 := by
        have hpow : 2 ^ p2.1 = 2 ^ p1.1 * 2 ^ (p2.1 - p1.1) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [hpow, mul_assoc] at heq
        have hc : p1.2 = 2 ^ (p2.1 - p1.1) * p2.2 :=
          Nat.eq_of_mul_eq_mul_left (by positivity) heq
        exact dvd_trans (dvd_pow_self 2 (by omega)) ⟨p2.2, hc⟩
      rcases h2 with ⟨r, hr⟩; rcases hu1_odd with ⟨s, hs⟩; omega
    · have h2 : 2 ∣ p2.2 := by
        have hpow : 2 ^ p1.1 = 2 ^ p2.1 * 2 ^ (p1.1 - p2.1) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        rw [hpow, mul_assoc] at heq
        have hc : 2 ^ (p1.1 - p2.1) * p1.2 = p2.2 :=
          Nat.eq_of_mul_eq_mul_left (by positivity) heq
        exact dvd_trans (dvd_pow_self 2 (by omega)) ⟨p1.2, hc.symm⟩
      rcases h2 with ⟨r, hr⟩; rcases hu2_odd with ⟨s, hs⟩; omega
  have h2 : p1.2 = p2.2 := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
  exact Prod.ext h1 h2

private lemma odd_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    (Nat.divisors n).filter (fun d => d % 2 = 1) = Nat.divisors (n / 2 ^ n.factorization 2) := by
  obtain ⟨hnm, hm_odd, hm0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set m := n / 2 ^ e
  have hn0 : n ≠ 0 := by omega
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    have hcop : Nat.Coprime d (2 ^ e) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rintro ⟨t, ht⟩; omega)).symm
    exact ⟨hcop.dvd_of_dvd_mul_left (hnm ▸ hd), hm0⟩
  · rintro ⟨hd, _⟩
    have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (odd_of_dvd_odd hd hm_odd)
    exact ⟨⟨dvd_trans hd ⟨2 ^ e, by rw [mul_comm, ← hnm]⟩, hn0⟩, hd_odd⟩

private lemma sigma_eq_a038712_mul_sigmaOdd {n : ℕ} (hn : 1 ≤ n) :
    sigma n = a038712 n * sigmaOdd n ∧ 0 < sigmaOdd n := by
  obtain ⟨hnm, hm_odd, hm0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set m := n / 2 ^ e
  have hsig_odd : sigmaOdd n = (Nat.divisors m).sum id := by
    unfold sigmaOdd; rw [odd_divisors_eq hn]
  have hpos : 0 < sigmaOdd n := by
    rw [hsig_odd]
    have h1 : 1 ∈ Nat.divisors m := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
    have hle : 1 ≤ (Nat.divisors m).sum id :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  refine ⟨?_, hpos⟩
  unfold sigma
  rw [divisors_bijection_two_adic hn, Finset.sum_image (two_adic_inj (e := e) hm_odd)]
  simp only [id_eq]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, geom_sum_two e]
  change (2 ^ (e + 1) - 1) * (Nat.divisors m).sum id = a038712 n * sigmaOdd n
  rw [← hsig_odd]
  rfl

/-! ### Section 3: Total SRS area equals `sigma(n)` via Höft's odd-divisor pairing -/

private lemma dyckStaircase_gt_rowLen {n j : ℕ} (hj : rowLen n < j) :
    dyckStaircase n j = 0 := by
  unfold dyckStaircase
  have hlt : n < j * (j + 1) / 2 := by
    by_contra hge
    have := tri_le_iff_le_rowLen.mp (not_lt.mp hge)
    omega
  rw [if_pos (Or.inr hlt)]

private lemma sum_legs_mul_width_eq {n : ℕ} :
    (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegHalf n j : ℤ) * srsWidthHalf n j) =
      (Finset.Icc 1 (rowLen n)).sum (fun j => (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (dyckStaircase n j : ℤ)) := by
  set r := rowLen n
  have hleg : ∀ j ∈ Finset.Icc 1 r,
      (dyckLegHalf n j : ℤ) = (dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    unfold dyckLegHalf
    have hle : dyckStaircase n (j + 1) ≤ dyckStaircase n j := by
      by_cases hjr : j = r
      · rw [hjr, dyckStaircase_gt_rowLen (by omega)]; exact Nat.zero_le _
      · unfold dyckStaircase
        have htri1 : j * (j + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr hj.2
        have htri2 : (j + 1) * (j + 1 + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr (by omega)
        rw [if_neg (by omega), if_neg (by omega)]
        have hts1 := tri_sub_add j hj.1
        have hts2 := tri_sub_add (j + 1) (by omega)
        have hdiv2 : (j + 1) * ((n - (j + 1) * j / 2) / (j + 1)) ≤ n - (j + 1) * j / 2 :=
          Nat.mul_div_le _ _
        have hsimp : j + 1 - 1 = j := by omega
        rw [hsimp]
        have he1 : 2 ∣ j * (j - 1) := by
          cases j with | zero => omega | succ t => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self t).two_dvd
        have he2 : 2 ∣ (j + 1) * j := by
          simpa [Nat.mul_comm] using (Nat.even_mul_succ_self j).two_dvd
        have hdiff : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
          have : (j + 1) * j = j * (j + 1) := mul_comm _ _
          omega
        rw [Nat.le_div_iff_mul_le (by omega : 0 < j)]
        have hstep1 : (n - (j + 1) * j / 2) / (j + 1) * j ≤
            (n - (j + 1) * j / 2) / (j + 1) * (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ j)
        have hstep2 : (n - (j + 1) * j / 2) / (j + 1) * (j + 1) ≤ n - (j + 1) * j / 2 :=
          Nat.div_mul_le_self _ _
        omega
    exact Int.ofNat_sub hle
  have hsum : ∀ m : ℕ,
      (Finset.Icc 1 m).sum (fun j => ((dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) * srsWidthHalf n j) =
      (Finset.Icc 1 m).sum (fun j => (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (dyckStaircase n j : ℤ)) -
        (dyckStaircase n (m + 1) : ℤ) * srsWidthHalf n m := by
    intro m
    induction m with
    | zero => simp [srsWidthHalf_zero]
    | succ m ih =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, srsWidthHalf_succ]
        simp only [Nat.add_sub_cancel]
        ring
  rw [Finset.sum_congr rfl (fun j hj => by rw [hleg j hj]), hsum r,
    dyckStaircase_gt_rowLen (by omega : r < r + 1)]
  simp

private lemma two_mul_dyckStaircase_sub_one_odd {n d : ℕ} (_hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hd_le : d ≤ rowLen n) (hodd : Odd d) (hdvd : d ∣ n) :
    2 * (dyckStaircase n d : ℤ) - 1 = 2 * ((n / d : ℕ) : ℤ) - (d : ℤ) := by
  unfold dyckStaircase
  have htri : d * (d + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr hd_le
  rw [if_neg (by omega)]
  rcases hdvd with ⟨q, hq⟩
  rcases hodd with ⟨t, rfl⟩
  have hdiv_tri : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
    have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
      simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hdiv_tri]
  have hts := tri_sub_add (2 * t + 1) hd1
  have htq : t ≤ q := by nlinarith
  have hsub : n - (2 * t + 1) * t = (2 * t + 1) * (q - t) := by
    rw [hq, Nat.mul_sub]
  rw [hsub, Nat.mul_div_cancel_left (q - t) (by omega), hq,
    Nat.mul_div_cancel_left q (by omega)]
  omega

private lemma two_mul_dyckStaircase_sub_one_even {n m : ℕ} (_hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (h2m_le : 2 * m ≤ rowLen n) (hm_dvd : m ∣ n) (h2m_ndvd : ¬((2 * m) ∣ n)) :
    2 * (dyckStaircase n (2 * m) : ℤ) - 1 = ((n / m : ℕ) : ℤ) - (2 * m : ℤ) := by
  unfold dyckStaircase
  have htri : (2 * m) * (2 * m + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr h2m_le
  rw [if_neg (by omega)]
  rcases hm_dvd with ⟨q, hq⟩
  have hodd_q : Odd q := by
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ho
    · exfalso; exact h2m_ndvd ⟨r, by rw [hq, hr]; ring⟩
    · exact ho
  rcases hodd_q with ⟨r, rfl⟩
  have hdiv_tri : (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    have : (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    omega
  rw [hdiv_tri]
  have hmr : m ≤ r + 1 := by
    have : (2 * m) * (2 * m + 1) ≤ 2 * (m * (2 * r + 1)) := by
      have he : 2 ∣ (2 * m) * (2 * m + 1) := ⟨m * (2 * m + 1), by ring⟩
      rcases he with ⟨t, ht⟩; omega
    nlinarith
  have hsub : n - m * (2 * m - 1) = (2 * m) * (r + 1 - m) := by
    have h1 : m * (2 * r + 1) - m * (2 * m - 1) = m * (2 * (r + 1 - m)) := by
      rw [← Nat.mul_sub]; congr 1; omega
    rw [hq, h1]; ring
  rw [hsub, Nat.mul_div_cancel_left (r + 1 - m) (by omega), hq,
    Nat.mul_div_cancel_left (2 * r + 1) (by omega)]
  omega

private lemma total_srs_area_eq_sigma {n : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegHalf n j : ℤ) * srsWidthHalf n j) -
      srsWidthHalf n (rowLen n) = (sigma n : ℤ) := by
  set r := rowLen n
  rw [sum_legs_mul_width_eq]
  unfold srsWidthHalf
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ j ∈ Finset.Icc 1 r,
      2 * ((-1 : ℤ) ^ (j - 1) * dyckDelta n j * (dyckStaircase n j : ℤ)) -
        (-1 : ℤ) ^ (j - 1) * dyckDelta n j =
      (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (2 * (dyckStaircase n j : ℤ) - 1) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hrew]
  -- Split the sum over j ∈ [1, r] into odd j and even j
  obtain ⟨hnu, hu_odd, hu0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set u := n / 2 ^ e
  have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
  have hsplit : (Finset.Icc 1 r).sum (fun j => (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (2 * (dyckStaircase n j : ℤ) - 1)) =
      ((Nat.divisors u).filter fun d => d ≤ r).sum (fun d => (2 : ℤ) ^ (e + 1) * ((u / d : ℕ) : ℤ) - (d : ℤ)) +
      ((Nat.divisors u).filter fun d => 2 ^ (e + 1) * (u / d) ≤ r).sum (fun d => (2 : ℤ) ^ (e + 1) * ((u / d : ℕ) : ℤ) - (d : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 r) (fun j => j % 2 = 1)]
    congr 1
    · symm
      refine Finset.sum_bij_ne_zero (fun d _ _ => d) ?_ ?_ ?_ ?_
      · intro d hd _
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hu_pos
        have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (odd_of_dvd_odd hd.1.1 hu_odd)
        exact ⟨⟨hd_pos, hd.2⟩, hd_odd⟩
      · intro d1 _ _ d2 _ _ h; exact h
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        have hodd_j : Odd j := Nat.odd_iff.mpr hj.2
        have hne' := hne
        rw [dyckDelta_odd_iff hn hj.1.1 hj.1.2 hodd_j] at hne'
        have hdvd_n : j ∣ n := by
          by_contra hnot; rw [if_neg hnot] at hne'; simp at hne'
        have hdvd_u : j ∣ u := by
          have hcop : Nat.Coprime j (2 ^ e) := by
            apply Nat.Coprime.pow_right
            exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
              rintro ⟨t, ht⟩; omega)).symm
          exact hcop.dvd_of_dvd_mul_left (hnu ▸ hdvd_n)
        have hj_mem : j ∈ (Nat.divisors u).filter (fun d => d ≤ r) := by
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hdvd_u, hu0⟩, hj.1.2⟩
        have hval : (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (2 * (dyckStaircase n j : ℤ) - 1) =
            (2 : ℤ) ^ (e + 1) * ((u / j : ℕ) : ℤ) - (j : ℤ) := by
          rw [dyckDelta_odd_iff hn hj.1.1 hj.1.2 hodd_j, if_pos hdvd_n,
            two_mul_dyckStaircase_sub_one_odd hn hj.1.1 hj.1.2 hodd_j hdvd_n]
          have hsign : (-1 : ℤ) ^ (j - 1) = 1 := by
            rcases hodd_j with ⟨t, rfl⟩; exact Even.neg_one_pow ⟨t, by omega⟩
          rw [hsign, one_mul, one_mul]
          have hdiv_eq : n / j = 2 ^ e * (u / j) := by
            rcases hdvd_u with ⟨q, hq⟩
            have hnu' : n = 2 ^ e * u := hnu
            rw [hnu', hq, ← mul_assoc, mul_comm (2 ^ e) j, mul_assoc,
              Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          rw [hdiv_eq]; push_cast; ring
        refine ⟨j, hj_mem, ?_, rfl⟩
        rw [← hval]; exact hne
      · intro d hd _
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hu_pos
        have hodd_d : Odd d := odd_of_dvd_odd hd.1.1 hu_odd
        have hdvd_n : d ∣ n := dvd_trans hd.1.1 ⟨2 ^ e, by rw [mul_comm, ← hnu]⟩
        rw [dyckDelta_odd_iff hn hd_pos hd.2 hodd_d, if_pos hdvd_n,
          two_mul_dyckStaircase_sub_one_odd hn hd_pos hd.2 hodd_d hdvd_n]
        have hsign : (-1 : ℤ) ^ (d - 1) = 1 := by
          rcases hodd_d with ⟨t, rfl⟩; exact Even.neg_one_pow ⟨t, by omega⟩
        rw [hsign, one_mul, one_mul]
        have hdiv_eq : n / d = 2 ^ e * (u / d) := by
          rcases hd.1.1 with ⟨q, hq⟩
          have hnu' : n = 2 ^ e * u := hnu
          rw [hnu', hq, ← mul_assoc, mul_comm (2 ^ e) d, mul_assoc,
            Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv_eq]; push_cast; ring
    · symm
      refine Finset.sum_bij_ne_zero (fun d _ _ => 2 ^ (e + 1) * (u / d)) ?_ ?_ ?_ ?_
      · intro d hd _
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        have hud_pos : 1 ≤ u / d := by
          rcases hd.1.1 with ⟨q, hq⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hu_pos
          rw [hq, Nat.mul_div_cancel_left q (by omega)]
          rcases q with _ | q; · simp at hq; omega
          · omega
        have h2pos : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
        have hev : (2 ^ (e + 1) * (u / d)) % 2 = 0 := by
          have : 2 ^ (e + 1) * (u / d) = 2 * (2 ^ e * (u / d)) := by rw [pow_succ]; ring
          omega
        exact ⟨⟨Nat.mul_pos h2pos hud_pos, hd.2⟩, by omega⟩
      · intro d1 hd1 _ d2 hd2 _ heq
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
        have hq : u / d1 = u / d2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
        have h1 : d1 * (u / d1) = u := Nat.mul_div_cancel' hd1.1.1
        have h2 : d2 * (u / d2) = u := Nat.mul_div_cancel' hd2.1.1
        have hud_pos : 0 < u / d2 := by
          rcases hd2.1.1 with ⟨q, hq2⟩
          have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2.1.1 hu_pos
          rw [hq2, Nat.mul_div_cancel_left q hd2_pos]
          rcases q with _ | q; · simp at hq2; omega
          · omega
        rw [hq] at h1
        exact Nat.eq_of_mul_eq_mul_right hud_pos (h1.trans h2.symm)
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        set m := j / 2
        have h2m : j = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        have hne' := hne
        rw [h2m, dyckDelta_even_iff hn hm1 (by omega)] at hne'
        have hm_cond : m ∣ n ∧ ¬((2 * m) ∣ n) := by
          by_contra hnot; rw [if_neg hnot] at hne'; simp at hne'
        have hm_fac : m.factorization 2 = e := by
          have hn0 : n ≠ 0 := by omega
          have hle : m.factorization 2 ≤ e :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp
              (dvd_trans (Nat.ordProj_dvd m 2) hm_cond.1)
          by_contra hlt
          apply hm_cond.2
          obtain ⟨hm_eq, hm_odd, _⟩ := two_adic_decomp hm1
          set w := m / 2 ^ m.factorization 2
          have hcop : Nat.Coprime w (2 ^ e) := by
            apply Nat.Coprime.pow_right
            exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
              rintro ⟨t, ht⟩; rcases hm_odd with ⟨s, hs⟩; omega)).symm
          have hw_dvd_u : w ∣ u := hcop.dvd_of_dvd_mul_left
            (hnu ▸ dvd_trans ⟨2 ^ m.factorization 2, by rw [mul_comm, ← hm_eq]⟩ hm_cond.1)
          rw [hm_eq, hnu]
          have : 2 * (2 ^ m.factorization 2 * w) = 2 ^ (m.factorization 2 + 1) * w := by
            rw [pow_succ]; ring
          rw [this]
          exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hw_dvd_u
        obtain ⟨hm_eq, _, _⟩ := two_adic_decomp hm1
        set d' := m / 2 ^ e
        have hm_eq' : m = 2 ^ e * d' := by simpa [d', hm_fac] using hm_eq
        have hd'_dvd_u : d' ∣ u := by
          have hnu' : n = 2 ^ e * u := hnu
          rw [hm_eq', hnu'] at hm_cond
          exact (mul_dvd_mul_iff_left (by positivity : 2 ^ e ≠ 0)).mp hm_cond.1
        set d := u / d'
        have hd_dvd_u : d ∣ u := Nat.div_dvd_of_dvd hd'_dvd_u
        have hud : u / d = d' := Nat.div_div_self hd'_dvd_u hu0
        have hj_eq : 2 ^ (e + 1) * (u / d) = j := by
          rw [hud, h2m, hm_eq', pow_succ]; ring
        have hd_mem : d ∈ (Nat.divisors u).filter (fun d => 2 ^ (e + 1) * (u / d) ≤ r) := by
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hd_dvd_u, hu0⟩, hj_eq.symm ▸ hj.1.2⟩
        refine ⟨d, hd_mem, ?_, hj_eq⟩
        have hval : (-1 : ℤ) ^ (j - 1) * dyckDelta n j * (2 * (dyckStaircase n j : ℤ) - 1) =
            (2 : ℤ) ^ (e + 1) * ((u / d : ℕ) : ℤ) - (d : ℤ) := by
          rw [h2m, dyckDelta_even_iff hn hm1 (by omega), if_pos hm_cond,
            two_mul_dyckStaircase_sub_one_even hn hm1 (by omega) hm_cond.1 hm_cond.2]
          have hsign : (-1 : ℤ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
          rw [hsign, mul_one]
          have hnm_div : n / m = d := by
            have hnu' : n = 2 ^ e * u := hnu
            rw [hnu', hm_eq', Nat.mul_div_mul_left _ _ (by positivity)]
          rw [hnm_div, hud, hm_eq']
          push_cast; ring
        rw [← hval]
        exact hne
      · intro d hd _
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        set d' := u / d
        have hd'_dvd_u : d' ∣ u := Nat.div_dvd_of_dvd hd.1.1
        have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'_dvd_u hu_pos
        set m := 2 ^ e * d'
        have h2m_eq : 2 ^ (e + 1) * d' = 2 * m := by rw [pow_succ]; ring
        have hm1 : 1 ≤ m := Nat.mul_pos Nat.one_le_two_pow hd'_pos
        have hm_dvd : m ∣ n := by
          have hnu' : n = 2 ^ e * u := hnu
          rw [hnu']; exact mul_dvd_mul_left (2 ^ e) hd'_dvd_u
        have h2m_ndvd : ¬((2 * m) ∣ n) := by
          have hnu' : n = 2 ^ e * u := hnu
          rw [hnu']
          intro h
          have h1 : 2 ^ e * (2 * d') ∣ 2 ^ e * u := by
            have : 2 * m = 2 ^ e * (2 * d') := by ring
            rwa [← this]
          have h2 : 2 * d' ∣ u := (mul_dvd_mul_iff_left (by positivity : 2 ^ e ≠ 0)).mp h1
          have h2u : 2 ∣ u := dvd_trans (dvd_mul_right 2 d') h2
          rcases h2u with ⟨t, ht⟩
          have hu_odd' : Odd u := hu_odd
          rcases hu_odd' with ⟨s, hs⟩
          omega
        rw [h2m_eq, dyckDelta_even_iff hn hm1 (h2m_eq ▸ hd.2), if_pos ⟨hm_dvd, h2m_ndvd⟩,
          two_mul_dyckStaircase_sub_one_even hn hm1 (h2m_eq ▸ hd.2) hm_dvd h2m_ndvd]
        have hsign : (-1 : ℤ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
        rw [hsign, mul_one]
        have hnm_div : n / m = d := by
          have hnu' : n = 2 ^ e * u := hnu
          rw [hnu', Nat.mul_div_mul_left _ _ (by positivity)]
          exact Nat.div_div_self hd.1.1 hu0
        rw [hnm_div]
        have hm_cast : (m : ℤ) = (2 : ℤ) ^ e * (d' : ℤ) := by rfl
        rw [hm_cast]; ring
  rw [hsplit]
  have hpart : (Nat.divisors u).filter (fun d => 2 ^ (e + 1) * (u / d) ≤ r) =
      (Nat.divisors u).filter (fun d => ¬(d ≤ r)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      refine ⟨⟨hd, hu0⟩, ?_⟩
      intro hdr
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hd
      have h2n : 2 * n = d * (2 ^ (e + 1) * (u / d)) := by
        have hnu' : n = 2 ^ e * u := hnu
        calc 2 * n = 2 * (2 ^ e * u) := by rw [hnu']
          _ = 2 ^ (e + 1) * (d * (u / d)) := by rw [hmul, pow_succ]; ring
          _ = d * (2 ^ (e + 1) * (u / d)) := by ring
      have hprod_le : d * (2 ^ (e + 1) * (u / d)) ≤ r * r := Nat.mul_le_mul hdr hle
      have hr_le : r * (r + 1) ≤ 2 * n := rowLen_bounds.1
      nlinarith
    · rintro ⟨⟨hd, _⟩, hgt⟩
      refine ⟨⟨hd, hu0⟩, ?_⟩
      have hd_gt : r + 1 ≤ d := by omega
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hd
      have h2n : 2 * n = d * (2 ^ (e + 1) * (u / d)) := by
        have hnu' : n = 2 ^ e * u := hnu
        calc 2 * n = 2 * (2 ^ e * u) := by rw [hnu']
          _ = 2 ^ (e + 1) * (d * (u / d)) := by rw [hmul, pow_succ]; ring
          _ = d * (2 ^ (e + 1) * (u / d)) := by ring
      have hr_lt : 2 * n < (r + 1) * (r + 2) := rowLen_bounds.2
      by_contra hgt2
      have h2_ge : r + 1 ≤ 2 ^ (e + 1) * (u / d) := by omega
      have hne : d ≠ 2 ^ (e + 1) * (u / d) := by
        have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (odd_of_dvd_odd hd hu_odd)
        have hev : (2 ^ (e + 1) * (u / d)) % 2 = 0 := by
          have : 2 ^ (e + 1) * (u / d) = 2 * (2 ^ e * (u / d)) := by rw [pow_succ]; ring
          omega
        omega
      rcases lt_or_gt_of_ne hne with h | h
      · have hprod : (r + 1) * (r + 2) ≤ d * (2 ^ (e + 1) * (u / d)) :=
          Nat.mul_le_mul hd_gt (by omega)
        omega
      · have hprod : (r + 2) * (r + 1) ≤ d * (2 ^ (e + 1) * (u / d)) :=
          Nat.mul_le_mul (by omega) h2_ge
        nlinarith
  rw [hpart, Finset.sum_filter_add_sum_filter_not]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiv_sum : (Nat.divisors u).sum (fun d => ((u / d : ℕ) : ℤ)) =
      (Nat.divisors u).sum (fun d => (d : ℤ)) := by
    refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Nat.mem_divisors] at hd ⊢; exact ⟨Nat.div_dvd_of_dvd hd.1, hu0⟩
    · intro d1 hd1 d2 hd2 heq
      rw [Nat.mem_divisors] at hd1 hd2
      have h1 := Nat.div_div_self hd1.1 hu0
      have h2 := Nat.div_div_self hd2.1 hu0
      rw [← h1, heq, h2]
    · intro d hd
      rw [Nat.mem_divisors] at hd
      exact ⟨u / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hu0⟩, Nat.div_div_self hd.1 hu0⟩
    · intro d _; rfl
  rw [hdiv_sum]
  obtain ⟨hsig_eq, _⟩ := sigma_eq_a038712_mul_sigmaOdd hn
  have hsig_odd : sigmaOdd n = (Nat.divisors u).sum id := by
    unfold sigmaOdd; rw [odd_divisors_eq hn]
  have hsum_cast : (Nat.divisors u).sum (fun d => (d : ℤ)) = (sigmaOdd n : ℤ) := by
    rw [hsig_odd]; simp [Nat.cast_sum]
  rw [hsum_cast, hsig_eq]
  unfold a038712
  have h1 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
  change (2 : ℤ) ^ (e + 1) * (sigmaOdd n : ℤ) - (sigmaOdd n : ℤ) =
    (((2 ^ (e + 1) - 1) * sigmaOdd n : ℕ) : ℤ)
  rw [Nat.cast_mul, Int.ofNat_sub h1, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-! ### Section 4: Characterization, uniqueness, symmetry, and 2-adic closure of `twoDenseBlocks` -/

private lemma mem_sortedDivisors {n d : ℕ} (hn : 1 ≤ n) :
    d ∈ sortedDivisors n ↔ d ∈ Nat.divisors n := by
  unfold sortedDivisors
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd_pos, hd⟩; exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    exact ⟨by omega, hd_pos, hd⟩

private lemma sortedDivisors_pairwise_lt (n : ℕ) :
    (sortedDivisors n).Pairwise (· < ·) := by
  unfold sortedDivisors
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma sortedDivisors_nodup (n : ℕ) : (sortedDivisors n).Nodup :=
  (sortedDivisors_pairwise_lt n).imp (fun h => ne_of_lt h)

private lemma sortedDivisors_pos {n d : ℕ} (hd : d ∈ sortedDivisors n) : 0 < d := by
  unfold sortedDivisors at hd
  simp only [List.mem_filter, decide_eq_true_eq] at hd
  exact hd.2.1

private lemma sortedDivisors_reverse_div {n : ℕ} (hn : 1 ≤ n) :
    (sortedDivisors n).reverse.map (fun d => n / d) = sortedDivisors n := by
  have hperm : ((sortedDivisors n).reverse.map (fun d => n / d)).Perm (sortedDivisors n) := by
    have hnd1 : ((sortedDivisors n).reverse.map (fun d => n / d)).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_reverse.mpr (sortedDivisors_nodup n))]
      intro x hx y hy heq
      rw [List.mem_reverse, mem_sortedDivisors hn, Nat.mem_divisors] at hx hy
      have hx_eq := Nat.div_div_self hx.1 hx.2
      have hy_eq := Nat.div_div_self hy.1 hy.2
      rw [← hx_eq, heq, hy_eq]
    have hnd2 : (sortedDivisors n).Nodup := sortedDivisors_nodup n
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro d
    simp only [List.mem_map, List.mem_reverse, mem_sortedDivisors hn, Nat.mem_divisors]
    constructor
    · rintro ⟨x, ⟨hx, hn0⟩, rfl⟩
      exact ⟨Nat.div_dvd_of_dvd hx, hn0⟩
    · rintro ⟨hd, hn0⟩
      exact ⟨n / d, ⟨Nat.div_dvd_of_dvd hd, hn0⟩, Nat.div_div_self hd hn0⟩
  have hpw1 : ((sortedDivisors n).reverse.map (fun d => n / d)).Pairwise (· ≤ ·) := by
    have hpw : (sortedDivisors n).Pairwise (· < ·) := sortedDivisors_pairwise_lt n
    have hrev : (sortedDivisors n).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr hpw
    rw [List.pairwise_map]
    refine hrev.imp_of_mem ?_
    intro x y hx hy hgt
    rw [List.mem_reverse, mem_sortedDivisors hn, Nat.mem_divisors] at hx hy
    have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hy.1 (by omega)
    exact Nat.div_le_div_left (le_of_lt hgt) hy_pos
  have hpw2 : (sortedDivisors n).Pairwise (· ≤ ·) :=
    (sortedDivisors_pairwise_lt n).imp le_of_lt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2

private lemma list_sum_sortedDivisors {n : ℕ} (hn : 1 ≤ n) :
    (sortedDivisors n).sum = sigma n := by
  unfold sigma
  have hto : (sortedDivisors n).toFinset = Nat.divisors n := by
    ext d; simp [mem_sortedDivisors hn]
  rw [← hto, List.sum_toFinset _ (sortedDivisors_nodup n)]
  simp

private def IsTwoDenseBlocks (L : List ℕ) (B : List (List ℕ)) : Prop :=
  B.flatten = L ∧
  (∀ b ∈ B, b ≠ [] ∧ b.IsChain (fun x y => y ≤ 2 * x)) ∧
  B.IsChain (fun b1 b2 => ∃ h1 : b1 ≠ [], ∃ h2 : b2 ≠ [], 2 * b1.getLast h1 < b2.head h2)

private lemma splitTwoDenseAux_spec (cur : List ℕ) (last : ℕ) (xs : List ℕ)
    (hcur_ne : cur ≠ [])
    (hcur_head : cur.head hcur_ne = last)
    (hcur_chain : cur.reverse.IsChain (fun x y => y ≤ 2 * x)) :
    IsTwoDenseBlocks (cur.reverse ++ xs) (splitTwoDenseAux cur last xs) := by
  induction xs generalizing cur last with
  | nil =>
      simp only [List.append_nil, splitTwoDenseAux, IsTwoDenseBlocks, List.flatten_cons,
        List.flatten_nil, List.mem_singleton, forall_eq, List.isChain_singleton, and_true, true_and]
      exact ⟨List.reverse_ne_nil_iff.mpr hcur_ne, hcur_chain⟩
  | cons x xs ih =>
      unfold splitTwoDenseAux
      by_cases hle : x ≤ 2 * last
      · rw [if_pos hle]
        have hrev_eq : (x :: cur).reverse ++ xs = cur.reverse ++ (x :: xs) := by simp
        rw [← hrev_eq]
        have hchain' : (x :: cur).reverse.IsChain (fun a b => b ≤ 2 * a) := by
          rw [List.reverse_cons]
          have hlast : cur.reverse.getLast (List.reverse_ne_nil_iff.mpr hcur_ne) = last := by
            rw [List.getLast_reverse]; exact hcur_head
          exact List.IsChain.append hcur_chain (List.isChain_singleton x) (fun a ha b hb => by
            simp only [List.getLast?_eq_some_getLast (List.reverse_ne_nil_iff.mpr hcur_ne),
              Option.mem_def, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; rw [hlast]; exact hle)
        exact ih (x :: cur) x (List.cons_ne_nil x cur) rfl hchain'
      · rw [if_neg hle]
        have hih := ih [x] x (List.cons_ne_nil x []) rfl (List.isChain_singleton x)
        rcases hih with ⟨hflat, hmem, hchain_tail⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.flatten_cons, hflat]; simp
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨List.reverse_ne_nil_iff.mpr hcur_ne, hcur_chain⟩
          · exact hmem b hb'
        · -- Show head of splitTwoDenseAux [x] x xs starts with x
          have hne_tail : splitTwoDenseAux [x] x xs ≠ [] := by
            intro he; rw [he] at hflat; simp at hflat
          cases htail : splitTwoDenseAux [x] x xs with
          | nil => exact absurd htail hne_tail
          | cons b2 rest =>
              rw [htail] at hflat hmem hchain_tail
              have hb2_ne : b2 ≠ [] := (hmem b2 (List.mem_cons_self ..)).1
              have hb2_head : b2.head hb2_ne = x := by
                cases b2 with
                | nil => exact absurd rfl hb2_ne
                | cons y ys =>
                    simp only [List.flatten_cons, List.cons_append, List.reverse_singleton] at hflat
                    exact (List.cons.inj hflat).1
              rw [List.isChain_cons_cons]
              refine ⟨⟨List.reverse_ne_nil_iff.mpr hcur_ne, hb2_ne, ?_⟩, hchain_tail⟩
              rw [List.getLast_reverse, hcur_head, hb2_head]
              omega

private lemma splitTwoDense_spec (L : List ℕ) :
    IsTwoDenseBlocks L (splitTwoDense L) := by
  cases L with
  | nil =>
      simp [splitTwoDense, IsTwoDenseBlocks]
  | cons x xs =>
      simpa [splitTwoDense] using
        splitTwoDenseAux_spec [x] x xs (List.cons_ne_nil x []) rfl (List.isChain_singleton x)

private lemma isTwoDenseBlocks_unique {L : List ℕ} {B1 B2 : List (List ℕ)}
    (h1 : IsTwoDenseBlocks L B1) (h2 : IsTwoDenseBlocks L B2) : B1 = B2 := by
  induction B1 generalizing L B2 with
  | nil =>
      rcases h1 with ⟨hf1, _, _⟩
      rcases h2 with ⟨hf2, hm2, _⟩
      cases B2 with
      | nil => rfl
      | cons b rest =>
          have hne := (hm2 b (List.mem_cons_self ..)).1
          rw [← hf1] at hf2
          simp only [List.flatten_nil, List.flatten_cons, List.append_eq_nil_iff] at hf2
          exact absurd hf2.1 hne
  | cons b1 r1 ih =>
      cases B2 with
      | nil =>
          rcases h1 with ⟨hf1, hm1, _⟩
          rcases h2 with ⟨hf2, _, _⟩
          have hne := (hm1 b1 (List.mem_cons_self ..)).1
          rw [← hf2] at hf1
          simp only [List.flatten_nil, List.flatten_cons, List.append_eq_nil_iff] at hf1
          exact absurd hf1.1 hne
      | cons b2 r2 =>
          rcases h1 with ⟨hf1, hm1, hc1⟩
          rcases h2 with ⟨hf2, hm2, hc2⟩
          have hb1_spec := hm1 b1 (List.mem_cons_self ..)
          have hb2_spec := hm2 b2 (List.mem_cons_self ..)
          have hcat : b1 ++ r1.flatten = b2 ++ r2.flatten := hf1.trans hf2.symm
          have hlen_eq : b1.length = b2.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · -- b1 is a strict prefix of b2, so r1 must be nonempty and its first element is in b2!
              have hpref : b2 = b1 ++ b2.drop b1.length := by
                have htake : b2.take b1.length = b1 := by
                  have := congrArg (List.take b1.length) hcat
                  rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at this
                  exact this.symm
                conv_lhs => rw [← List.take_append_drop b1.length b2, htake]
              have hdrop_ne : b2.drop b1.length ≠ [] := by
                intro he; have := congrArg List.length hpref
                rw [he, List.append_nil] at this; omega
              cases hd : b2.drop b1.length with
              | nil => exact absurd hd hdrop_ne
              | cons y ys =>
                  rw [hpref, hd, List.append_assoc] at hcat
                  have hr1_eq : r1.flatten = y :: (ys ++ r2.flatten) :=
                    List.append_cancel_left hcat
                  cases r1 with
                  | nil => simp at hr1_eq
                  | cons b1' r1' =>
                      rw [List.isChain_cons_cons] at hc1
                      rcases hc1.1 with ⟨h1ne, h1'ne, hgap⟩
                      have hy_eq : b1'.head h1'ne = y := by
                        cases b1' with
                        | nil => exact absurd rfl h1'ne
                        | cons z zs =>
                            simp only [List.flatten_cons, List.cons_append] at hr1_eq
                            exact (List.cons.inj hr1_eq).1
                      have hchain2 := hb2_spec.2
                      rw [hpref, hd] at hchain2
                      have hrel : y ≤ 2 * b1.getLast h1ne := by
                        have hsplit := List.isChain_append.mp hchain2
                        have := hsplit.2.2 (b1.getLast h1ne)
                          (by simp [List.getLast?_eq_some_getLast h1ne]) y
                          (by simp)
                        exact this
                      omega
            · -- symmetric case: b2 is a strict prefix of b1
              have hpref : b1 = b2 ++ b1.drop b2.length := by
                have htake : b1.take b2.length = b2 := by
                  have := congrArg (List.take b2.length) hcat
                  rw [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at this
                  exact this
                conv_lhs => rw [← List.take_append_drop b2.length b1, htake]
              have hdrop_ne : b1.drop b2.length ≠ [] := by
                intro he; have := congrArg List.length hpref
                rw [he, List.append_nil] at this; omega
              cases hd : b1.drop b2.length with
              | nil => exact absurd hd hdrop_ne
              | cons y ys =>
                  rw [hpref, hd, List.append_assoc] at hcat
                  have hr2_eq : r2.flatten = y :: (ys ++ r1.flatten) :=
                    (List.append_cancel_left hcat).symm
                  cases r2 with
                  | nil => simp at hr2_eq
                  | cons b2' r2' =>
                      rw [List.isChain_cons_cons] at hc2
                      rcases hc2.1 with ⟨h2ne, h2'ne, hgap⟩
                      have hy_eq : b2'.head h2'ne = y := by
                        cases b2' with
                        | nil => exact absurd rfl h2'ne
                        | cons z zs =>
                            simp only [List.flatten_cons, List.cons_append] at hr2_eq
                            exact (List.cons.inj hr2_eq).1
                      have hchain1 := hb1_spec.2
                      rw [hpref, hd] at hchain1
                      have hrel : y ≤ 2 * b2.getLast h2ne := by
                        have hsplit := List.isChain_append.mp hchain1
                        exact hsplit.2.2 (b2.getLast h2ne)
                          (by simp [List.getLast?_eq_some_getLast h2ne]) y (by simp)
                      omega
          have hb_eq : b1 = b2 := by
            have := congrArg (List.take b1.length) hcat
            rw [List.take_left, hlen_eq, List.take_left] at this
            exact this
          subst hb_eq
          have hr_flat : r1.flatten = r2.flatten := List.append_cancel_left hcat
          have hr_eq : r1 = r2 := ih
            ⟨rfl, fun b hb => hm1 b (List.mem_cons_of_mem _ hb), hc1.tail⟩
            ⟨hr_flat.symm, fun b hb => hm2 b (List.mem_cons_of_mem _ hb), hc2.tail⟩
          rw [hr_eq]

private lemma twoDenseBlocks_symm {n : ℕ} (hn : 1 ≤ n) :
    ((twoDenseBlocks n).reverse.map fun b => b.reverse.map (fun d => n / d)) =
      twoDenseBlocks n := by
  have hspec := splitTwoDense_spec (sortedDivisors n)
  change IsTwoDenseBlocks (sortedDivisors n) (twoDenseBlocks n) at hspec
  apply isTwoDenseBlocks_unique _ hspec
  rcases hspec with ⟨hflat, hmem, hchain⟩
  have hdiv_mem : ∀ b ∈ twoDenseBlocks n, ∀ d ∈ b, d ∣ n ∧ 0 < d := by
    intro b hb d hd
    have hds : d ∈ sortedDivisors n := by
      rw [← hflat, List.mem_flatten]; exact ⟨b, hb, hd⟩
    rw [mem_sortedDivisors hn, Nat.mem_divisors] at hds
    exact ⟨hds.1, Nat.pos_of_dvd_of_pos hds.1 (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- flatten
    have hfl : ∀ (B : List (List ℕ)),
        (B.reverse.map (fun b => b.reverse.map (fun d => n / d))).flatten =
          B.flatten.reverse.map (fun d => n / d) := by
      intro B
      induction B with
      | nil => simp
      | cons b rest ih =>
          rw [List.reverse_cons, List.map_append, List.flatten_append, ih]
          simp [List.reverse_append, List.map_append]
    rw [hfl, hflat, sortedDivisors_reverse_div hn]
  · -- each block nonempty and 2-dense
    intro b' hb'
    rw [List.mem_map] at hb'
    rcases hb' with ⟨b, hb_rev, rfl⟩
    rw [List.mem_reverse] at hb_rev
    rcases hmem b hb_rev with ⟨hb_ne, hb_chain⟩
    refine ⟨by simp [hb_ne], ?_⟩
    rw [List.isChain_map]
    have hrev_chain : b.reverse.IsChain (fun y x => y ≤ 2 * x) :=
      List.isChain_reverse.mpr hb_chain
    -- Actually prove pairwise relation for adjacent elements in b.reverse
    have haux : ∀ (l : List ℕ), (∀ d ∈ l, d ∣ n ∧ 0 < d) →
        l.IsChain (fun y x => y ≤ 2 * x) →
        l.IsChain (fun y x => n / x ≤ 2 * (n / y)) := by
      intro l hl hc
      induction l with
      | nil => exact List.isChain_nil
      | cons a rest ih =>
          cases rest with
          | nil => exact List.isChain_singleton a
          | cons c rest' =>
              rw [List.isChain_cons_cons] at hc ⊢
              refine ⟨?_, ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hc.2⟩
              have ha := hl a (List.mem_cons_self ..)
              have hc_d := hl c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hma : a * (n / a) = n := Nat.mul_div_cancel' ha.1
              have hmc : c * (n / c) = n := Nat.mul_div_cancel' hc_d.1
              -- need n / c ≤ 2 * (n / a), multiply by a * c > 0:
              -- a * (c * (n / c)) = a * n ≤ 2 * c * n = c * (2 * a * (n / a)) = a * c * (2 * (n / a))
              have hmul_le : a * c * (n / c) ≤ a * c * (2 * (n / a)) := by
                calc a * c * (n / c) = a * (c * (n / c)) := by ring
                  _ = a * n := by rw [hmc]
                  _ ≤ 2 * c * n := Nat.mul_le_mul_right n hc.1
                  _ = 2 * c * (a * (n / a)) := by rw [hma]
                  _ = a * c * (2 * (n / a)) := by ring
              exact Nat.le_of_mul_le_mul_left hmul_le (Nat.mul_pos ha.2 hc_d.2)
    exact haux b.reverse (fun d hd => hdiv_mem b hb_rev d (List.mem_reverse.mp hd)) hrev_chain
  · -- chain between consecutive blocks
    rw [List.isChain_map]
    have hrev_chain : (twoDenseBlocks n).reverse.IsChain
        (fun b2 b1 => ∃ h1 : b1 ≠ [], ∃ h2 : b2 ≠ [], 2 * b1.getLast h1 < b2.head h2) :=
      List.isChain_reverse.mpr hchain
    have haux : ∀ (B : List (List ℕ)),
        (∀ b ∈ B, ∀ d ∈ b, d ∣ n ∧ 0 < d) →
        B.IsChain (fun b2 b1 => ∃ h1 : b1 ≠ [], ∃ h2 : b2 ≠ [], 2 * b1.getLast h1 < b2.head h2) →
        B.IsChain (fun b2 b1 =>
          ∃ h1 : b2.reverse.map (fun d => n / d) ≠ [],
          ∃ h2 : b1.reverse.map (fun d => n / d) ≠ [],
          2 * (b2.reverse.map (fun d => n / d)).getLast h1 <
            (b1.reverse.map (fun d => n / d)).head h2) := by
      intro B hB hc
      induction B with
      | nil => exact List.isChain_nil
      | cons b2 rest ih =>
          cases rest with
          | nil => exact List.isChain_singleton b2
          | cons b1 rest' =>
              rw [List.isChain_cons_cons] at hc ⊢
              rcases hc.1 with ⟨h1ne, h2ne, hgap⟩
              refine ⟨⟨by simp [h2ne], by simp [h1ne], ?_⟩,
                ih (fun b hb => hB b (List.mem_cons_of_mem _ hb)) hc.2⟩
              have hgl : (b2.reverse.map (fun d => n / d)).getLast (by simp [h2ne]) =
                  n / b2.head h2ne := by
                rw [List.getLast_map, List.getLast_reverse]
              have hhd : (b1.reverse.map (fun d => n / d)).head (by simp [h1ne]) =
                  n / b1.getLast h1ne := by
                rw [List.head_map, List.head_reverse]
              rw [hgl, hhd]
              set x := b1.getLast h1ne
              set y := b2.head h2ne
              have hx := hB b1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) x (List.getLast_mem h1ne)
              have hy := hB b2 (List.mem_cons_self ..) y (List.head_mem h2ne)
              have hmx : x * (n / x) = n := Nat.mul_div_cancel' hx.1
              have hmy : y * (n / y) = n := Nat.mul_div_cancel' hy.1
              have hmul_lt : x * y * (2 * (n / y)) < x * y * (n / x) := by
                calc x * y * (2 * (n / y)) = 2 * x * (y * (n / y)) := by ring
                  _ = 2 * x * n := by rw [hmy]
                  _ < y * n := Nat.mul_lt_mul_of_pos_right hgap (by omega)
                  _ = y * (x * (n / x)) := by rw [hmx]
                  _ = x * y * (n / x) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul_lt
    exact haux (twoDenseBlocks n).reverse
      (fun b hb => hdiv_mem b (List.mem_reverse.mp hb)) hrev_chain

private lemma a384149Row_reverse_getD {n k : ℕ} (hn : 1 ≤ n) (hk : k < (twoDenseBlocks n).length) :
    (a384149Row n).reverse.getD k 0 = (((twoDenseBlocks n).getD k []).map (fun d => n / d)).sum := by
  unfold a384149Row
  rw [← List.map_reverse]
  have hsym := twoDenseBlocks_symm hn
  have hmap_sum : (twoDenseBlocks n).reverse.map List.sum =
      ((twoDenseBlocks n).reverse.map (fun b => b.reverse.map (fun d => n / d))).map
        (fun b => (b.map (fun d => n / d)).sum) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro b hb
    rw [List.mem_reverse] at hb
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    have hspec := splitTwoDense_spec (sortedDivisors n)
    have hinv : b.reverse.map (fun x => n / (n / x)) = b.reverse := by
      have hcongr : b.reverse.map (fun x => n / (n / x)) = b.reverse.map id := by
        refine List.map_congr_left ?_
        intro x hx
        rw [List.mem_reverse] at hx
        have hxs : x ∈ sortedDivisors n := by
          rw [← hspec.1, List.mem_flatten]; exact ⟨b, hb, hx⟩
        rw [mem_sortedDivisors hn, Nat.mem_divisors] at hxs
        exact Nat.div_div_self hxs.1 hxs.2
      rw [hcongr, List.map_id]
    rw [show ((fun d => n / d) ∘ fun d => n / d) = (fun x => n / (n / x)) from rfl, hinv,
      List.sum_reverse]
  rw [hmap_sum, hsym]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

/-! ### Section 5: Interval structure and 2-adic closure of each 2-dense block -/

private lemma chain_pairwise_lt_of_flatten {B : List (List ℕ)} {L : List ℕ}
    (hflat : B.flatten = L) (hL : L.Pairwise (· < ·)) :
    ∀ i j (hi : i < B.length) (hj : j < B.length), i < j →
      ∀ x ∈ B[i], ∀ y ∈ B[j], x < y := by
  induction B generalizing L with
  | nil => intro i _ hi; simp at hi
  | cons b rest ih =>
      intro i j hi hj hij x hx y hy
      rw [List.flatten_cons] at hflat
      rw [← hflat, List.pairwise_append] at hL
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < rest.length := by simpa using hj
              have hy' : y ∈ rest.flatten := by
                rw [List.mem_flatten]
                exact ⟨rest[j'], List.getElem_mem hj', by simpa using hy⟩
              exact hL.2.2 x (by simpa using hx) y hy'
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact ih rfl hL.2.1 i' j' (by simpa using hi) (by simpa using hj) (by omega)
                x (by simpa using hx) y (by simpa using hy)

private lemma block_pairwise_lt {n : ℕ} {b : List ℕ} (hb : b ∈ twoDenseBlocks n) :
    b.Pairwise (· < ·) := by
  have hspec := splitTwoDense_spec (sortedDivisors n)
  have hpw := sortedDivisors_pairwise_lt n
  rw [← hspec.1] at hpw
  have haux : ∀ (B : List (List ℕ)), B.flatten.Pairwise (· < ·) → ∀ c ∈ B, c.Pairwise (· < ·) := by
    intro B hB c hc
    induction B with
    | nil => simp at hc
    | cons a rest ih =>
        rw [List.flatten_cons, List.pairwise_append] at hB
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hB.1
        · exact ih hB.2.1 hc'
  exact haux (twoDenseBlocks n) hpw b hb

private lemma block_nodup {n : ℕ} {b : List ℕ} (hb : b ∈ twoDenseBlocks n) : b.Nodup :=
  (block_pairwise_lt hb).imp ne_of_lt

private lemma block_head_le_all {n : ℕ} {b : List ℕ} (hb : b ∈ twoDenseBlocks n)
    (hne : b ≠ []) {d : ℕ} (hd : d ∈ b) : b.head hne ≤ d := by
  have hpw := block_pairwise_lt hb
  cases b with
  | nil => exact absurd rfl hne
  | cons a rest =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact le_refl _
      · exact le_of_lt (hpw.1 d hd')

private lemma block_all_le_getLast {n : ℕ} {b : List ℕ} (hb : b ∈ twoDenseBlocks n)
    (hne : b ≠ []) {d : ℕ} (hd : d ∈ b) : d ≤ b.getLast hne := by
  have hpw := block_pairwise_lt hb
  have hrev := List.pairwise_reverse.mpr hpw
  have hd_rev : d ∈ b.reverse := List.mem_reverse.mpr hd
  cases hbr : b.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hbr) hne
  | cons a rest =>
      rw [hbr, List.pairwise_cons] at hrev
      rw [hbr] at hd_rev
      have hgl : b.getLast hne = a := by
        rw [← List.head_reverse (h := List.reverse_ne_nil_iff.mpr hne)]
        simp [hbr]
      rw [hgl]
      rcases List.mem_cons.mp hd_rev with rfl | hd'
      · exact le_refl _
      · exact le_of_lt (hrev.1 d hd')

private lemma block_interval_and_gaps {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < (twoDenseBlocks n).length) :
    let b := (twoDenseBlocks n)[k]
    have hne : b ≠ [] := ((splitTwoDense_spec (sortedDivisors n)).2.1 b (List.getElem_mem hk)).1
    let lo := b.head hne
    let hi := b.getLast hne
    (∀ d, d ∈ b ↔ d ∣ n ∧ lo ≤ d ∧ d ≤ hi) ∧
    (∀ d, d ∣ n → d < lo → 2 * d < lo) ∧
    (∀ d, d ∣ n → hi < d → 2 * hi < d) := by
  have hspec : IsTwoDenseBlocks (sortedDivisors n) (twoDenseBlocks n) :=
    splitTwoDense_spec (sortedDivisors n)
  have hb_mem : (twoDenseBlocks n)[k] ∈ twoDenseBlocks n := List.getElem_mem hk
  have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ hb_mem).1
  have hpw_ord := chain_pairwise_lt_of_flatten hspec.1 (sortedDivisors_pairwise_lt n)
  have hgap_adj : ∀ i (hi1 : i + 1 < (twoDenseBlocks n).length),
      ∃ ha : (twoDenseBlocks n)[i] ≠ [], ∃ hb' : (twoDenseBlocks n)[i + 1] ≠ [],
        2 * (twoDenseBlocks n)[i].getLast ha < (twoDenseBlocks n)[i + 1].head hb' := by
    intro i hi1
    exact List.isChain_iff_getElem.mp hspec.2.2 i hi1
  refine ⟨?_, ?_, ?_⟩
  · intro d
    constructor
    · intro hd
      have hds : d ∈ sortedDivisors n := by
        rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd⟩
      rw [mem_sortedDivisors hn, Nat.mem_divisors] at hds
      exact ⟨hds.1, block_head_le_all hb_mem hne hd, block_all_le_getLast hb_mem hne hd⟩
    · rintro ⟨hd, hlo, hhi⟩
      have hds : d ∈ sortedDivisors n := (mem_sortedDivisors hn).mpr (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
      rw [← hspec.1, List.mem_flatten] at hds
      rcases hds with ⟨b', hb', hdb'⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      by_cases hjk : j = k
      · subst hjk; exact hdb'
      · exfalso
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have := hpw_ord j k hj hk hlt d hdb' _ (List.head_mem hne)
          omega
        · have := hpw_ord k j hk hj hgt _ (List.getLast_mem hne) d hdb'
          omega
  · intro d hd hlt
    have hds : d ∈ sortedDivisors n := (mem_sortedDivisors hn).mpr (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    rw [← hspec.1, List.mem_flatten] at hds
    rcases hds with ⟨b', hb', hdb'⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    have hjk : j < k := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · have := block_head_le_all hb_mem hne hdb'; omega
      · have := hpw_ord k j hk hj hgt _ (List.head_mem hne) d hdb'; omega
    obtain ⟨ha, hb_ne, hgap⟩ := hgap_adj (k - 1) (by omega)
    have hsub : k - 1 + 1 = k := by omega
    have hhead_eq : (twoDenseBlocks n)[k - 1 + 1].head hb_ne = (twoDenseBlocks n)[k].head hne := by
      congr 1; simp [hsub]
    rw [hhead_eq] at hgap
    have hd_le : d ≤ (twoDenseBlocks n)[k - 1].getLast ha := by
      by_cases hj' : j = k - 1
      · subst hj'; exact block_all_le_getLast (List.getElem_mem (by omega)) ha hdb'
      · exact le_of_lt (hpw_ord j (k - 1) hj (by omega) (by omega) d hdb' _ (List.getLast_mem ha))
    omega
  · intro d hd hgt
    have hds : d ∈ sortedDivisors n := (mem_sortedDivisors hn).mpr (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    rw [← hspec.1, List.mem_flatten] at hds
    rcases hds with ⟨b', hb', hdb'⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    have hkj : k < j := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · have := block_all_le_getLast hb_mem hne hdb'; omega
      · have := hpw_ord j k hj hk hlt d hdb' _ (List.getLast_mem hne); omega
    have hk1 : k + 1 < (twoDenseBlocks n).length := by omega
    obtain ⟨ha, hb_ne, hgap⟩ := hgap_adj k hk1
    have hle_d : (twoDenseBlocks n)[k + 1].head hb_ne ≤ d := by
      by_cases hj' : j = k + 1
      · subst hj'; exact block_head_le_all (List.getElem_mem hk1) hb_ne hdb'
      · exact le_of_lt (hpw_ord (k + 1) j hk1 hj (by omega) _ (List.head_mem hb_ne) d hdb')
    omega

private lemma block_closed_two {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < (twoDenseBlocks n).length) :
    let b := (twoDenseBlocks n)[k]
    (∀ d ∈ b, 2 ∣ d → d / 2 ∈ b) ∧
    (∀ d ∈ b, 2 * d ∣ n → 2 * d ∈ b) := by
  obtain ⟨hint, hgap_lo, hgap_hi⟩ := block_interval_and_gaps hn hk
  set b := (twoDenseBlocks n)[k]
  have hne : b ≠ [] := ((splitTwoDense_spec (sortedDivisors n)).2.1 b (List.getElem_mem hk)).1
  set lo := b.head hne
  set hi := b.getLast hne
  refine ⟨?_, ?_⟩
  · intro d hd h2d
    rw [hint] at hd ⊢
    have hd2_dvd : d / 2 ∣ n := dvd_trans (Nat.div_dvd_of_dvd h2d) hd.1
    have hmul : 2 * (d / 2) = d := Nat.mul_div_cancel' h2d
    refine ⟨hd2_dvd, ?_, by omega⟩
    by_contra hlt
    have := hgap_lo (d / 2) hd2_dvd (not_le.mp hlt)
    omega
  · intro d hd h2dn
    rw [hint] at hd ⊢
    refine ⟨h2dn, by omega, ?_⟩
    by_contra hgt
    have := hgap_hi (2 * d) h2dn (not_le.mp hgt)
    omega

private lemma block_two_pow_iff {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < (twoDenseBlocks n).length)
    {j u : ℕ} (hj : j ≤ n.factorization 2) (hu : u ∣ n / 2 ^ n.factorization 2) :
    2 ^ j * u ∈ (twoDenseBlocks n)[k] ↔ u ∈ (twoDenseBlocks n)[k] := by
  obtain ⟨hnm, _, _⟩ := two_adic_decomp hn
  obtain ⟨hdown, hup⟩ := block_closed_two hn hk
  induction j with
  | zero => simp
  | succ j ih =>
      have hj' : j ≤ n.factorization 2 := by omega
      rw [← ih hj']
      have hpow_eq : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [pow_succ]; ring
      constructor
      · intro h
        have h2 : 2 ∣ 2 ^ (j + 1) * u := ⟨2 ^ j * u, hpow_eq⟩
        have hdiv : 2 ^ (j + 1) * u / 2 = 2 ^ j * u := by
          rw [hpow_eq, Nat.mul_div_cancel_left _ (by omega)]
        simpa [hdiv] using hdown _ h h2
      · intro h
        rw [hpow_eq]
        apply hup _ h
        rw [← hpow_eq, hnm]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 hj) hu

private lemma part2_for_block {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < (twoDenseBlocks n).length) :
    ((twoDenseBlocks n)[k]).sum =
      (((twoDenseBlocks n)[k]).filter fun d => d % 2 = 1).sum * a038712 n := by
  set b := (twoDenseBlocks n)[k]
  have hb_mem : b ∈ twoDenseBlocks n := List.getElem_mem hk
  have hb_nd : b.Nodup := block_nodup hb_mem
  obtain ⟨hnm, hm_odd, hm0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set m := n / 2 ^ e
  set Bset := b.toFinset
  set Uset := (b.filter (fun d => d % 2 = 1)).toFinset
  have hBsum : b.sum = Bset.sum id := by
    rw [List.sum_toFinset _ hb_nd]; simp
  have hUsum : (b.filter (fun d => d % 2 = 1)).sum = Uset.sum id := by
    rw [List.sum_toFinset _ (hb_nd.filter _)]; simp
  have hUsub : Uset ⊆ Nat.divisors m := by
    intro u hu
    simp only [Uset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    have hspec := splitTwoDense_spec (sortedDivisors n)
    have hus : u ∈ sortedDivisors n := by
      rw [← hspec.1, List.mem_flatten]; exact ⟨b, hb_mem, hu.1⟩
    rw [mem_sortedDivisors hn] at hus
    have := (odd_divisors_eq hn) ▸ Finset.mem_filter.mpr ⟨hus, hu.2⟩
    exact this
  have hBeq : Bset = (Finset.range (e + 1) ×ˢ Uset).image (fun p => 2 ^ p.1 * p.2) := by
    ext d
    simp only [Bset, Uset, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, List.mem_filter, decide_eq_true_eq, Prod.exists]
    constructor
    · intro hd
      have hspec := splitTwoDense_spec (sortedDivisors n)
      have hds : d ∈ sortedDivisors n := by
        rw [← hspec.1, List.mem_flatten]; exact ⟨b, hb_mem, hd⟩
      rw [mem_sortedDivisors hn, divisors_bijection_two_adic hn, Finset.mem_image] at hds
      rcases hds with ⟨⟨j, u⟩, hju, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hju
      have hu_in : u ∈ b := (block_two_pow_iff hn hk (by omega) hju.2.1).mp hd
      have hu_odd : u % 2 = 1 := Nat.odd_iff.mp (odd_of_dvd_odd hju.2.1 hm_odd)
      exact ⟨j, u, ⟨hju.1, hu_in, hu_odd⟩, rfl⟩
    · rintro ⟨j, u, ⟨hj, hu_in, hu_odd⟩, rfl⟩
      have hu_mem : u ∈ Nat.divisors m := hUsub (by simp [Uset, hu_in, hu_odd])
      rw [Nat.mem_divisors] at hu_mem
      exact (block_two_pow_iff hn hk (by omega) hu_mem.1).mpr hu_in
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 2 ^ p.1 * p.2)
      ((Finset.range (e + 1) ×ˢ Uset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    refine (two_adic_inj (e := e) hm_odd).mono ?_
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
    exact ⟨hp.1, hUsub hp.2⟩
  rw [hBsum, hUsum, hBeq, Finset.sum_image hinj]
  simp only [id_eq]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, geom_sum_two e, mul_comm]
  rfl

/-! ### Section 6: Exact correspondence with `collectPosRuns` and area computation -/

private def RunsSpec (f : ℕ → ℤ) (lo hi : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ L, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi) ∧
  L.IsChain (fun p q => p.2 + 1 < q.1) ∧
  (∀ t, lo ≤ t → t ≤ hi → (0 < f t ↔ ∃ p ∈ L, p.1 ≤ t ∧ t ≤ p.2))

private lemma runsSpec_chain_lt {f : ℕ → ℤ} {lo hi : ℕ} {p : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (h : RunsSpec f lo hi (p :: rest)) :
    ∀ q ∈ rest, p.2 + 1 < q.1 := by
  have hpw : (p :: rest).Pairwise (fun a b => a.2 + 1 < b.1) := by
    have haux : ∀ (L : List (ℕ × ℕ)),
        (∀ x ∈ L, x.1 ≤ x.2) →
        L.IsChain (fun a b => a.2 + 1 < b.1) →
        L.Pairwise (fun a b => a.2 + 1 < b.1) := by
      intro L hle hc
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
          rw [List.pairwise_cons]
          refine ⟨?_, ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hc.tail⟩
          intro y hy
          cases xs with
          | nil => simp at hy
          | cons z zs =>
              rw [List.isChain_cons_cons] at hc
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hc.1
              · have hz_lt := (ih (fun w hw => hle w (List.mem_cons_of_mem _ hw)) hc.2)
                rw [List.pairwise_cons] at hz_lt
                have hzy := hz_lt.1 y hy'
                have hzle := hle z (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                omega
    exact haux (p :: rest) (fun x hx => (h.1 x hx).2.1) h.2.1
  rw [List.pairwise_cons] at hpw
  exact hpw.1

private lemma collectPosRuns_eq_aux (f : ℕ → ℤ) :
    ∀ (rem j : ℕ) (cur : Option (ℕ × ℕ)) (L : List (ℕ × ℕ)),
      (match cur with
       | none => RunsSpec f j (j + rem - 1) L ∧ (rem = 0 → L = [])
       | some (a, b) =>
           b + 1 = j ∧ a ≤ b ∧
           ∃ c rest, L = (a, c) :: rest ∧ b ≤ c ∧
             RunsSpec f a (j + rem - 1) ((a, c) :: rest)) →
      collectPosRuns f j rem cur = L := by
  intro rem
  induction rem with
  | zero =>
      intro j cur L h
      cases cur with
      | none =>
          simp only [collectPosRuns]
          exact (h.2 rfl).symm
      | some p =>
          rcases p with ⟨a, b⟩
          rcases h with ⟨hbj, hab, c, rest, rfl, hbc, hspec⟩
          simp only [collectPosRuns]
          have hc_le : c ≤ j + 0 - 1 := (hspec.1 (a, c) (List.mem_cons_self ..)).2.2
          have hcb : c = b := by omega
          have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons q qs =>
                have hq_gt := runsSpec_chain_lt hspec q (List.mem_cons_self ..)
                have hq_le := hspec.1 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                omega
          rw [hcb, hrest_nil]
  | succ rem ih =>
      intro j cur L h
      have hhi : j + (rem + 1) - 1 = j + rem := by omega
      cases cur with
      | none =>
          rcases h with ⟨hspec, _⟩
          rw [hhi] at hspec
          simp only [collectPosRuns]
          by_cases hfj : 0 < f j
          · rw [if_pos hfj]
            have hex := (hspec.2.2 j (le_refl j) (by omega)).mp hfj
            cases L with
            | nil => simp at hex
            | cons p rest =>
                rcases p with ⟨a, c⟩
                have ha_ge : j ≤ a := (hspec.1 (a, c) (List.mem_cons_self ..)).1
                have ha_eq : a = j := by
                  rcases hex with ⟨q, hq, hq1, hq2⟩
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · omega
                  · have hlt := runsSpec_chain_lt hspec q hq'
                    have hle := (hspec.1 (a, c) (List.mem_cons_self ..)).2.1
                    omega
                subst a
                apply ih (j + 1) (some (j, j)) ((j, c) :: rest)
                refine ⟨rfl, le_refl j, c, rest, rfl, (hspec.1 (j, c) (List.mem_cons_self ..)).2.1, ?_⟩
                simpa [show j + 1 + rem - 1 = j + rem by omega] using hspec
          · rw [if_neg hfj]
            apply ih (j + 1) none L
            have hno_j : ∀ p ∈ L, j + 1 ≤ p.1 := by
              intro p hp
              have hp_spec := hspec.1 p hp
              by_contra hlt
              have hp1 : p.1 = j := by omega
              have : 0 < f j := (hspec.2.2 j (le_refl j) (by omega)).mpr ⟨p, hp, by omega, by omega⟩
              exact hfj this
            refine ⟨⟨?_, hspec.2.1, ?_⟩, ?_⟩
            · intro p hp
              have hp_spec := hspec.1 p hp
              exact ⟨hno_j p hp, hp_spec.2.1, by omega⟩
            · intro t ht1 ht2
              exact hspec.2.2 t (by omega) (by omega)
            · intro hr0
              subst hr0
              cases L with
              | nil => rfl
              | cons p rest =>
                  have h1 := hno_j p (List.mem_cons_self ..)
                  have h2 := hspec.1 p (List.mem_cons_self ..)
                  omega
      | some p =>
          rcases p with ⟨a, b⟩
          rcases h with ⟨hbj, hab, c, rest, rfl, hbc, hspec⟩
          rw [hhi] at hspec
          simp only [collectPosRuns]
          by_cases hfj : 0 < f j
          · rw [if_pos hfj]
            have hjc : j ≤ c := by
              have hex := (hspec.2.2 j (by omega) (by omega)).mp hfj
              rcases hex with ⟨q, hq, hq1, hq2⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hq2
              · have hlt := runsSpec_chain_lt hspec q hq'
                omega
            apply ih (j + 1) (some (a, j)) ((a, c) :: rest)
            refine ⟨rfl, by omega, c, rest, rfl, hjc, ?_⟩
            simpa [show j + 1 + rem - 1 = j + rem by omega] using hspec
          · rw [if_neg hfj]
            have hcb : c = b := by
              by_contra hne
              have hjc : j ≤ c := by omega
              have : 0 < f j := (hspec.2.2 j (by omega) (by omega)).mpr
                ⟨(a, c), List.mem_cons_self .., by omega, hjc⟩
              exact hfj this
            subst hcb
            congr 1
            apply ih (j + 1) none rest
            refine ⟨⟨?_, hspec.2.1.tail, ?_⟩, ?_⟩
            · intro q hq
              have hq_spec := hspec.1 q (List.mem_cons_of_mem _ hq)
              have hq_gt := runsSpec_chain_lt hspec q hq
              exact ⟨by omega, hq_spec.2.1, by omega⟩
            · intro t ht1 ht2
              rw [hspec.2.2 t (by omega) (by omega)]
              constructor
              · rintro ⟨q, hq, hq1, hq2⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · omega
                · exact ⟨q, hq', hq1, hq2⟩
              · rintro ⟨q, hq, hq1, hq2⟩
                exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
            · intro hr0
              subst hr0
              cases rest with
              | nil => rfl
              | cons q qs =>
                  have hq_spec := hspec.1 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  have hq_gt := runsSpec_chain_lt hspec q (List.mem_cons_self ..)
                  omega

private lemma collectPosRuns_eq_of_spec {f : ℕ → ℤ} {M : ℕ} {L : List (ℕ × ℕ)}
    (hM : 1 ≤ M) (hspec : RunsSpec f 1 M L) :
    collectPosRuns f 1 M none = L := by
  apply collectPosRuns_eq_aux f M 1 none L
  refine ⟨?_, by omega⟩
  simpa [show 1 + M - 1 = M by omega] using hspec

private def blockRun (n : ℕ) (b : List ℕ) : ℕ × ℕ :=
  let r := rowLen n
  let lo := b.headD 0
  let hi := b.getLastD 0
  if 2 * hi ≤ r then (lo, 2 * hi - 1)
  else if lo ≤ r then (lo, 2 * r + 1 - lo)
  else (2 * r + 2 - 2 * (n / lo), 2 * r + 1 - (n / hi))

private lemma headD_eq_head {b : List ℕ} (hne : b ≠ []) : b.headD 0 = b.head hne := by
  cases b with | nil => exact absurd rfl hne | cons x xs => rfl

private lemma getLastD_eq_getLast {b : List ℕ} (hne : b ≠ []) : b.getLastD 0 = b.getLast hne := by
  induction b with
  | nil => exact absurd rfl hne
  | cons x xs _ =>
      cases xs with
      | nil => rfl
      | cons y ys => simp [List.getLastD]

private lemma twoDenseBlocks_spec (n : ℕ) :
    IsTwoDenseBlocks (sortedDivisors n) (twoDenseBlocks n) :=
  splitTwoDense_spec (sortedDivisors n)

private lemma symm_block_endpoints {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < (twoDenseBlocks n).length) :
    let hne : (twoDenseBlocks n)[k] ≠ [] :=
      ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).1
    let hne' : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega) ≠ [] :=
      ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem (by omega))).1
    (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega) =
      ((twoDenseBlocks n)[k]).reverse.map (fun d => n / d) ∧
    ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega)).head hne' =
      n / ((twoDenseBlocks n)[k]).getLast hne ∧
    ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega)).getLast hne' =
      n / ((twoDenseBlocks n)[k]).head hne := by
  dsimp only
  have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
  have hne : (twoDenseBlocks n)[k] ≠ [] :=
    ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).1
  have hne' : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' ≠ [] :=
    ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk')).1
  have hsym := twoDenseBlocks_symm hn
  have hget : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' =
      ((twoDenseBlocks n)[k]).reverse.map (fun d => n / d) := by
    let revMap := (twoDenseBlocks n).reverse.map (fun b => b.reverse.map (fun d => n / d))
    have h1 : revMap[(twoDenseBlocks n).length - 1 - k]'(by simp [revMap, hk']) =
        (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' := by
      simp only [revMap]
      congr 1
    rw [← h1]
    simp only [revMap, List.getElem_map, List.getElem_reverse]
    have hidx : (twoDenseBlocks n).length - 1 - ((twoDenseBlocks n).length - 1 - k) = k := by omega
    simp [hidx]
  refine ⟨hget, ?_, ?_⟩
  · have : ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').head hne' =
        (((twoDenseBlocks n)[k]).reverse.map (fun d => n / d)).head (by simp [hne]) := by
      congr 1
    rw [this, List.head_map, List.head_reverse]
  · have : ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' =
        (((twoDenseBlocks n)[k]).reverse.map (fun d => n / d)).getLast (by simp [hne]) := by
      congr 1
    rw [this, List.getLast_map, List.getLast_reverse]

private lemma block_pos_dichotomy {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < (twoDenseBlocks n).length)
    (hne : (twoDenseBlocks n)[k] ≠ [] := ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).1) :
    (2 * (twoDenseBlocks n)[k].getLast hne ≤ rowLen n →
      rowLen n < n / (twoDenseBlocks n)[k].getLast hne ∧ k < (twoDenseBlocks n).length - 1 - k) ∧
    ((twoDenseBlocks n)[k].head hne ≤ rowLen n → rowLen n < 2 * (twoDenseBlocks n)[k].getLast hne →
      k = (twoDenseBlocks n).length - 1 - k ∧
      (twoDenseBlocks n)[k].head hne = n / (twoDenseBlocks n)[k].getLast hne ∧
      (twoDenseBlocks n)[k].getLast hne = n / (twoDenseBlocks n)[k].head hne) ∧
    (rowLen n < (twoDenseBlocks n)[k].head hne →
      2 * (n / (twoDenseBlocks n)[k].head hne) ≤ rowLen n ∧
      (twoDenseBlocks n).length - 1 - k < k) := by
  have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
  have hne' : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' ≠ [] :=
    ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk')).1
  obtain ⟨hbk', hlo', hhi'⟩ := symm_block_endpoints hn hk
  obtain ⟨hint, hgap_lo, hgap_hi⟩ := block_interval_and_gaps hn hk
  have hlo_dvd : (twoDenseBlocks n)[k].head hne ∣ n := (hint _).mp (List.head_mem hne) |>.1
  have hhi_dvd : (twoDenseBlocks n)[k].getLast hne ∣ n := (hint _).mp (List.getLast_mem hne) |>.1
  have hlo_pos : 0 < (twoDenseBlocks n)[k].head hne := Nat.pos_of_dvd_of_pos hlo_dvd (by omega)
  have hhi_pos : 0 < (twoDenseBlocks n)[k].getLast hne := Nat.pos_of_dvd_of_pos hhi_dvd (by omega)
  have hr_bounds := rowLen_bounds (n := n)
  have hpw_ord := chain_pairwise_lt_of_flatten
    (twoDenseBlocks_spec n).1 (sortedDivisors_pairwise_lt n)
  refine ⟨?_, ?_, ?_⟩
  · intro h2hi
    have hmul : (twoDenseBlocks n)[k].getLast hne * (n / (twoDenseBlocks n)[k].getLast hne) = n :=
      Nat.mul_div_cancel' hhi_dvd
    have h2n : 2 * n = (2 * (twoDenseBlocks n)[k].getLast hne) * (n / (twoDenseBlocks n)[k].getLast hne) := by
      linarith
    have hr_lt : rowLen n < n / (twoDenseBlocks n)[k].getLast hne := by
      by_contra hle
      have hle' : n / (twoDenseBlocks n)[k].getLast hne ≤ rowLen n := not_lt.mp hle
      have hprod : (2 * (twoDenseBlocks n)[k].getLast hne) * (n / (twoDenseBlocks n)[k].getLast hne) ≤
          rowLen n * rowLen n := Nat.mul_le_mul h2hi hle'
      nlinarith
    refine ⟨hr_lt, ?_⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have heq_hd : n / (twoDenseBlocks n)[k].getLast hne = (twoDenseBlocks n)[k].head hne := by
        rw [← hlo']; congr 1; simp [heq]
      have hlo_le_hi : (twoDenseBlocks n)[k].head hne ≤ (twoDenseBlocks n)[k].getLast hne :=
        block_head_le_all (List.getElem_mem hk) hne (List.getLast_mem hne)
      omega
    · have := hpw_ord ((twoDenseBlocks n).length - 1 - k) k hk' hk hgt
        ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k].head hne') (List.head_mem hne')
        ((twoDenseBlocks n)[k].getLast hne) (List.getLast_mem hne)
      rw [hlo'] at this
      omega
  · intro hlo_le h2hi_gt
    set S := ((twoDenseBlocks n)[k].toFinset).filter (fun d => d ≤ rowLen n)
    have hSne : S.Nonempty := ⟨(twoDenseBlocks n)[k].head hne, by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      exact ⟨List.head_mem hne, hlo_le⟩⟩
    set d := S.max' hSne
    have hd_mem : d ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hd_mem
    have hd_dvd : d ∣ n := (hint d).mp hd_mem.1 |>.1
    have h2d_gt : rowLen n < 2 * d := by
      by_contra h2d_le
      have h2d_le' : 2 * d ≤ rowLen n := not_lt.mp h2d_le
      have hd_lt_hi : d < (twoDenseBlocks n)[k].getLast hne := by
        have := (hint d).mp hd_mem.1 |>.2.2
        omega
      have hchain := ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).2
      have hpw_b := block_pairwise_lt (List.getElem_mem hk)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hd_mem.1
      have hidx_lt : idx + 1 < (twoDenseBlocks n)[k].length := by
        by_contra hge
        have hlast_idx : idx = (twoDenseBlocks n)[k].length - 1 := by omega
        have : d = (twoDenseBlocks n)[k].getLast hne := by
          rw [← hget, List.getLast_eq_getElem]; congr 1
        omega
      set d_next := (twoDenseBlocks n)[k][idx + 1]
      have hdn_mem : d_next ∈ (twoDenseBlocks n)[k] := List.getElem_mem hidx_lt
      have hdn_gt : d < d_next := by
        rw [← hget]; exact (List.pairwise_iff_getElem.mp hpw_b) idx (idx + 1) hidx hidx_lt (by omega)
      have hdn_le2d : d_next ≤ 2 * d := by
        rw [← hget]; exact (List.isChain_iff_getElem.mp hchain) idx hidx_lt
      have hdn_S : d_next ∈ S := by
        simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hdn_mem, by omega⟩
      have := Finset.le_max' S d_next hdn_S
      omega
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hnd_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
    have hnd_le2d : n / d ≤ 2 * d := by
      have h1 : 2 * d * (n / d) = 2 * n := by linarith
      have h2 : rowLen n + 1 ≤ 2 * d := by omega
      by_contra hgt
      have h4 : (rowLen n + 1) * (rowLen n + 2) ≤ 2 * d * (n / d) := Nat.mul_le_mul h2 (by omega)
      omega
    have hd_le2nd : d ≤ 2 * (n / d) := by
      have h1 : d * (2 * (n / d)) = 2 * n := by linarith
      have h2 : d * (d + 1) ≤ rowLen n * (rowLen n + 1) := Nat.mul_le_mul hd_mem.2 (by omega)
      by_contra hgt
      have h3 : 2 * (n / d) + 1 ≤ d := by omega
      nlinarith
    have hnd_in_bk : n / d ∈ (twoDenseBlocks n)[k] := by
      rw [hint]
      refine ⟨hnd_dvd, ?_, ?_⟩
      · by_contra hlt
        have hgap := hgap_lo (n / d) hnd_dvd (not_le.mp hlt)
        have hlo_le_d := (hint d).mp hd_mem.1 |>.2.1
        omega
      · by_contra hgt
        have hgap := hgap_hi (n / d) hnd_dvd (not_le.mp hgt)
        have hd_le_hi := (hint d).mp hd_mem.1 |>.2.2
        omega
    have hnd_in_bk' : n / d ∈ (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' := by
      rw [hbk', List.mem_map]
      exact ⟨d, List.mem_reverse.mpr hd_mem.1, rfl⟩
    have hkk' : k = (twoDenseBlocks n).length - 1 - k := by
      by_contra hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · have := hpw_ord k ((twoDenseBlocks n).length - 1 - k) hk hk' hlt (n / d) hnd_in_bk (n / d) hnd_in_bk'
        omega
      · have := hpw_ord ((twoDenseBlocks n).length - 1 - k) k hk' hk hgt (n / d) hnd_in_bk' (n / d) hnd_in_bk
        omega
    refine ⟨hkk', ?_, ?_⟩
    · rw [← hlo']; congr 2
    · rw [← hhi']; congr 2
  · intro hr_lt_lo
    have hr1 : 1 ≤ rowLen n := tri_le_iff_le_rowLen.mp (by omega : 1 * (1 + 1) / 2 ≤ n)
    have hmul : (twoDenseBlocks n)[k].head hne * (n / (twoDenseBlocks n)[k].head hne) = n :=
      Nat.mul_div_cancel' hlo_dvd
    have hnlo_lt : n / (twoDenseBlocks n)[k].head hne < (twoDenseBlocks n)[k].head hne := by
      by_contra hge
      have h1 : rowLen n + 1 ≤ (twoDenseBlocks n)[k].head hne := by omega
      have h2 : rowLen n + 1 ≤ n / (twoDenseBlocks n)[k].head hne := by omega
      have h3 : (rowLen n + 1) * (rowLen n + 1) ≤
          (twoDenseBlocks n)[k].head hne * (n / (twoDenseBlocks n)[k].head hne) :=
        Nat.mul_le_mul h1 h2
      rw [hmul] at h3
      nlinarith
    have hgap := hgap_lo (n / (twoDenseBlocks n)[k].head hne) (Nat.div_dvd_of_dvd hlo_dvd) hnlo_lt
    have h2nlo_le : 2 * (n / (twoDenseBlocks n)[k].head hne) ≤ rowLen n := by
      by_contra hgt
      have h1 : rowLen n + 1 ≤ 2 * (n / (twoDenseBlocks n)[k].head hne) := by omega
      have h2 : rowLen n + 2 ≤ (twoDenseBlocks n)[k].head hne := by omega
      have h3 : (rowLen n + 1) * (rowLen n + 2) ≤
          2 * (n / (twoDenseBlocks n)[k].head hne) * (twoDenseBlocks n)[k].head hne :=
        Nat.mul_le_mul h1 h2
      have h4 : 2 * (n / (twoDenseBlocks n)[k].head hne) * (twoDenseBlocks n)[k].head hne = 2 * n := by
        linarith
      omega
    refine ⟨h2nlo_le, ?_⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have heq_gl : n / (twoDenseBlocks n)[k].head hne = (twoDenseBlocks n)[k].getLast hne := by
        rw [← hhi']; congr 2; exact heq.symm
      have hlo_le_hi := block_head_le_all (List.getElem_mem hk) hne (List.getLast_mem hne)
      omega
    · have := hpw_ord k ((twoDenseBlocks n).length - 1 - k) hk hk' hgt
        ((twoDenseBlocks n)[k].head hne) (List.head_mem hne)
        ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k].getLast hne') (List.getLast_mem hne')
      rw [hhi'] at this
      omega

private lemma srsWidthHalf_pos_iff {n j : ℕ} (hn : 1 ≤ n) (_hj1 : 1 ≤ j) (hj2 : j ≤ rowLen n) :
    0 < srsWidthHalf n j ↔ ∃ d, d ∣ n ∧ d ≤ j ∧ j < 2 * d := by
  rw [srsWidthHalf_eq_divisors_card hn hj2]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨d, ⟨hd, _⟩, h1, h2⟩; exact ⟨d, hd, h2, by omega⟩
  · rintro ⟨d, hd, h1, h2⟩; exact ⟨d, ⟨hd, by omega⟩, by omega, h1⟩

private lemma block_run_mem_iff {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < (twoDenseBlocks n).length) {t : ℕ}
    (_ht1 : 1 ≤ t) (_ht2 : t ≤ rowLen n)
    (hne : (twoDenseBlocks n)[k] ≠ [] := ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).1) :
    ((twoDenseBlocks n)[k].head hne ≤ t ∧ t < 2 * (twoDenseBlocks n)[k].getLast hne) ↔
      ∃ d ∈ (twoDenseBlocks n)[k], d ≤ t ∧ t < 2 * d := by
  have hb_mem : (twoDenseBlocks n)[k] ∈ twoDenseBlocks n := List.getElem_mem hk
  obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
  constructor
  · rintro ⟨hlo_le, ht_lt⟩
    set S := ((twoDenseBlocks n)[k].toFinset).filter (fun d => d ≤ t)
    have hSne : S.Nonempty := ⟨(twoDenseBlocks n)[k].head hne, by
      simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨List.head_mem hne, hlo_le⟩⟩
    set d := S.max' hSne
    have hd_mem : d ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hd_mem
    refine ⟨d, hd_mem.1, hd_mem.2, ?_⟩
    by_contra hge
    have h2d_le : 2 * d ≤ t := not_lt.mp hge
    have hd_lt_hi : d < (twoDenseBlocks n)[k].getLast hne := by
      have := (hint d).mp hd_mem.1 |>.2.2
      omega
    have hchain := ((twoDenseBlocks_spec n).2.1 _ hb_mem).2
    have hpw_b := block_pairwise_lt hb_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hd_mem.1
    have hidx_lt : idx + 1 < (twoDenseBlocks n)[k].length := by
      by_contra hge'
      have hlast_idx : idx = (twoDenseBlocks n)[k].length - 1 := by omega
      have : d = (twoDenseBlocks n)[k].getLast hne := by
        rw [← hget, List.getLast_eq_getElem]; congr 1
      omega
    set d_next := (twoDenseBlocks n)[k][idx + 1]
    have hdn_mem : d_next ∈ (twoDenseBlocks n)[k] := List.getElem_mem hidx_lt
    have hdn_gt : d < d_next := by
      rw [← hget]; exact (List.pairwise_iff_getElem.mp hpw_b) idx (idx + 1) hidx hidx_lt (by omega)
    have hdn_le2d : d_next ≤ 2 * d := by
      rw [← hget]; exact (List.isChain_iff_getElem.mp hchain) idx hidx_lt
    have hdn_S : d_next ∈ S := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hdn_mem, by omega⟩
    have := Finset.le_max' S d_next hdn_S
    omega
  · rintro ⟨d, hd, h1, h2⟩
    have h3 := (hint d).mp hd
    omega

private lemma collectPosRuns_eq_blockRuns {n : ℕ} (hn : 1 ≤ n) :
    collectPosRuns (srsWidthFull n) 1 (2 * rowLen n) none =
      (twoDenseBlocks n).map (blockRun n) := by
  have hr1 : 1 ≤ rowLen n := tri_le_iff_le_rowLen.mp (by omega : 1 * (1 + 1) / 2 ≤ n)
  apply collectPosRuns_eq_of_spec (by omega : 1 ≤ 2 * rowLen n)
  have hspec := twoDenseBlocks_spec n
  have hpw_ord := chain_pairwise_lt_of_flatten hspec.1 (sortedDivisors_pairwise_lt n)
  have hgap_adj : ∀ i (hi1 : i + 1 < (twoDenseBlocks n).length),
      ∃ ha : (twoDenseBlocks n)[i] ≠ [], ∃ hb' : (twoDenseBlocks n)[i + 1] ≠ [],
        2 * (twoDenseBlocks n)[i].getLast ha < (twoDenseBlocks n)[i + 1].head hb' := by
    intro i hi1; exact List.isChain_iff_getElem.mp hspec.2.2 i hi1
  have hrun_get : ∀ k (hk : k < (twoDenseBlocks n).length)
      (hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1),
      blockRun n (twoDenseBlocks n)[k] =
        if 2 * (twoDenseBlocks n)[k].getLast hne ≤ rowLen n then
          ((twoDenseBlocks n)[k].head hne, 2 * (twoDenseBlocks n)[k].getLast hne - 1)
        else if (twoDenseBlocks n)[k].head hne ≤ rowLen n then
          ((twoDenseBlocks n)[k].head hne, 2 * rowLen n + 1 - (twoDenseBlocks n)[k].head hne)
        else
          (2 * rowLen n + 2 - 2 * (n / (twoDenseBlocks n)[k].head hne),
            2 * rowLen n + 1 - (n / (twoDenseBlocks n)[k].getLast hne)) := by
    intro k hk hne
    unfold blockRun
    rw [headD_eq_head hne, getLastD_eq_getLast hne]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
    obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
    have hlo_dvd : (twoDenseBlocks n)[k].head hne ∣ n := (hint _).mp (List.head_mem hne) |>.1
    have hhi_dvd : (twoDenseBlocks n)[k].getLast hne ∣ n := (hint _).mp (List.getLast_mem hne) |>.1
    have hlo_pos : 1 ≤ (twoDenseBlocks n)[k].head hne := Nat.pos_of_dvd_of_pos hlo_dvd (by omega)
    have hhi_pos : 1 ≤ (twoDenseBlocks n)[k].getLast hne := Nat.pos_of_dvd_of_pos hhi_dvd (by omega)
    have hlo_le_hi : (twoDenseBlocks n)[k].head hne ≤ (twoDenseBlocks n)[k].getLast hne :=
      block_head_le_all (List.getElem_mem hk) hne (List.getLast_mem hne)
    obtain ⟨_, _, hC⟩ := block_pos_dichotomy hn hk hne
    rw [hrun_get k hk hne]
    split_ifs with h1 h2
    · exact ⟨hlo_pos, by omega, by omega⟩
    · exact ⟨hlo_pos, by omega, by omega⟩
    · obtain ⟨h2nlo, _⟩ := hC (not_le.mp h2)
      have hnlo_pos : 1 ≤ n / (twoDenseBlocks n)[k].head hne := by
        have := Nat.mul_div_cancel' hlo_dvd
        rcases hq : n / (twoDenseBlocks n)[k].head hne with _ | q
        · rw [hq, mul_zero] at this; omega
        · omega
      have hnhi_pos : 1 ≤ n / (twoDenseBlocks n)[k].getLast hne := by
        have := Nat.mul_div_cancel' hhi_dvd
        rcases hq : n / (twoDenseBlocks n)[k].getLast hne with _ | q
        · rw [hq, mul_zero] at this; omega
        · omega
      have hnhi_le : n / (twoDenseBlocks n)[k].getLast hne ≤ n / (twoDenseBlocks n)[k].head hne :=
        Nat.div_le_div_left hlo_le_hi hlo_pos
      exact ⟨by omega, by omega, by omega⟩
  · rw [List.isChain_iff_getElem]
    intro i hi1
    simp only [List.length_map] at hi1
    rw [List.getElem_map, List.getElem_map]
    have hi0 : i < (twoDenseBlocks n).length := by omega
    have hne1 : (twoDenseBlocks n)[i] ≠ [] := (hspec.2.1 _ (List.getElem_mem hi0)).1
    have hne2 : (twoDenseBlocks n)[i + 1] ≠ [] := (hspec.2.1 _ (List.getElem_mem hi1)).1
    obtain ⟨_, _, hgap⟩ := hgap_adj i hi1
    have hgap' : 2 * (twoDenseBlocks n)[i].getLast hne1 < (twoDenseBlocks n)[i + 1].head hne2 := hgap
    obtain ⟨hA1, hB1, hC1⟩ := block_pos_dichotomy hn hi0 hne1
    obtain ⟨hA2, hB2, hC2⟩ := block_pos_dichotomy hn hi1 hne2
    have hlo1_le_hi1 : (twoDenseBlocks n)[i].head hne1 ≤ (twoDenseBlocks n)[i].getLast hne1 :=
      block_head_le_all (List.getElem_mem hi0) hne1 (List.getLast_mem hne1)
    have hlo2_le_hi2 : (twoDenseBlocks n)[i + 1].head hne2 ≤ (twoDenseBlocks n)[i + 1].getLast hne2 :=
      block_head_le_all (List.getElem_mem hi1) hne2 (List.getLast_mem hne2)
    obtain ⟨hint1, _, _⟩ := block_interval_and_gaps hn hi0
    obtain ⟨hint2, _, _⟩ := block_interval_and_gaps hn hi1
    have hhi1_dvd := (hint1 _).mp (List.getLast_mem hne1) |>.1
    have hhi1_pos : 1 ≤ (twoDenseBlocks n)[i].getLast hne1 := Nat.pos_of_dvd_of_pos hhi1_dvd (by omega)
    have hlo2_dvd := (hint2 _).mp (List.head_mem hne2) |>.1
    have hlt_sym : 2 * (n / (twoDenseBlocks n)[i + 1].head hne2) <
        n / (twoDenseBlocks n)[i].getLast hne1 := by
      have hm1 := Nat.mul_div_cancel' hhi1_dvd
      have hm2 := Nat.mul_div_cancel' hlo2_dvd
      have hmul : (twoDenseBlocks n)[i].getLast hne1 * (twoDenseBlocks n)[i + 1].head hne2 *
          (2 * (n / (twoDenseBlocks n)[i + 1].head hne2)) <
          (twoDenseBlocks n)[i].getLast hne1 * (twoDenseBlocks n)[i + 1].head hne2 *
          (n / (twoDenseBlocks n)[i].getLast hne1) := by
        calc _ = 2 * (twoDenseBlocks n)[i].getLast hne1 *
              ((twoDenseBlocks n)[i + 1].head hne2 * (n / (twoDenseBlocks n)[i + 1].head hne2)) := by ring
          _ = 2 * (twoDenseBlocks n)[i].getLast hne1 * n := by rw [hm2]
          _ < (twoDenseBlocks n)[i + 1].head hne2 * n := Nat.mul_lt_mul_of_pos_right hgap' (by omega)
          _ = (twoDenseBlocks n)[i + 1].head hne2 *
              ((twoDenseBlocks n)[i].getLast hne1 * (n / (twoDenseBlocks n)[i].getLast hne1)) := by rw [hm1]
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    rw [hrun_get i hi0 hne1, hrun_get (i + 1) hi1 hne2]
    by_cases c1 : 2 * (twoDenseBlocks n)[i].getLast hne1 ≤ rowLen n
    · rw [if_pos c1]
      by_cases d1 : 2 * (twoDenseBlocks n)[i + 1].getLast hne2 ≤ rowLen n
      · rw [if_pos d1]; dsimp only; omega
      · rw [if_neg d1]
        by_cases d2 : (twoDenseBlocks n)[i + 1].head hne2 ≤ rowLen n
        · rw [if_pos d2]; dsimp only; omega
        · rw [if_neg d2]; obtain ⟨h2nlo2, _⟩ := hC2 (not_le.mp d2); dsimp only; omega
    · rw [if_neg c1]
      by_cases c2 : (twoDenseBlocks n)[i].head hne1 ≤ rowLen n
      · rw [if_pos c2]
        by_cases d1 : 2 * (twoDenseBlocks n)[i + 1].getLast hne2 ≤ rowLen n
        · omega
        · rw [if_neg d1]
          by_cases d2 : (twoDenseBlocks n)[i + 1].head hne2 ≤ rowLen n
          · have h1 := (hB1 c2 (not_le.mp c1)).1
            have h2 := (hB2 d2 (not_le.mp d1)).1
            omega
          · rw [if_neg d2]
            have hlo1_eq := (hB1 c2 (not_le.mp c1)).2.1
            obtain ⟨h2nlo2, _⟩ := hC2 (not_le.mp d2)
            dsimp only; omega
      · rw [if_neg c2]
        have hr_lt_lo2 : rowLen n < (twoDenseBlocks n)[i + 1].head hne2 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        obtain ⟨h2nlo1, _⟩ := hC1 (not_le.mp c2)
        obtain ⟨h2nlo2, _⟩ := hC2 hr_lt_lo2
        have hlo1_pos : 1 ≤ (twoDenseBlocks n)[i].head hne1 :=
          Nat.pos_of_dvd_of_pos ((hint1 _).mp (List.head_mem hne1) |>.1) (by omega)
        have hnhi1_le : n / (twoDenseBlocks n)[i].getLast hne1 ≤ n / (twoDenseBlocks n)[i].head hne1 :=
          Nat.div_le_div_left hlo1_le_hi1 hlo1_pos
        dsimp only; omega
  · intro t ht1 ht2
    have hhalf : ∀ u, 1 ≤ u → u ≤ rowLen n →
        (0 < srsWidthHalf n u ↔ ∃ p ∈ (twoDenseBlocks n).map (blockRun n), p.1 ≤ u ∧ u ≤ p.2) := by
      intro u hu1 hu2
      rw [srsWidthHalf_pos_iff hn hu1 hu2]
      constructor
      · rintro ⟨d, hd, hdu, hu2d⟩
        have hds : d ∈ sortedDivisors n := (mem_sortedDivisors hn).mpr (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
        rw [← hspec.1, List.mem_flatten] at hds
        rcases hds with ⟨b, hb, hdb⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
        obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
        have hd_bounds := (hint d).mp hdb
        refine ⟨blockRun n (twoDenseBlocks n)[k],
          List.mem_map.mpr ⟨(twoDenseBlocks n)[k], List.getElem_mem hk, rfl⟩, ?_⟩
        rw [hrun_get k hk hne]
        split_ifs with c1 c2
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
        · omega
      · rintro ⟨p, hp, hp1, hp2⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨b, hb, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
        obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
        obtain ⟨_, _, hC⟩ := block_pos_dichotomy hn hk hne
        rw [hrun_get k hk hne] at hp1 hp2
        split_ifs at hp1 hp2 with c1 c2
        · obtain ⟨d, hdb, h1, h2⟩ := (block_run_mem_iff hn hk hu1 hu2 hne).mp ⟨hp1, by omega⟩
          exact ⟨d, (hint d).mp hdb |>.1, h1, h2⟩
        · obtain ⟨d, hdb, h1, h2⟩ := (block_run_mem_iff hn hk hu1 hu2 hne).mp ⟨hp1, by omega⟩
          exact ⟨d, (hint d).mp hdb |>.1, h1, h2⟩
        · obtain ⟨h2nlo, _⟩ := hC (not_le.mp c2)
          omega
    have hrun_symm : ∀ k (hk : k < (twoDenseBlocks n).length),
        (blockRun n ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega))).1 =
          2 * rowLen n + 1 - (blockRun n (twoDenseBlocks n)[k]).2 ∧
        (blockRun n ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'(by omega))).2 =
          2 * rowLen n + 1 - (blockRun n (twoDenseBlocks n)[k]).1 := by
      intro k hk
      have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
      have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
      have hne' : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' ≠ [] :=
        (hspec.2.1 _ (List.getElem_mem hk')).1
      obtain ⟨_, hlo', hhi'⟩ := symm_block_endpoints hn hk
      obtain ⟨hA, hB, hC⟩ := block_pos_dichotomy hn hk hne
      obtain ⟨hA', hB', hC'⟩ := block_pos_dichotomy hn hk' hne'
      obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
      have hlo_dvd := (hint _).mp (List.head_mem hne) |>.1
      have hhi_dvd := (hint _).mp (List.getLast_mem hne) |>.1
      have hlo_pos : 1 ≤ (twoDenseBlocks n)[k].head hne := Nat.pos_of_dvd_of_pos hlo_dvd (by omega)
      have hhi_pos : 1 ≤ (twoDenseBlocks n)[k].getLast hne := Nat.pos_of_dvd_of_pos hhi_dvd (by omega)
      have hdiv_lo : n / (n / (twoDenseBlocks n)[k].head hne) = (twoDenseBlocks n)[k].head hne :=
        Nat.div_div_self hlo_dvd (by omega)
      have hdiv_hi : n / (n / (twoDenseBlocks n)[k].getLast hne) = (twoDenseBlocks n)[k].getLast hne :=
        Nat.div_div_self hhi_dvd (by omega)
      rw [hrun_get k hk hne, hrun_get ((twoDenseBlocks n).length - 1 - k) hk' hne']
      by_cases c1 : 2 * (twoDenseBlocks n)[k].getLast hne ≤ rowLen n
      · rw [if_pos c1]
        have hr_lt := (hA c1).1
        have hlo'_gt : rowLen n < (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k].head hne' := by
          rw [hlo']; exact hr_lt
        have hlo'_le_hi' := block_head_le_all (List.getElem_mem hk') hne' (List.getLast_mem hne')
        rw [if_neg (by omega), if_neg (by omega), hlo', hhi', hdiv_hi, hdiv_lo]
        dsimp only; omega
      · rw [if_neg c1]
        by_cases c2 : (twoDenseBlocks n)[k].head hne ≤ rowLen n
        · rw [if_pos c2]
          obtain ⟨hkk', hlo_eq, hhi_eq⟩ := hB c2 (not_le.mp c1)
          rw [hlo', hhi', ← hlo_eq, ← hhi_eq, if_neg c1, if_pos c2]
          dsimp only; omega
        · rw [if_neg c2]
          obtain ⟨h2nlo, _⟩ := hC (not_le.mp c2)
          have h2hi'_le : 2 * (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k].getLast hne' ≤ rowLen n := by
            rw [hhi']; exact h2nlo
          rw [if_pos h2hi'_le, hlo', hhi']
          dsimp only; omega
    unfold srsWidthFull
    by_cases htr : t ≤ rowLen n
    · rw [if_pos htr]; exact hhalf t ht1 htr
    · rw [if_neg htr]
      have hu1 : 1 ≤ 2 * rowLen n + 1 - t := by omega
      have hu2 : 2 * rowLen n + 1 - t ≤ rowLen n := by omega
      rw [hhalf (2 * rowLen n + 1 - t) hu1 hu2]
      have hp_le_all : ∀ k (hk : k < (twoDenseBlocks n).length),
          (blockRun n (twoDenseBlocks n)[k]).2 ≤ 2 * rowLen n := by
        intro k hk
        have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
        obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
        have hlo_pos : 1 ≤ (twoDenseBlocks n)[k].head hne :=
          Nat.pos_of_dvd_of_pos ((hint _).mp (List.head_mem hne) |>.1) (by omega)
        have hhi_dvd := (hint _).mp (List.getLast_mem hne) |>.1
        have hnhi_pos : 1 ≤ n / (twoDenseBlocks n)[k].getLast hne := by
          have := Nat.mul_div_cancel' hhi_dvd
          rcases hq : n / (twoDenseBlocks n)[k].getLast hne with _ | q
          · rw [hq, mul_zero] at this; omega
          · omega
        rw [hrun_get k hk hne]
        split_ifs <;> dsimp only <;> omega
      constructor
      · rintro ⟨p, hp, hp1, hp2⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨b, hb, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
        obtain ⟨hs1, hs2⟩ := hrun_symm k hk
        have hle := hp_le_all k hk
        refine ⟨blockRun n ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk'),
          List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩, by omega, by omega⟩
      · rintro ⟨p, hp, hp1, hp2⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨b, hb, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
        obtain ⟨hs1, hs2⟩ := hrun_symm k hk
        have hle := hp_le_all k hk
        refine ⟨blockRun n ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk'),
          List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩, by omega, by omega⟩

/-! ### Section 7: Area formula for each block and proof of `main` -/

private lemma two_mul_dyckStaircase_diff {n d : ℕ} (hn : 1 ≤ n) (hdvd : d ∣ n)
    (h2d : 2 * d ≤ rowLen n) :
    2 * ((dyckStaircase n d : ℤ) - (dyckStaircase n (2 * d) : ℤ)) =
      (d : ℤ) + ((n / d : ℕ) : ℤ) + (if d % 2 = 1 then 1 else 0) -
        (if (n / d) % 2 = 1 then 1 else 0) := by
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hnd : n / d = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
  rw [hnd]
  have htri1 : d * (d + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr (by omega)
  have htri2 : (2 * d) * (2 * d + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr h2d
  have hq_ge : 2 * d + 1 ≤ q := by
    have hdiv_eq : (2 * d) * (2 * d + 1) / 2 = d * (2 * d + 1) := by
      have : (2 * d) * (2 * d + 1) = 2 * (d * (2 * d + 1)) := by ring
      omega
    have : d * (2 * d + 1) ≤ d * q := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hS1 : 2 * (dyckStaircase n d : ℤ) = 2 * (q : ℤ) - (d : ℤ) + (if d % 2 = 1 then 1 else 0) := by
    unfold dyckStaircase
    rw [if_neg (by omega)]
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hmod : d % 2 = 0 := by omega
      rw [if_neg (by omega)]
      have hdt : d = 2 * t := by omega
      have hdiv_tri : d * (d - 1) / 2 = t * (2 * t - 1) := by
        have : d * (d - 1) = 2 * (t * (2 * t - 1)) := by rw [hdt]; ring
        omega
      have hsub : n - d * (d - 1) / 2 = d * (q - t) + t := by
        rw [hdiv_tri, hq]
        have h1 : t * (2 * t - 1) + t = d * t := by
          cases t with
          | zero => omega
          | succ u =>
              rw [hdt]
              have : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
              rw [this]; ring
        have h2 : d * (q - t) + d * t = d * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      rw [hsub, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : t < d), add_zero]
      omega
    · have hmod : d % 2 = 1 := by omega
      rw [if_pos hmod]
      have hdiv_tri : d * (d - 1) / 2 = d * t := by
        have : d * (d - 1) = 2 * (d * t) := by rw [ht]; simp only [Nat.add_sub_cancel]; ring
        omega
      have hsub : n - d * (d - 1) / 2 = d * (q - t) := by
        rw [hdiv_tri, hq, ← Nat.mul_sub]
      rw [hsub, Nat.mul_div_cancel_left (q - t) (by omega)]
      omega
  have hS2 : 2 * (dyckStaircase n (2 * d) : ℤ) =
      (q : ℤ) - 2 * (d : ℤ) + (if q % 2 = 1 then 1 else 0) := by
    unfold dyckStaircase
    rw [if_neg (by omega)]
    have hdiv_tri : (2 * d) * (2 * d - 1) / 2 = d * (2 * d - 1) := by
      have : (2 * d) * (2 * d - 1) = 2 * (d * (2 * d - 1)) := by ring
      omega
    rw [hdiv_tri, hq, ← Nat.mul_sub]
    have hdiv_eq : d * (q - (2 * d - 1)) / (2 * d) = (q - (2 * d - 1)) / 2 := by
      rw [mul_comm 2 d, Nat.mul_div_mul_left _ _ (by omega)]
    rw [hdiv_eq]
    rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [if_neg (by omega)]; omega
    · rw [if_pos (by omega)]; omega
  linarith

private lemma odd_indicator_cancel_block {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < (twoDenseBlocks n).length) :
    ((twoDenseBlocks n)[k]).toFinset.sum (fun d => (if d % 2 = 1 then (1 : ℤ) else 0) -
      (if (n / d) % 2 = 1 then (1 : ℤ) else 0)) = 0 := by
  have hb_mem : (twoDenseBlocks n)[k] ∈ twoDenseBlocks n := List.getElem_mem hk
  obtain ⟨hnm, hm_odd, hm0⟩ := two_adic_decomp hn
  set e := n.factorization 2
  set m := n / 2 ^ e
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun d _ => 2 ^ (e - d.factorization 2) * (d / 2 ^ d.factorization 2))
    ?_ ?_ ?_ ?_
  · intro d hd
    rw [List.mem_toFinset] at hd ⊢
    have hspec := twoDenseBlocks_spec n
    have hds : d ∈ sortedDivisors n := by rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd⟩
    rw [mem_sortedDivisors hn, Nat.mem_divisors] at hds
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hds.1 (by omega)
    obtain ⟨hdu, hu_odd, _⟩ := two_adic_decomp hd_pos
    set j := d.factorization 2
    set u := d / 2 ^ j
    have hj_le : j ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (dvd_trans (Nat.ordProj_dvd d 2) hds.1)
    have hcop : Nat.Coprime u (2 ^ e) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rintro ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega)).symm
    have hu_dvd_m : u ∣ m := hcop.dvd_of_dvd_mul_left
      (hnm ▸ dvd_trans ⟨2 ^ j, by rw [mul_comm, ← hdu]⟩ hds.1)
    have hu_in : u ∈ (twoDenseBlocks n)[k] := (block_two_pow_iff hn hk hj_le hu_dvd_m).mp (hdu ▸ hd)
    exact (block_two_pow_iff hn hk (by omega) hu_dvd_m).mpr hu_in
  · intro d1 hd1 d2 hd2 heq
    rw [List.mem_toFinset] at hd1 hd2
    have hspec := twoDenseBlocks_spec n
    have hd1s : d1 ∈ sortedDivisors n := by rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd1⟩
    have hd2s : d2 ∈ sortedDivisors n := by rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd2⟩
    rw [mem_sortedDivisors hn, Nat.mem_divisors] at hd1s hd2s
    have hd1_pos : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hd1s.1 (by omega)
    have hd2_pos : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hd2s.1 (by omega)
    obtain ⟨hd1u, hu1_odd, _⟩ := two_adic_decomp hd1_pos
    obtain ⟨hd2u, hu2_odd, _⟩ := two_adic_decomp hd2_pos
    have hj1_le : d1.factorization 2 ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (dvd_trans (Nat.ordProj_dvd d1 2) hd1s.1)
    have hj2_le : d2.factorization 2 ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (dvd_trans (Nat.ordProj_dvd d2 2) hd2s.1)
    have hu1_dvd : d1 / 2 ^ d1.factorization 2 ∣ m := by
      have hcop : Nat.Coprime (d1 / 2 ^ d1.factorization 2) (2 ^ e) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          rintro ⟨t, ht⟩; rcases hu1_odd with ⟨s, hs⟩; omega)).symm
      exact hcop.dvd_of_dvd_mul_left (hnm ▸ dvd_trans ⟨2 ^ d1.factorization 2, by rw [mul_comm, ← hd1u]⟩ hd1s.1)
    have hu2_dvd : d2 / 2 ^ d2.factorization 2 ∣ m := by
      have hcop : Nat.Coprime (d2 / 2 ^ d2.factorization 2) (2 ^ e) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          rintro ⟨t, ht⟩; rcases hu2_odd with ⟨s, hs⟩; omega)).symm
      exact hcop.dvd_of_dvd_mul_left (hnm ▸ dvd_trans ⟨2 ^ d2.factorization 2, by rw [mul_comm, ← hd2u]⟩ hd2s.1)
    have hp1 : (e - d1.factorization 2, d1 / 2 ^ d1.factorization 2) ∈
        Finset.range (e + 1) ×ˢ Nat.divisors m := by
      simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
      exact ⟨by omega, hu1_dvd, hm0⟩
    have hp2 : (e - d2.factorization 2, d2 / 2 ^ d2.factorization 2) ∈
        Finset.range (e + 1) ×ˢ Nat.divisors m := by
      simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
      exact ⟨by omega, hu2_dvd, hm0⟩
    have hpair := two_adic_inj (e := e) hm_odd hp1 hp2 heq
    have hfst : e - d1.factorization 2 = e - d2.factorization 2 := congrArg Prod.fst hpair
    have hsnd : d1 / 2 ^ d1.factorization 2 = d2 / 2 ^ d2.factorization 2 := congrArg Prod.snd hpair
    have hfac : d1.factorization 2 = d2.factorization 2 := by omega
    rw [hd1u, hd2u, hsnd, hfac]
  · intro d hd
    rw [List.mem_toFinset] at hd
    have hspec := twoDenseBlocks_spec n
    have hds : d ∈ sortedDivisors n := by rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd⟩
    rw [mem_sortedDivisors hn, Nat.mem_divisors] at hds
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hds.1 (by omega)
    obtain ⟨hdu, hu_odd, _⟩ := two_adic_decomp hd_pos
    set j := d.factorization 2
    set u := d / 2 ^ j
    have hj_le : j ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (dvd_trans (Nat.ordProj_dvd d 2) hds.1)
    have hcop : Nat.Coprime u (2 ^ e) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rintro ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega)).symm
    have hu_dvd_m : u ∣ m := hcop.dvd_of_dvd_mul_left
      (hnm ▸ dvd_trans ⟨2 ^ j, by rw [mul_comm, ← hdu]⟩ hds.1)
    have hu_in : u ∈ (twoDenseBlocks n)[k] := (block_two_pow_iff hn hk hj_le hu_dvd_m).mp (hdu ▸ hd)
    set d' := 2 ^ (e - j) * u
    have hd'_in : d' ∈ ((twoDenseBlocks n)[k]).toFinset := by
      rw [List.mem_toFinset]
      exact (block_two_pow_iff hn hk (by omega) hu_dvd_m).mpr hu_in
    have hd'_fac : d'.factorization 2 = e - j := by
      have hu_ne : u ≠ 0 := by intro h0; rcases hu_odd with ⟨s, hs⟩; omega
      rw [Nat.factorization_mul (by positivity) hu_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have hu_f : u.factorization 2 = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        refine Or.inr (Or.inl ?_)
        rintro ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega
      omega
    have hd'_div : d' / 2 ^ d'.factorization 2 = u := by
      rw [hd'_fac, Nat.mul_div_cancel_left u (by positivity)]
    refine ⟨d', hd'_in, ?_⟩
    rw [hd'_div, hd'_fac, show e - (e - j) = j by omega]
    exact hdu.symm
  · intro d hd
    rw [List.mem_toFinset] at hd
    have hspec := twoDenseBlocks_spec n
    have hds : d ∈ sortedDivisors n := by rw [← hspec.1, List.mem_flatten]; exact ⟨_, hb_mem, hd⟩
    rw [mem_sortedDivisors hn, Nat.mem_divisors] at hds
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hds.1 (by omega)
    obtain ⟨hdu, hu_odd, _⟩ := two_adic_decomp hd_pos
    set j := d.factorization 2
    set u := d / 2 ^ j
    have hj_le : j ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (dvd_trans (Nat.ordProj_dvd d 2) hds.1)
    have hcop : Nat.Coprime u (2 ^ e) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rintro ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega)).symm
    have hu_dvd_m : u ∣ m := hcop.dvd_of_dvd_mul_left
      (hnm ▸ dvd_trans ⟨2 ^ j, by rw [mul_comm, ← hdu]⟩ hds.1)
    set d' := 2 ^ (e - j) * u
    have hnd' : n / d' = 2 ^ j * (m / u) := by
      have hpow : 2 ^ e = 2 ^ (e - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj_le]
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd_m (Nat.pos_of_ne_zero hm0)
      obtain ⟨q, hq⟩ := hu_dvd_m
      have hmu : m / u = q := by
        rw [hq, Nat.mul_div_cancel_left q hu_pos]
      rw [hmu, hnm, hpow, hq]
      have heq : 2 ^ (e - j) * 2 ^ j * (u * q) = (2 ^ (e - j) * u) * (2 ^ j * q) := by ring
      rw [heq, Nat.mul_div_cancel_left _ (Nat.mul_pos (by positivity) hu_pos)]
    have hmu_odd : Odd (m / u) := odd_of_dvd_odd (Nat.div_dvd_of_dvd hu_dvd_m) hm_odd
    have hdu' : d = 2 ^ j * u := hdu
    have hiff : d % 2 = 1 ↔ (n / d') % 2 = 1 := by
      rw [hnd']
      cases hj : j with
      | zero =>
          simp only [pow_zero, one_mul]
          have hd_odd : d % 2 = 1 := by
            have : d = u := by simpa [hj] using hdu'
            rw [this]; exact Nat.odd_iff.mp hu_odd
          have hq_odd : (m / u) % 2 = 1 := Nat.odd_iff.mp hmu_odd
          simp [hd_odd, hq_odd]
      | succ j' =>
          have hd_ev : d % 2 = 0 := by
            have : d = 2 * (2 ^ j' * u) := by rw [hdu', hj, pow_succ]; ring
            omega
          have hq_ev : (2 ^ (j' + 1) * (m / u)) % 2 = 0 := by
            have : 2 ^ (j' + 1) * (m / u) = 2 * (2 ^ j' * (m / u)) := by rw [pow_succ]; ring
            omega
          omega
    by_cases hc : d % 2 = 1
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma block_half_area {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < (twoDenseBlocks n).length)
    (hne : (twoDenseBlocks n)[k] ≠ [] := ((twoDenseBlocks_spec n).2.1 _ (List.getElem_mem hk)).1)
    (h2hi : 2 * (twoDenseBlocks n)[k].getLast hne ≤ rowLen n) :
    2 * srsPartArea n ((twoDenseBlocks n)[k].head hne) (2 * (twoDenseBlocks n)[k].getLast hne - 1) =
      ((twoDenseBlocks n)[k].sum : ℤ) + (((twoDenseBlocks n)[k].map fun d => n / d).sum : ℤ) := by
  have hb_mem : (twoDenseBlocks n)[k] ∈ twoDenseBlocks n := List.getElem_mem hk
  obtain ⟨hint, hgap_lo, hgap_hi⟩ := block_interval_and_gaps hn hk
  have hlo_pos : 1 ≤ (twoDenseBlocks n)[k].head hne :=
    Nat.pos_of_dvd_of_pos ((hint _).mp (List.head_mem hne) |>.1) (by omega)
  have hhi_pos : 1 ≤ (twoDenseBlocks n)[k].getLast hne :=
    Nat.pos_of_dvd_of_pos ((hint _).mp (List.getLast_mem hne) |>.1) (by omega)
  have hlo_le_hi : (twoDenseBlocks n)[k].head hne ≤ (twoDenseBlocks n)[k].getLast hne :=
    block_head_le_all hb_mem hne (List.getLast_mem hne)
  unfold srsPartArea
  rw [if_neg (by omega), sub_zero]
  have hterm : ∀ j ∈ Finset.Icc ((twoDenseBlocks n)[k].head hne) (2 * (twoDenseBlocks n)[k].getLast hne - 1),
      (dyckLegFull n j : ℤ) * srsWidthFull n j =
      ((dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) *
        ((twoDenseBlocks n)[k]).toFinset.sum (fun d => if d ≤ j ∧ j < 2 * d then (1 : ℤ) else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjr : j ≤ rowLen n := by omega
    unfold dyckLegFull srsWidthFull
    rw [if_pos hjr, if_pos hjr]
    have hleg : (dyckLegHalf n j : ℤ) = (dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ) := by
      unfold dyckLegHalf
      have hle : dyckStaircase n (j + 1) ≤ dyckStaircase n j := by
        by_cases hjr' : j = rowLen n
        · rw [hjr', dyckStaircase_gt_rowLen (by omega)]; exact Nat.zero_le _
        · unfold dyckStaircase
          have htri1 : j * (j + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr hjr
          have htri2 : (j + 1) * (j + 1 + 1) / 2 ≤ n := tri_le_iff_le_rowLen.mpr (by omega)
          rw [if_neg (by omega), if_neg (by omega)]
          have hts1 := tri_sub_add j (by omega)
          have hsimp : j + 1 - 1 = j := by omega
          rw [hsimp]
          have he1 : 2 ∣ j * (j - 1) := by
            cases j with | zero => omega | succ t => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self t).two_dvd
          have he2 : 2 ∣ (j + 1) * j := by simpa [Nat.mul_comm] using (Nat.even_mul_succ_self j).two_dvd
          have hdiff : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
            have : (j + 1) * j = j * (j + 1) := mul_comm _ _
            omega
          rw [Nat.le_div_iff_mul_le (by omega : 0 < j)]
          have hstep1 : (n - (j + 1) * j / 2) / (j + 1) * j ≤
              (n - (j + 1) * j / 2) / (j + 1) * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
          have hstep2 : (n - (j + 1) * j / 2) / (j + 1) * (j + 1) ≤ n - (j + 1) * j / 2 :=
            Nat.div_mul_le_self _ _
          omega
      exact Int.ofNat_sub hle
    rw [hleg, srsWidthHalf_eq_divisors_card hn hjr]
    congr 1
    have hset : (Nat.divisors n).filter (fun d => j / 2 < d ∧ d ≤ j) =
        ((twoDenseBlocks n)[k]).toFinset.filter (fun d => d ≤ j ∧ j < 2 * d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset]
      constructor
      · rintro ⟨⟨hd, _⟩, h1, h2⟩
        refine ⟨(hint d).mpr ⟨hd, ?_, ?_⟩, h2, by omega⟩
        · by_contra hlt; have := hgap_lo d hd (not_le.mp hlt); omega
        · by_contra hgt; have := hgap_hi d hd (not_le.mp hgt); omega
      · rintro ⟨hdb, h1, h2⟩
        exact ⟨⟨(hint d).mp hdb |>.1, by omega⟩, by omega, h1⟩
    rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)]
  rw [Finset.sum_comm]
  have htele : ∀ d ∈ ((twoDenseBlocks n)[k]).toFinset,
      (Finset.Icc ((twoDenseBlocks n)[k].head hne) (2 * (twoDenseBlocks n)[k].getLast hne - 1)).sum
        (fun j => ((dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) *
          (if d ≤ j ∧ j < 2 * d then (1 : ℤ) else 0)) =
      (dyckStaircase n d : ℤ) - (dyckStaircase n (2 * d) : ℤ) := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have hdb := (hint d).mp hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb.1 (by omega)
    have hfilt : (Finset.Icc ((twoDenseBlocks n)[k].head hne)
        (2 * (twoDenseBlocks n)[k].getLast hne - 1)).filter (fun j => d ≤ j ∧ j < 2 * d) =
        Finset.Icc d (2 * d - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hsum_eq : (Finset.Icc ((twoDenseBlocks n)[k].head hne)
        (2 * (twoDenseBlocks n)[k].getLast hne - 1)).sum
        (fun j => ((dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) *
          (if d ≤ j ∧ j < 2 * d then (1 : ℤ) else 0)) =
        (Finset.Icc d (2 * d - 1)).sum (fun j => (dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum_eq]
    have htel_aux : ∀ m : ℕ,
        (Finset.Icc d (d + m)).sum (fun j => (dyckStaircase n j : ℤ) - (dyckStaircase n (j + 1) : ℤ)) =
        (dyckStaircase n d : ℤ) - (dyckStaircase n (d + m + 1) : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hI : Finset.Icc d (d + (m + 1)) = insert (d + (m + 1)) (Finset.Icc d (d + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih]
          have : d + m + 1 = d + (m + 1) := by omega
          rw [this]; ring
    have heq1 : 2 * d - 1 = d + (d - 1) := by omega
    have heq2 : d + (d - 1) + 1 = 2 * d := by omega
    rw [heq1, htel_aux (d - 1), heq2]
  rw [Finset.sum_congr rfl htele, Finset.mul_sum]
  have h2term : ∀ d ∈ ((twoDenseBlocks n)[k]).toFinset,
      2 * ((dyckStaircase n d : ℤ) - (dyckStaircase n (2 * d) : ℤ)) =
      ((d : ℤ) + ((n / d : ℕ) : ℤ)) +
        ((if d % 2 = 1 then (1 : ℤ) else 0) - (if (n / d) % 2 = 1 then (1 : ℤ) else 0)) := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have hdb := (hint d).mp hd
    have := two_mul_dyckStaircase_diff hn hdb.1 (by omega)
    linarith
  rw [Finset.sum_congr rfl h2term, Finset.sum_add_distrib, odd_indicator_cancel_block hn hk, add_zero,
    Finset.sum_add_distrib]
  have hb_nd : ((twoDenseBlocks n)[k]).Nodup := block_nodup hb_mem
  have hs1 : ((twoDenseBlocks n)[k]).toFinset.sum (fun d => (d : ℤ)) = (((twoDenseBlocks n)[k]).sum : ℤ) := by
    rw [List.sum_toFinset _ hb_nd]; simp
  have hs2 : ((twoDenseBlocks n)[k]).toFinset.sum (fun d => ((n / d : ℕ) : ℤ)) =
      ((((twoDenseBlocks n)[k]).map fun d => n / d).sum : ℤ) := by
    rw [List.sum_toFinset _ hb_nd, Nat.cast_list_sum, List.map_map]
    rfl
  rw [hs1, hs2]

private lemma srsPartArea_mirror {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ rowLen n) :
    srsPartArea n (2 * rowLen n + 1 - b) (2 * rowLen n + 1 - a) = srsPartArea n a b := by
  unfold srsPartArea
  rw [if_neg (by omega), if_neg (by omega), sub_zero, sub_zero]
  refine Finset.sum_bij (fun j _ => 2 * rowLen n + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨2 * rowLen n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj
    unfold dyckLegFull srsWidthFull
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]

private lemma sum_a237270Row_eq_sigma {n : ℕ} (hn : 1 ≤ n) :
    (a237270Row n).sum = (sigma n : ℤ) := by
  have hr1 : 1 ≤ rowLen n := tri_le_iff_le_rowLen.mp (by omega : 1 * (1 + 1) / 2 ≤ n)
  set runs := collectPosRuns (srsWidthFull n) 1 (2 * rowLen n) none
  unfold a237270Row
  change (runs.map fun p => srsPartArea n p.1 p.2).sum = (sigma n : ℤ)
  have hmap_sub : (runs.map fun p => srsPartArea n p.1 p.2).sum =
      (runs.map fun p => (Finset.Icc p.1 p.2).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j).sum -
      (runs.map fun p => if p.1 ≤ rowLen n ∧ rowLen n < p.2 then srsWidthHalf n (rowLen n) else 0).sum := by
    have hsub : ∀ L : List (ℕ × ℕ),
        (L.map fun p => srsPartArea n p.1 p.2).sum =
        (L.map fun p => (Finset.Icc p.1 p.2).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j).sum -
        (L.map fun p => if p.1 ≤ rowLen n ∧ rowLen n < p.2 then srsWidthHalf n (rowLen n) else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          unfold srsPartArea
          ring
    exact hsub runs
  rw [hmap_sub]
  have hruns_spec : RunsSpec (srsWidthFull n) 1 (2 * rowLen n) runs := by
    have haux : ∀ (rem j : ℕ) (cur : Option (ℕ × ℕ)), 1 ≤ j →
        (match cur with
         | none => True
         | some (a, b) => b + 1 = j ∧ 1 ≤ a ∧ a ≤ b ∧ ∀ t, a ≤ t → t ≤ b → 0 < srsWidthFull n t) →
        RunsSpec (srsWidthFull n) (match cur with | none => j | some (a, _) => a) (j + rem - 1)
          (collectPosRuns (srsWidthFull n) j rem cur) := by
      intro rem
      induction rem with
      | zero =>
          intro j cur hj1 hcur
          cases cur with
          | none =>
              simp only [collectPosRuns, RunsSpec, List.not_mem_nil, false_implies, forall_const,
                List.isChain_nil, true_and, false_and, exists_false, iff_false]
              intro t ht1 ht2; omega
          | some p =>
              rcases p with ⟨a, b⟩
              rcases hcur with ⟨hbj, ha1, hab, hpos⟩
              simp only [collectPosRuns, RunsSpec, List.mem_singleton, forall_eq,
                List.isChain_singleton, true_and, exists_eq_left]
              refine ⟨⟨le_refl a, hab, by omega⟩, fun t ht1 ht2 => ?_⟩
              have ht_le_b : t ≤ b := by omega
              exact ⟨fun _ => ⟨ht1, ht_le_b⟩, fun _ => hpos t ht1 ht_le_b⟩
      | succ rem ih =>
          intro j cur hj1 hcur
          have hhi : j + (rem + 1) - 1 = j + rem := by omega
          cases cur with
          | none =>
              simp only [collectPosRuns]
              by_cases hf : 0 < srsWidthFull n j
              · rw [if_pos hf]
                have := ih (j + 1) (some (j, j)) (by omega) ⟨rfl, hj1, le_refl j, fun t h1 h2 => by
                  have htj : t = j := by omega
                  subst t
                  exact hf⟩
                simpa [show j + 1 + rem - 1 = j + rem by omega, hhi] using this
              · rw [if_neg hf]
                have hih := ih (j + 1) none (by omega) trivial
                dsimp only at hih
                have hhi' : j + 1 + rem - 1 = j + rem := by omega
                rw [hhi'] at hih
                rw [hhi]
                refine ⟨fun p hp => ?_, hih.2.1, fun t ht1 ht2 => ?_⟩
                · have := hih.1 p hp; exact ⟨by omega, this.2.1, this.2.2⟩
                · by_cases htj : t = j
                  · subst t
                    constructor
                    · intro h; exact absurd h hf
                    · rintro ⟨p, hp, h1, h2⟩; have := hih.1 p hp; omega
                  · exact hih.2.2 t (by omega) ht2
          | some p =>
              rcases p with ⟨a, b⟩
              rcases hcur with ⟨hbj, ha1, hab, hpos⟩
              simp only [collectPosRuns]
              by_cases hf : 0 < srsWidthFull n j
              · rw [if_pos hf]
                have := ih (j + 1) (some (a, j)) (by omega) ⟨rfl, ha1, by omega, fun t h1 h2 => by
                  by_cases htj : t = j
                  · subst t; exact hf
                  · exact hpos t h1 (by omega)⟩
                simpa [show j + 1 + rem - 1 = j + rem by omega, hhi] using this
              · rw [if_neg hf]
                have hih := ih (j + 1) none (by omega) trivial
                dsimp only at hih
                have hhi' : j + 1 + rem - 1 = j + rem := by omega
                rw [hhi'] at hih
                rw [hhi]
                refine ⟨?_, ?_, ?_⟩
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨le_refl a, hab, by omega⟩
                  · have := hih.1 q hq'; exact ⟨by omega, this.2.1, this.2.2⟩
                · cases hr : collectPosRuns (srsWidthFull n) (j + 1) rem none with
                  | nil => exact List.isChain_singleton (a, b)
                  | cons q qs =>
                      rw [hr] at hih
                      rw [List.isChain_cons_cons]
                      have hq := hih.1 q (List.mem_cons_self ..)
                      exact ⟨by omega, hih.2.1⟩
                · intro t ht1 ht2
                  by_cases htb : t ≤ b
                  · constructor
                    · intro _; exact ⟨(a, b), List.mem_cons_self .., ht1, htb⟩
                    · intro _; exact hpos t ht1 htb
                  · by_cases htj : t = j
                    · subst t
                      constructor
                      · intro h; exact absurd h hf
                      · rintro ⟨q, hq, h1, h2⟩
                        rcases List.mem_cons.mp hq with rfl | hq'
                        · omega
                        · have := hih.1 q hq'; omega
                    · rw [hih.2.2 t (by omega) ht2]
                      constructor
                      · rintro ⟨q, hq, h1, h2⟩; exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
                      · rintro ⟨q, hq, h1, h2⟩
                        rcases List.mem_cons.mp hq with rfl | hq'
                        · omega
                        · exact ⟨q, hq', h1, h2⟩
    simpa [runs, show 1 + 2 * rowLen n - 1 = 2 * rowLen n by omega] using
      haux (2 * rowLen n) 1 none (le_refl 1) trivial
  have hpw_r : runs.Pairwise (fun a b => a.2 + 1 < b.1) := by
    have haux : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1 ≤ x.2) →
        L.IsChain (fun a b => a.2 + 1 < b.1) → L.Pairwise (fun a b => a.2 + 1 < b.1) := by
      intro L hle hc
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
          rw [List.pairwise_cons]
          refine ⟨?_, ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hc.tail⟩
          intro y hy
          cases xs with
          | nil => simp at hy
          | cons z zs =>
              rw [List.isChain_cons_cons] at hc
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hc.1
              · have hz := ih (fun w hw => hle w (List.mem_cons_of_mem _ hw)) hc.2
                rw [List.pairwise_cons] at hz
                have := hz.1 y hy'; have := hle z (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                omega
    exact haux runs (fun x hx => (hruns_spec.1 x hx).2.1) hruns_spec.2.1
  have hsum_runs : (runs.map fun p => (Finset.Icc p.1 p.2).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j).sum =
      (Finset.Icc 1 (2 * rowLen n)).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j := by
    have hdisj : ∀ j ∈ Finset.Icc 1 (2 * rowLen n),
        (runs.map fun p => if p.1 ≤ j ∧ j ≤ p.2 then (dyckLegFull n j : ℤ) * srsWidthFull n j else 0).sum =
        (dyckLegFull n j : ℤ) * srsWidthFull n j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hpw_disj : ∀ (L : List (ℕ × ℕ)),
          (∀ p ∈ L, ¬(p.1 ≤ j ∧ j ≤ p.2)) →
          (L.map fun p => if p.1 ≤ j ∧ j ≤ p.2 then (dyckLegFull n j : ℤ) * srsWidthFull n j else 0).sum = 0 := by
        intro L hno
        induction L with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, if_neg (hno p (List.mem_cons_self ..)), zero_add]
            exact ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
      have hnonneg : 0 ≤ srsWidthFull n j := by
        unfold srsWidthFull
        by_cases hjr : j ≤ rowLen n
        · rw [if_pos hjr, srsWidthHalf_eq_divisors_card hn hjr]; exact Nat.cast_nonneg _
        · rw [if_neg hjr, srsWidthHalf_eq_divisors_card hn (by omega)]; exact Nat.cast_nonneg _
      by_cases hf : 0 < srsWidthFull n j
      · obtain ⟨p0, hp0, hj1, hj2⟩ := (hruns_spec.2.2 j hj.1 hj.2).mp hf
        have huniq : ∀ (L : List (ℕ × ℕ)),
            L.Pairwise (fun a b => a.2 + 1 < b.1) →
            (∃ p ∈ L, p.1 ≤ j ∧ j ≤ p.2) →
            (L.map fun p => if p.1 ≤ j ∧ j ≤ p.2 then (dyckLegFull n j : ℤ) * srsWidthFull n j else 0).sum =
              (dyckLegFull n j : ℤ) * srsWidthFull n j := by
          intro L hpw hex
          induction L with
          | nil => simp at hex
          | cons p ps ih =>
              rw [List.pairwise_cons] at hpw
              simp only [List.map_cons, List.sum_cons]
              by_cases hpj : p.1 ≤ j ∧ j ≤ p.2
              · rw [if_pos hpj, hpw_disj ps (fun q hq => by have := hpw.1 q hq; omega), add_zero]
              · rw [if_neg hpj, zero_add]
                rcases hex with ⟨q, hq, hq1, hq2⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact absurd ⟨hq1, hq2⟩ hpj
                · exact ih hpw.2 ⟨q, hq', hq1, hq2⟩
        exact huniq runs hpw_r ⟨p0, hp0, hj1, hj2⟩
      · have hzero : srsWidthFull n j = 0 := by omega
        rw [hzero, mul_zero]
        have hno : ∀ p ∈ runs, ¬(p.1 ≤ j ∧ j ≤ p.2) := by
          intro p hp hmem
          exact hf ((hruns_spec.2.2 j hj.1 hj.2).mpr ⟨p, hp, hmem.1, hmem.2⟩)
        exact List.sum_eq_zero (fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩; rw [if_neg (hno p hp)])
    rw [← Finset.sum_congr rfl hdisj]
    have hswap : ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rowLen n) →
        (Finset.Icc 1 (2 * rowLen n)).sum (fun j => (L.map fun p => if p.1 ≤ j ∧ j ≤ p.2 then (dyckLegFull n j : ℤ) * srsWidthFull n j else 0).sum) =
        (L.map fun p => (Finset.Icc p.1 p.2).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          congr 1
          rw [← Finset.sum_filter]
          congr 1
          have hp := hL p (List.mem_cons_self ..)
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    exact (hswap runs hruns_spec.1).symm
  have hfull_eq : (Finset.Icc 1 (2 * rowLen n)).sum (fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j) =
      2 * (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegHalf n j : ℤ) * srsWidthHalf n j) := by
    have hsplit_Icc : Finset.Icc 1 (2 * rowLen n) =
        Finset.Icc 1 (rowLen n) ∪ Finset.Icc (rowLen n + 1) (2 * rowLen n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (rowLen n)) (Finset.Icc (rowLen n + 1) (2 * rowLen n)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_Icc, Finset.sum_union hdisj]
    have hleft : (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j) =
        (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegHalf n j : ℤ) * srsWidthHalf n j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj; unfold dyckLegFull srsWidthFull; rw [if_pos hj.2, if_pos hj.2]
    have hright : (Finset.Icc (rowLen n + 1) (2 * rowLen n)).sum (fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j) =
        (Finset.Icc 1 (rowLen n)).sum (fun j => (dyckLegHalf n j : ℤ) * srsWidthHalf n j) := by
      refine Finset.sum_bij (fun j _ => 2 * rowLen n + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨2 * rowLen n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        unfold dyckLegFull srsWidthFull; rw [if_neg (by omega), if_neg (by omega)]
    rw [hleft, hright]; ring
  have hcorr : (runs.map fun p => if p.1 ≤ rowLen n ∧ rowLen n < p.2 then srsWidthHalf n (rowLen n) else 0).sum =
      srsWidthHalf n (rowLen n) := by
    have hnonneg : 0 ≤ srsWidthHalf n (rowLen n) := by
      rw [srsWidthHalf_eq_divisors_card hn (le_refl _)]; exact Nat.cast_nonneg _
    by_cases hpos : 0 < srsWidthHalf n (rowLen n)
    · have hfr : 0 < srsWidthFull n (rowLen n) := by
        unfold srsWidthFull; rw [if_pos (le_refl _)]; exact hpos
      have hfr1 : 0 < srsWidthFull n (rowLen n + 1) := by
        unfold srsWidthFull; rw [if_neg (by omega)]
        simpa [show 2 * rowLen n + 1 - (rowLen n + 1) = rowLen n by omega] using hpos
      obtain ⟨p0, hp0, hp0_1, hp0_2⟩ := (hruns_spec.2.2 (rowLen n) hr1 (by omega)).mp hfr
      obtain ⟨p1, hp1, hp1_1, hp1_2⟩ := (hruns_spec.2.2 (rowLen n + 1) (by omega) (by omega)).mp hfr1
      have hp01 : p0 = p1 := by
        by_contra hne
        have haux : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.2 + 1 < b.1) →
            p0 ∈ L → p1 ∈ L → p0 ≠ p1 → p0.2 + 1 < p1.1 ∨ p1.2 + 1 < p0.1 := by
          intro L hpw h1 h2 hne'
          induction L with
          | nil => simp at h1
          | cons x xs ih =>
              rw [List.pairwise_cons] at hpw
              rcases List.mem_cons.mp h1 with rfl | h1'
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact absurd rfl hne'
                · exact Or.inl (hpw.1 p1 h2')
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact Or.inr (hpw.1 p0 h1')
                · exact ih hpw.2 h1' h2'
        rcases haux runs hpw_r hp0 hp1 hne with h | h <;> omega
      subst hp01
      have huniq : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.2 + 1 < b.1) →
          (∃ p ∈ L, p.1 ≤ rowLen n ∧ rowLen n < p.2) →
          (L.map fun p => if p.1 ≤ rowLen n ∧ rowLen n < p.2 then srsWidthHalf n (rowLen n) else 0).sum =
            srsWidthHalf n (rowLen n) := by
        intro L hpw hex
        induction L with
        | nil => simp at hex
        | cons p ps ih =>
            rw [List.pairwise_cons] at hpw
            simp only [List.map_cons, List.sum_cons]
            by_cases hpc : p.1 ≤ rowLen n ∧ rowLen n < p.2
            · rw [if_pos hpc]
              have hzero : (ps.map fun q => if q.1 ≤ rowLen n ∧ rowLen n < q.2 then srsWidthHalf n (rowLen n) else 0).sum = 0 :=
                List.sum_eq_zero (fun x hx => by
                  rw [List.mem_map] at hx; rcases hx with ⟨q, hq, rfl⟩
                  have := hpw.1 q hq; rw [if_neg (by omega)])
              rw [hzero, add_zero]
            · rw [if_neg hpc, zero_add]
              rcases hex with ⟨q, hq, hq1, hq2⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact absurd ⟨hq1, hq2⟩ hpc
              · exact ih hpw.2 ⟨q, hq', hq1, hq2⟩
      exact huniq runs hpw_r ⟨p0, hp0, hp0_1, by omega⟩
    · have hzero : srsWidthHalf n (rowLen n) = 0 := by omega
      rw [hzero]
      exact List.sum_eq_zero (fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; split_ifs <;> rfl)
  rw [hsum_runs, hfull_eq, hcorr, total_srs_area_eq_sigma hn]

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      (a384149Row n).length = (a237270Row n).length ∧
      (∀ k : ℕ, k < (a384149Row n).length →
        2 * (a237270Row n).getD k 0 =
          ((a384149Row n).getD k 0 : ℤ) + ((a384149Row n).reverse.getD k 0 : ℤ)) ∧
      (∀ k : ℕ, k < (a384149Row n).length →
        (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * a038712 n ∧
        (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * (sigma n / sigmaOdd n) ∧
        sigmaOdd n ∣ sigma n) := by
  intro n hn
  have hspec := twoDenseBlocks_spec n
  have hruns : collectPosRuns (srsWidthFull n) 1 (2 * rowLen n) none =
      (twoDenseBlocks n).map (blockRun n) :=
    collectPosRuns_eq_blockRuns hn
  have hlen : (a384149Row n).length = (a237270Row n).length := by
    unfold a384149Row a237270Row
    rw [hruns, List.length_map, List.length_map, List.length_map]
  have hnonmid : ∀ k (hk : k < (twoDenseBlocks n).length)
      (hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1),
      ¬((twoDenseBlocks n)[k].head hne ≤ rowLen n ∧ rowLen n < 2 * (twoDenseBlocks n)[k].getLast hne) →
      2 * (a237270Row n).getD k 0 =
        ((a384149Row n).getD k 0 : ℤ) + ((a384149Row n).reverse.getD k 0 : ℤ) := by
    intro k hk hne hnotmid
    have ha23 : (a237270Row n).getD k 0 =
        srsPartArea n (blockRun n (twoDenseBlocks n)[k]).1 (blockRun n (twoDenseBlocks n)[k]).2 := by
      unfold a237270Row
      rw [hruns, List.map_map]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some, Function.comp_apply]
    have ha38 : (a384149Row n).getD k 0 = (twoDenseBlocks n)[k].sum := by
      unfold a384149Row
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some]
    have ha38_rev : (a384149Row n).reverse.getD k 0 = ((twoDenseBlocks n)[k].map (fun d => n / d)).sum := by
      rw [a384149Row_reverse_getD hn hk]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [ha23, ha38, ha38_rev]
    unfold blockRun
    rw [headD_eq_head hne, getLastD_eq_getLast hne]
    by_cases h2hi : 2 * (twoDenseBlocks n)[k].getLast hne ≤ rowLen n
    · rw [if_pos h2hi]
      exact block_half_area hn hk hne h2hi
    · have hr_lt : rowLen n < (twoDenseBlocks n)[k].head hne := by omega
      rw [if_neg h2hi, if_neg (by omega)]
      have hk' : (twoDenseBlocks n).length - 1 - k < (twoDenseBlocks n).length := by omega
      have hne' : (twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk' ≠ [] :=
        (hspec.2.1 _ (List.getElem_mem hk')).1
      obtain ⟨hbk', hlo', hhi'⟩ := symm_block_endpoints hn hk
      obtain ⟨_, _, hC⟩ := block_pos_dichotomy hn hk hne
      obtain ⟨h2nlo, _⟩ := hC hr_lt
      have h2hi' : 2 * ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' ≤ rowLen n := by
        rw [hhi']; exact h2nlo
      obtain ⟨hint', _, _⟩ := block_interval_and_gaps hn hk'
      have hlo'_pos : 1 ≤ ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').head hne' :=
        Nat.pos_of_dvd_of_pos ((hint' _).mp (List.head_mem hne') |>.1) (by omega)
      have hhi'_pos : 1 ≤ ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' :=
        Nat.pos_of_dvd_of_pos ((hint' _).mp (List.getLast_mem hne') |>.1) (by omega)
      have hlo'_le_hi' := block_head_le_all (List.getElem_mem hk') hne' (List.getLast_mem hne')
      have hmir := srsPartArea_mirror hlo'_pos
        (by omega : ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').head hne' ≤
          2 * ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' - 1)
        (by omega : 2 * ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' - 1 ≤ rowLen n)
      have heq_lo : 2 * rowLen n + 2 - 2 * (n / (twoDenseBlocks n)[k].head hne) =
          2 * rowLen n + 1 - (2 * ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').getLast hne' - 1) := by
        rw [hhi']; omega
      have heq_hi : 2 * rowLen n + 1 - n / (twoDenseBlocks n)[k].getLast hne =
          2 * rowLen n + 1 - ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').head hne' := by
        rw [hlo']
      dsimp only
      rw [heq_lo, heq_hi, hmir, block_half_area hn hk' hne' h2hi']
      have hs1 : ((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').sum =
          ((twoDenseBlocks n)[k].map (fun d => n / d)).sum := by
        rw [hbk', List.map_reverse, List.sum_reverse]
      have hs2 : (((twoDenseBlocks n)[(twoDenseBlocks n).length - 1 - k]'hk').map (fun d => n / d)).sum =
          (twoDenseBlocks n)[k].sum := by
        rw [hbk', List.map_map]
        have hcongr : (twoDenseBlocks n)[k].reverse.map ((fun d => n / d) ∘ fun d => n / d) =
            (twoDenseBlocks n)[k].reverse.map id := by
          refine List.map_congr_left fun x hx => ?_
          rw [List.mem_reverse] at hx
          obtain ⟨hint, _, _⟩ := block_interval_and_gaps hn hk
          exact Nat.div_div_self ((hint x).mp hx |>.1) (by omega)
        rw [hcongr, List.map_id, List.sum_reverse]
      rw [hs1, hs2]; ring
  refine ⟨hlen, ?_, ?_⟩
  · intro k hk_len
    have hk : k < (twoDenseBlocks n).length := by simpa [a384149Row] using hk_len
    have hne : (twoDenseBlocks n)[k] ≠ [] := (hspec.2.1 _ (List.getElem_mem hk)).1
    by_cases hmid : (twoDenseBlocks n)[k].head hne ≤ rowLen n ∧
        rowLen n < 2 * (twoDenseBlocks n)[k].getLast hne
    · have hmid_uniq : ∀ i (hi : i < (twoDenseBlocks n).length), i ≠ k →
          ∀ hnei : (twoDenseBlocks n)[i] ≠ [],
          ¬((twoDenseBlocks n)[i].head hnei ≤ rowLen n ∧
            rowLen n < 2 * (twoDenseBlocks n)[i].getLast hnei) := by
        intro i hi hne_i hnei hmidi
        have hk_eq := (block_pos_dichotomy hn hk hne).2.1 hmid.1 hmid.2 |>.1
        have hi_eq := (block_pos_dichotomy hn hi hnei).2.1 hmidi.1 hmidi.2 |>.1
        omega
      have htot_lhs : (Finset.range (twoDenseBlocks n).length).sum (fun i => 2 * (a237270Row n).getD i 0) =
          2 * (sigma n : ℤ) := by
        rw [← Finset.mul_sum, ← sum_a237270Row_eq_sigma hn]
        congr 1
        have hlen2 : (a237270Row n).length = (twoDenseBlocks n).length := by
          rw [← hlen]; simp [a384149Row]
        have hlist : ∀ (L : List ℤ), (Finset.range L.length).sum (fun i => L.getD i 0) = L.sum := by
          intro L
          induction L with
          | nil => simp
          | cons x xs ih =>
              rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
              simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
        rw [← hlen2, hlist]
      have htot_rhs : (Finset.range (twoDenseBlocks n).length).sum
          (fun i => ((a384149Row n).getD i 0 : ℤ) + ((a384149Row n).reverse.getD i 0 : ℤ)) =
          2 * (sigma n : ℤ) := by
        rw [Finset.sum_add_distrib]
        have hlist : ∀ (L : List ℕ), (Finset.range L.length).sum (fun i => (L.getD i 0 : ℤ)) = (L.sum : ℤ) := by
          intro L
          induction L with
          | nil => simp
          | cons x xs ih =>
              rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.cast_add]
              simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
        have hlen1 : (a384149Row n).length = (twoDenseBlocks n).length := by simp [a384149Row]
        have hlen1_rev : (a384149Row n).reverse.length = (twoDenseBlocks n).length := by simp [a384149Row]
        have hs1 : (Finset.range (twoDenseBlocks n).length).sum (fun i => ((a384149Row n).getD i 0 : ℤ)) =
            (sigma n : ℤ) := by
          rw [← hlen1, hlist]
          unfold a384149Row
          rw [← List.sum_flatten, hspec.1, list_sum_sortedDivisors hn]
        have hs2 : (Finset.range (twoDenseBlocks n).length).sum (fun i => ((a384149Row n).reverse.getD i 0 : ℤ)) =
            (sigma n : ℤ) := by
          rw [← hlen1_rev, hlist, List.sum_reverse]
          unfold a384149Row
          rw [← List.sum_flatten, hspec.1, list_sum_sortedDivisors hn]
        rw [hs1, hs2]; ring
      have hk_mem : k ∈ Finset.range (twoDenseBlocks n).length := Finset.mem_range.mpr hk
      have hdiff : (Finset.range (twoDenseBlocks n).length).sum (fun i =>
          2 * (a237270Row n).getD i 0 -
          (((a384149Row n).getD i 0 : ℤ) + ((a384149Row n).reverse.getD i 0 : ℤ))) = 0 := by
        rw [Finset.sum_sub_distrib, htot_lhs, htot_rhs, sub_self]
      have hsingle : (Finset.range (twoDenseBlocks n).length).sum (fun i =>
          2 * (a237270Row n).getD i 0 -
          (((a384149Row n).getD i 0 : ℤ) + ((a384149Row n).reverse.getD i 0 : ℤ))) =
          2 * (a237270Row n).getD k 0 -
          (((a384149Row n).getD k 0 : ℤ) + ((a384149Row n).reverse.getD k 0 : ℤ)) := by
        refine Finset.sum_eq_single k ?_ ?_
        · intro i hi hne_i
          rw [Finset.mem_range] at hi
          have hnei : (twoDenseBlocks n)[i] ≠ [] := (hspec.2.1 _ (List.getElem_mem hi)).1
          have := hnonmid i hi hnei (hmid_uniq i hi hne_i hnei)
          omega
        · intro hnot; exact absurd hk_mem hnot
      rw [hsingle] at hdiff
      omega
    · exact hnonmid k hk hne hmid
  · intro k hk_len
    have hk : k < (twoDenseBlocks n).length := by simpa [a384149Row] using hk_len
    obtain ⟨hsig_eq, hsig_pos⟩ := sigma_eq_a038712_mul_sigmaOdd hn
    have hdiv_eq : sigma n / sigmaOdd n = a038712 n := by
      rw [hsig_eq, Nat.mul_div_cancel _ hsig_pos]
    have hdvd : sigmaOdd n ∣ sigma n := ⟨a038712 n, by rw [hsig_eq, mul_comm]⟩
    have h1 : (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * a038712 n := by
      unfold a384149Row a384226Row
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some]
      exact part2_for_block hn hk
    exact ⟨h1, by rw [hdiv_eq]; exact h1, hdvd⟩

end A384149Proof

open OMA.S_oeis_a384149 A384149Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a384149.main :=
  main_proof
