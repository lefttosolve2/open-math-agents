import OMAStatements.S_oeis_a285901
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A285901Proof
open OMA.S_oeis_a285901

private lemma tri_le_iff_le_rowLen {k j : ℕ} :
    j * (j + 1) / 2 ≤ k ↔ j ≤ rowLen k := by
  unfold rowLen
  set s := Nat.sqrt (8 * k + 1)
  have hs1 : s * s ≤ 8 * k + 1 := Nat.sqrt_le (8 * k + 1)
  have hs2 : 8 * k + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * k + 1)
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have heven : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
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

private lemma tri_sub_add (j : ℕ) (hj : 1 ≤ j) :
    j * (j - 1) / 2 + j = j * (j + 1) / 2 := by
  have h1 : 2 ∣ j * (j - 1) := by
    cases j with
    | zero => omega
    | succ m =>
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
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
    have hmod_pos : 1 ≤ a % j := by omega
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
  have hj0 : j ≠ 0 := by omega
  have hnot1 : ¬(j = 0 ∨ k < j * (j + 1) / 2) := by omega
  rw [if_neg hnot1]
  have hts := tri_sub_add j hj1
  by_cases heq : k = j * (j + 1) / 2
  · have hlt : k - 1 < j * (j + 1) / 2 := by omega
    rw [if_pos (Or.inr hlt)]
    have hsub : k - j * (j - 1) / 2 = j := by omega
    rw [hsub, Nat.div_self (by omega : 0 < j), if_pos (dvd_refl j)]
    norm_num
  · have hge : j * (j + 1) / 2 ≤ k - 1 := by omega
    have hnot2 : ¬(j = 0 ∨ k - 1 < j * (j + 1) / 2) := by omega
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
        · exfalso
          apply hnot
          exact ⟨r, by rw [hq, hr]; ring⟩
        · exact ho
      rcases hodd_q with ⟨r, rfl⟩
      have hge : 2 * m - 1 ≤ 2 * r + 1 := by
        have : m * (2 * m - 1) ≤ m * (2 * r + 1) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hmr : m ≤ r + 1 := by omega
      refine ⟨r + 1 - m, ?_⟩
      have h1 : m * (2 * r + 1) - m * (2 * m - 1) = m * (2 * (r + 1 - m)) := by
        rw [← Nat.mul_sub]
        congr 1
        omega
      rw [hq, h1]
      ring
  simp [hiff]

private lemma srsWidth_zero (k : ℕ) : srsWidth k 0 = 0 := by
  simp [srsWidth]

private lemma srsWidth_succ (k j : ℕ) :
    srsWidth k (j + 1) = srsWidth k j + (-1 : ℤ) ^ j * dyckDelta k (j + 1) := by
  unfold srsWidth
  have h : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)]
  simp only [Nat.add_sub_cancel]
  ring

private lemma srsWidth_eq_divisors_card {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ rowLen k) :
    srsWidth k j = (((Nat.divisors k).filter fun d => j / 2 < d ∧ d ≤ j).card : ℤ) := by
  induction j with
  | zero =>
      rw [srsWidth_zero]
      have hempty : (Nat.divisors k).filter (fun d => 0 / 2 < d ∧ d ≤ 0) = ∅ := by
        ext d; simp; omega
      rw [hempty]
      simp
  | succ j ih =>
      have hj' : j ≤ rowLen k := by omega
      rw [srsWidth_succ, ih hj']
      rcases Nat.even_or_odd (j + 1) with ⟨m, hm⟩ | hodd
      · have h2m : j + 1 = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        have hsign : (-1 : ℤ) ^ j = -1 := by
          have : Odd j := ⟨m - 1, by omega⟩
          exact Odd.neg_one_pow this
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
              ext d
              simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, by omega, h2⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨hm_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, by omega, h2⟩
            have hB : (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m) = insert (2 * m) S := by
              ext d
              simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = 2 * m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, h1, by omega⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨h2m_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, h1, by omega⟩
            have hm_not : m ∉ S := by simp [S]
            have h2m_not : 2 * m ∉ S := by simp [S]; omega
            rw [hA, hB, Finset.card_insert_of_notMem hm_not, Finset.card_insert_of_notMem h2m_not]
          · simp only [hm_dvd, h2m_dvd, not_false_eq_true, and_self, ↓reduceIte]
            set S := (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m - 1)
            have hA : (Nat.divisors k).filter (fun d => m - 1 < d ∧ d ≤ 2 * m - 1) = insert m S := by
              ext d
              simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                by_cases hdm : d = m
                · exact Or.inl hdm
                · exact Or.inr ⟨⟨hd, hk0⟩, by omega, h2⟩
              · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
                · exact ⟨⟨hm_dvd, hk0⟩, by omega, by omega⟩
                · exact ⟨⟨hd, hk0⟩, by omega, h2⟩
            have hB : (Nat.divisors k).filter (fun d => m < d ∧ d ≤ 2 * m) = S := by
              ext d
              simp only [S, Finset.mem_filter, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                have hne : d ≠ 2 * m := fun h => h2m_dvd (h ▸ hd)
                exact ⟨⟨hd, hk0⟩, h1, by omega⟩
              · rintro ⟨⟨hd, _⟩, h1, h2⟩
                exact ⟨⟨hd, hk0⟩, h1, by omega⟩
            have hm_not : m ∉ S := by simp [S]
            rw [hA, hB, Finset.card_insert_of_notMem hm_not]
            push_cast
            ring
        · have h2m_not_dvd : ¬((2 * m) ∣ k) := fun h => hm_dvd (dvd_trans (dvd_mul_left m 2) h)
          simp only [hm_dvd, false_and, ↓reduceIte, mul_zero, add_zero]
          congr 2
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ m := fun h => hm_dvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ 2 * m := fun h => h2m_not_dvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
      · have hsign : (-1 : ℤ) ^ j = 1 := by
          rcases hodd with ⟨m, hm⟩
          have : Even j := ⟨m, by omega⟩
          exact Even.neg_one_pow this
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
            ext d
            simp only [S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨hd, _⟩, h1, h2⟩
              by_cases hdj : d = j + 1
              · exact Or.inl hdj
              · exact Or.inr ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro (rfl | ⟨⟨hd, _⟩, h1, h2⟩)
              · exact ⟨⟨hdvd, hk0⟩, by omega, le_refl _⟩
              · exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          have hnot : j + 1 ∉ S := by simp [S]
          rw [hB, Finset.card_insert_of_notMem hnot]
          push_cast
          ring
        · rw [if_neg hdvd, add_zero]
          congr 2
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, h1, h2⟩
            have hne : d ≠ j + 1 := fun h => hdvd (h ▸ hd)
            exact ⟨⟨hd, hk0⟩, by omega, by omega⟩

private lemma srsWidth_nonneg {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ rowLen k) :
    0 ≤ srsWidth k j := by
  rw [srsWidth_eq_divisors_card hk hj]
  exact Nat.cast_nonneg _

private lemma srsWidth_le_maxWidth {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ rowLen k) :
    srsWidth k j ≤ (maxWidth k : ℤ) := by
  have hmem : j ∈ Finset.Icc 1 (rowLen k) := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
  have hle : (srsWidth k j).toNat ≤ maxWidth k :=
    Finset.le_sup (f := fun j => (srsWidth k j).toNat) hmem
  omega

private lemma layerSubparts_eq_starts (k h : ℕ) :
    layerSubparts k h =
      ((Finset.Icc 1 (rowLen k)).filter fun l =>
        (h : ℤ) ≤ srsWidth k l ∧ (l = 1 ∨ srsWidth k (l - 1) < (h : ℤ))).card := by
  unfold layerSubparts
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hl1, hl2⟩, _⟩, hle, hall, hstart, _⟩
    exact ⟨⟨hl1, hl2⟩, hall p.1 ⟨le_refl p.1, hle⟩, hstart⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    rcases hp1 with ⟨⟨_, ⟨_, hr1⟩⟩, hle1, hall1, _, hend1⟩
    rcases hp2 with ⟨⟨_, ⟨_, hr2⟩⟩, hle2, hall2, _, hend2⟩
    have hreq : p1.2 = p2.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hend1 with he1 | hlt1
        · omega
        · have hge := hall2 (p1.2 + 1) ⟨by omega, by omega⟩
          omega
      · rcases hend2 with he2 | hlt2
        · omega
        · have hge := hall1 (p2.2 + 1) ⟨by omega, by omega⟩
          omega
    exact Prod.ext heq hreq
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    rcases hl with ⟨⟨hl1, hl2⟩, hge_l, hstart⟩
    set bad := (Finset.Icc (l + 1) (rowLen k)).filter (fun t => srsWidth k t < (h : ℤ))
    by_cases hne : bad.Nonempty
    · set t0 := bad.min' hne
      have ht0_mem : t0 ∈ bad := Finset.min'_mem bad hne
      simp only [bad, Finset.mem_filter, Finset.mem_Icc] at ht0_mem
      refine ⟨(l, t0 - 1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨hl1, hl2⟩, ⟨by omega, by omega⟩⟩, by omega, ?_, hstart, Or.inr ?_⟩
      · intro j hj
        by_cases hjl : j = l
        · exact hjl ▸ hge_l
        · by_contra hlt
          have hlt' : srsWidth k j < (h : ℤ) := not_le.mp hlt
          have hj_bad : j ∈ bad := by
            simp only [bad, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hlt'⟩
          have := Finset.min'_le bad j hj_bad
          omega
      · have : t0 - 1 + 1 = t0 := by omega
        rw [this]
        exact ht0_mem.2
    · refine ⟨(l, rowLen k), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨hl1, hl2⟩, ⟨by omega, le_refl _⟩⟩, hl2, ?_, hstart, Or.inl trivial⟩
      intro j hj
      by_cases hjl : j = l
      · exact hjl ▸ hge_l
      · by_contra hlt
        have hlt' : srsWidth k j < (h : ℤ) := not_le.mp hlt
        apply hne
        exact ⟨j, by simp only [bad, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hj.2⟩, hlt'⟩⟩

private lemma octantSubparts_eq_odd_deltas {k : ℕ} (hk : 1 ≤ k) :
    octantSubparts k =
      ((Finset.Icc 1 (rowLen k)).filter fun j => Odd j ∧ dyckDelta k j = 1).card := by
  unfold octantSubparts
  have h1 : ∀ h ∈ Finset.Icc 1 (maxWidth k),
      layerSubparts k h =
        ((Finset.Icc 1 (rowLen k)).filter fun j =>
          srsWidth k (j - 1) < (h : ℤ) ∧ (h : ℤ) ≤ srsWidth k j).card := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    rw [layerSubparts_eq_starts]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hge, rfl | hlt⟩
      · refine ⟨⟨hj1, hj2⟩, ?_, hge⟩
        simp only [Nat.sub_self, srsWidth_zero]
        omega
      · exact ⟨⟨hj1, hj2⟩, hlt, hge⟩
    · rintro ⟨⟨hj1, hj2⟩, hlt, hge⟩
      exact ⟨⟨hj1, hj2⟩, hge, Or.inr hlt⟩
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj1 : 1 ≤ j := hj.1
  have hj2 : j ≤ rowLen k := hj.2
  have hstep : srsWidth k j = srsWidth k (j - 1) + (-1 : ℤ) ^ (j - 1) * dyckDelta k j := by
    have := srsWidth_succ k (j - 1)
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at this
    exact this
  have hdelta_01 : dyckDelta k j = 0 ∨ dyckDelta k j = 1 := by
    rw [dyckDelta_eq hk hj1 hj2]
    split_ifs <;> simp
  have hnonneg : 0 ≤ srsWidth k (j - 1) := srsWidth_nonneg hk (by omega)
  have hmax : srsWidth k j ≤ (maxWidth k : ℤ) := srsWidth_le_maxWidth hj1 hj2
  rcases Nat.even_or_odd j with heven | hodd
  · have hnotodd : ¬Odd j := Nat.not_odd_iff_even.mpr heven
    rw [if_neg (fun h => hnotodd h.1)]
    have hsign : (-1 : ℤ) ^ (j - 1) = -1 := by
      rcases heven with ⟨m, hm⟩
      have : Odd (j - 1) := ⟨m - 1, by omega⟩
      exact Odd.neg_one_pow this
    have hle : srsWidth k j ≤ srsWidth k (j - 1) := by
      rw [hstep, hsign]
      rcases hdelta_01 with hd | hd <;> omega
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg]
    omega
  · have hsign : (-1 : ℤ) ^ (j - 1) = 1 := by
      rcases hodd with ⟨m, hm⟩
      have : Even (j - 1) := ⟨m, by omega⟩
      exact Even.neg_one_pow this
    rcases hdelta_01 with hd0 | hd1
    · rw [if_neg (by omega)]
      have heq : srsWidth k j = srsWidth k (j - 1) := by rw [hstep, hsign, hd0]; ring
      apply Finset.sum_eq_zero
      intro h _
      rw [if_neg]
      omega
    · rw [if_pos ⟨hodd, hd1⟩]
      have hsucc : srsWidth k j = srsWidth k (j - 1) + 1 := by rw [hstep, hsign, hd1]; ring
      set h0 := (srsWidth k j).toNat
      have hh0_cast : (h0 : ℤ) = srsWidth k j := Int.toNat_of_nonneg (by omega)
      have hh0_mem : h0 ∈ Finset.Icc 1 (maxWidth k) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single h0]
      · rw [if_pos]
        omega
      · intro h _ hne
        rw [if_neg]
        omega
      · intro hnot
        exact absurd hh0_mem hnot

private lemma sum_consec (s m : ℕ) :
    (Finset.range m).sum (fun i => s + i) = m * s + m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ t => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have h2 : 2 ∣ (m + 1) * m := by
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      have h3 : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with
        | zero => simp
        | succ t => simp only [Nat.add_sub_cancel]; ring
      simp only [Nat.add_sub_cancel]
      have h4 : (m + 1) * s = m * s + s := by ring
      omega

private lemma oddConsecPartitions_eq_odd_deltas {k : ℕ} (hk : 1 ≤ k) :
    oddConsecPartitions k =
      ((Finset.Icc 1 (rowLen k)).filter fun j => Odd j ∧ dyckDelta k j = 1).card := by
  unfold oddConsecPartitions
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hs1, _⟩, ⟨hm1, _⟩⟩, hodd, hsum⟩
    rw [sum_consec] at hsum
    have hts := tri_sub_add p.2 hm1
    have htri : p.2 * (p.2 + 1) / 2 ≤ k := by
      have : p.2 ≤ p.2 * p.1 := Nat.le_mul_of_pos_right p.2 (by omega)
      omega
    have hm_le : p.2 ≤ rowLen k := tri_le_iff_le_rowLen.mp htri
    refine ⟨⟨hm1, hm_le⟩, hodd, ?_⟩
    rw [dyckDelta_eq hk hm1 hm_le]
    have hdvd : p.2 ∣ (k - p.2 * (p.2 - 1) / 2) := ⟨p.1, by omega⟩
    rw [if_pos hdvd]
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    rcases hp1 with ⟨⟨_, ⟨hm1, _⟩⟩, _, hsum1⟩
    rcases hp2 with ⟨_, _, hsum2⟩
    rw [sum_consec] at hsum1 hsum2
    rw [heq] at hsum1 hm1
    have hmul : p2.2 * p1.1 = p2.2 * p2.1 := by omega
    have hs : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    exact Prod.ext hs heq
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hm2⟩, hodd, hdelta⟩
    rw [dyckDelta_eq hk hm1 hm2] at hdelta
    have hdvd : m ∣ (k - m * (m - 1) / 2) := by
      by_contra hnot
      rw [if_neg hnot] at hdelta
      omega
    set s := (k - m * (m - 1) / 2) / m
    have hts := tri_sub_add m hm1
    have htri : m * (m + 1) / 2 ≤ k := tri_le_iff_le_rowLen.mpr hm2
    have hms : m * s = k - m * (m - 1) / 2 := Nat.mul_div_cancel' hdvd
    have hs1 : 1 ≤ s := by
      rcases s with _ | s'
      · simp at hms; omega
      · omega
    have hs_le : s ≤ k := by
      have : s ≤ m * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    have hm_le_k : m ≤ k := by omega
    refine ⟨(s, m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hs1, hs_le⟩, ⟨hm1, hm_le_k⟩⟩, hodd, ?_⟩
    rw [sum_consec]
    omega

end A285901Proof

open OMA.S_oeis_a285901 A285901Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  unfold a285901
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [oddConsecPartitions_eq_odd_deltas hk.1, octantSubparts_eq_odd_deltas hk.1]
