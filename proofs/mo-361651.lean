import OMAStatements.S_mo_361651
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.unif_Ico_361651 (n : ℕ) (hn : 0 < n) (a b : ℝ) (ha : 0 < a) :
    OMA.S_mo_361651.unif n (Ico a b) = ENNReal.ofReal ((n : ℝ) * (min b (1 / (n : ℝ)) - a)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold OMA.S_mo_361651.unif
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo]
  have hset : Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ Ico a b = Ico a (min b (1 / (n : ℝ))) := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h4, h2⟩
    · rintro ⟨h3, h4, h2⟩
      exact ⟨⟨by linarith, h2⟩, h3, h4⟩
  rw [hset, Real.volume_Ioo, Real.volume_Ico, sub_zero, ENNReal.ofReal_mul hn'.le]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

theorem OMA.nonpos_361651 (n : ℕ) (hn : 0 < n) (a b : ℝ) (h : 1 ≤ (n : ℝ) * a) :
    (n : ℝ) * (min b (1 / (n : ℝ)) - a) ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : min b (1 / (n : ℝ)) ≤ 1 / n := min_le_right _ _
  have h2 : (n : ℝ) * (1 / n) = 1 := by field_simp
  nlinarith

theorem OMA.fails_of_361651 (N : Set ℕ) (hN : ∀ n ∈ N, 0 < n) (c m p q vA vB vU vC : ℝ)
    (hc : 0 < c) (hcm : c ≤ m) (hmp : m ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hvA : 0 ≤ vA) (hvB : 0 ≤ vB) (hvU : 0 ≤ vU) (hvC : 0 ≤ vC)
    (hA : ∀ n ∈ N, (n : ℝ) * (min p (1 / (n : ℝ)) - c) ≤ vA)
    (hB : ∀ n ∈ N, max ((n : ℝ) * (min m (1 / (n : ℝ)) - c)) 0 +
      max ((n : ℝ) * (min q (1 / (n : ℝ)) - p)) 0 ≤ vB)
    (nU : ℕ) (hnU : nU ∈ N) (hU : vU ≤ (nU : ℝ) * (min q (1 / (nU : ℝ)) - c))
    (nC : ℕ) (hnC : nC ∈ N) (hC : vC ≤ (nC : ℝ) * (min m (1 / (nC : ℝ)) - c))
    (hlt : vA + vB < vU + vC) : OMA.S_mo_361651.FailsCondition5 N := by
  have hp : 0 < p := by linarith
  have hdisj : Disjoint (Ico c m) (Ico p q) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith
  have hU' : Ico c p ∪ (Ico c m ∪ Ico p q) = Ico c q := by
    ext x
    simp only [mem_union, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases h : x < p
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
  have hC' : Ico c p ∩ (Ico c m ∪ Ico p q) = Ico c m := by
    ext x
    simp only [mem_union, mem_Ico, mem_inter_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact ⟨h1, h4⟩
      · exact absurd h3 (not_le.2 h2)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, Or.inl ⟨h1, h2⟩⟩
  refine ⟨Ico c p, Ico c m ∪ Ico p q, measurableSet_Ico,
    measurableSet_Ico.union measurableSet_Ico, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hU', hC']
  have bA : OMA.S_mo_361651.upper N (Ico c p) ≤ ENNReal.ofReal vA := by
    unfold OMA.S_mo_361651.upper
    refine iSup₂_le (fun n hn => ?_)
    rw [OMA.unif_Ico_361651 n (hN n hn) c p hc]
    exact ENNReal.ofReal_le_ofReal (hA n hn)
  have bB : OMA.S_mo_361651.upper N (Ico c m ∪ Ico p q) ≤ ENNReal.ofReal vB := by
    unfold OMA.S_mo_361651.upper
    refine iSup₂_le (fun n hn => ?_)
    rw [measure_union hdisj measurableSet_Ico, OMA.unif_Ico_361651 n (hN n hn) c m hc,
      OMA.unif_Ico_361651 n (hN n hn) p q hp]
    have e1 : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
      intro r
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]
    rw [e1 ((n : ℝ) * (min m (1 / (n : ℝ)) - c)), e1 ((n : ℝ) * (min q (1 / (n : ℝ)) - p)),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hB n hn)
  have bU : ENNReal.ofReal vU ≤ OMA.S_mo_361651.upper N (Ico c q) := by
    unfold OMA.S_mo_361651.upper
    refine le_trans ?_ (le_iSup₂ (f := fun n (_ : n ∈ N) => OMA.S_mo_361651.unif n (Ico c q)) nU hnU)
    rw [OMA.unif_Ico_361651 nU (hN nU hnU) c q hc]
    exact ENNReal.ofReal_le_ofReal hU
  have bC : ENNReal.ofReal vC ≤ OMA.S_mo_361651.upper N (Ico c m) := by
    unfold OMA.S_mo_361651.upper
    refine le_trans ?_ (le_iSup₂ (f := fun n (_ : n ∈ N) => OMA.S_mo_361651.unif n (Ico c m)) nC hnC)
    rw [OMA.unif_Ico_361651 nC (hN nC hnC) c m hc]
    exact ENNReal.ofReal_le_ofReal hC
  calc OMA.S_mo_361651.upper N (Ico c p) + OMA.S_mo_361651.upper N (Ico c m ∪ Ico p q)
      ≤ ENNReal.ofReal vA + ENNReal.ofReal vB := add_le_add bA bB
    _ = ENNReal.ofReal (vA + vB) := (ENNReal.ofReal_add hvA hvB).symm
    _ < ENNReal.ofReal (vU + vC) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        exact hlt
    _ = ENNReal.ofReal vU + ENNReal.ofReal vC := ENNReal.ofReal_add hvU hvC
    _ ≤ _ := add_le_add bU bC

theorem OMA.solution : type_of% @OMA.S_mo_361651.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine OMA.fails_of_361651 {n : ℕ | Odd n} (fun n hn => hn.pos) (1/5) (1/3) (3/5) (13/15)
      (2/5) (2/5) (2/3) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ 1 (by decide) (by norm_num)
      3 (by decide) (by norm_num) (by norm_num)
    · intro n hn
      have h0 : 0 < n := hn.pos
      rcases le_or_gt n 4 with h | h
      · interval_cases n
        · norm_num [min_def]
        · exfalso; simp [Nat.odd_iff] at hn
        · norm_num [min_def]
        · exfalso; simp [Nat.odd_iff] at hn
      · have : (5 : ℝ) ≤ n := by exact_mod_cast h
        have := OMA.nonpos_361651 n h0 (1/5) (3/5) (by linarith)
        linarith
    · intro n hn
      have h0 : 0 < n := hn.pos
      rcases le_or_gt n 4 with h | h
      · interval_cases n
        · norm_num [min_def, max_def]
        · exfalso; simp [Nat.odd_iff] at hn
        · norm_num [min_def, max_def]
        · exfalso; simp [Nat.odd_iff] at hn
      · have : (5 : ℝ) ≤ n := by exact_mod_cast h
        have h1 := OMA.nonpos_361651 n h0 (1/5) (1/3) (by linarith)
        have h2 := OMA.nonpos_361651 n h0 (3/5) (13/15) (by linarith)
        rw [max_eq_right h1, max_eq_right h2]
        norm_num
  · refine OMA.fails_of_361651 {n : ℕ | 0 < n ∧ Even n} (fun n hn => hn.1) (1/6) (1/4) (1/3) (5/12)
      (1/3) (1/3) (1/2) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ 2 (by decide) (by norm_num)
      4 (by decide) (by norm_num) (by norm_num)
    · intro n hn
      have h0 : 0 < n := hn.1
      rcases le_or_gt n 5 with h | h
      · interval_cases n
        · exfalso; simp [Nat.even_iff] at hn
        · norm_num [min_def]
        · exfalso; simp [Nat.even_iff] at hn
        · norm_num [min_def]
        · exfalso; simp [Nat.even_iff] at hn
      · have : (6 : ℝ) ≤ n := by exact_mod_cast h
        have := OMA.nonpos_361651 n h0 (1/6) (1/3) (by linarith)
        linarith
    · intro n hn
      have h0 : 0 < n := hn.1
      rcases le_or_gt n 5 with h | h
      · interval_cases n
        · exfalso; simp [Nat.even_iff] at hn
        · norm_num [min_def, max_def]
        · exfalso; simp [Nat.even_iff] at hn
        · norm_num [min_def, max_def]
        · exfalso; simp [Nat.even_iff] at hn
      · have : (6 : ℝ) ≤ n := by exact_mod_cast h
        have h1 := OMA.nonpos_361651 n h0 (1/6) (1/4) (by linarith)
        have h2 := OMA.nonpos_361651 n h0 (1/3) (5/12) (by linarith)
        rw [max_eq_right h1, max_eq_right h2]
        norm_num
  · refine OMA.fails_of_361651 {n : ℕ | 0 < n} (fun n hn => hn) (1/4) (1/2) (3/4) 1
      (1/2) (1/2) (3/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ 1 (by decide) (by norm_num)
      2 (by decide) (by norm_num) (by norm_num)
    · intro n hn
      have h0 : 0 < n := hn
      rcases le_or_gt n 3 with h | h
      · interval_cases n <;> norm_num [min_def]
      · have : (4 : ℝ) ≤ n := by exact_mod_cast h
        have := OMA.nonpos_361651 n h0 (1/4) (3/4) (by linarith)
        linarith
    · intro n hn
      have h0 : 0 < n := hn
      rcases le_or_gt n 3 with h | h
      · interval_cases n <;> norm_num [min_def, max_def]
      · have : (4 : ℝ) ≤ n := by exact_mod_cast h
        have h1 := OMA.nonpos_361651 n h0 (1/4) (1/2) (by linarith)
        have h2 := OMA.nonpos_361651 n h0 (3/4) 1 (by linarith)
        rw [max_eq_right h1, max_eq_right h2]
        norm_num
