import OMAStatements.S_mo_194480
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset OMA.S_mo_194480

private lemma plancherelMellin_neg {K : Type*} [Field K] (r : K) (n : ℤ) :
    plancherelMellin r (-n) = plancherelMellin r n := by
  simp only [plancherelMellin, neg_eq_zero, Int.natAbs_neg]

private lemma plancherel_diff_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (n : ℤ) :
    (1 + r ^ 2) * plancherelMellin r n -
      r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
    if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases h0 : n = 0
  · subst h0
    simp only [plancherelMellin, ↓reduceIte, zero_sub, zero_add, neg_eq_zero, one_ne_zero,
      Int.natAbs_neg, Int.natAbs_one, Nat.sub_self, pow_zero, mul_one]
    apply mul_left_cancel₀ h2
    have hmul : 2 * (-(1 - r) / 2) = -(1 - r) := mul_div_cancel₀ _ h2
    calc 2 * (1 + r ^ 2 - r * (-(1 - r) / 2 + -(1 - r) / 2))
        = 2 * (1 + r ^ 2) - r * (2 * (-(1 - r) / 2) + 2 * (-(1 - r) / 2)) := by ring
      _ = 2 * (1 + r ^ 2) - r * (-(1 - r) + -(1 - r)) := by rw [hmul]
      _ = 2 * (1 + r) := by ring
  · by_cases h1 : n.natAbs = 1
    · have hcases : n = 1 ∨ n = -1 := Int.natAbs_eq_iff.mp h1
      rcases hcases with rfl | rfl
      · simp only [plancherelMellin, one_ne_zero, ↓reduceIte, Int.natAbs_one, Nat.sub_self,
          pow_zero, mul_one, sub_self]
        have h2ne : (1 + 1 : ℤ) ≠ 0 := by decide
        have h2abs : (1 + 1 : ℤ).natAbs - 1 = 1 := by decide
        rw [if_neg h2ne, h2abs, pow_one]
        apply mul_left_cancel₀ h2
        have hmul1 : 2 * (-(1 - r) / 2) = -(1 - r) := mul_div_cancel₀ _ h2
        have hmul2 : 2 * (-(1 + r) / 2) = -(1 + r) := mul_div_cancel₀ _ h2
        calc 2 * ((1 + r ^ 2) * (-(1 - r) / 2) - r * (1 + -(1 - r) / 2 * r))
            = (1 + r ^ 2) * (2 * (-(1 - r) / 2)) - 2 * r - r ^ 2 * (2 * (-(1 - r) / 2)) := by ring
          _ = (1 + r ^ 2) * -(1 - r) - 2 * r - r ^ 2 * -(1 - r) := by rw [hmul1]
          _ = -(1 + r) := by ring
          _ = 2 * (-(1 + r) / 2) := hmul2.symm
      · have hne : (-1 : ℤ) ≠ 0 := by decide
        have hne2 : (-1 - 1 : ℤ) ≠ 0 := by decide
        have h2abs : (-1 - 1 : ℤ).natAbs - 1 = 1 := by decide
        have h0' : (-1 + 1 : ℤ) = 0 := by decide
        simp only [plancherelMellin, hne, ↓reduceIte, Int.natAbs_neg, Int.natAbs_one,
          Nat.sub_self, pow_zero, mul_one, hne2, h2abs, pow_one, h0']
        apply mul_left_cancel₀ h2
        have hmul1 : 2 * (-(1 - r) / 2) = -(1 - r) := mul_div_cancel₀ _ h2
        have hmul2 : 2 * (-(1 + r) / 2) = -(1 + r) := mul_div_cancel₀ _ h2
        calc 2 * ((1 + r ^ 2) * (-(1 - r) / 2) - r * (-(1 - r) / 2 * r + 1))
            = (1 + r ^ 2) * (2 * (-(1 - r) / 2)) - r ^ 2 * (2 * (-(1 - r) / 2)) - 2 * r := by ring
          _ = (1 + r ^ 2) * -(1 - r) - r ^ 2 * -(1 - r) - 2 * r := by rw [hmul1]
          _ = -(1 + r) := by ring
          _ = 2 * (-(1 + r) / 2) := hmul2.symm
    · have hge2 : 2 ≤ n.natAbs := by
        have hpos : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
        omega
      have hnm1 : n - 1 ≠ 0 := by omega
      have hnp1 : n + 1 ≠ 0 := by omega
      simp only [h0, h1, ↓reduceIte, plancherelMellin, hnm1, hnp1]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hk1 : (n + 1).natAbs - 1 + 1 = n.natAbs - 1 := by omega
        have hk2 : (n - 1).natAbs - 1 = (n + 1).natAbs - 1 + 2 := by omega
        rw [← hk1, hk2, pow_succ, pow_add]
        ring
      · have hk1 : (n - 1).natAbs - 1 + 1 = n.natAbs - 1 := by omega
        have hk2 : (n + 1).natAbs - 1 = (n - 1).natAbs - 1 + 2 := by omega
        rw [← hk1, hk2, pow_succ, pow_add]
        ring

private lemma bernoulli_ineq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {δ : K} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : K) * δ ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ 1 + δ := by linarith
    have hmul : (1 + (m : K) * δ) * (1 + δ) ≤ (1 + δ) ^ m * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih h1
    have hnonneg : 0 ≤ (m : K) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg δ)
    push_cast
    rw [pow_succ]
    linarith

private lemma abs_pow_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {r : K} (hr : |r| < 1) {ε : K} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → |r| ^ k < ε := by
  by_cases h0 : |r| = 0
  · refine ⟨1, fun k hk => ?_⟩
    rw [h0, zero_pow (by omega : k ≠ 0)]
    exact hε
  · have hrpos : 0 < |r| := lt_of_le_of_ne (abs_nonneg r) (Ne.symm h0)
    set δ : K := (1 - |r|) / |r|
    have hδ : 0 < δ := div_pos (by linarith) hrpos
    obtain ⟨N, hN⟩ := Archimedean.arch (1 / ε) hδ
    refine ⟨N, fun k hk => ?_⟩
    have h1d : 1 + δ = 1 / |r| := by
      dsimp only [δ]
      rw [one_add_div (ne_of_gt hrpos)]
      ring_nf
    have hNk : (N : K) * δ ≤ (k : K) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (le_of_lt hδ)
    have harch : 1 / ε ≤ (N : K) * δ := by simpa [nsmul_eq_mul] using hN
    have hbern : 1 + (k : K) * δ ≤ (1 + δ) ^ k := bernoulli_ineq (le_of_lt hδ) k
    have hlt : 1 / ε < (1 / |r|) ^ k := by
      rw [← h1d]
      linarith
    rw [one_div_pow] at hlt
    have hpow_pos : 0 < |r| ^ k := pow_pos hrpos k
    have hmul : 1 / ε * (ε * |r| ^ k) < 1 / |r| ^ k * (ε * |r| ^ k) :=
      mul_lt_mul_of_pos_right hlt (mul_pos hε hpow_pos)
    have hlhs : 1 / ε * (ε * |r| ^ k) = |r| ^ k := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hε), one_mul]
    have hrhs : 1 / |r| ^ k * (ε * |r| ^ k) = ε := by
      rw [mul_comm ε (|r| ^ k), ← mul_assoc, one_div_mul_cancel (ne_of_gt hpow_pos), one_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul

private lemma plancherelMellin_vanish {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {r : K} (hr : |r| < 1) {ε : K} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |plancherelMellin r n| < ε := by
  have hc : 0 < |(1 - r) / 2| + 1 := by linarith [abs_nonneg ((1 - r) / 2)]
  obtain ⟨N, hN⟩ := abs_pow_lt hr (div_pos hε hc)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hne : n ≠ 0 := by
    intro h0
    subst h0
    simp at hn
  simp only [plancherelMellin, hne, ↓reduceIte, abs_mul, abs_pow, neg_div, abs_neg]
  have hpow : |r| ^ (n.natAbs - 1) < ε / (|(1 - r) / 2| + 1) := hN (n.natAbs - 1) (by omega)
  have hle : |(1 - r) / 2| * |r| ^ (n.natAbs - 1) ≤
      (|(1 - r) / 2| + 1) * |r| ^ (n.natAbs - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg r) _)
  have hlt : (|(1 - r) / 2| + 1) * |r| ^ (n.natAbs - 1) < ε := by
    calc (|(1 - r) / 2| + 1) * |r| ^ (n.natAbs - 1)
        < (|(1 - r) / 2| + 1) * (ε / (|(1 - r) / 2| + 1)) := mul_lt_mul_of_pos_left hpow hc
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hc)
  exact lt_of_le_of_lt hle hlt

private lemma plancherel_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {r : K} (hr : |r| < 1) (M : ℤ → K)
    (heq : ∀ n : ℤ, (1 + r ^ 2) * M n - r * (M (n - 1) + M (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0)
    (hvan : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |M n| < ε) :
    ∀ n : ℤ, M n = plancherelMellin r n := by
  intro n₀
  set D : ℤ → K := fun n => M n - plancherelMellin r n
  have hD_eq : ∀ n : ℤ, (1 + r ^ 2) * D n = r * (D (n - 1) + D (n + 1)) := by
    intro n
    have h1 := heq n
    have h2 := plancherel_diff_eq r n
    dsimp only [D]
    linarith
  have hD_van : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |D n| < ε := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := hvan (ε / 2) hε2
    obtain ⟨N₂, hN₂⟩ := plancherelMellin_vanish hr hε2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : |M n| < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 : |plancherelMellin r n| < ε / 2 := hN₂ n (le_trans (le_max_right _ _) hn)
    have htri : |D n| ≤ |M n| + |plancherelMellin r n| := abs_sub _ _
    linarith
  by_contra hne
  have hDne : D n₀ ≠ 0 := sub_ne_zero.mpr hne
  have hε : 0 < |D n₀| := abs_pos.mpr hDne
  obtain ⟨N, hN⟩ := hD_van |D n₀| hε
  have hn₀_lt : n₀.natAbs < N := by
    by_contra hge
    exact lt_irrefl _ (hN n₀ (Nat.not_lt.mp hge))
  have hn₀_mem : n₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
    Finset.exists_max_image (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => |D k|) ⟨n₀, hn₀_mem⟩
  have hk₀_ge : |D n₀| ≤ |D k₀| := hk₀_max n₀ hn₀_mem
  have hk₀_pos : 0 < |D k₀| := lt_of_lt_of_le hε hk₀_ge
  have hk₀_lt : k₀.natAbs < N := by
    by_contra hge
    have hlt := hN k₀ (Nat.not_lt.mp hge)
    linarith
  have hkm1_mem : k₀ - 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have hkp1_mem : k₀ + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have hle1 : |D (k₀ - 1)| ≤ |D k₀| := hk₀_max (k₀ - 1) hkm1_mem
  have hle2 : |D (k₀ + 1)| ≤ |D k₀| := hk₀_max (k₀ + 1) hkp1_mem
  have habs := congrArg abs (hD_eq k₀)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : K) ≤ 1 + r ^ 2)] at habs
  have htri : |D (k₀ - 1) + D (k₀ + 1)| ≤ |D (k₀ - 1)| + |D (k₀ + 1)| := abs_add_le _ _
  have hrhs : |r| * |D (k₀ - 1) + D (k₀ + 1)| ≤ |r| * (2 * |D k₀|) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    linarith
  have hineq : (1 + r ^ 2) * |D k₀| ≤ |r| * (2 * |D k₀|) := by
    rw [habs]
    exact hrhs
  have hsq : (1 - |r|) ^ 2 * |D k₀| ≤ 0 := by
    have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith
  have hpos_prod : 0 < (1 - |r|) ^ 2 * |D k₀| :=
    mul_pos (sq_pos_of_pos (by linarith)) hk₀_pos
  linarith

private lemma sum_Icc_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), plancherelMellin r k = (r ^ b - r ^ (a - 1)) / 2 := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq
      simp only [Finset.Icc_self, Finset.sum_singleton, plancherelMellin]
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hne, Int.natAbs_natCast, Nat.add_sub_cancel, pow_succ, div_mul_eq_mul_div]
      congr 1; ring
    · have ham : a ≤ m := by omega
      have hsplit : Finset.Icc (a : ℤ) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (a : ℤ) (m : ℤ)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (a : ℤ) (m : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih ham]
      simp only [plancherelMellin]
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hne, Int.natAbs_natCast, Nat.add_sub_cancel, pow_succ]
      rw [div_mul_eq_mul_div, ← add_div]
      congr 1
      ring

private lemma sum_Icc_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    ∑ k ∈ Finset.Icc (-(a : ℤ)) (-(b : ℤ)), plancherelMellin r k = (r ^ a - r ^ (b - 1)) / 2 := by
  have hbij : ∑ k ∈ Finset.Icc (-(a : ℤ)) (-(b : ℤ)), plancherelMellin r k =
      ∑ k ∈ Finset.Icc (b : ℤ) (a : ℤ), plancherelMellin r k := by
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k _; exact neg_neg k
    · intro k _; exact neg_neg k
    · intro k _; exact (plancherelMellin_neg r k).symm
  rw [hbij]
  exact sum_Icc_pos r b a hb hba

private lemma sum_Icc_straddle {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (a b : ℕ) :
    ∑ k ∈ Finset.Icc (-(a : ℤ)) (b : ℤ), plancherelMellin r k = (r ^ a + r ^ b) / 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hneg_sum : ∑ k ∈ Finset.Icc (-(a : ℤ)) (-1 : ℤ), plancherelMellin r k = (r ^ a - 1) / 2 := by
    cases a with
    | zero =>
      have hemp : Finset.Icc (-(0 : ℕ) : ℤ) (-1 : ℤ) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, pow_zero, sub_self, zero_div]
    | succ a' =>
      have h := sum_Icc_neg r (a' + 1) 1 (le_refl 1) (by omega)
      simpa using h
  have hpos_sum : ∑ k ∈ Finset.Icc (1 : ℤ) (b : ℤ), plancherelMellin r k = (r ^ b - 1) / 2 := by
    cases b with
    | zero =>
      have hemp : Finset.Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, pow_zero, sub_self, zero_div]
    | succ b' =>
      have h := sum_Icc_pos r 1 (b' + 1) (le_refl 1) (by omega)
      simpa using h
  have hpart : Finset.Icc (-(a : ℤ)) (b : ℤ) =
      insert (0 : ℤ) (Finset.Icc (-(a : ℤ)) (-1 : ℤ) ∪ Finset.Icc (1 : ℤ) (b : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have h0not : (0 : ℤ) ∉ Finset.Icc (-(a : ℤ)) (-1 : ℤ) ∪ Finset.Icc (1 : ℤ) (b : ℤ) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (-(a : ℤ)) (-1 : ℤ)) (Finset.Icc (1 : ℤ) (b : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj, hneg_sum, hpos_sum]
  simp only [plancherelMellin, ↓reduceIte]
  apply mul_left_cancel₀ h2
  have hm1 : 2 * ((r ^ a - 1) / 2) = r ^ a - 1 := mul_div_cancel₀ _ h2
  have hm2 : 2 * ((r ^ b - 1) / 2) = r ^ b - 1 := mul_div_cancel₀ _ h2
  have hm3 : 2 * ((r ^ a + r ^ b) / 2) = r ^ a + r ^ b := mul_div_cancel₀ _ h2
  calc 2 * (1 + ((r ^ a - 1) / 2 + (r ^ b - 1) / 2))
      = 2 + 2 * ((r ^ a - 1) / 2) + 2 * ((r ^ b - 1) / 2) := by ring
    _ = 2 + (r ^ a - 1) + (r ^ b - 1) := by rw [hm1, hm2]
    _ = r ^ a + r ^ b := by ring
    _ = 2 * ((r ^ a + r ^ b) / 2) := hm3.symm

private lemma macdonald_inner_split {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), macdonaldCoeff r n l * plancherelMellin r (j + l) =
      plancherelMellin r (j - n) + plancherelMellin r (j + n) +
      (1 - r) * ∑ k ∈ Finset.Icc (j - (n - 1 : ℕ)) (j + (n - 1 : ℕ)), plancherelMellin r k := by
  have hn0 : n ≠ 0 := by omega
  have hpart : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      insert (-(n : ℤ)) (insert (n : ℤ) (Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ))) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : -(n : ℤ) ∉ insert (n : ℤ) (Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot2 : (n : ℤ) ∉ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  have hc1 : macdonaldCoeff r n (-(n : ℤ)) = 1 := by
    simp only [macdonaldCoeff, hn0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hc2 : macdonaldCoeff r n (n : ℤ) = 1 := by
    simp only [macdonaldCoeff, hn0, ↓reduceIte, Int.natAbs_natCast]
  have hmid : ∑ l ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      macdonaldCoeff r n l * plancherelMellin r (j + l) =
      (1 - r) * ∑ k ∈ Finset.Icc (j - (n - 1 : ℕ)) (j + (n - 1 : ℕ)), plancherelMellin r k := by
    have hcongr : ∑ l ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        macdonaldCoeff r n l * plancherelMellin r (j + l) =
        ∑ l ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
          (1 - r) * plancherelMellin r (j + l) := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hlt : l.natAbs < n := by omega
      have hne : l.natAbs ≠ n := ne_of_lt hlt
      simp only [macdonaldCoeff, hn0, hne, hlt, ↓reduceIte]
    rw [hcongr, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun l => j + l) (fun k => k - j) ?_ ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro l _; omega
    · intro k _; omega
    · intro l _; rfl
  rw [hc1, hc2, one_mul, one_mul, hmid]
  have hsub : j + -(n : ℤ) = j - (n : ℤ) := by ring
  rw [hsub, add_assoc]

private lemma macdonald_inner_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : j.natAbs < n) :
    ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), macdonaldCoeff r n l * plancherelMellin r (j + l) = 0 := by
  rw [macdonald_inner_split r hn j]
  set a : ℕ := ((n - 1 : ℕ) - j).toNat
  set b : ℕ := ((n - 1 : ℕ) + j).toNat
  have ha_eq : -(a : ℤ) = j - (n - 1 : ℕ) := by dsimp only [a]; omega
  have hb_eq : (b : ℤ) = j + (n - 1 : ℕ) := by dsimp only [b]; omega
  rw [← ha_eq, ← hb_eq, sum_Icc_straddle r a b]
  have hjm : j - (n : ℤ) ≠ 0 := by omega
  have hjp : j + (n : ℤ) ≠ 0 := by omega
  have habs_m : (j - (n : ℤ)).natAbs - 1 = a := by dsimp only [a]; omega
  have habs_p : (j + (n : ℤ)).natAbs - 1 = b := by dsimp only [b]; omega
  simp only [plancherelMellin, hjm, hjp, ↓reduceIte, habs_m, habs_p]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', ← add_div, ← add_div]
  have hnum : -(1 - r) * r ^ a + -(1 - r) * r ^ b + (1 - r) * (r ^ a + r ^ b) = 0 := by ring
  rw [hnum, zero_div]

private lemma macdonald_inner_boundary {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : j.natAbs = n) :
    ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), macdonaldCoeff r n l * plancherelMellin r (j + l) =
      (1 + r) / 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [macdonald_inner_split r hn j]
  rcases Int.natAbs_eq_iff.mp hj with rfl | rfl
  · have hlo : ((n : ℤ) - (n - 1 : ℕ)) = ((1 : ℕ) : ℤ) := by omega
    have hhi : ((n : ℤ) + (n - 1 : ℕ)) = ((2 * n - 1 : ℕ) : ℤ) := by omega
    rw [hlo, hhi, sum_Icc_pos r 1 (2 * n - 1) (le_refl 1) (by omega)]
    have hjp : (n : ℤ) + (n : ℤ) ≠ 0 := by omega
    have habs : ((n : ℤ) + (n : ℤ)).natAbs - 1 = 2 * n - 1 := by omega
    simp only [sub_self, plancherelMellin, ↓reduceIte, hjp, habs, Nat.sub_self, pow_zero]
    apply mul_left_cancel₀ h2
    have hm1 : 2 * (-(1 - r) / 2) = -(1 - r) := mul_div_cancel₀ _ h2
    have hm2 : 2 * ((r ^ (2 * n - 1) - 1) / 2) = r ^ (2 * n - 1) - 1 := mul_div_cancel₀ _ h2
    have hm3 : 2 * ((1 + r) / 2) = 1 + r := mul_div_cancel₀ _ h2
    calc 2 * (1 + -(1 - r) / 2 * r ^ (2 * n - 1) + (1 - r) * ((r ^ (2 * n - 1) - 1) / 2))
        = 2 + (2 * (-(1 - r) / 2)) * r ^ (2 * n - 1) +
            (1 - r) * (2 * ((r ^ (2 * n - 1) - 1) / 2)) := by ring
      _ = 2 + -(1 - r) * r ^ (2 * n - 1) + (1 - r) * (r ^ (2 * n - 1) - 1) := by rw [hm1, hm2]
      _ = 1 + r := by ring
      _ = 2 * ((1 + r) / 2) := hm3.symm
  · have hlo : (-(n : ℤ) - (n - 1 : ℕ)) = -((2 * n - 1 : ℕ) : ℤ) := by omega
    have hhi : (-(n : ℤ) + (n - 1 : ℕ)) = -((1 : ℕ) : ℤ) := by omega
    rw [hlo, hhi, sum_Icc_neg r (2 * n - 1) 1 (le_refl 1) (by omega)]
    have hjm : -(n : ℤ) - (n : ℤ) ≠ 0 := by omega
    have habs : (-(n : ℤ) - (n : ℤ)).natAbs - 1 = 2 * n - 1 := by omega
    simp only [neg_add_cancel, plancherelMellin, ↓reduceIte, hjm, habs, Nat.sub_self, pow_zero]
    apply mul_left_cancel₀ h2
    have hm1 : 2 * (-(1 - r) / 2) = -(1 - r) := mul_div_cancel₀ _ h2
    have hm2 : 2 * ((r ^ (2 * n - 1) - 1) / 2) = r ^ (2 * n - 1) - 1 := mul_div_cancel₀ _ h2
    have hm3 : 2 * ((1 + r) / 2) = 1 + r := mul_div_cancel₀ _ h2
    calc 2 * (-(1 - r) / 2 * r ^ (2 * n - 1) + 1 + (1 - r) * ((r ^ (2 * n - 1) - 1) / 2))
        = (2 * (-(1 - r) / 2)) * r ^ (2 * n - 1) + 2 +
            (1 - r) * (2 * ((r ^ (2 * n - 1) - 1) / 2)) := by ring
      _ = -(1 - r) * r ^ (2 * n - 1) + 2 + (1 - r) * (r ^ (2 * n - 1) - 1) := by rw [hm1, hm2]
      _ = 1 + r := by ring
      _ = 2 * ((1 + r) / 2) := hm3.symm

private lemma plancherelPair_laurentMul {K : Type*} [Field K]
    (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        macdonaldCoeff r m j *
          ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            macdonaldCoeff r n l * plancherelMellin r (j + l) := by
  simp only [plancherelPair, laurentMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [Finset.mul_sum]
  have hzero : ∀ k ∈ Finset.Icc (-((m + n : ℕ) : ℤ)) ((m + n : ℕ) : ℤ),
      k ∉ Finset.Icc (j - (n : ℤ)) (j + (n : ℤ)) →
      macdonaldCoeff r m j * macdonaldCoeff r n (k - j) * plancherelMellin r k = 0 := by
    intro k _ hk
    rw [Finset.mem_Icc] at hk
    have hgt : n < (k - j).natAbs := by omega
    have hcoeff : macdonaldCoeff r n (k - j) = 0 := by
      by_cases hn0 : n = 0
      · subst hn0
        have hne : k - j ≠ 0 := by omega
        simp only [macdonaldCoeff, ↓reduceIte, hne]
      · have hne : (k - j).natAbs ≠ n := ne_of_gt hgt
        have hnotlt : ¬ (k - j).natAbs < n := not_lt.mpr (le_of_lt hgt)
        simp only [macdonaldCoeff, hn0, hne, hnotlt, ↓reduceIte]
    rw [hcoeff, mul_zero, zero_mul]
  have hsub : Finset.Icc (j - (n : ℤ)) (j + (n : ℤ)) ⊆
      Finset.Icc (-((m + n : ℕ) : ℤ)) ((m + n : ℕ) : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_nbij' (fun k => k - j) (fun l => j + l) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
  · intro k _; omega
  · intro l _; omega
  · intro k _
    have hkj : j + (k - j) = k := by ring
    rw [hkj, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ r n
    exact plancherel_diff_eq r n
  · intro K _ _ _ _ r hr M heq hvan
    exact plancherel_unique hr M heq hvan
  · intro K _ _ _ r N
    rw [sum_Icc_straddle r N N]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    calc (r ^ N + r ^ N) / 2 = (2 * r ^ N) / 2 := by congr 1; ring
      _ = r ^ N := mul_div_cancel_left₀ _ h2
  · intro K _ _ _ r m n
    constructor
    · by_cases hm : m = 0
      · subst hm
        simp only [plancherelPair, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
          macdonaldCoeff, ↓reduceIte, plancherelMellin, mul_one]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have h := macdonald_inner_zero r hm1 (j := 0) (by simpa using Nat.pos_of_ne_zero hm)
        simpa only [plancherelPair, zero_add, hm, ↓reduceIte] using h
    · rw [plancherelPair_laurentMul]
      by_cases hmn : m = n
      · subst hmn
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
            macdonaldCoeff, ↓reduceIte, add_zero, plancherelMellin, mul_one, sq]
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          let F : ℤ → K := fun j =>
            macdonaldCoeff r m j *
              ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                macdonaldCoeff r m l * plancherelMellin r (j + l)
          change ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), F j = _
          have hpart : Finset.Icc (-(m : ℤ)) (m : ℤ) =
              insert (-(m : ℤ)) (insert (m : ℤ)
                (Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : -(m : ℤ) ∉
              insert (m : ℤ) (Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnot2 : (m : ℤ) ∉ Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
          have hmid : ∑ j ∈ Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ), F j = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j hj
            rw [Finset.mem_Icc] at hj
            dsimp only [F]
            rw [macdonald_inner_zero r hm1 (by omega), mul_zero]
          have hb1 : F (-(m : ℤ)) = (1 + r) / 2 := by
            dsimp only [F]
            have hc1 : macdonaldCoeff r m (-(m : ℤ)) = 1 := by
              simp only [macdonaldCoeff, hm0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
            rw [hc1, one_mul]
            exact macdonald_inner_boundary r hm1 (by simp only [Int.natAbs_neg, Int.natAbs_natCast])
          have hb2 : F (m : ℤ) = (1 + r) / 2 := by
            dsimp only [F]
            have hc2 : macdonaldCoeff r m (m : ℤ) = 1 := by
              simp only [macdonaldCoeff, hm0, ↓reduceIte, Int.natAbs_natCast]
            rw [hc2, one_mul]
            exact macdonald_inner_boundary r hm1 (by simp only [Int.natAbs_natCast])
          rw [hmid, hb1, hb2, add_zero]
          simp only [↓reduceIte, hm0]
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          rw [← add_div]
          calc (1 + r + (1 + r)) / 2 = (2 * (1 + r)) / 2 := by congr 1; ring
            _ = 1 + r := mul_div_cancel_left₀ _ h2
      · simp only [hmn, ↓reduceIte]
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have hn1 : 1 ≤ n := by omega
          refine Finset.sum_eq_zero ?_
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [macdonald_inner_zero r hn1 (by omega), mul_zero]
        · have hm1 : 1 ≤ m := by omega
          have hswap :
              ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                macdonaldCoeff r m j *
                  ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                    macdonaldCoeff r n l * plancherelMellin r (j + l) =
              ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                macdonaldCoeff r n l *
                  ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                    macdonaldCoeff r m j * plancherelMellin r (l + j) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro l _
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [add_comm j l]
            ring
          rw [hswap]
          refine Finset.sum_eq_zero ?_
          intro l hl
          rw [Finset.mem_Icc] at hl
          rw [macdonald_inner_zero r hm1 (by omega), mul_zero]
