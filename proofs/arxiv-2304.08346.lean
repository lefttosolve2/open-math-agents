import OMAStatements.S_arxiv_2304_08346
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2304_08346

section Proof

private lemma case_three (k : Fin 3 → ℝ) :
    invariant k ≤ 0 ∧ (invariant k = 0 ↔
      ∃ i : Fin 3, ∃ c : ℝ, ∀ j : Fin 3, j ≠ i → k j = c) := by
  have hinv : invariant k =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (k i - k j) ^ 2 * (k j - k l) ^ 2 * (k l - k i) ^ 2) := by
    simp [invariant]
  rw [hinv]
  have hterm_nonneg : ∀ i j l : Fin 3,
      0 ≤ (k i - k j) ^ 2 * (k j - k l) ^ 2 * (k l - k i) ^ 2 := fun i j l => by
    positivity
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      (k i - k j) ^ 2 * (k j - k l) ^ 2 * (k l - k i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hterm_nonneg i j l
  refine ⟨by linarith, ?_⟩
  rw [neg_eq_zero]
  constructor
  · intro hzero
    have hall : ∀ i j l : Fin 3,
        (k i - k j) ^ 2 * (k j - k l) ^ 2 * (k l - k i) ^ 2 = 0 := by
      intro i j l
      have h1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          ∑ b : Fin 3, ∑ d : Fin 3,
            (k a - k b) ^ 2 * (k b - k d) ^ 2 * (k d - k a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => hterm_nonneg a b d).mp hzero
      have h2 : ∀ b ∈ (Finset.univ : Finset (Fin 3)),
          ∑ d : Fin 3, (k i - k b) ^ 2 * (k b - k d) ^ 2 * (k d - k i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          Finset.sum_nonneg fun d _ => hterm_nonneg i b d).mp (h1 i (Finset.mem_univ _))
      have h3 : ∀ d ∈ (Finset.univ : Finset (Fin 3)),
          (k i - k j) ^ 2 * (k j - k d) ^ 2 * (k d - k i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hterm_nonneg i j d).mp
          (h2 j (Finset.mem_univ _))
      exact h3 l (Finset.mem_univ _)
    have h012 := hall 0 1 2
    have hcases : k 0 = k 1 ∨ k 1 = k 2 ∨ k 2 = k 0 := by
      rcases mul_eq_zero.mp h012 with h12 | h20
      · rcases mul_eq_zero.mp h12 with h01 | h12'
        · left; linarith [sq_eq_zero_iff.mp h01]
        · right; left; linarith [sq_eq_zero_iff.mp h12']
      · right; right; linarith [sq_eq_zero_iff.mp h20]
    rcases hcases with h01 | h12 | h20
    · refine ⟨2, k 0, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · exact h01.symm
      · exact absurd rfl hj
    · refine ⟨0, k 1, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · exact h12.symm
    · refine ⟨1, k 0, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · exact h20
  · rintro ⟨i, c, hc⟩
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun d _ => ?_
    by_cases hab : a = b
    · simp [hab]
    by_cases hbd : b = d
    · simp [hbd]
    by_cases hda : d = a
    · simp [hda]
    by_cases hai : a = i
    · have hbi : b ≠ i := fun h => hab (hai.trans h.symm)
      have hdi : d ≠ i := fun h => hda (h.trans hai.symm)
      rw [hc b hbi, hc d hdi]
      ring
    · by_cases hbi : b = i
      · have hdi : d ≠ i := fun h => hbd (hbi.trans h.symm)
        rw [hc a hai, hc d hdi]
        ring
      · rw [hc a hai, hc b hbi]
        ring

private lemma invariant_eq_zero_of_almost_const {n : ℕ} (hn4 : 4 ≤ n) (k : Fin n → ℝ)
    (hsum : ∑ i, k i = 0) (i₀ : Fin n) (c : ℝ) (hc : ∀ j, j ≠ i₀ → k j = c) :
    invariant k = 0 := by
  have hn3 : n ≠ 3 := by omega
  have hinv : invariant k = (∑ i, k i ^ 4) -
      (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 2 := by
    simp [invariant, hn3]
  rw [hinv]
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hScard : (S.card : ℝ) = (n : ℝ) - 1 := by
    have hcS : S.card = n - 1 := by
      simp [S, Finset.card_erase_of_mem]
    rw [hcS, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsum_split : ∀ f : Fin n → ℝ, ∑ i, f i = f i₀ + ∑ i ∈ S, f i := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hki₀ : k i₀ = -(((n : ℝ) - 1) * c) := by
    have h1 := hsum
    rw [hsum_split] at h1
    have h2 : ∑ i ∈ S, k i = ((n : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl fun j hj => hc j (Finset.ne_of_mem_erase hj),
        Finset.sum_const, nsmul_eq_mul, hScard]
    linarith
  have hs2 : ∑ i, k i ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * c ^ 2 := by
    rw [hsum_split]
    have h2 : ∑ i ∈ S, k i ^ 2 = ((n : ℝ) - 1) * c ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.ne_of_mem_erase hj)],
        Finset.sum_const, nsmul_eq_mul, hScard]
    rw [hki₀, h2]
    ring
  have hs4 : ∑ i, k i ^ 4 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * n + 3) * c ^ 4 := by
    rw [hsum_split]
    have h2 : ∑ i ∈ S, k i ^ 4 = ((n : ℝ) - 1) * c ^ 4 := by
      rw [Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.ne_of_mem_erase hj)],
        Finset.sum_const, nsmul_eq_mul, hScard]
    rw [hki₀, h2]
    ring
  rw [hs2, hs4]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  field_simp
  ring

private lemma normalized_neg_invariant_pos {n : ℕ} (hn4 : 4 ≤ n) (x : Fin n → ℝ)
    (i₀ : Fin n) (hx0 : x i₀ = 1) (hxle : ∀ i, |x i| ≤ 1) (hxsum : ∑ i, x i = 0) :
    invariant x ≤ 0 ∧ (invariant x = 0 → ∀ j, j ≠ i₀ → x j = -1 / ((n : ℝ) - 1)) := by
  have hn3 : n ≠ 3 := by omega
  have hinv : invariant x = (∑ i, x i ^ 4) -
      (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, x i ^ 2) ^ 2 := by
    simp [invariant, hn3]
  let m : ℝ := (n : ℝ) - 1
  have hm3 : (3 : ℝ) ≤ m := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hm0 : m ≠ 0 := by linarith
  have hm10 : m + 1 ≠ 0 := by linarith
  have hn_eq : (n : ℝ) = m + 1 := by ring
  let c : ℝ := -1 / m
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hScard_nat : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem]
  have hScard : (S.card : ℝ) = m := by
    rw [hScard_nat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let y : Fin n → ℝ := fun i => x i - c
  have hsum_split : ∀ f : Fin n → ℝ, ∑ i, f i = f i₀ + ∑ i ∈ S, f i := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hysum : ∑ i ∈ S, y i = 0 := by
    have hxS : ∑ i ∈ S, x i = -1 := by
      have h1 := hxsum
      rw [hsum_split, hx0] at h1
      linarith
    have hcS : ∑ i ∈ S, c = -1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hScard]
      dsimp only [c]
      field_simp
    calc ∑ i ∈ S, y i = (∑ i ∈ S, x i) - ∑ i ∈ S, c := Finset.sum_sub_distrib
      _ = (-1) - (-1) := by rw [hxS, hcS]
      _ = 0 := by ring
  let T : ℝ := ∑ i ∈ S, y i ^ 2
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hS2 : ∑ i, x i ^ 2 = (m + 1) / m + T := by
    rw [hsum_split, hx0]
    have h1 : ∑ i ∈ S, x i ^ 2 = ∑ i ∈ S, (c ^ 2 + 2 * c * y i + y i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hScard, ← Finset.mul_sum, hysum]
    dsimp only [c, T]
    field_simp
    ring
  have hS4 : ∑ i, x i ^ 4 = (m ^ 3 + 1) / m ^ 3 + (6 / m ^ 2) * T -
      (4 / m) * (∑ i ∈ S, y i ^ 3) + (∑ i ∈ S, y i ^ 4) := by
    rw [hsum_split, hx0]
    have h1 : ∑ i ∈ S, x i ^ 4 =
        ∑ i ∈ S, (c ^ 4 + 4 * c ^ 3 * y i + 6 * c ^ 2 * y i ^ 2 +
          4 * c * y i ^ 3 + y i ^ 4) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hysum]
    dsimp only [c, T]
    field_simp
    ring
  have hneg_inv : -invariant x =
      (2 * (m ^ 2 - m - 2) / m ^ 2) * T +
      ((m ^ 2 - m + 1) / ((m + 1) * m)) * T ^ 2 +
      (4 / m) * (∑ i ∈ S, y i ^ 3) - (∑ i ∈ S, y i ^ 4) := by
    rw [hinv, hS2, hS4, hn_eq]
    have hsub : m + 1 - 1 = m := by ring
    rw [hsub]
    field_simp
    ring
  have hy_bounds : ∀ i ∈ S, -(m - 1) / m ≤ y i ∧ y i ≤ (m + 1) / m := by
    intro i _
    have hb : -1 ≤ x i ∧ x i ≤ 1 := abs_le.mp (hxle i)
    have h1 : -(m - 1) / m = -1 - c := by dsimp only [c]; field_simp; ring
    have h2 : (m + 1) / m = 1 - c := by dsimp only [c]; field_simp; ring
    dsimp only [y]
    constructor <;> linarith
  have hmain_pos : 0 < T → 0 < -invariant x := by
    intro hTpos
    by_cases hn6 : 6 ≤ n
    · have hm5 : (5 : ℝ) ≤ m := by
        have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
        linarith
      have hpt : ∀ i ∈ S,
          y i ^ 4 - (4 / m) * y i ^ 3 ≤ ((m ^ 2 + 2 * m - 3) / m ^ 2) * y i ^ 2 := by
        intro i hi
        obtain ⟨hlo, hhi⟩ := hy_bounds i hi
        have hfac : ((m ^ 2 + 2 * m - 3) / m ^ 2) - (y i ^ 2 - (4 / m) * y i) =
            ((m + 3) / m - y i) * (y i + (m - 1) / m) := by
          field_simp
          ring
        have h1 : 0 ≤ (m + 3) / m - y i := by
          have : (m + 1) / m ≤ (m + 3) / m := by
            apply div_le_div_of_nonneg_right (by linarith) (by linarith)
          linarith
        have h2 : 0 ≤ y i + (m - 1) / m := by
          have : -(m - 1) / m = -((m - 1) / m) := by ring
          linarith
        have hquad : y i ^ 2 - (4 / m) * y i ≤ (m ^ 2 + 2 * m - 3) / m ^ 2 := by
          nlinarith [mul_nonneg h1 h2]
        nlinarith [sq_nonneg (y i)]
      have hsum_bd : (∑ i ∈ S, y i ^ 4) - (4 / m) * (∑ i ∈ S, y i ^ 3) ≤
          ((m ^ 2 + 2 * m - 3) / m ^ 2) * T := by
        calc (∑ i ∈ S, y i ^ 4) - (4 / m) * (∑ i ∈ S, y i ^ 3)
            = ∑ i ∈ S, (y i ^ 4 - (4 / m) * y i ^ 3) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          _ ≤ ∑ i ∈ S, ((m ^ 2 + 2 * m - 3) / m ^ 2) * y i ^ 2 :=
                Finset.sum_le_sum hpt
          _ = ((m ^ 2 + 2 * m - 3) / m ^ 2) * T := by
                rw [← Finset.mul_sum]
      have hlin : 0 < (2 * (m ^ 2 - m - 2) / m ^ 2 - (m ^ 2 + 2 * m - 3) / m ^ 2) * T := by
        have hcoeff : 0 < (m ^ 2 - 4 * m - 1) / m ^ 2 := by
          apply div_pos _ (by positivity)
          nlinarith
        have heq : 2 * (m ^ 2 - m - 2) / m ^ 2 - (m ^ 2 + 2 * m - 3) / m ^ 2 =
            (m ^ 2 - 4 * m - 1) / m ^ 2 := by ring
        rw [heq]
        exact mul_pos hcoeff hTpos
      have hquad_nonneg : 0 ≤ ((m ^ 2 - m + 1) / ((m + 1) * m)) * T ^ 2 := by
        have hnum : 0 ≤ m ^ 2 - m + 1 := by nlinarith
        have hden : 0 ≤ (m + 1) * m := by positivity
        exact mul_nonneg (div_nonneg hnum hden) (sq_nonneg T)
      linarith
    · have hn45 : n = 4 ∨ n = 5 := by omega
      rcases hn45 with rfl | rfl
      · have hm_eq : m = 3 := by norm_num [m]
        have hScard3 : S.card = 3 := by omega
        obtain ⟨a, b, d, hab, had, hbd, hS_eq⟩ := Finset.card_eq_three.mp hScard3
        have hsum_y : y a + y b + y d = 0 := by
          have h1 := hysum
          rw [hS_eq, Finset.sum_insert (by simp [hab, had]),
            Finset.sum_insert (by simp [hbd]), Finset.sum_singleton] at h1
          linarith
        have hT_eq : T = y a ^ 2 + y b ^ 2 + y d ^ 2 := by
          dsimp only [T]
          rw [hS_eq, Finset.sum_insert (by simp [hab, had]),
            Finset.sum_insert (by simp [hbd]), Finset.sum_singleton]
          ring
        have hS3_eq : ∑ i ∈ S, y i ^ 3 = y a ^ 3 + y b ^ 3 + y d ^ 3 := by
          rw [hS_eq, Finset.sum_insert (by simp [hab, had]),
            Finset.sum_insert (by simp [hbd]), Finset.sum_singleton]
          ring
        have hS4_eq : ∑ i ∈ S, y i ^ 4 = y a ^ 4 + y b ^ 4 + y d ^ 4 := by
          rw [hS_eq, Finset.sum_insert (by simp [hab, had]),
            Finset.sum_insert (by simp [hbd]), Finset.sum_singleton]
          ring
        have hneg_simp : -invariant x = (8 / 9) * T + (1 / 12) * T ^ 2 + 4 * y a * y b * y d := by
          rw [hneg_inv, hm_eq, hS3_eq, hS4_eq]
          have hwd : y d = -(y a + y b) := by linarith
          rw [hT_eq, hwd]
          ring
        have hya : -(2 / 3 : ℝ) ≤ y a ∧ y a ≤ 4 / 3 := by
          have := hy_bounds a (by rw [hS_eq]; simp)
          rw [hm_eq] at this
          constructor <;> linarith
        have hyb : -(2 / 3 : ℝ) ≤ y b ∧ y b ≤ 4 / 3 := by
          have := hy_bounds b (by rw [hS_eq]; simp)
          rw [hm_eq] at this
          constructor <;> linarith
        have hyd : -(2 / 3 : ℝ) ≤ y d ∧ y d ≤ 4 / 3 := by
          have := hy_bounds d (by rw [hS_eq]; simp)
          rw [hm_eq] at this
          constructor <;> linarith
        have hT_lt : T < 32 / 3 := by
          have h1 : y a ^ 2 ≤ 16 / 9 := by nlinarith
          have h2 : y b ^ 2 ≤ 16 / 9 := by nlinarith
          have h3 : y d ^ 2 ≤ 16 / 9 := by nlinarith
          linarith
        have hdiff_pos : 0 < ((8 / 9) * T - (1 / 12) * T ^ 2) ^ 2 := by
          have h1 : 0 < (8 / 9) * T - (1 / 12) * T ^ 2 := by nlinarith
          positivity
        have hid : ((8 / 9) * T + (1 / 12) * T ^ 2) ^ 2 - (4 * y a * y b * y d) ^ 2 =
            ((8 / 9) * T - (1 / 12) * T ^ 2) ^ 2 +
              (16 / 27) * (y a - y b) ^ 2 * (2 * y a + y b) ^ 2 * (y a + 2 * y b) ^ 2 := by
          have hwd : y d = -(y a + y b) := by linarith
          rw [hT_eq, hwd]
          ring
        have hsq_nonneg : 0 ≤ (16 / 27 : ℝ) * (y a - y b) ^ 2 * (2 * y a + y b) ^ 2 *
            (y a + 2 * y b) ^ 2 := by positivity
        have hA_pos : 0 < (8 / 9) * T + (1 / 12) * T ^ 2 := by nlinarith
        rw [hneg_simp]
        nlinarith
      · have hm_eq : m = 4 := by norm_num [m]
        have hneg5 : -invariant x = (5 / 4) * T + (13 / 20) * T ^ 2 +
            (∑ i ∈ S, y i ^ 3) - (∑ i ∈ S, y i ^ 4) := by
          rw [hneg_inv, hm_eq]
          ring
        by_cases hT_small : T ≤ 1 / 4
        · have hpt : ∀ i ∈ S, y i ^ 4 - y i ^ 3 ≤ (3 / 4) * y i ^ 2 := by
            intro i hi
            have hsq : y i ^ 2 ≤ T :=
              Finset.single_le_sum (fun j _ => sq_nonneg (y j)) hi
            have hy_le : -(1 / 2 : ℝ) ≤ y i ∧ y i ≤ 1 / 2 := by
              constructor <;> nlinarith
            have hquad : y i ^ 2 - y i ≤ 3 / 4 := by nlinarith
            nlinarith [sq_nonneg (y i)]
          have hsum_bd : (∑ i ∈ S, y i ^ 4) - (∑ i ∈ S, y i ^ 3) ≤ (3 / 4) * T := by
            calc (∑ i ∈ S, y i ^ 4) - (∑ i ∈ S, y i ^ 3)
                = ∑ i ∈ S, (y i ^ 4 - y i ^ 3) := (Finset.sum_sub_distrib).symm
              _ ≤ ∑ i ∈ S, (3 / 4) * y i ^ 2 := Finset.sum_le_sum hpt
              _ = (3 / 4) * T := by rw [← Finset.mul_sum]
          nlinarith
        · push_neg at hT_small
          have hpt : ∀ i ∈ S, y i ^ 4 - y i ^ 3 ≤ (21 / 16) * y i ^ 2 := by
            intro i hi
            obtain ⟨hlo, hhi⟩ := hy_bounds i hi
            rw [hm_eq] at hlo hhi
            have hfac : (21 / 16 : ℝ) - (y i ^ 2 - y i) =
                (7 / 4 - y i) * (y i + 3 / 4) := by ring
            have hquad : y i ^ 2 - y i ≤ 21 / 16 := by nlinarith
            nlinarith [sq_nonneg (y i)]
          have hsum_bd : (∑ i ∈ S, y i ^ 4) - (∑ i ∈ S, y i ^ 3) ≤ (21 / 16) * T := by
            calc (∑ i ∈ S, y i ^ 4) - (∑ i ∈ S, y i ^ 3)
                = ∑ i ∈ S, (y i ^ 4 - y i ^ 3) := (Finset.sum_sub_distrib).symm
              _ ≤ ∑ i ∈ S, (21 / 16) * y i ^ 2 := Finset.sum_le_sum hpt
              _ = (21 / 16) * T := by rw [← Finset.mul_sum]
          nlinarith
  have hle : invariant x ≤ 0 := by
    rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
    · have hy0 : ∀ i ∈ S, y i = 0 := fun i hi =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp
          hT0.symm i hi)
      have hxc : ∀ j, j ≠ i₀ → x j = c := fun j hj => by
        have := hy0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        dsimp only [y] at this
        linarith
      rw [invariant_eq_zero_of_almost_const hn4 x hxsum i₀ c hxc]
    · linarith [hmain_pos hTpos]
  refine ⟨hle, fun hzero j hj => ?_⟩
  have hT0 : T = 0 := by
    by_contra hne
    have hTpos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hne)
    linarith [hmain_pos hTpos]
  have hy0 : y j = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (y l)).mp
      hT0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  dsimp only [y, c, m] at hy0
  linarith

private theorem solution_aux :
    ∀ (n : ℕ) (_ : 3 ≤ n) (k : Fin n → ℝ), (∑ i, k i = 0) →
      invariant k ≤ 0 ∧ (invariant k = 0 ↔
        ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  intro n hn k hsum
  by_cases hn3 : n = 3
  · subst hn3
    exact case_three k
  · have hn4 : 4 ≤ n := by omega
    by_cases hkz : ∀ i, k i = 0
    · have hinv0 : invariant k = 0 := by
        simp [invariant, hn3, hkz]
      refine ⟨by linarith, ⟨fun _ => ⟨⟨0, by omega⟩, 0, fun j _ => hkz j⟩, fun _ => hinv0⟩⟩
    · push_neg at hkz
      obtain ⟨i₁, hi₁⟩ := hkz
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
      obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |k i|) hne_univ
      let M : ℝ := |k i₀|
      have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hi₁) (hmax i₁ (Finset.mem_univ i₁))
      let s : ℝ := if 0 ≤ k i₀ then 1 else -1
      have hs2 : s ^ 2 = 1 := by
        dsimp only [s]; split_ifs <;> norm_num
      have hs_ki₀ : s * k i₀ = M := by
        dsimp only [s, M]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push_neg at h
          rw [neg_one_mul, abs_of_neg h]
      let x : Fin n → ℝ := fun i => (s / M) * k i
      have hx0 : x i₀ = 1 := by
        dsimp only [x]
        rw [div_mul_eq_mul_div, hs_ki₀, div_self (ne_of_gt hM_pos)]
      have hxle : ∀ i, |x i| ≤ 1 := by
        intro i
        dsimp only [x]
        rw [abs_mul, abs_div, abs_of_pos hM_pos]
        have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        rw [hs_abs, one_div, inv_mul_le_iff₀ hM_pos, mul_one]
        exact hmax i (Finset.mem_univ i)
      have hxsum : ∑ i, x i = 0 := by
        dsimp only [x]
        rw [← Finset.mul_sum, hsum, mul_zero]
      have hscale : invariant k = M ^ 4 * invariant x := by
        have hinv_k : invariant k = (∑ i, k i ^ 4) -
            (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 2 := by
          simp [invariant, hn3]
        have hinv_x : invariant x = (∑ i, x i ^ 4) -
            (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, x i ^ 2) ^ 2 := by
          simp [invariant, hn3]
        have h2 : ∑ i, x i ^ 2 = (1 / M ^ 2) * ∑ i, k i ^ 2 := by
          calc ∑ i, x i ^ 2 = ∑ i, (1 / M ^ 2) * k i ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [x]
                rw [mul_pow, div_pow, hs2]
            _ = (1 / M ^ 2) * ∑ i, k i ^ 2 := by rw [← Finset.mul_sum]
        have h4 : ∑ i, x i ^ 4 = (1 / M ^ 4) * ∑ i, k i ^ 4 := by
          calc ∑ i, x i ^ 4 = ∑ i, (1 / M ^ 4) * k i ^ 4 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [x]
                have hs4 : s ^ 4 = 1 := by linear_combination (s ^ 2 + 1) * hs2
                rw [mul_pow, div_pow, hs4]
            _ = (1 / M ^ 4) * ∑ i, k i ^ 4 := by rw [← Finset.mul_sum]
        rw [hinv_k, hinv_x, h2, h4]
        have hM4 : M ^ 4 ≠ 0 := by positivity
        field_simp
      obtain ⟨hx_le, hx_eq⟩ := normalized_neg_invariant_pos hn4 x i₀ hx0 hxle hxsum
      refine ⟨by rw [hscale]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx_le, ?_⟩
      constructor
      · intro hzero
        have hx0' : invariant x = 0 := by
          rw [hscale] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
        have hxc := hx_eq hx0'
        refine ⟨i₀, -(s * M) / ((n : ℝ) - 1), fun j hj => ?_⟩
        have hxj := hxc j hj
        dsimp only [x] at hxj
        have hkj : k j = (s * M) * x j := by
          dsimp only [x]
          have hMne : M ≠ 0 := ne_of_gt hM_pos
          calc k j = s ^ 2 * k j := by rw [hs2, one_mul]
            _ = (s * M) * ((s / M) * k j) := by field_simp
        rw [hkj, hxj]
        ring
      · rintro ⟨i, c, hc⟩
        exact invariant_eq_zero_of_almost_const hn4 k hsum i c hc

end Proof

end OMA.S_arxiv_2304_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main :=
  OMA.S_arxiv_2304_08346.solution_aux
