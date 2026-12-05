import OMAStatements.S_arxiv_2304_08346
import Mathlib

/-!
# Pointwise quartic curvature-rigidity inequality for all dimensions `n ≥ 3` (arXiv:2304.08346)

We prove the full dimensional extension conjectured in the abstract of Tyrrell (arXiv:2304.08346):
* For `n = 3`, `invariant k = -(∑ i j l, (k i - k j)^2 (k j - k l)^2 (k l - k i)^2) ≤ 0`,
  vanishing iff at least two of the three principal curvatures agree.
* For `n ≥ 4`, if `k ≠ 0` and `∑ k = 0`, we reflect `k ↦ -k` if needed so `k i₀ = M = max_j |k j| > 0`,
  write `a = M / (n - 1)` and `y j = k j + a` on `T = univ.erase i₀` (so `∑_{j ∈ T} y j = 0` and
  `-(n - 2) a ≤ y j ≤ n a`), expanding `Cₙ S² - ∑ k⁴ = 2 n (n - 3) a² s₂ + 4 a s₃ + Cₙ s₂² - s₄`.
  * For `n ≥ 5`, `Cₙ s₂² - s₄ ≥ -(1 - Cₙ) s₄` yields `∑_{j ∈ T} y j² Q(y j)` where the concave
    quadratic `Q` is strictly positive on `[-(n - 2) a, n a]`.
  * For `n = 4`, the three-variable zero-sum identities `s₄ = s₂² / 2` and `s₂³ ≥ 6 s₃²` together
    with `s₂ ≤ 48 a²` force `96 a² s₂ + 48 a s₃ + s₂² > 0` whenever `s₂ > 0`.
-/

open scoped BigOperators

namespace OMA.P230408346

private lemma invariant_neg {n : ℕ} (k : Fin n → ℝ) :
    OMA.S_arxiv_2304_08346.invariant (-k) = OMA.S_arxiv_2304_08346.invariant k := by
  by_cases hn : n = 3
  · simp only [OMA.S_arxiv_2304_08346.invariant, hn, ↓reduceIte, Pi.neg_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp only [OMA.S_arxiv_2304_08346.invariant, hn, ↓reduceIte, Pi.neg_apply]
    have h4 : (∑ i : Fin n, (-k i) ^ 4) = ∑ i : Fin n, k i ^ 4 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin n, (-k i) ^ 2) = ∑ i : Fin n, k i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4, h2]

private lemma exists_one_distinct_neg {n : ℕ} (k : Fin n → ℝ) :
    (∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → (-k) j = c) ↔
      (∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  constructor
  · rintro ⟨i, c, hc⟩
    refine ⟨i, -c, fun j hj => ?_⟩
    have h := hc j hj
    simp only [Pi.neg_apply] at h
    linarith
  · rintro ⟨i, c, hc⟩
    refine ⟨i, -c, fun j hj => ?_⟩
    simp only [Pi.neg_apply, hc j hj]

private lemma sum_sq_le_sq_sum {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∑ x ∈ s, g x ^ 2 ≤ (∑ x ∈ s, g x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ g x := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hsum0 : 0 ≤ ∑ x ∈ s, g x := Finset.sum_nonneg hs0
    have hih := ih hs0
    nlinarith

private lemma quad_pos_on_Icc {A B D L R y : ℝ} (hA : 0 < A) (hLR : L < R)
    (hyL : L ≤ y) (hyR : y ≤ R)
    (hQL : 0 < -A * L ^ 2 + B * L + D) (hQR : 0 < -A * R ^ 2 + B * R + D) :
    0 < -A * y ^ 2 + B * y + D := by
  have hid : -A * y ^ 2 + B * y + D =
      ((R - y) / (R - L)) * (-A * L ^ 2 + B * L + D) +
      ((y - L) / (R - L)) * (-A * R ^ 2 + B * R + D) +
      A * (y - L) * (R - y) := by
    have hne : R - L ≠ 0 := sub_ne_zero.mpr hLR.ne'
    field_simp [hne]
    ring
  rw [hid]
  have h1 : 0 ≤ ((R - y) / (R - L)) * (-A * L ^ 2 + B * L + D) := by positivity
  have h2 : 0 ≤ ((y - L) / (R - L)) * (-A * R ^ 2 + B * R + D) := by positivity
  have h3 : 0 ≤ A * (y - L) * (R - y) :=
    mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hyL)) (sub_nonneg.mpr hyR)
  by_cases hmid : y ≤ (L + R) / 2
  · have hcoef : 0 < (R - y) / (R - L) := div_pos (by linarith) (sub_pos.mpr hLR)
    have hpos1 : 0 < ((R - y) / (R - L)) * (-A * L ^ 2 + B * L + D) := mul_pos hcoef hQL
    linarith
  · have hcoef : 0 < (y - L) / (R - L) := div_pos (by linarith) (sub_pos.mpr hLR)
    have hpos2 : 0 < ((y - L) / (R - L)) * (-A * R ^ 2 + B * R + D) := mul_pos hcoef hQR
    linarith

private lemma case_n3 (k : Fin 3 → ℝ) :
    OMA.S_arxiv_2304_08346.invariant k ≤ 0 ∧
      (OMA.S_arxiv_2304_08346.invariant k = 0 ↔
        ∃ i : Fin 3, ∃ c : ℝ, ∀ j : Fin 3, j ≠ i → k j = c) := by
  let f : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun i j l => (k i - k j) ^ 2 * (k j - k l) ^ 2 * (k l - k i) ^ 2
  have hinv : OMA.S_arxiv_2304_08346.invariant k = -(∑ i, ∑ j, ∑ l, f i j l) := by
    simp [OMA.S_arxiv_2304_08346.invariant, f]
  have hnn : ∀ i j l, 0 ≤ f i j l := fun i j l => by positivity
  have hle : OMA.S_arxiv_2304_08346.invariant k ≤ 0 := by
    rw [hinv]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hnn _ _ _)
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [hinv, neg_eq_zero] at heq
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hnn i j l) |>.mp heq 0 (Finset.mem_univ _)
    have h01 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun l _ =>
      hnn 0 j l) |>.mp h0 1 (Finset.mem_univ _)
    have h012 := Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn 0 1 l) |>.mp h01 2
      (Finset.mem_univ _)
    dsimp [f] at h012
    rcases mul_eq_zero.mp h012 with h12 | h20
    · rcases mul_eq_zero.mp h12 with h01' | h12'
      · refine ⟨2, k 0, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h01')).symm
        · exact absurd rfl hj
      · refine ⟨0, k 1, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · rfl
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h12')).symm
    · refine ⟨1, k 0, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h20)
  · rintro ⟨i, c, hc⟩
    rw [hinv, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun l _ => ?_
    dsimp [f]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases l <;>
      simp_all [sub_self]

private lemma inv_eq_zero_of_one_distinct {n : ℕ} (hn4 : 4 ≤ n) (k : Fin n → ℝ)
    (hsum : ∑ j, k j = 0) (heq : ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) :
    OMA.S_arxiv_2304_08346.invariant k = 0 := by
  have hn3 : n ≠ 3 := by omega
  simp only [OMA.S_arxiv_2304_08346.invariant, hn3, ↓reduceIte]
  obtain ⟨i, c, hc⟩ := heq
  let T : Finset (Fin n) := Finset.univ.erase i
  have hTcard : (T.card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hsum_split : ∑ j : Fin n, k j = k i + ∑ j ∈ T, k j :=
    (Finset.add_sum_erase _ k (Finset.mem_univ i)).symm
  have hTsum : ∑ j ∈ T, k j = ((n : ℝ) - 1) * c := by
    calc ∑ j ∈ T, k j = ∑ _ ∈ T, c :=
          Finset.sum_congr rfl fun j hj => hc j (Finset.mem_erase.mp hj).1
      _ = (T.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * c := by rw [hTcard]
  have hki : k i = -(((n : ℝ) - 1) * c) := by linarith
  have hs2 : ∑ j : Fin n, k j ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * c ^ 2 := by
    rw [← Finset.add_sum_erase _ (fun j => k j ^ 2) (Finset.mem_univ i)]
    have hT2 : ∑ j ∈ T, k j ^ 2 = ((n : ℝ) - 1) * c ^ 2 := by
      calc ∑ j ∈ T, k j ^ 2 = ∑ _ ∈ T, c ^ 2 :=
            Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.mem_erase.mp hj).1]
        _ = (T.card : ℝ) * c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * c ^ 2 := by rw [hTcard]
    rw [hT2, hki]
    ring
  have hs4 : ∑ j : Fin n, k j ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * n + 3) * c ^ 4 := by
    rw [← Finset.add_sum_erase _ (fun j => k j ^ 4) (Finset.mem_univ i)]
    have hT4 : ∑ j ∈ T, k j ^ 4 = ((n : ℝ) - 1) * c ^ 4 := by
      calc ∑ j ∈ T, k j ^ 4 = ∑ _ ∈ T, c ^ 4 :=
            Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.mem_erase.mp hj).1]
        _ = (T.card : ℝ) * c ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * c ^ 4 := by rw [hTcard]
    rw [hT4, hki]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
    linarith
  rw [hs2, hs4]
  field_simp [hn0, hn1]
  ring

private lemma n4_quad_pos {a s₂ s₃ : ℝ} (ha : 0 < a) (hs2 : 0 < s₂) (hs2_le : s₂ ≤ 48 * a ^ 2)
    (hs3_bd : 6 * s₃ ^ 2 ≤ s₂ ^ 3) :
    0 < 96 * a ^ 2 * s₂ + 48 * a * s₃ + s₂ ^ 2 := by
  have hstep1 : (48 * a * s₃) ^ 2 = 384 * a ^ 2 * (6 * s₃ ^ 2) := by ring
  have hstep2 : 384 * a ^ 2 * (6 * s₃ ^ 2) ≤ 384 * a ^ 2 * s₂ ^ 3 :=
    mul_le_mul_of_nonneg_left hs3_bd (by positivity)
  have hstep3 : (96 * a ^ 2 * s₂ + s₂ ^ 2) ^ 2 - 384 * a ^ 2 * s₂ ^ 3 =
      s₂ ^ 2 * (96 * a ^ 2 - s₂) ^ 2 := by ring
  have hgap : 0 < s₂ ^ 2 * (96 * a ^ 2 - s₂) ^ 2 := by
    have h48 : 48 * a ^ 2 ≤ 96 * a ^ 2 - s₂ := by linarith
    have hpos48 : 0 < 96 * a ^ 2 - s₂ := lt_of_lt_of_le (by positivity) h48
    positivity
  have hsq_strict : (48 * a * s₃) ^ 2 < (96 * a ^ 2 * s₂ + s₂ ^ 2) ^ 2 := by linarith
  by_contra! hle
  have h1 : 0 ≤ -(48 * a * s₃) - (96 * a ^ 2 * s₂ + s₂ ^ 2) := by linarith
  have h2 : 0 ≤ -(48 * a * s₃) + (96 * a ^ 2 * s₂ + s₂ ^ 2) := by
    linarith [show 0 ≤ 96 * a ^ 2 * s₂ + s₂ ^ 2 by positivity]
  have hdiff_nn : 0 ≤ (48 * a * s₃) ^ 2 - (96 * a ^ 2 * s₂ + s₂ ^ 2) ^ 2 := by
    calc (0 : ℝ) ≤ (-(48 * a * s₃) - (96 * a ^ 2 * s₂ + s₂ ^ 2)) *
          (-(48 * a * s₃) + (96 * a ^ 2 * s₂ + s₂ ^ 2)) := mul_nonneg h1 h2
      _ = (48 * a * s₃) ^ 2 - (96 * a ^ 2 * s₂ + s₂ ^ 2) ^ 2 := by ring
  linarith

private lemma ge5_quad_bounds {a r : ℝ} (ha : 0 < a) (hr : 5 ≤ r) :
    let A : ℝ := (2 * r - 3) / (r * (r - 1))
    let B : ℝ := 4 * a
    let D : ℝ := 2 * r * (r - 3) * a ^ 2
    let L : ℝ := -((r - 2) * a)
    let R : ℝ := r * a
    0 < A ∧ L < R ∧ 0 < -A * L ^ 2 + B * L + D ∧ 0 < -A * R ^ 2 + B * R + D := by
  intro A B D L R
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hden_pos : 0 < r * (r - 1) := mul_pos hr0 hr1
  have hA : 0 < A := div_pos (by linarith) hden_pos
  have hLR : L < R := by
    dsimp [L, R]
    nlinarith
  let m : ℝ := r - 5
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hrm : r = m + 5 := by dsimp [m]; ring
  have hQL : 0 < -A * L ^ 2 + B * L + D := by
    have hnum : (-A * L ^ 2 + B * L + D) * (r * (r - 1)) =
        a ^ 2 * (2 * m ^ 4 + 26 * m ^ 3 + 119 * m ^ 2 + 212 * m + 97) := by
      dsimp [A, B, D, L]
      field_simp [hr0.ne', hr1.ne']
      rw [hrm]
      ring
    have hprod_pos : 0 < (-A * L ^ 2 + B * L + D) * (r * (r - 1)) := by
      rw [hnum]
      positivity
    exact (mul_pos_iff_of_pos_right hden_pos).mp hprod_pos
  have hQR : 0 < -A * R ^ 2 + B * R + D := by
    have hnum : (-A * R ^ 2 + B * R + D) * (r * (r - 1)) =
        a ^ 2 * r ^ 2 * (2 * m ^ 2 + 14 * m + 25) := by
      dsimp [A, B, D, R]
      field_simp [hr0.ne', hr1.ne']
      rw [hrm]
      ring
    have hprod_pos : 0 < (-A * R ^ 2 + B * R + D) * (r * (r - 1)) := by
      rw [hnum]
      positivity
    exact (mul_pos_iff_of_pos_right hden_pos).mp hprod_pos
  exact ⟨hA, hLR, hQL, hQR⟩

private lemma case_ge4_normalized {n : ℕ} (hn4 : 4 ≤ n) (k : Fin n → ℝ)
    (hsum : ∑ j, k j = 0) (i₀ : Fin n) (hpos : 0 < k i₀)
    (hbound : ∀ j, -(k i₀) ≤ k j ∧ k j ≤ k i₀) :
    OMA.S_arxiv_2304_08346.invariant k ≤ 0 ∧
      (OMA.S_arxiv_2304_08346.invariant k = 0 →
        ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  have hn3 : n ≠ 3 := by omega
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  let a : ℝ := k i₀ / ((n : ℝ) - 1)
  have ha : 0 < a := div_pos hpos (by linarith)
  have hki0 : k i₀ = ((n : ℝ) - 1) * a := by
    dsimp [a]; field_simp [hn1]
  let T : Finset (Fin n) := Finset.univ.erase i₀
  have hTcard : (T.card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  let y : Fin n → ℝ := fun j => k j + a
  have hkj : ∀ j, k j = y j - a := fun j => by dsimp [y]; ring
  have hy_sum : ∑ j ∈ T, y j = 0 := by
    have hsumT : ∑ j ∈ T, k j = -k i₀ := by
      have hsp := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      linarith
    calc ∑ j ∈ T, (k j + a) = (∑ j ∈ T, k j) + (T.card : ℝ) * a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = -k i₀ + ((n : ℝ) - 1) * a := by rw [hsumT, hTcard]
      _ = 0 := by linarith
  let s₂ : ℝ := ∑ j ∈ T, y j ^ 2
  let s₃ : ℝ := ∑ j ∈ T, y j ^ 3
  let s₄ : ℝ := ∑ j ∈ T, y j ^ 4
  have hs₂_nn : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : ∑ j : Fin n, k j ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * a ^ 2 + s₂ := by
    rw [← Finset.add_sum_erase _ (fun j => k j ^ 2) (Finset.mem_univ i₀)]
    have hT2 : ∑ j ∈ T, k j ^ 2 = ((n : ℝ) - 1) * a ^ 2 + s₂ := by
      calc ∑ j ∈ T, k j ^ 2 = ∑ j ∈ T, (y j ^ 2 - 2 * a * y j + a ^ 2) :=
            Finset.sum_congr rfl fun j _ => by rw [hkj j]; ring
        _ = (∑ j ∈ T, y j ^ 2) - 2 * a * (∑ j ∈ T, y j) + (T.card : ℝ) * a ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * a ^ 2 + s₂ := by
            rw [hy_sum, hTcard]; dsimp [s₂]; ring
    rw [hT2, hki0]
    ring
  have hS4 : ∑ j : Fin n, k j ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * n + 3) * a ^ 4 +
        6 * a ^ 2 * s₂ - 4 * a * s₃ + s₄ := by
    rw [← Finset.add_sum_erase _ (fun j => k j ^ 4) (Finset.mem_univ i₀)]
    have hT4 : ∑ j ∈ T, k j ^ 4 =
        ((n : ℝ) - 1) * a ^ 4 + 6 * a ^ 2 * s₂ - 4 * a * s₃ + s₄ := by
      calc ∑ j ∈ T, k j ^ 4
          = ∑ j ∈ T, (y j ^ 4 - 4 * a * y j ^ 3 + 6 * a ^ 2 * y j ^ 2 -
              4 * a ^ 3 * y j + a ^ 4) :=
            Finset.sum_congr rfl fun j _ => by rw [hkj j]; ring
        _ = (∑ j ∈ T, y j ^ 4) - 4 * a * (∑ j ∈ T, y j ^ 3) + 6 * a ^ 2 * (∑ j ∈ T, y j ^ 2) -
              4 * a ^ 3 * (∑ j ∈ T, y j) + (T.card : ℝ) * a ^ 4 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * a ^ 4 + 6 * a ^ 2 * s₂ - 4 * a * s₃ + s₄ := by
            rw [hy_sum, hTcard]; dsimp [s₂, s₃, s₄]; ring
    rw [hT4, hki0]
    ring
  let Cn : ℝ := ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * ((n : ℝ) - 1))
  have hCn_pos : 0 < Cn := by
    dsimp [Cn]
    have hnum : 0 < (n : ℝ) ^ 2 - 3 * n + 3 := by nlinarith
    have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact div_pos hnum hden
  have hdiff : -OMA.S_arxiv_2304_08346.invariant k =
      2 * (n : ℝ) * ((n : ℝ) - 3) * a ^ 2 * s₂ + 4 * a * s₃ + Cn * s₂ ^ 2 - s₄ := by
    simp only [OMA.S_arxiv_2304_08346.invariant, hn3, ↓reduceIte]
    rw [neg_sub, hS2, hS4]
    dsimp [Cn]
    field_simp [hn0, hn1]
    ring
  have hy_bounds : ∀ j, -(((n : ℝ) - 2) * a) ≤ y j ∧ y j ≤ (n : ℝ) * a := by
    intro j
    obtain ⟨hlo, hhi⟩ := hbound j
    dsimp [y]
    constructor <;> linarith [hki0]
  have hy_zero_const : s₂ = 0 → ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c := by
    intro hs0
    have hy0 : ∀ j ∈ T, y j = 0 := by
      intro j hj
      have hj2 : y j ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hs0 j hj
      exact sq_eq_zero_iff.mp hj2
    refine ⟨i₀, -a, fun j hj => ?_⟩
    have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [hkj j, hy0 j hjT, zero_sub]
  by_cases hn4eq : n = 4
  · subst hn4eq
    have hT_eq : T = Finset.univ.image i₀.succAbove := by
      ext j
      rw [Finset.mem_erase, Finset.mem_image]
      constructor
      · intro ⟨hne, _⟩
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r, Finset.mem_univ r, hr⟩
      · rintro ⟨r, _, rfl⟩
        exact ⟨Fin.succAbove_ne i₀ r, Finset.mem_univ _⟩
    have hinj : Function.Injective i₀.succAbove := Fin.succAbove_right_injective
    let u := y (i₀.succAbove 0)
    let v := y (i₀.succAbove 1)
    let w := y (i₀.succAbove 2)
    have huw : u + v + w = 0 := by
      have hs := hy_sum
      rw [hT_eq, Finset.sum_image (fun x _ y' _ h => hinj h), Fin.sum_univ_three] at hs
      exact hs
    have hw : w = -u - v := by linarith
    have hs2_3 : s₂ = u ^ 2 + v ^ 2 + w ^ 2 := by
      dsimp [s₂]
      rw [hT_eq, Finset.sum_image (fun x _ y' _ h => hinj h), Fin.sum_univ_three]
    have hs3_3 : s₃ = u ^ 3 + v ^ 3 + w ^ 3 := by
      dsimp [s₃]
      rw [hT_eq, Finset.sum_image (fun x _ y' _ h => hinj h), Fin.sum_univ_three]
    have hs4_3 : s₄ = u ^ 4 + v ^ 4 + w ^ 4 := by
      dsimp [s₄]
      rw [hT_eq, Finset.sum_image (fun x _ y' _ h => hinj h), Fin.sum_univ_three]
    have hs4_eq : s₄ = s₂ ^ 2 / 2 := by
      rw [hs4_3, hs2_3, hw]; ring
    have hs3_bound : 6 * s₃ ^ 2 ≤ s₂ ^ 3 := by
      have hid : s₂ ^ 3 - 6 * s₃ ^ 2 = 2 * (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2 := by
        rw [hs2_3, hs3_3, hw]; ring
      have hnn : 0 ≤ 2 * (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2 := by positivity
      linarith
    have h12diff : 12 * (-OMA.S_arxiv_2304_08346.invariant k) =
        96 * a ^ 2 * s₂ + 48 * a * s₃ + s₂ ^ 2 := by
      rw [hdiff, hs4_eq]
      dsimp [Cn]
      norm_num
      ring
    have hs2_le48 : s₂ ≤ 48 * a ^ 2 := by
      have hb : ∀ z : Fin 4, y z ^ 2 ≤ 16 * a ^ 2 := by
        intro z
        obtain ⟨hlo, hhi⟩ := hy_bounds z
        norm_num at hlo hhi
        have hmul : 0 ≤ (4 * a - y z) * (4 * a + y z) := mul_nonneg (by linarith) (by linarith)
        linarith [show (4 * a - y z) * (4 * a + y z) = 16 * a ^ 2 - y z ^ 2 by ring]
      rw [hs2_3]
      linarith [hb (i₀.succAbove 0), hb (i₀.succAbove 1), hb (i₀.succAbove 2)]
    have hpos_of_s2_pos : 0 < s₂ → 0 < 96 * a ^ 2 * s₂ + 48 * a * s₃ + s₂ ^ 2 := fun hs2_pos =>
      n4_quad_pos ha hs2_pos hs2_le48 hs3_bound
    have hge0 : 0 ≤ -OMA.S_arxiv_2304_08346.invariant k := by
      rcases eq_or_lt_of_le hs₂_nn with hs0 | hspos
      · have hs3_0 : s₃ = 0 := by
          have h6 : 6 * s₃ ^ 2 ≤ 0 := by rw [← hs0] at hs3_bound; simpa using hs3_bound
          have hs3_sq : s₃ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg s₃)
          exact sq_eq_zero_iff.mp hs3_sq
        rw [hdiff, ← hs0, hs3_0, hs4_eq, ← hs0]
        norm_num
      · have h12pos := hpos_of_s2_pos hspos
        linarith
    refine ⟨by linarith, fun heq => ?_⟩
    apply hy_zero_const
    by_contra hsne
    have hspos : 0 < s₂ := lt_of_le_of_ne hs₂_nn (Ne.symm hsne)
    have h12pos := hpos_of_s2_pos hspos
    linarith
  · have hn5 : 5 ≤ n := by omega
    have hn5R : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn5
    have hs4_le : s₄ ≤ s₂ ^ 2 := by
      have h := sum_sq_le_sq_sum T (fun j => y j ^ 2) (fun _ _ => sq_nonneg _)
      simpa [s₄, s₂, ← pow_mul] using h
    have h1_sub_Cn : 1 - Cn = (2 * (n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp [Cn]
      field_simp [hn0, hn1]
      ring
    let A : ℝ := (2 * (n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1))
    let B : ℝ := 4 * a
    let D : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 3) * a ^ 2
    let L : ℝ := -(((n : ℝ) - 2) * a)
    let R : ℝ := (n : ℝ) * a
    have ⟨hA, hLR, hQL, hQR⟩ :
        0 < A ∧ L < R ∧ 0 < -A * L ^ 2 + B * L + D ∧ 0 < -A * R ^ 2 + B * R + D :=
      ge5_quad_bounds ha hn5R
    have hQ_pos : ∀ j, 0 < -A * y j ^ 2 + B * y j + D := fun j =>
      quad_pos_on_Icc hA hLR (hy_bounds j).1 (hy_bounds j).2 hQL hQR
    have hsum_quad :
        2 * (n : ℝ) * ((n : ℝ) - 3) * a ^ 2 * s₂ + 4 * a * s₃ - A * s₄ =
          ∑ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) := by
      calc 2 * (n : ℝ) * ((n : ℝ) - 3) * a ^ 2 * s₂ + 4 * a * s₃ - A * s₄
          = D * (∑ j ∈ T, y j ^ 2) + B * (∑ j ∈ T, y j ^ 3) - A * (∑ j ∈ T, y j ^ 4) := rfl
        _ = ∑ j ∈ T, (D * y j ^ 2 + B * y j ^ 3 - A * y j ^ 4) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) :=
            Finset.sum_congr rfl fun j _ => by ring
    have hdiff_ge : ∑ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) ≤
        -OMA.S_arxiv_2304_08346.invariant k := by
      rw [hdiff, ← hsum_quad]
      have hC_split : Cn * s₂ ^ 2 - s₄ = Cn * (s₂ ^ 2 - s₄) - A * s₄ := by
        have hAC : A = 1 - Cn := h1_sub_Cn.symm
        rw [hAC]; ring
      have hC_nn : 0 ≤ Cn * (s₂ ^ 2 - s₄) := mul_nonneg hCn_pos.le (sub_nonneg.mpr hs4_le)
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hQ_pos j).le
    refine ⟨by linarith, fun heq => ?_⟩
    apply hy_zero_const
    have hsz : ∑ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) = 0 := by linarith
    have hterm : ∀ j ∈ T, y j ^ 2 * (-A * y j ^ 2 + B * y j + D) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (hQ_pos j).le).mp hsz
    dsimp [s₂]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact (mul_eq_zero.mp (hterm j hj)).resolve_right (hQ_pos j).ne'

end OMA.P230408346

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn3 k hsum
  by_cases hn_eq3 : n = 3
  · subst hn_eq3
    exact OMA.P230408346.case_n3 k
  · have hn4 : 4 ≤ n := by omega
    by_cases hzero : ∀ j : Fin n, k j = 0
    · have hconst : ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c :=
        ⟨⟨0, by omega⟩, 0, fun j _ => hzero j⟩
      have heq0 := OMA.P230408346.inv_eq_zero_of_one_distinct hn4 k hsum hconst
      exact ⟨le_of_eq heq0, ⟨fun _ => hconst, fun _ => heq0⟩⟩
    · push Not at hzero
      obtain ⟨j₁, hj₁⟩ := hzero
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₁, Finset.mem_univ j₁⟩
      obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i => |k i|) hne_univ
      have hM_pos : 0 < |k i₀| := lt_of_lt_of_le (abs_pos.mpr hj₁) (himax j₁ (Finset.mem_univ j₁))
      rcases le_or_gt 0 (k i₀) with hki_nn | hki_neg
      · have hki_pos : 0 < k i₀ := by rwa [abs_of_nonneg hki_nn] at hM_pos
        have hbound : ∀ j, -(k i₀) ≤ k j ∧ k j ≤ k i₀ := fun j => by
          have habs : |k j| ≤ k i₀ := by
            rw [← abs_of_nonneg hki_nn]
            exact himax j (Finset.mem_univ j)
          exact abs_le.mp habs
        obtain ⟨hle, hfwd⟩ := OMA.P230408346.case_ge4_normalized hn4 k hsum i₀ hki_pos hbound
        exact ⟨hle, ⟨hfwd, OMA.P230408346.inv_eq_zero_of_one_distinct hn4 k hsum⟩⟩
      · have hsum_neg : ∑ j : Fin n, (-k) j = 0 := by
          simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_zero]
        have hki_pos : 0 < (-k) i₀ := by simp only [Pi.neg_apply]; linarith
        have hbound : ∀ j, -((-k) i₀) ≤ (-k) j ∧ (-k) j ≤ (-k) i₀ := fun j => by
          have habs : |(-k) j| ≤ (-k) i₀ := by
            simp only [Pi.neg_apply, abs_neg]
            rw [← abs_of_neg hki_neg]
            exact himax j (Finset.mem_univ j)
          exact abs_le.mp habs
        obtain ⟨hle, hfwd⟩ := OMA.P230408346.case_ge4_normalized hn4 (-k) hsum_neg i₀ hki_pos hbound
        rw [OMA.P230408346.invariant_neg] at hle hfwd
        rw [← OMA.P230408346.exists_one_distinct_neg]
        refine ⟨hle, ⟨hfwd, fun hc => ?_⟩⟩
        rw [OMA.P230408346.exists_one_distinct_neg] at hc
        exact OMA.P230408346.inv_eq_zero_of_one_distinct hn4 k hsum hc
