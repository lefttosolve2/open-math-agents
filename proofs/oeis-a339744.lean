import OMAStatements.S_oeis_a339744
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open OMA.S_oeis_a339744

namespace A339744Proof

private lemma decompose : ∀ n, 0 < n → ∃ d s, n = d ^ 2 * s ∧ Squarefree s := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : Squarefree n
    · exact ⟨1, n, by simp, hs⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hs; push Not at hs
      obtain ⟨p, hp, u, hu⟩ := hs
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun h => by simp_all
      have hpp : 4 ≤ p * p := by nlinarith [hp.two_le]
      obtain ⟨d, s, hds, hs'⟩ := ih u (by nlinarith) hu0
      exact ⟨p * d, s, by rw [hu, hds]; ring, hs'⟩

private lemma sigma_le (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n * (2 * n.sqrt) := by
  let S := Icc 1 n.sqrt
  have hsub : n.divisors ⊆ S ∪ S.image (n / ·) := fun i hi => by
    obtain ⟨⟨j, hj⟩, hn⟩ := Nat.mem_divisors.mp hi
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by simp_all
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by simp_all
    by_cases h : i ≤ n.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi0, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj0, ?_⟩, by rw [hj, Nat.mul_div_cancel _ hj0]⟩)
      by_contra! h'
      nlinarith [Nat.lt_succ_sqrt' n, Nat.mul_le_mul (show n.sqrt + 1 ≤ i by omega) (show n.sqrt + 1 ≤ j by omega)]
  have hcard : n.divisors.card ≤ 2 * n.sqrt :=
    (card_le_card hsub).trans ((card_union_le ..).trans (by
      have := card_image_le (s := S) (f := (n / ·)); simp [S, Nat.card_Icc] at *; omega))
  calc ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by simp [ArithmeticFunction.sigma_apply]
    _ ≤ ∑ _ ∈ n.divisors, n := sum_le_sum fun i hi =>
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1
    _ ≤ n * (2 * n.sqrt) := by simpa [mul_comm] using Nat.mul_le_mul_left n hcard

private lemma split (n D : ℕ) (hn : 0 < n) (h : rad n ^ 2 < ArithmeticFunction.sigma 1 n) :
    n ≤ (2 * D ^ 4) ^ 2 ∨ ∃ d, D < d ∧ d ≤ n ∧ d ^ 2 ∣ n := by
  obtain ⟨d, s, hds, hs⟩ := decompose n hn
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  have hradpos : 0 < rad n := Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hr : s ≤ rad n := by
    apply Nat.le_of_dvd hradpos
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hradpos.ne']
    simpa [rad, Nat.primeFactors_prod_primeFactors] using Nat.primeFactors_mono (hds ▸ dvd_mul_left _ _) hn.ne'
  by_cases hd : d ≤ D
  · left
    have hsq : s ^ 2 < n * (2 * n.sqrt) := (Nat.pow_le_pow_left hr 2).trans_lt (h.trans_le (sigma_le n))
    have h1 : n < 2 * D ^ 4 * n.sqrt := by
      have hmul := Nat.mul_lt_mul_of_pos_left hsq (show 0 < d ^ 4 by positivity)
      have hle := Nat.mul_le_mul_right (n * (2 * n.sqrt)) (Nat.pow_le_pow_left hd 4)
      exact Nat.lt_of_mul_lt_mul_left (by nlinarith [show n * n = d ^ 4 * s ^ 2 by rw [hds]; ring] :
        n * n < n * (2 * D ^ 4 * n.sqrt))
    by_contra! hbig
    nlinarith [Nat.sqrt_le' n, Nat.le_sqrt'.mpr hbig.le]
  · exact Or.inr ⟨d, by omega, Nat.le_of_dvd hn (hds ▸ dvd_mul_of_dvd_left (dvd_pow_self d (by decide)) _), ⟨s, hds⟩⟩

private lemma tail (D : ℕ) (hD : 0 < D) (m : ℕ) :
    (∑ i ∈ range m, 1 / ((D : ℝ) + i + 1) ^ 2) + 1 / ((D : ℝ) + m) ≤ 1 / (D : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : 1 / ((D : ℝ) + m + 1) ^ 2 + 1 / ((D : ℝ) + m + 1) ≤ 1 / ((D : ℝ) + m) := by
      field_simp [(by positivity : (D : ℝ) + m ≠ 0), (by positivity : (D : ℝ) + m + 1 ≠ 0)]
      nlinarith
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]; linarith

lemma count_le (D X : ℕ) (hD : 0 < D) :
    (((Icc 1 X).filter isTerm).card : ℝ) ≤ ((2 * D ^ 4) ^ 2 : ℕ) + (X : ℝ) / D := by
  let C := (2 * D ^ 4) ^ 2
  let M := fun i : ℕ => (range (X + 1)).filter fun n => n ≠ 0 ∧ (D + i + 1) ^ 2 ∣ n
  have hsub : (Icc 1 X).filter isTerm ⊆ Icc 1 C ∪ (range (X + 1)).biUnion M := fun n hn => by
    obtain ⟨hn, hn0, hbad⟩ := mem_filter.mp hn
    have hnX := (mem_Icc.mp hn).2
    rcases split n D hn0 hbad with h | ⟨d, hd, hnd, hdvd⟩
    · exact mem_union_left _ (mem_Icc.mpr ⟨hn0, h⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨d - (D + 1), mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_⟩⟩)
      rwa [show D + (d - (D + 1)) + 1 = d by omega]
  have hc : ((Icc 1 X).filter isTerm).card ≤ C + ∑ i ∈ range (X + 1), X / (D + i + 1) ^ 2 := by
    calc _ ≤ (Icc 1 C ∪ (range (X + 1)).biUnion M).card := card_le_card hsub
      _ ≤ (Icc 1 C).card + ((range (X + 1)).biUnion M).card := card_union_le ..
      _ ≤ (Icc 1 C).card + ∑ i ∈ range (X + 1), (M i).card := Nat.add_le_add_left card_biUnion_le _
      _ = _ := by simp [Nat.card_Icc, M, Nat.card_multiples']
  have hr : ∑ i ∈ range (X + 1), ((X / (D + i + 1) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / D := by
    calc _ ≤ ∑ i ∈ range (X + 1), (X : ℝ) * (1 / ((D : ℝ) + i + 1) ^ 2) :=
          sum_le_sum fun i _ => by
            simpa [div_eq_mul_inv] using
              (Nat.cast_div_le : ((X / (D + i + 1) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (((D + i + 1) ^ 2 : ℕ) : ℝ))
      _ = (X : ℝ) * ∑ i ∈ range (X + 1), 1 / ((D : ℝ) + i + 1) ^ 2 := (mul_sum ..).symm
      _ ≤ (X : ℝ) * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left
          (by linarith [tail D hD (X + 1), show (0 : ℝ) ≤ 1 / ((D : ℝ) + (X + 1 : ℕ)) by positivity]) (by positivity)
      _ = _ := by ring
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  exact hc'.trans (add_le_add_right hr _)

end A339744Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a339744.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  let D := k + 1
  obtain ⟨N, hN⟩ := exists_nat_gt ((((2 * D ^ 4) ^ 2 : ℕ) : ℝ) / (ε / 2))
  refine ⟨N + 1, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (show N ≤ X by omega)
  have hC : (((2 * D ^ 4) ^ 2 : ℕ) : ℝ) < ε / 2 * X := by
    linarith [(div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp (hN.trans_le hNX)]
  have hb := A339744Proof.count_le D X (by omega)
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hX0]
  have hD : (X : ℝ) / D < ε / 2 * X := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_lt_mul_of_pos_right (by simpa [D, one_div] using hk) hX0
  linarith
