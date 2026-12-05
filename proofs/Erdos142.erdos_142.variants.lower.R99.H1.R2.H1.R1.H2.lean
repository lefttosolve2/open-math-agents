import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1
import Mathlib

/-!
# Dyadic summation of (log n)^2 / n

Step H2 of reduction R99.H1.R2.H1.R1 of Erdős 142 (reduction by @bennybuoy): there is K such
that every finite B with at most D 2^j / (j + 1)^4 elements in each dyadic block [2^j, 2^(j+1))
has Σ_{n ∈ B} (log n)^2 / n ≤ K D. Elementary, with K = 2.

Proof. For n in the block j we have log n ≤ (j + 1) log 2 ≤ j + 1 and n ≥ 2^j, so each term is
at most (j + 1)^2 / 2^j (`hpt`); the term n = 0 vanishes. The block j therefore contributes at
most D / (j + 1)^2, and Σ_j 1/(j + 1)^2 ≤ 2 by telescoping (`basel`).
-/

namespace OMADyad

/-- Σ_{j < J} 1/(j + 1)^2 ≤ 2. -/
theorem basel (J : ℕ) : ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1) ^ 2
      ≤ 2 - 1 / ((J : ℝ) + 1) := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have ha : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have h1 : 1 / (((J : ℝ) + 1) + 1) ^ 2 ≤ 1 / (((J : ℝ) + 1) * (((J : ℝ) + 1) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have e : 1 / (((J : ℝ) + 1) * (((J : ℝ) + 1) + 1))
          = 1 / ((J : ℝ) + 1) - 1 / (((J : ℝ) + 1) + 1) := by
        field_simp
        ring
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0
    simp
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have h2 := h J'
    have hp : (0 : ℝ) < 1 / ((J' : ℝ) + 1) := by positivity
    linarith

/-- A set with at most D 2^j / (j + 1)^4 elements in each dyadic block has
Σ (log n)^2 / n ≤ 2 D. -/
theorem dyad (D : ℝ) (hD : 0 ≤ D) (B : Finset ℕ)
    (h : ∀ j : ℕ, ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ)
      ≤ D * 2 ^ j / ((j : ℝ) + 1) ^ 4) :
    (∑ n ∈ B, (Real.log (n : ℝ)) ^ 2 / n) ≤ 2 * D := by
  classical
  have hl2 : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpt : ∀ n : ℕ, 0 < n → (Real.log (n : ℝ)) ^ 2 / n
      ≤ ((Nat.log 2 n : ℝ) + 1) ^ 2 / 2 ^ (Nat.log 2 n) := by
    intro n hn
    have a1 := Nat.pow_log_le_self 2 hn.ne'
    have a2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have a1R : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast a1
    have a2R : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast a2.le
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
      have h1 := Real.log_le_log (by linarith) a2R
      rw [Real.log_pow] at h1
      push_cast at h1
      have h2 : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ ((Nat.log 2 n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      linarith
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hlog0 hlog 2) (by positivity) a1R
  obtain ⟨B', hB'⟩ : ∃ B', B' = B.filter (fun n => 0 < n) := ⟨_, rfl⟩
  have hsum0 : ∑ n ∈ B, (Real.log (n : ℝ)) ^ 2 / n
      = ∑ n ∈ B', (Real.log (n : ℝ)) ^ 2 / n := by
    rw [hB', Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hn : 0 < n
    · rw [if_pos hn]
    · have h0 : n = 0 := by omega
      rw [if_neg hn, h0]
      simp
  rw [hsum0]
  obtain ⟨J, hJ⟩ : ∃ J, J = B.sup id + 1 := ⟨_, rfl⟩
  have hmaps : ∀ n ∈ B', Nat.log 2 n ∈ Finset.range J := by
    intro n hn
    rw [hB'] at hn
    have h1 : n ≤ B.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hn).1
    have h2 := Nat.log_le_self 2 n
    rw [hJ]
    exact Finset.mem_range.mpr (by omega)
  calc ∑ n ∈ B', (Real.log (n : ℝ)) ^ 2 / n
      ≤ ∑ n ∈ B', ((Nat.log 2 n : ℝ) + 1) ^ 2 / 2 ^ (Nat.log 2 n) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [hB'] at hn
        exact hpt n (Finset.mem_filter.mp hn).2
    _ = ∑ j ∈ Finset.range J, ∑ n ∈ B'.filter (fun n => Nat.log 2 n = j),
          ((Nat.log 2 n : ℝ) + 1) ^ 2 / 2 ^ (Nat.log 2 n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ Finset.range J, D * (1 / ((j : ℝ) + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hc : ((B'.filter (fun n => Nat.log 2 n = j)).card : ℝ)
            ≤ D * 2 ^ j / ((j : ℝ) + 1) ^ 4 := by
          refine le_trans ?_ (h j)
          exact_mod_cast Finset.card_le_card (by
            intro n hn
            obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
            rw [hB'] at hn1
            obtain ⟨hnB, hn0⟩ := Finset.mem_filter.mp hn1
            have a1 := Nat.pow_log_le_self 2 hn0.ne'
            have a2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
            rw [hn2] at a1 a2
            exact Finset.mem_filter.mpr ⟨hnB, a1, a2⟩)
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        calc ∑ n ∈ B'.filter (fun n => Nat.log 2 n = j),
              ((Nat.log 2 n : ℝ) + 1) ^ 2 / 2 ^ (Nat.log 2 n)
            = ∑ _n ∈ B'.filter (fun n => Nat.log 2 n = j), ((j : ℝ) + 1) ^ 2 / 2 ^ j := by
              refine Finset.sum_congr rfl (fun n hn => ?_)
              rw [(Finset.mem_filter.mp hn).2]
          _ = ((B'.filter (fun n => Nat.log 2 n = j)).card : ℝ)
                * (((j : ℝ) + 1) ^ 2 / 2 ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D * 2 ^ j / ((j : ℝ) + 1) ^ 4) * (((j : ℝ) + 1) ^ 2 / 2 ^ j) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = D * (1 / ((j : ℝ) + 1) ^ 2) := by
              field_simp
    _ = D * ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ D * 2 := mul_le_mul_of_nonneg_left (basel J) hD
    _ = 2 * D := by ring

end OMADyad

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1.H2 :=
  ⟨2, fun D hD B h => OMADyad.dyad D hD B h⟩
