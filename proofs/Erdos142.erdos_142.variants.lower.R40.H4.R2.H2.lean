import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R40.H4.R2.H2
-/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H2 := by
  intro f hf hamp δ hδ
  have h1 := hamp δ hδ
  rw [Filter.eventually_atTop] at h1 ⊢
  obtain ⟨J₀, hJ₀⟩ := h1
  set J := max J₀ 4
  have hJpos : 0 < J := by omega
  have hstep : ∀ j : ℕ, J ≤ j → δ < (j : ℝ) * f j →
      (3 / 2 : ℝ) * ((j : ℝ) * f j) ≤ ((j / 2 : ℕ) : ℝ) * f (j / 2) := by
    intro j hj hgt
    have hjJ₀ : J₀ ≤ j := le_trans (le_max_left _ _) hj
    have hj4 : 4 ≤ j := le_trans (le_max_right _ _) hj
    have h4f : 4 * f j ≤ f (j / 2) := hJ₀ j hjJ₀ hgt
    have hdiv : (3 / 8 : ℝ) * (j : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := by
      have hnat : 3 * j ≤ 8 * (j / 2) := by omega
      have hR : (3 : ℝ) * (j : ℝ) ≤ 8 * ((j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hfnn : 0 ≤ f j := (hf j).1
    calc
      (3 / 2 : ℝ) * ((j : ℝ) * f j) = ((3 / 8 : ℝ) * (j : ℝ)) * (4 * f j) := by ring
      _ ≤ ((j / 2 : ℕ) : ℝ) * (4 * f j) := mul_le_mul_of_nonneg_right hdiv (by linarith)
      _ ≤ ((j / 2 : ℕ) : ℝ) * f (j / 2) := mul_le_mul_of_nonneg_left h4f (Nat.cast_nonneg _)
  have hex_m : ∃ m : ℕ, 2 * (J : ℝ) < (3 / 2 : ℝ) ^ m * δ := by
    have ht : Tendsto (fun m : ℕ => (3 / 2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hev := ht.eventually_gt_atTop ((2 * (J : ℝ)) / δ)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m, hm⟩ := hev
    exact ⟨m, by have := (div_lt_iff₀ hδ).mp (hm m le_rfl); linarith⟩
  obtain ⟨m, hm⟩ := hex_m
  refine ⟨2 ^ m * J, fun n hn => ?_⟩
  by_contra hgt
  push Not at hgt
  set r := Nat.log 2 (n / J)
  have hq_ge : 2 ^ m ≤ n / J := (Nat.le_div_iff_mul_le hJpos).mpr hn
  have hm_le_r : m ≤ r := Nat.le_log_of_pow_le (by norm_num) hq_ge
  have h2r_le : 2 ^ r ≤ n / J := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega)
  have hlt_2r1 : n / J < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / J)
  have h2rJ_le : 2 ^ r * J ≤ n := (Nat.le_div_iff_mul_le hJpos).mp h2r_le
  have hlt_n : n < 2 ^ (r + 1) * J := (Nat.div_lt_iff_lt_mul hJpos).mp hlt_2r1
  have hiter : ∀ k : ℕ, k ≤ r → 2 ^ (r - k) * J ≤ n / 2 ^ k ∧
      (3 / 2 : ℝ) ^ k * δ < ((n / 2 ^ k : ℕ) : ℝ) * f (n / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using And.intro h2rJ_le hgt
    | succ k ih =>
      intro hkr
      obtain ⟨hge_k, hgt_k⟩ := ih (by omega)
      have hge_J : J ≤ n / 2 ^ k := by
        have h1 : 1 ≤ 2 ^ (r - k) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      have hgt_δ : δ < ((n / 2 ^ k : ℕ) : ℝ) * f (n / 2 ^ k) := by
        have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hamp_k := hstep (n / 2 ^ k) hge_J hgt_δ
      have hdiv_eq : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv_eq]
      constructor
      · have h2mul : 2 * (2 ^ (r - (k + 1)) * J) = 2 ^ (r - k) * J := by
          have : r - k = (r - (k + 1)) + 1 := by omega
          rw [this, pow_succ']; ring
        omega
      · rw [pow_succ', mul_assoc]
        have hmul : (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * δ) <
            (3 / 2 : ℝ) * (((n / 2 ^ k : ℕ) : ℝ) * f (n / 2 ^ k)) :=
          mul_lt_mul_of_pos_left hgt_k (by norm_num)
        exact lt_of_lt_of_le hmul hamp_k
  obtain ⟨_, hgt_r⟩ := hiter r le_rfl
  have hnr_lt : n / 2 ^ r < 2 * J := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) r)]
    have : 2 * J * 2 ^ r = 2 ^ (r + 1) * J := by rw [pow_succ']; ring
    omega
  have hnr_R : ((n / 2 ^ r : ℕ) : ℝ) * f (n / 2 ^ r) ≤ ((n / 2 ^ r : ℕ) : ℝ) := by
    have hle1 := (hf (n / 2 ^ r)).2
    have hnn : (0 : ℝ) ≤ ((n / 2 ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnr_2J : ((n / 2 ^ r : ℕ) : ℝ) < 2 * (J : ℝ) := by exact_mod_cast hnr_lt
  have hpow_mono : (3 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hm_le_r
  have h32_gt : 2 * (J : ℝ) < (3 / 2 : ℝ) ^ r * δ := lt_of_lt_of_le hm (mul_le_mul_of_nonneg_right hpow_mono hδ.le)
  linarith
