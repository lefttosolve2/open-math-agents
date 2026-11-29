import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1

-- Credit: @Oceanswave
/-! Harmonic-series divergence (`k ≥ 2`) and Big-O constant-absorption bridge
(`Erdos1101.erdos_1101.parts.i.R1.H1`). -/

open Nat Filter
open scoped Classical

private lemma not_summable_of_le_linear {u : ℕ → ℕ} (hsm : StrictMono u)
    (hsum : Summable (fun n : ℕ => (1 : ℝ) / (u n : ℝ)))
    {C : ℝ} (hC : 0 < C) (hbound : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ C * (n : ℝ)) : False := by
  have hcomp : ∀ᶠ n : ℕ in atTop, (C⁻¹ : ℝ) * (n : ℝ)⁻¹ ≤ (1 : ℝ) / (u n : ℝ) := by
    filter_upwards [hbound, eventually_ge_atTop 1] with n hle hn1
    have hu_pos : 0 < u n := lt_of_le_of_lt (Nat.zero_le (u 0)) (hsm hn1)
    have hu_rpos : (0 : ℝ) < (u n : ℝ) := by exact_mod_cast hu_pos
    rw [one_div, ← mul_inv]
    exact inv_anti₀ hu_rpos (by linarith)
  rw [Filter.eventually_atTop] at hcomp
  obtain ⟨N, hN⟩ := hcomp
  have hsum_shift : Summable (fun n : ℕ => (1 : ℝ) / (u (n + N) : ℝ)) :=
    (summable_nat_add_iff N).mpr hsum
  have hsum_scaled_shift : Summable (fun n : ℕ => (C⁻¹ : ℝ) * ((n + N : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => hN (n + N) (Nat.le_add_left N n)) hsum_shift
  have hsum_scaled : Summable (fun n : ℕ => (C⁻¹ : ℝ) * (n : ℝ)⁻¹) :=
    (summable_nat_add_iff N).mp hsum_scaled_shift
  have hsum_inv : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    have h1 := hsum_scaled.mul_left C
    have heq : (fun n : ℕ => C * ((C⁻¹ : ℝ) * (n : ℝ)⁻¹)) = (fun n : ℕ => (n : ℝ)⁻¹) := by
      ext n
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    rwa [heq] at h1
  exact Real.not_summable_natCast_inv hsum_inv

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1.H1 := by
  intro h2
  rintro ⟨u, hgood, k, hbigO⟩
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC_bound⟩ := hbigO
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hbound : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ C' * (n : ℝ) ^ k := by
    filter_upwards [hC_bound] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hn
    have h1 : C * (n : ℝ) ^ k ≤ C' * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    exact hn.trans h1
  by_cases hk1 : k ≤ 1
  · have hlin : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ C' * (n : ℝ) := by
      filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
      have hpow : (n : ℝ) ^ k ≤ (n : ℝ) := by
        interval_cases k
        · simp; exact_mod_cast hn1
        · simp
      exact hn.trans (mul_le_mul_of_nonneg_left hpow hC'_pos.le)
    exact not_summable_of_le_linear hgood.1 hgood.2.2.1 hC'_pos hlin
  · have hpoly : ∀ᶠ n : ℕ in atTop, u n ≤ n ^ (k + 1) := by
      filter_upwards [hbound, eventually_ge_atTop ⌈C'⌉₊] with n hn hnC
      have hC_le : C' ≤ (n : ℝ) := (Nat.le_ceil C').trans (by exact_mod_cast hnC)
      have hreal : (u n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
        calc (u n : ℝ)
            ≤ C' * (n : ℝ) ^ k := hn
          _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = (n : ℝ) ^ (k + 1) := by ring
      exact_mod_cast hreal
    exact h2 u hgood (k + 1) (by omega) hpoly
