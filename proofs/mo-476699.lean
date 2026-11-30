import OMAStatements.S_mo_476699
import Mathlib

namespace OMA.P_mo_476699

/-- Abel summation identity. -/
theorem abel_id (a : ℕ → ℂ) (ρ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n =
      (∑ n ∈ Finset.Icc 1 N, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)) * (((N : ℝ) ^ ρ : ℝ) : ℂ)
      - ∑ m ∈ Finset.range N, (∑ n ∈ Finset.Icc 1 m, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)) *
          ((((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ ρ := Real.rpow_pos_of_pos (by positivity) _
    have hne : ((((N + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hcan : a (N + 1) / ((((N + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) * ((((N + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ)
        = a (N + 1) := div_mul_cancel₀ _ hne
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega), Finset.sum_range_succ]
    rw [ih, add_mul, hcan]
    push_cast
    ring

/-- Increments of n^rho are nonnegative. -/
theorem d_nonneg (ρ : ℝ) (hρ0 : 0 < ρ) (m : ℕ) :
    0 ≤ ((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ := by
  have : (m : ℝ) ^ ρ ≤ ((m + 1 : ℕ) : ℝ) ^ ρ :=
    Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hρ0.le
  linarith

/-- The key bound m^(1-rho) * ((m+1)^rho - m^rho) <= 1 for m >= 1. -/
theorem d_bound (ρ : ℝ) (hρ1 : ρ < 1) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 - ρ) * (((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ) ≤ 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hx : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1 : ((m + 1 : ℕ) : ℝ) ^ (ρ - 1) ≤ (m : ℝ) ^ (ρ - 1) :=
    Real.rpow_le_rpow_of_nonpos hmpos (by rw [hx]; linarith) (by linarith)
  have h2 : ((m + 1 : ℕ) : ℝ) ^ ρ = ((m + 1 : ℕ) : ℝ) ^ (ρ - 1) * ((m + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_add_one hm1pos.ne']; congr 1; ring
  have h3 : (m : ℝ) ^ ρ = (m : ℝ) ^ (ρ - 1) * (m : ℝ) := by
    rw [← Real.rpow_add_one hmpos.ne']; congr 1; ring
  have h4 : (m : ℝ) ^ (1 - ρ) * (m : ℝ) ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add hmpos]; simp
  have h6 := mul_le_mul_of_nonneg_right h1 hm1pos.le
  have h7 : (m : ℝ) ^ (ρ - 1) * ((m + 1 : ℕ) : ℝ) = (m : ℝ) ^ (ρ - 1) * (m : ℝ) + (m : ℝ) ^ (ρ - 1) := by
    rw [hx]; ring
  have h5 : ((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ ≤ (m : ℝ) ^ (ρ - 1) := by
    rw [h2, h3]; linarith
  calc (m : ℝ) ^ (1 - ρ) * (((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ)
      ≤ (m : ℝ) ^ (1 - ρ) * (m : ℝ) ^ (ρ - 1) :=
        mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hmpos.le _)
    _ = 1 := h4

end OMA.P_mo_476699

open OMA.P_mo_476699 in
theorem OMA.solution : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ0 hρ1 hB
  rw [Asymptotics.isLittleO_iff] at hB ⊢
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hB hc3)
  -- abbreviations
  let B : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)
  let d : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) ^ ρ - (m : ℝ) ^ ρ
  have hBn : ∀ n, N0 ≤ n → ‖B n‖ ≤ c / 3 * (n : ℝ) ^ (1 - ρ) := by
    intro n hn
    have h := hN0 n hn
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
  let N1 := max N0 1
  let C : ℝ := ∑ m ∈ Finset.range N1, ‖B m‖ * d m
  have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range (N1 + M), ‖B m‖ * d m ≤ C + M * (c / 3) := by
    intro M
    induction M with
    | zero => simp [C]
    | succ M ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      have hn0 : N0 ≤ N1 + M := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
      have hn1 : 1 ≤ N1 + M := le_trans (le_max_right _ _) (Nat.le_add_right _ _)
      have hb := hBn (N1 + M) hn0
      have hdb := d_bound ρ hρ1 (N1 + M) hn1
      have hdn := d_nonneg ρ hρ0 (N1 + M)
      have hterm : ‖B (N1 + M)‖ * d (N1 + M) ≤ c / 3 := by
        calc ‖B (N1 + M)‖ * d (N1 + M)
            ≤ (c / 3 * ((N1 + M : ℕ) : ℝ) ^ (1 - ρ)) * d (N1 + M) :=
              mul_le_mul_of_nonneg_right hb hdn
          _ = c / 3 * (((N1 + M : ℕ) : ℝ) ^ (1 - ρ) * d (N1 + M)) := by ring
          _ ≤ c / 3 * 1 := mul_le_mul_of_nonneg_left hdb hc3.le
          _ = c / 3 := by ring
      push_cast
      linarith
  obtain ⟨N2, hN2⟩ := exists_nat_ge (C / (c / 3))
  have hC : C ≤ c / 3 * N2 := by
    have := (div_le_iff₀ hc3).mp hN2
    linarith
  refine Filter.eventually_atTop.mpr ⟨max N1 (max N2 1), ?_⟩
  intro N hN
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN1
  have hid := abel_id a ρ (N1 + M)
  have hpow : ((N1 + M : ℕ) : ℝ) ^ (1 - ρ) * ((N1 + M : ℕ) : ℝ) ^ ρ = ((N1 + M : ℕ) : ℝ) := by
    rw [← Real.rpow_add hNr]; simp
  have hfirst : ‖B (N1 + M) * ((((N1 + M : ℕ) : ℝ) ^ ρ : ℝ) : ℂ)‖ ≤ c / 3 * ((N1 + M : ℕ) : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hNr.le _)]
    calc ‖B (N1 + M)‖ * ((N1 + M : ℕ) : ℝ) ^ ρ
        ≤ (c / 3 * ((N1 + M : ℕ) : ℝ) ^ (1 - ρ)) * ((N1 + M : ℕ) : ℝ) ^ ρ :=
          mul_le_mul_of_nonneg_right (hBn _ hN0') (Real.rpow_nonneg hNr.le _)
      _ = c / 3 * (((N1 + M : ℕ) : ℝ) ^ (1 - ρ) * ((N1 + M : ℕ) : ℝ) ^ ρ) := by ring
      _ = c / 3 * ((N1 + M : ℕ) : ℝ) := by rw [hpow]
  have hsecond : ‖∑ m ∈ Finset.range (N1 + M), B m * ((d m : ℝ) : ℂ)‖ ≤ C + M * (c / 3) := by
    refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq ?_) (hsum M))
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d_nonneg ρ hρ0 m)]
  have hMle : (M : ℝ) ≤ ((N1 + M : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N1]
  have hN2r : (N2 : ℝ) ≤ ((N1 + M : ℕ) : ℝ) := by exact_mod_cast hN2'
  rw [Real.norm_of_nonneg hNr.le]
  show ‖∑ n ∈ Finset.Icc 1 (N1 + M), a n‖ ≤ c * ((N1 + M : ℕ) : ℝ)
  rw [hid]
  refine le_trans (norm_sub_le _ _) ?_
  have e1 : c / 3 * (N2 : ℝ) ≤ c / 3 * ((N1 + M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN2r hc3.le
  have e2 : (M : ℝ) * (c / 3) ≤ ((N1 + M : ℕ) : ℝ) * (c / 3) := mul_le_mul_of_nonneg_right hMle hc3.le
  have := add_le_add hfirst hsecond
  linarith
