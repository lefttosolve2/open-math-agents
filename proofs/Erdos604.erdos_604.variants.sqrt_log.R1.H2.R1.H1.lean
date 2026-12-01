import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
import Mathlib

/-!
# Pinned-distance bridge from integer multiplicity cutoffs to reciprocal sums

For any finite set `B ⊆ ℝ²` and `x ∈ B`, partitioning `B.erase x` by the pinned distance
`y ↦ dist y x` shows that the reciprocal multiplicity sum
`∑ y ∈ B.erase x, (|{z ∈ B.erase x | dist z x = dist y x}| : ℝ)⁻¹`
equals the number of distinct pinned distances `((B.erase x).image (fun y => dist y x)).card`.
Comparing `Nat.log 2 n` with `Real.log n` (using `1 / 2 < Real.log 2`) converts both the
multiplicity cutoff and the integer `n ^ 4` bound into the continuous `C * n ^ 2 / √(log n)`
lower bound.
-/

open Filter Finset
open scoped EuclideanGeometry Classical

private lemma sum_inv_fiber_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∑ y ∈ s, ((s.filter (fun z => f z = f y)).card : ℝ)⁻¹ = ((s.image f).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun y hy => Finset.mem_image_of_mem f hy)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hr
  have hne : (s.filter (fun z => f z = f y₀)).Nonempty :=
    ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, rfl⟩⟩
  have hpos : (0 : ℝ) < ((s.filter (fun z => f z = f y₀)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  calc ∑ y ∈ s.filter (fun z => f z = f y₀), ((s.filter (fun z => f z = f y)).card : ℝ)⁻¹
      = ∑ _y ∈ s.filter (fun z => f z = f y₀), ((s.filter (fun z => f z = f y₀)).card : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
    _ = ((s.filter (fun z => f z = f y₀)).card : ℝ) *
          ((s.filter (fun z => f z = f y₀)).card : ℝ)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hpos.ne'
    _ = ((1 : ℕ) : ℝ) := by simp

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  intro P ⟨A, hA, hEv⟩
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    exact h1
  let C : ℝ := 1 / Real.sqrt (3 * (A : ℝ))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (4 : ℕ)] with n hn hn4 B hP hfilt
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < n)]
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith [Real.exp_one_lt_d9]
  have hlog2_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 ^ Nat.log 2 n : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpowr : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpowr
    simpa [Real.log_pow] using h1
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfilt_int : ∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n := by
    intro x hx
    refine le_trans ?_ (hfilt x hx)
    apply Nat.mul_le_mul_left 2
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy_mem, hy_cond⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy_mem, ?_⟩
    have hcond_r : 2 * (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2 ≤
        (Nat.log 2 n : ℝ) := by exact_mod_cast hy_cond
    have hsq_le : (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2 ≤
        Real.log (n : ℝ) := by linarith
    calc (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)
        = Real.sqrt ((((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt hsq_le
  have hint := hn B hP hfilt_int
  have hsum_eq :
      ∑ x ∈ B, ∑ y ∈ B.erase x,
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹ =
      ((∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_inv_fiber_card (B.erase x) (fun y => dist y x)
  rw [hsum_eq]
  generalize (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card) = S at hint ⊢
  have hint_r : (n : ℝ) ^ 4 ≤ (A : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (S : ℝ) ^ 2 := by
    have h1 : ((n ^ 4 : ℕ) : ℝ) ≤ ((A * (Nat.log 2 n + 1) * S ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hint
    push_cast at h1
    exact h1
  have h3log : (Nat.log 2 n : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by linarith
  have hbound_sq : (n : ℝ) ^ 4 ≤ (3 * (A : ℝ) * Real.log (n : ℝ)) * (S : ℝ) ^ 2 := by
    have hstep : (A : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (S : ℝ) ^ 2 ≤
        (A : ℝ) * (3 * Real.log (n : ℝ)) * (S : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3log hA_pos.le) (sq_nonneg (S : ℝ))
    linarith
  have hsqrt_le : (n : ℝ) ^ 2 ≤ Real.sqrt (3 * (A : ℝ)) * Real.sqrt (Real.log (n : ℝ)) * (S : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hbound_sq
    have h3A_nn : 0 ≤ 3 * (A : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_mul (mul_nonneg h3A_nn hlog_nn), Real.sqrt_mul h3A_nn,
      Real.sqrt_sq (Nat.cast_nonneg S)] at h1
    exact h1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_3A_pos : 0 < Real.sqrt (3 * (A : ℝ)) := by positivity
  dsimp [C]
  rw [one_div, inv_mul_eq_div, div_div, div_le_iff₀ (mul_pos hsqrt_3A_pos hsqrt_log_pos)]
  linarith
