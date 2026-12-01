import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
import Mathlib

/-!
Non-combinatorial reduction step for the sqrt-log variant of Erdos Problem 604:
fiberwise multiplicity inversion and logarithmic threshold comparison.
-/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H1

open Classical in
lemma sum_inv_fiber_card {α β : Type*} (S : Finset α) (f : α → β) :
    (∑ y ∈ S, (((S.filter (fun z => f z = f y)).card : ℝ))⁻¹) = ((S.image f).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem f hy)]
  have h1 : ∀ d ∈ S.image f,
      (∑ y ∈ S.filter (fun y => f y = d), (((S.filter (fun z => f z = f y)).card : ℝ))⁻¹) = 1 := by
    intro d hd
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hd
    set F := S.filter (fun z => f z = f y₀)
    have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, rfl⟩⟩
    have hF_ne : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF_pos.ne'
    have hcongr : ∀ y ∈ F,
        (((S.filter (fun z => f z = f y)).card : ℝ))⁻¹ = (F.card : ℝ)⁻¹ := by
      intro y hy
      have hfy : f y = f y₀ := (Finset.mem_filter.mp hy).2
      have hset : S.filter (fun z => f z = f y) = F := by
        refine Finset.filter_congr fun z _ => ?_
        rw [hfy]
      rw [hset]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hF_ne]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma log2_le_two_log {n : ℕ} (hn2 : 2 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ).log := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ).log :=
    Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow] at h1
  have h2 : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
  linarith

lemma algebraic_step {A n S : ℕ} (hA : 0 < A) (hn2 : 2 ≤ n)
    (hn4 : n ^ 4 ≤ A * (Nat.log 2 n + 1) * S ^ 2) :
    (2 * Real.sqrt (A : ℝ))⁻¹ * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤ (S : ℝ) := by
  have hAR_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hD_pos : 0 < 2 * Real.sqrt (A : ℝ) := by positivity
  have hlog_bound : (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ).log := log2_le_two_log hn2
  have hlog_pos : 0 < (n : ℝ).log :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL_pos : 0 < (n : ℝ).log.sqrt := Real.sqrt_pos.mpr hlog_pos
  have hlog_nat1 : (1 : ℕ) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
  have hlog_succ : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ).log := by
    have h1R : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_nat1
    push_cast
    linarith
  have hn4R : (n : ℝ) ^ 4 ≤ (A : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 := by
    exact_mod_cast hn4
  have hsq_le : ((n : ℝ) ^ 2) ^ 2 ≤ (2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ)) ^ 2 := by
    have hAS_nn : 0 ≤ (A : ℝ) * (S : ℝ) ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hlog_succ hAS_nn
    have hsqA : (Real.sqrt (A : ℝ)) ^ 2 = (A : ℝ) := Real.sq_sqrt hAR_pos.le
    have hsqL : ((n : ℝ).log.sqrt) ^ 2 = (n : ℝ).log := Real.sq_sqrt hlog_pos.le
    have hsq_eq : (2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ)) ^ 2 =
        (A : ℝ) * (S : ℝ) ^ 2 * (4 * (n : ℝ).log) := by
      calc (2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ)) ^ 2
          = 4 * (Real.sqrt (A : ℝ)) ^ 2 * ((n : ℝ).log.sqrt) ^ 2 * (S : ℝ) ^ 2 := by ring
        _ = 4 * (A : ℝ) * (n : ℝ).log * (S : ℝ) ^ 2 := by rw [hsqA, hsqL]
        _ = (A : ℝ) * (S : ℝ) ^ 2 * (4 * (n : ℝ).log) := by ring
    linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring,
      show (A : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 =
        (A : ℝ) * (S : ℝ) ^ 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) by ring]
  have hn2_le : (n : ℝ) ^ 2 ≤ 2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq_le
  have hinv_nn : 0 ≤ (2 * Real.sqrt (A : ℝ))⁻¹ * ((n : ℝ).log.sqrt)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hn2_le hinv_nn
  have hlhs : (n : ℝ) ^ 2 * ((2 * Real.sqrt (A : ℝ))⁻¹ * ((n : ℝ).log.sqrt)⁻¹) =
      (2 * Real.sqrt (A : ℝ))⁻¹ * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt := by
    rw [div_eq_mul_inv]
    ring
  have hrhs : 2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ) *
      ((2 * Real.sqrt (A : ℝ))⁻¹ * ((n : ℝ).log.sqrt)⁻¹) = (S : ℝ) := by
    calc 2 * Real.sqrt (A : ℝ) * (n : ℝ).log.sqrt * (S : ℝ) *
          ((2 * Real.sqrt (A : ℝ))⁻¹ * ((n : ℝ).log.sqrt)⁻¹)
        = (S : ℝ) * ((2 * Real.sqrt (A : ℝ)) * (2 * Real.sqrt (A : ℝ))⁻¹) *
            ((n : ℝ).log.sqrt * ((n : ℝ).log.sqrt)⁻¹) := by ring
      _ = (S : ℝ) * 1 * 1 := by rw [mul_inv_cancel₀ hD_pos.ne', mul_inv_cancel₀ hL_pos.ne']
      _ = (S : ℝ) := by ring
  linarith

open Classical in
lemma main_abstract {X : Type*} [DecidableEq X] (d : X → X → ℝ) (P : ℕ → Finset X → Prop)
    (h : ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ B : Finset X, P n B →
      (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
        2 * ((B.erase x).filter (fun z => d z x = d y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
      n ^ 4 ≤ A * (Nat.log 2 n + 1) * (∑ x ∈ B, ((B.erase x).image (fun y => d y x)).card) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ B : Finset X, P n B →
      (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
        (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ) ≤
          (n : ℝ).log.sqrt)).card ≤ n) →
      C * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤
        ∑ x ∈ B, ∑ y ∈ B.erase x,
          (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ)⁻¹ := by
  rcases h with ⟨A, hA, hA_ev⟩
  have hAR_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  refine ⟨(2 * Real.sqrt (A : ℝ))⁻¹, by positivity, ?_⟩
  refine (hA_ev.and (Filter.eventually_ge_atTop 2)).mono fun n ⟨hnA, hn2⟩ B hPB hfilt => ?_
  have hlog_bound : (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ).log := log2_le_two_log hn2
  have hfilt' : ∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => d z x = d y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n := by
    intro x hx
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) (hfilt x hx)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyB, hmy⟩
    refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
    have hmR : 2 * (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ) ^ 2 ≤
        (Nat.log 2 n : ℝ) := by exact_mod_cast hmy
    have hmsq : (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ) ^ 2 ≤ (n : ℝ).log := by
      linarith
    calc (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ)
        = Real.sqrt ((((B.erase x).filter (fun z => d z x = d y x)).card : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ (n : ℝ).log.sqrt := Real.sqrt_le_sqrt hmsq
  have halg := algebraic_step hA hn2 (hnA B hPB hfilt')
  have hsum_eq : (∑ x ∈ B, ∑ y ∈ B.erase x,
      (((B.erase x).filter (fun z => d z x = d y x)).card : ℝ)⁻¹) =
        ((∑ x ∈ B, ((B.erase x).image (fun y => d y x)).card : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun x _ => sum_inv_fiber_card (B.erase x) (fun z => d z x)),
      Nat.cast_sum]
  rwa [hsum_eq]

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H1

open scoped EuclideanGeometry in
open Classical in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 :=
  fun P h => OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H1.main_abstract dist P h
