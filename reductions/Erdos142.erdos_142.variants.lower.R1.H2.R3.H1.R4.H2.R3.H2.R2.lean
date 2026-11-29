import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3
import Mathlib

/-!
# Spatial trisection and mod-3 fiber equidistribution reduction for k >= 5 density increment

H1 packages two elementary Finset cardinality identities: identifying filtered arithmetic
progression indices with the physical set intersection, and partitioning a finite set
of natural numbers by residue modulo 3.

H2 is the k >= 5 density-increment core restricted to intervals whose spatial thirds
(left, middle, right blocks of length N / 3) show no density increment and whose mod-3
residue fibers each lie within the balanced two-sided window [(1 - 2*c0)/3 * |S| - 2,
(1 + c0)/3 * |S| + 1]. Enlarging A to max A 2 forces N >= exp 2 > 6, so all three
spatial thirds and all three mod-3 subprogressions satisfy the scale lower bound
N / exp(A' * log(4N / |S|)^B) <= M.
-/
-- Credit: @drdedge

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2

def H1 : Prop :=
  (∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card) ∧
  (∀ S : Finset ℕ,
    S.card = (S.filter (fun x => x % 3 = 0)).card +
      (S.filter (fun x => x % 3 = 1)).card +
      (S.filter (fun x => x % 3 = 2)).card)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (∀ a ∈ ({0, N / 3, N - N / 3} : Finset ℕ),
          (((Finset.Icc 1 (N / 3)).filter (fun j => a + 1 * j ∈ S)).card : ℝ) <
            (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ)) →
        (∀ r ∈ ({0, 1, 2} : Finset ℕ),
          (1 - 2 * c0) * (S.card : ℝ) / 3 - 2 ≤ ((S.filter (fun x => x % 3 = r)).card : ℝ) ∧
            ((S.filter (fun x => x % 3 = r)).card : ℝ) ≤ (1 + c0) * (S.card : ℝ) / 3 + 1) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3.H2 := by
  intro haux hcore k hk5
  obtain ⟨hcount, hmodpart⟩ := haux
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore k hk5
  let A' : ℝ := max A 2
  refine ⟨A', B, c0, le_trans hA (le_max_left A 2), hB, hc0, ?_⟩
  intro N S hN2 hsub hfree hpos hdens hscale'
  have hN50 : 50 ≤ N := by nlinarith
  have hM3_pos : 1 ≤ N / 3 := by omega
  have hM31_pos : 1 ≤ (N - 1) / 3 := by omega
  have hM32_pos : 1 ≤ (N - 2) / 3 := by omega
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hScard_le : S.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSposR]
    linarith
  have hexp1_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have hA'_ge2 : (2 : ℝ) ≤ A' := le_max_right A 2
  have h2_le_Ax : (2 : ℝ) ≤ A' * x ^ B := by
    calc
      (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ A' * 1 := by linarith
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 (by linarith)
  have h6_lt_exp2 : (6 : ℝ) < Real.exp 2 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h6_le_exp : (6 : ℝ) ≤ Real.exp (A' * x ^ B) :=
    le_trans (le_of_lt h6_lt_exp2) (Real.exp_le_exp.mpr h2_le_Ax)
  have hE_pos : (0 : ℝ) < Real.exp (A' * x ^ B) := Real.exp_pos _
  have hAx_le : A * x ^ B ≤ A' * x ^ B :=
    mul_le_mul_of_nonneg_right (le_max_left A 2) (by linarith)
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr hAx_le
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  have hscale_div : ∀ M : ℕ, N ≤ 6 * M → (N : ℝ) / Real.exp (A' * x ^ B) ≤ (M : ℝ) := by
    intro M hNM
    rw [div_le_iff₀ hE_pos]
    have hNM_R : (N : ℝ) ≤ 6 * (M : ℝ) := by exact_mod_cast hNM
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    calc
      (N : ℝ) ≤ (M : ℝ) * 6 := by linarith
      _ ≤ (M : ℝ) * Real.exp (A' * x ^ B) := mul_le_mul_of_nonneg_left h6_le_exp hM0
  have hL1 : (N : ℝ) / Real.exp (A' * x ^ B) ≤ ((N / 3 : ℕ) : ℝ) := hscale_div (N / 3) (by omega)
  have hL2 : (N : ℝ) / Real.exp (A' * x ^ B) ≤ (((N - 1) / 3 : ℕ) : ℝ) :=
    hscale_div ((N - 1) / 3) (by omega)
  have hL3 : (N : ℝ) / Real.exp (A' * x ^ B) ≤ (((N - 2) / 3 : ℕ) : ℝ) :=
    hscale_div ((N - 2) / 3) (by omega)
  by_cases hb1 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ)
  · exact ⟨0, 1, N / 3, Nat.one_pos, hM3_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL1, hb1⟩
  by_cases hb2 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => N / 3 + 1 * j ∈ S)).card : ℝ)
  · exact ⟨N / 3, 1, N / 3, Nat.one_pos, hM3_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL1, hb2⟩
  by_cases hb3 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => (N - N / 3) + 1 * j ∈ S)).card : ℝ)
  · exact ⟨N - N / 3, 1, N / 3, Nat.one_pos, hM3_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL1, hb3⟩
  by_cases hm0 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨0, 3, N / 3, by omega, hM3_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL1, hm0⟩
  by_cases hm1 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨1, 3, (N - 1) / 3, by omega, hM31_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL2, hm1⟩
  by_cases hm2 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨2, 3, (N - 2) / 3, by omega, hM32_pos,
      fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega, hL3, hm2⟩
  push Not at hb1 hb2 hb3 hm0 hm1 hm2
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef_nn : (0 : ℝ) ≤ (1 + c0) * ((S.card : ℝ) / (N : ℝ)) :=
    mul_nonneg (by linarith) (div_nonneg hSposR.le hNposR.le)
  have hsub0 : S.filter (fun x => x % 3 = 0) ⊆
      ((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).image (fun j => 0 + 3 * j) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hy ⊢
    obtain ⟨hyS, hymod⟩ := hy
    have hyIcc := Finset.mem_Icc.mp (hsub hyS)
    refine ⟨y / 3, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hyEq : 0 + 3 * (y / 3) = y := by omega
    rw [hyEq]
    exact hyS
  have hsub1 : S.filter (fun x => x % 3 = 1) ⊆
      insert 1 (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).image (fun j => 1 + 3 * j)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hy ⊢
    obtain ⟨hyS, hymod⟩ := hy
    have hyIcc := Finset.mem_Icc.mp (hsub hyS)
    by_cases hy1 : y = 1
    · exact Or.inl hy1
    · right
      refine ⟨(y - 1) / 3, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hyEq : 1 + 3 * ((y - 1) / 3) = y := by omega
      rw [hyEq]
      exact hyS
  have hsub2 : S.filter (fun x => x % 3 = 2) ⊆
      insert 2 (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).image (fun j => 2 + 3 * j)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hy ⊢
    obtain ⟨hyS, hymod⟩ := hy
    have hyIcc := Finset.mem_Icc.mp (hsub hyS)
    by_cases hy2 : y = 2
    · exact Or.inl hy2
    · right
      refine ⟨(y - 2) / 3, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hyEq : 2 + 3 * ((y - 2) / 3) = y := by omega
      rw [hyEq]
      exact hyS
  have hc0_nat : (S.filter (fun x => x % 3 = 0)).card ≤
      ((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card :=
    (Finset.card_le_card hsub0).trans Finset.card_image_le
  have hc1_nat : (S.filter (fun x => x % 3 = 1)).card ≤
      ((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card + 1 :=
    (Finset.card_le_card hsub1).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hc2_nat : (S.filter (fun x => x % 3 = 2)).card ≤
      ((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card + 1 :=
    (Finset.card_le_card hsub2).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hm3_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
    have hnat : (3 * (N / 3) : ℕ) ≤ N := by omega
    have hreal : (3 : ℝ) * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hm31_le : (((N - 1) / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
    have hnat : (3 * ((N - 1) / 3) : ℕ) ≤ N := by omega
    have hreal : (3 : ℝ) * (((N - 1) / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hm32_le : (((N - 2) / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
    have hnat : (3 * ((N - 2) / 3) : ℕ) ≤ N := by omega
    have hreal : (3 : ℝ) * (((N - 2) / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hsimp : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N : ℝ) / 3) =
      (1 + c0) * (S.card : ℝ) / 3 := by
    calc
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N : ℝ) / 3)
          = (1 + c0) * (S.card : ℝ) * ((N : ℝ) / (N : ℝ)) / 3 := by ring
      _ = (1 + c0) * (S.card : ℝ) / 3 := by rw [div_self hNposR.ne', mul_one]
  have hu0 : ((S.filter (fun x => x % 3 = 0)).card : ℝ) ≤ (1 + c0) * (S.card : ℝ) / 3 + 1 := by
    have hc0R : ((S.filter (fun x => x % 3 = 0)).card : ℝ) ≤
        (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ) := by exact_mod_cast hc0_nat
    have hmul : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hm3_le hcoef_nn
    linarith
  have hu1 : ((S.filter (fun x => x % 3 = 1)).card : ℝ) ≤ (1 + c0) * (S.card : ℝ) / 3 + 1 := by
    have hc1R : ((S.filter (fun x => x % 3 = 1)).card : ℝ) ≤
        (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ) + 1 := by
      exact_mod_cast hc1_nat
    have hmul : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ) ≤
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hm31_le hcoef_nn
    linarith
  have hu2 : ((S.filter (fun x => x % 3 = 2)).card : ℝ) ≤ (1 + c0) * (S.card : ℝ) / 3 + 1 := by
    have hc2R : ((S.filter (fun x => x % 3 = 2)).card : ℝ) ≤
        (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ) + 1 := by
      exact_mod_cast hc2_nat
    have hmul : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ) ≤
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hm32_le hcoef_nn
    linarith
  have hsumR : (S.card : ℝ) =
      ((S.filter (fun x => x % 3 = 0)).card : ℝ) +
      ((S.filter (fun x => x % 3 = 1)).card : ℝ) +
      ((S.filter (fun x => x % 3 = 2)).card : ℝ) := by
    exact_mod_cast hmodpart S
  have hl0 : (1 - 2 * c0) * (S.card : ℝ) / 3 - 2 ≤ ((S.filter (fun x => x % 3 = 0)).card : ℝ) := by
    linarith
  have hl1 : (1 - 2 * c0) * (S.card : ℝ) / 3 - 2 ≤ ((S.filter (fun x => x % 3 = 1)).card : ℝ) := by
    linarith
  have hl2 : (1 - 2 * c0) * (S.card : ℝ) / 3 - 2 ≤ ((S.filter (fun x => x % 3 = 2)).card : ℝ) := by
    linarith
  have hthirds : ∀ a ∈ ({0, N / 3, N - N / 3} : Finset ℕ),
      (((Finset.Icc 1 (N / 3)).filter (fun j => a + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hb1
    · exact hb2
    · exact hb3
  have hfibers : ∀ r ∈ ({0, 1, 2} : Finset ℕ),
      (1 - 2 * c0) * (S.card : ℝ) / 3 - 2 ≤ ((S.filter (fun x => x % 3 = r)).card : ℝ) ∧
        ((S.filter (fun x => x % 3 = r)).card : ℝ) ≤ (1 + c0) * (S.card : ℝ) / 3 + 1 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hl0, hu0⟩
    · exact ⟨hl1, hu1⟩
    · exact ⟨hl2, hu2⟩
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N S hN2 hsub hfree hpos hdens hscale hthirds hfibers
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, ?_⟩
  · exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb
  · rw [hcount S a d M hd]
    exact hinc

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2
