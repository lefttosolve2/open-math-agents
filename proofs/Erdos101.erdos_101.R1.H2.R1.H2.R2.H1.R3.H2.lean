import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R3.H2

For each part `P ∈ {X, Y, Z}`, `η * n ^ 2 < B.card ≤ ∑ p ∈ P, deg_B(p)` forces `P.Nonempty`
and `0 < n`; maximizing `deg_B(p)` over `P` yields `p₀ ∈ P` with `B.card ≤ deg_B(p₀) * P.card`
and `η * n < deg_B(p₀)`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H1R3H2

open EuclideanGeometry
open scoped Classical

private lemma heavy_point {η : ℝ} (hη : 0 < η) {n : ℕ} {S P : Finset ℝ²}
    (hS : S.card ≤ n) (hPS : P ⊆ S) {B : Finset (AffineSubspace ℝ ℝ²)}
    (hsum : B.card ≤ ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card)
    (hgt : η * (n : ℝ) ^ 2 < (B.card : ℝ)) :
    ∃ p₀ ∈ P, η * (n : ℝ) < ((B.filter (fun L => p₀ ∈ L)).card : ℝ) ∧
      B.card ≤ (B.filter (fun L => p₀ ∈ L)).card * P.card := by
  have hBpos : 0 < B.card := by
    have hnn : (0 : ℝ) ≤ η * (n : ℝ) ^ 2 := by positivity
    have hposR : (0 : ℝ) < (B.card : ℝ) := lt_of_le_of_lt hnn hgt
    exact_mod_cast hposR
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  have hPn : P.card ≤ n := (Finset.card_le_card hPS).trans hS
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hP1 : 1 ≤ P.card := Finset.card_pos.mpr hPne
    exact_mod_cast (by omega : 0 < n)
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P (fun p => (B.filter (fun L => p ∈ L)).card) hPne
  have hle : B.card ≤ (B.filter (fun L => p₀ ∈ L)).card * P.card := by
    calc B.card ≤ ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card := hsum
      _ ≤ ∑ _p ∈ P, (B.filter (fun L => p₀ ∈ L)).card := Finset.sum_le_sum fun p hp => hmax p hp
      _ = (B.filter (fun L => p₀ ∈ L)).card * P.card := by simp [mul_comm]
  have hlen : B.card ≤ (B.filter (fun L => p₀ ∈ L)).card * n :=
    hle.trans (Nat.mul_le_mul_left _ hPn)
  have hlenR : (B.card : ℝ) ≤ ((B.filter (fun L => p₀ ∈ L)).card : ℝ) * (n : ℝ) := by
    exact_mod_cast hlen
  refine ⟨p₀, hp₀, ?_, hle⟩
  nlinarith only [hgt, hlenR, hnpos]

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H2 := by
  intro η hη n S X Y Z hS hXS hYS hZS B hSX hSY hSZ hgt
  exact ⟨heavy_point hη hS hXS hSX hgt, heavy_point hη hS hYS hSY hgt, heavy_point hη hS hZS hSZ hgt⟩

end ProofR1H2R1H2R2H1R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H2 :=
  ProofR1H2R1H2R2H1R3H2.h2
