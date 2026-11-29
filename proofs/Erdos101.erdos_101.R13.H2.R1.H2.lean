import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1

-- Step Erdos101.erdos_101.R13.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R13.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R13_H2_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R13_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R13_H2_R1.H2
  intro η hη
  have hpow : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  set K : ℕ := ⌈1 / η⌉₊ + 1 with hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by
    have : (1 : ℕ) ≤ K := by omega
    exact_mod_cast this
  have hm0 : 0 < min η 1 := lt_min hη one_pos
  refine ⟨min η 1 / (2 * K), by positivity, 1, ?_⟩
  intro P Q hN hcap hlow
  have hnpos : (0 : ℝ) < P.card := by
    have : 0 < P.card := by omega
    exact_mod_cast this
  set d0 : ℕ := ⌈η * (P.card : ℝ)⌉₊ with hd0
  have hd0pos : 0 < d0 := Nat.ceil_pos.mpr (by positivity)
  have hd0le : η * (P.card : ℝ) ≤ d0 := Nat.le_ceil _
  have hdeg_ge : ∀ p ∈ P, d0 ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card :=
    fun p hp => Nat.ceil_le.mpr (hlow p hp)
  have hm1 : ∀ p ∈ P, 1 ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card / d0 := by
    intro p hp
    rw [Nat.le_div_iff_mul_le hd0pos, one_mul]
    exact hdeg_ge p hp
  have hbK : ∀ p ∈ P,
      Nat.log 2 ((Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card / d0) ∈ Finset.range K := by
    intro p hp
    rw [Finset.mem_range]
    set m := (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card / d0 with hm
    have h1 : Nat.log 2 m < 2 ^ Nat.log 2 m := hpow _
    have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by have := hm1 p hp; omega)
    have h3 : 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card :=
      le_trans (hcap p hp) (Nat.sub_le _ _)
    have h3r : 3 * ((Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card : ℝ) ≤ P.card := by
      exact_mod_cast h3
    have h4 : (m : ℝ) < K := by
      calc (m : ℝ) ≤ ((Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card : ℝ) / d0 := Nat.cast_div_le
        _ ≤ ((P.card : ℝ) / 3) / (η * P.card) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hd0le
        _ = 1 / (3 * η) := by field_simp
        _ ≤ 1 / η := one_div_le_one_div_of_le hη (by linarith)
        _ ≤ ⌈1 / η⌉₊ := Nat.le_ceil _
        _ < K := by rw [hK]; push_cast; linarith
    have h5 : m < K := by exact_mod_cast h4
    omega
  obtain ⟨y, hy, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hbK
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (b := (P.card : ℝ) / K)
    (by rw [Finset.card_range, nsmul_eq_mul]; field_simp; rfl)
  set W := P.filter (fun x =>
    Nat.log 2 ((Q.filter (fun q => x 0 * q 0 + x 1 * q 1 = 1)).card / d0) = y) with hWdef
  have key : ∀ p ∈ W, d0 * 2 ^ y ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ∧
      (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card < 2 * (d0 * 2 ^ y) := by
    intro p hpW
    obtain ⟨hp, hby⟩ := Finset.mem_filter.mp hpW
    set g := (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card with hg
    have l : 2 ^ y ≤ g / d0 := by
      rw [← hby]
      exact Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp (hm1 p hp))
    have h : g / d0 < 2 ^ (y + 1) := by
      rw [← hby]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hdm := Nat.div_add_mod g d0
    have hmod := Nat.mod_lt g hd0pos
    constructor
    · calc d0 * 2 ^ y ≤ d0 * (g / d0) := Nat.mul_le_mul_left _ l
        _ ≤ g := by omega
    · have h' : g / d0 + 1 ≤ 2 ^ (y + 1) := h
      have h'' : d0 * (g / d0 + 1) ≤ d0 * 2 ^ (y + 1) := Nat.mul_le_mul_left _ h'
      rw [pow_succ] at h''
      rw [Nat.mul_add, mul_one] at h''
      nlinarith
  have hWpos : 0 < W.card := by
    have : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) hW
    exact_mod_cast this
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hWpos
  have hD : η * (P.card : ℝ) ≤ ((d0 * 2 ^ y : ℕ) : ℝ) := by
    have : d0 ≤ d0 * 2 ^ y := Nat.le_mul_of_pos_right _ (by positivity)
    have : (d0 : ℝ) ≤ ((d0 * 2 ^ y : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc1 : min η 1 / (2 * K) ≤ η := by
    calc min η 1 / (2 * K) ≤ min η 1 := div_le_self hm0.le (by linarith)
      _ ≤ η := min_le_left _ _
  refine ⟨W, d0 * 2 ^ y, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, key⟩
  · have : min η 1 / (2 * K) * P.card ≤ P.card / K := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hKpos]
      have := min_le_right η 1
      nlinarith [mul_pos hnpos hKpos]
    exact le_trans this hW
  · calc min η 1 / (2 * K) * P.card ≤ η * P.card := mul_le_mul_of_nonneg_right hc1 hnpos.le
      _ ≤ _ := hD
  · have a := (key p0 hp0).1
    have b := hcap p0 (Finset.mem_filter.mp hp0).1
    omega
  · have hm := min_le_left η 1
    calc min η 1 / (2 * K) * (P.card : ℝ) ^ 2 ≤ ((P.card : ℝ) / K) * (η * P.card) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hKpos]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (P.card : ℝ))) hKpos.le,
            mul_nonneg (mul_nonneg hη.le (sq_nonneg (P.card : ℝ))) hKpos.le]
      _ ≤ (W.card : ℝ) * ((d0 * 2 ^ y : ℕ) : ℝ) :=
          mul_le_mul hW hD (by positivity) (by positivity)

end ODStep_Erdos101_erdos_101_R13_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H2 := ODStep_Erdos101_erdos_101_R13_H2_R1_H2.leaf
