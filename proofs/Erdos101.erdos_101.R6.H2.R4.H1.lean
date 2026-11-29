import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4
import Mathlib.Tactic

/-!
# Step Erdos101.erdos_101.R6.H2.R4.H1
Credit: @JustinFleenor
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4.H1 := by
  intro η hη
  let M : ℕ := ⌈1 / η⌉₊ + 1
  have hM_pos : 0 < M := by positivity
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let c : ℝ := min (1 / (M : ℝ)) (η / (M : ℝ))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, 1, ?_⟩
  intro A Q hAN _ hQ4 hAdeg _
  let deg : ℝ² → ℕ := fun a => (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
  let d0 : ℕ := ⌈η * (A.card : ℝ)⌉₊
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAN
  have hd0_ge_real : η * (A.card : ℝ) ≤ (d0 : ℝ) := Nat.le_ceil _
  have hd0_pos : 0 < d0 := Nat.ceil_pos.mpr (by positivity)
  let bucket : ℕ → Finset ℝ² :=
    fun k => A.filter (fun a => d0 * 2 ^ k ≤ deg a ∧ deg a < 2 * (d0 * 2 ^ k))
  have hcover : A ⊆ (Finset.range M).biUnion bucket := by
    intro a ha
    have hge_real : η * (A.card : ℝ) ≤ (deg a : ℝ) := hAdeg a ha
    have hd0_le : d0 ≤ deg a := Nat.ceil_le.mpr hge_real
    have hdeg_le_A : deg a ≤ A.card := by
      have h3 := OMA.R_Erdos101_erdos_101_R6_H2_R4.dual_star_degree_bound hQ4 ha
      change 3 * deg a ≤ A.card - 1 at h3
      omega
    let q : ℕ := deg a / d0
    have hq_pos : 0 < q := Nat.div_pos hd0_le hd0_pos
    have hq_le_M : q ≤ M := by
      have hceil : (1 / η : ℝ) ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
      have h1_le : (1 : ℝ) ≤ η * (M : ℝ) := by
        have hlt : (1 / η : ℝ) < (M : ℝ) := by
          dsimp only [M]
          push_cast
          linarith
        have := (div_lt_iff₀ hη).mp hlt
        linarith
      have hA_le_Md0 : (A.card : ℝ) ≤ (M : ℝ) * (d0 : ℝ) := by
        calc
          (A.card : ℝ) = 1 * (A.card : ℝ) := by ring
          _ ≤ (η * (M : ℝ)) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le hA_pos.le
          _ = (M : ℝ) * (η * (A.card : ℝ)) := by ring
          _ ≤ (M : ℝ) * (d0 : ℝ) :=
              mul_le_mul_of_nonneg_left hd0_ge_real hM_real.le
      have hnat_le : deg a ≤ M * d0 := by
        have h1 : (deg a : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hdeg_le_A
        exact_mod_cast h1.trans hA_le_Md0
      exact Nat.div_le_of_le_mul (by linarith)
    let k : ℕ := Nat.log 2 q
    have hpow_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq_pos.ne'
    have hlt_pow : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hk_lt_M : k < M := by
      have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hlo : d0 * 2 ^ k ≤ deg a := by
      calc
        d0 * 2 ^ k ≤ d0 * q := Nat.mul_le_mul_left d0 hpow_le
        _ ≤ deg a := Nat.mul_div_le (deg a) d0
    have hhi : deg a < 2 * (d0 * 2 ^ k) := by
      have hdiv_mod : d0 * q + deg a % d0 = deg a := Nat.div_add_mod (deg a) d0
      have hmod_lt : deg a % d0 < d0 := Nat.mod_lt (deg a) hd0_pos
      have hq1_le : q + 1 ≤ 2 * 2 ^ k := by
        rw [pow_succ'] at hlt_pow
        omega
      calc
        deg a = d0 * q + deg a % d0 := hdiv_mod.symm
        _ < d0 * q + d0 := by omega
        _ = d0 * (q + 1) := by ring
        _ ≤ d0 * (2 * 2 ^ k) := Nat.mul_le_mul_left d0 hq1_le
        _ = 2 * (d0 * 2 ^ k) := by ring
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_M,
      Finset.mem_filter.mpr ⟨ha, hlo, hhi⟩⟩
  have hsum_ge : A.card ≤ ∑ k ∈ Finset.range M, (bucket k).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  obtain ⟨k, hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.range M) (fun k => (bucket k).card) ⟨0, Finset.mem_range.mpr hM_pos⟩
  have hM_mul_ge : A.card ≤ M * (bucket k).card := by
    calc
      A.card ≤ ∑ j ∈ Finset.range M, (bucket j).card := hsum_ge
      _ ≤ ∑ _j ∈ Finset.range M, (bucket k).card := Finset.sum_le_sum fun j hj => hk_max j hj
      _ = M * (bucket k).card := by simp
  have hBk_pos : 0 < (bucket k).card := by
    by_contra h0
    have hz : (bucket k).card = 0 := by omega
    rw [hz, mul_zero] at hM_mul_ge
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hBk_pos
  obtain ⟨ha0A, ha0_lo, _⟩ := Finset.mem_filter.mp ha0
  let D : ℕ := d0 * 2 ^ k
  have hD_ge_d0 : d0 ≤ D := by
    dsimp only [D]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact Nat.le_mul_of_pos_right d0 this
  have hD_ge_real : η * (A.card : ℝ) ≤ (D : ℝ) :=
    hd0_ge_real.trans (by exact_mod_cast hD_ge_d0)
  have h3D_le : 3 * D ≤ A.card := by
    have h3 := OMA.R_Erdos101_erdos_101_R6_H2_R4.dual_star_degree_bound hQ4 ha0A
    change 3 * deg a0 ≤ A.card - 1 at h3
    have hD_le_deg : D ≤ deg a0 := ha0_lo
    omega
  have hBcard_real : (1 / (M : ℝ)) * (A.card : ℝ) ≤ ((bucket k).card : ℝ) := by
    have hcast : (A.card : ℝ) ≤ (M : ℝ) * ((bucket k).card : ℝ) := by exact_mod_cast hM_mul_ge
    rw [one_div, inv_mul_le_iff₀ hM_real]
    linarith
  have hc_le1 : c ≤ 1 / (M : ℝ) := min_le_left _ _
  have hc_le2 : c ≤ η / (M : ℝ) := min_le_right _ _
  refine ⟨bucket k, D, Finset.filter_subset _ A, ?_, hD_ge_real, h3D_le, ?_, ?_⟩
  · calc
      c * (A.card : ℝ) ≤ (1 / (M : ℝ)) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le1 hA_pos.le
      _ ≤ ((bucket k).card : ℝ) := hBcard_real
  · calc
      c * (A.card : ℝ) ^ 2 ≤ (η / (M : ℝ)) * (A.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg _)
      _ = ((1 / (M : ℝ)) * (A.card : ℝ)) * (η * (A.card : ℝ)) := by ring
      _ ≤ ((bucket k).card : ℝ) * (D : ℝ) :=
          mul_le_mul hBcard_real hD_ge_real (by positivity) (by positivity)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
