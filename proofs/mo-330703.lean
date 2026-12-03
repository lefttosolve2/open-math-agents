import OMAStatements.S_mo_330703
import Mathlib

namespace OMA.P_mo_330703

open OMA.S_mo_330703
open scoped RealInnerProductSpace

/-- The Euclidean projection onto the polyhedral cone `K = {x | ∀ i, 0 ≤ Y i x}` coincides
with the orthogonal projection onto the intersection of the kernels of the constraints active
at the minimizer `x₀ ∈ K`. -/
theorem solution : ∀ (m n : ℕ) (Y : Fin m → V n →L[ℝ] ℝ) (z : V n),
    ∃ s : Finset (Fin m), (∀ i, 0 ≤ Y i (candidate Y z s)) ∧
      ∀ x : V n, (∀ i, 0 ≤ Y i x) → dist z (candidate Y z s) ≤ dist z x := by
  intro m n Y z
  let K : Set (V n) := {x | ∀ i, 0 ≤ Y i x}
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ i : Fin m, {x : V n | 0 ≤ Y i x} := by ext x; simp [K]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (Y i).continuous
  have h0K : (0 : V n) ∈ K := fun i => by simp
  -- Find a nearest point `x₀ ∈ K` to `z` using compactness of `K ∩ closedBall z (dist z 0)`.
  let B : Set (V n) := K ∩ Metric.closedBall z (dist z 0)
  have hB_compact : IsCompact B := (isCompact_closedBall z (dist z 0)).inter_left hK_closed
  have hB_nonempty : B.Nonempty := ⟨0, h0K, by rw [Metric.mem_closedBall, dist_comm]⟩
  obtain ⟨x₀, hx₀B, hx₀min⟩ := hB_compact.exists_isMinOn hB_nonempty
    (continuous_const.dist continuous_id).continuousOn
  have hx₀K : x₀ ∈ K := hx₀B.1
  have hx₀_opt : ∀ x ∈ K, dist z x₀ ≤ dist z x := by
    intro x hx
    by_cases hle : dist z x ≤ dist z 0
    · exact hx₀min ⟨hx, by rwa [Metric.mem_closedBall, dist_comm]⟩
    · have h0le : dist z x₀ ≤ dist z 0 := hx₀min ⟨h0K, by rw [Metric.mem_closedBall, dist_comm]⟩
      linarith
  -- Let `s` be the set of constraints active at `x₀`.
  let s : Finset (Fin m) := Finset.univ.filter (fun i => Y i x₀ = 0)
  let W : Submodule ℝ (V n) := ⨅ i : s, (Y i).ker
  have hx₀W : x₀ ∈ W := by
    rw [Submodule.mem_iInf]
    intro i
    exact (Finset.mem_filter.mp i.property).2
  -- Show `⟪z - x₀, w⟫ = 0` for every `w ∈ W`.
  have horth : ∀ w ∈ W, ⟪z - x₀, w⟫ = 0 := by
    intro w hw
    have hw_ker : ∀ i ∈ s, Y i w = 0 := by
      intro i hi
      rw [Submodule.mem_iInf] at hw
      exact hw ⟨i, hi⟩
    let inactive : Finset (Fin m) := Finset.univ.filter (fun i => Y i x₀ ≠ 0)
    let ε : ℝ := ∏ i ∈ inactive, min 1 (Y i x₀ / (|Y i w| + 1))
    have hε_pos : 0 < ε := by
      apply Finset.prod_pos
      intro i hi
      have hne : Y i x₀ ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < Y i x₀ := lt_of_le_of_ne (hx₀K i) (Ne.symm hne)
      exact lt_min zero_lt_one (div_pos hpos (by positivity))
    have hε_le : ∀ i ∈ inactive, ε ≤ Y i x₀ / (|Y i w| + 1) := by
      intro i hi
      have h1 : ε ≤ min 1 (Y i x₀ / (|Y i w| + 1)) := by
        dsimp only [ε]
        rw [← Finset.mul_prod_erase inactive _ hi]
        have hrest : (∏ j ∈ inactive.erase i, min 1 (Y j x₀ / (|Y j w| + 1))) ≤ 1 :=
          Finset.prod_le_one
            (fun j hj => le_min zero_le_one (div_nonneg (hx₀K j) (by positivity)))
            (fun j _ => min_le_left _ _)
        have hfac : 0 ≤ min 1 (Y i x₀ / (|Y i w| + 1)) :=
          le_min zero_le_one (div_nonneg (hx₀K i) (by positivity))
        nlinarith
      exact le_trans h1 (min_le_right _ _)
    have hpert : ∀ t : ℝ, |t| ≤ ε → x₀ + t • w ∈ K := by
      intro t ht i
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hi : Y i x₀ = 0
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hi, hw_ker i his, mul_zero, add_zero]
      · have hi_in : i ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have h1 : |t| ≤ Y i x₀ / (|Y i w| + 1) := le_trans ht (hε_le i hi_in)
        have hden : 0 < |Y i w| + 1 := by positivity
        have h2 : |t| * (|Y i w| + 1) ≤ Y i x₀ := (le_div_iff₀ hden).mp h1
        have h3 : |t * Y i w| ≤ Y i x₀ := by
          rw [abs_mul]
          nlinarith [abs_nonneg t]
        linarith [(abs_le.mp h3).1]
    have hquad : ∀ t : ℝ, |t| ≤ ε → 2 * t * ⟪z - x₀, w⟫ ≤ t ^ 2 * ‖w‖ ^ 2 := by
      intro t ht
      have hdist : dist z x₀ ≤ dist z (x₀ + t • w) := hx₀_opt (x₀ + t • w) (hpert t ht)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hsq : ‖z - x₀‖ ^ 2 ≤ ‖z - (x₀ + t • w)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (z - x₀), norm_nonneg (z - (x₀ + t • w))]) hdist
      have hsub : z - (x₀ + t • w) = (z - x₀) - t • w := by abel
      have htsm : ‖t • w‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hexp : ‖(z - x₀) - t • w‖ ^ 2 =
          ‖z - x₀‖ ^ 2 - 2 * (t * ⟪z - x₀, w⟫) + t ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, htsm]
      rw [hsub, hexp] at hsq
      linarith
    -- Show `|⟪z - x₀, w⟫| ≤ δ` for every `δ > 0`, hence `⟪z - x₀, w⟫ = 0`.
    have habs_le : ∀ δ : ℝ, 0 < δ → |⟪z - x₀, w⟫| ≤ δ := by
      intro δ hδ
      let t : ℝ := min ε (2 * δ / (‖w‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min hε_pos (div_pos (by linarith) (by positivity))
      have ht_le_ε : t ≤ ε := min_le_left _ _
      have ht_le_δ : t ≤ 2 * δ / (‖w‖ ^ 2 + 1) := min_le_right _ _
      have hpos_q := hquad t (by rwa [abs_of_pos ht_pos])
      have hneg_q := hquad (-t) (by rwa [abs_neg, abs_of_pos ht_pos])
      have h1 : 2 * ⟪z - x₀, w⟫ ≤ t * ‖w‖ ^ 2 := by
        have : 2 * ⟪z - x₀, w⟫ * t ≤ (t * ‖w‖ ^ 2) * t := by nlinarith
        exact le_of_mul_le_mul_right this ht_pos
      have h2 : -(2 * ⟪z - x₀, w⟫) ≤ t * ‖w‖ ^ 2 := by
        have : -(2 * ⟪z - x₀, w⟫) * t ≤ (t * ‖w‖ ^ 2) * t := by nlinarith
        exact le_of_mul_le_mul_right this ht_pos
      have h3 : t * ‖w‖ ^ 2 ≤ 2 * δ := by
        have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
        have h4 : t * (‖w‖ ^ 2 + 1) ≤ 2 * δ := (le_div_iff₀ hden).mp ht_le_δ
        nlinarith [ht_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_contra hne
    have hpos : 0 < |⟪z - x₀, w⟫| := abs_pos.mpr hne
    linarith [habs_le (|⟪z - x₀, w⟫| / 2) (by linarith)]
  have hcand_eq : candidate Y z s = x₀ :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := W) hx₀W horth
  refine ⟨s, ?_, ?_⟩
  · rw [hcand_eq]; exact hx₀K
  · intro x hx; rw [hcand_eq]; exact hx₀_opt x hx

end OMA.P_mo_330703

theorem OMA.solution : type_of% @OMA.S_mo_330703.main :=
  OMA.P_mo_330703.solution
