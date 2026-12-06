import OMAStatements.S_mo_47918
import Mathlib

/-!
# Proof of mo-47918: Nonlinear circle fit global optimum and grid search bound

Minimizes the continuous circle-fit `loss` over the compact ball `closedBall (p k) B` and
bounds the loss outside that ball by `loss p r (p k)`, then rounds the global minimizer onto
`meshIndices B n` via coordinatewise floors `⌊(c - p k) i * n⌋` and compares losses by
triangle inequality.
-/

namespace OMA.P_mo_47918

open OMA.S_mo_47918
open scoped BigOperators

theorem main_proof : ∀ (m : ℕ) (p : Fin m → Plane) (k : Fin m) (r : ℝ), 0 < r →
    let B := r + Real.sqrt (loss p r (p k))
    let A := 4 * ∑ i, (B + 1 + dist (p k) (p i) + r)
    (∃ c : Plane, dist c (p k) ≤ B ∧ ∀ x : Plane, loss p r c ≤ loss p r x) ∧
    ∀ n : ℕ, 0 < n → ∃ j ∈ meshIndices B n,
      (∀ l ∈ meshIndices B n, loss p r (meshPoint (p k) n j) ≤
        loss p r (meshPoint (p k) n l)) ∧
      ∀ x : Plane, loss p r (meshPoint (p k) n j) ≤ loss p r x + A / n := by
  intro m p k r hr
  dsimp only
  set B := r + Real.sqrt (loss p r (p k))
  set A := 4 * ∑ i, (B + 1 + dist (p k) (p i) + r)
  have hB_pos : 0 < B := by
    have hs : 0 ≤ Real.sqrt (loss p r (p k)) := Real.sqrt_nonneg _
    linarith
  have hloss_cont : Continuous (loss p r) := by
    unfold loss
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_id.dist continuous_const).sub continuous_const).pow 2
  have hball_compact : IsCompact (Metric.closedBall (p k) B) := isCompact_closedBall (p k) B
  have hball_ne : (Metric.closedBall (p k) B).Nonempty :=
    ⟨p k, Metric.mem_closedBall_self hB_pos.le⟩
  obtain ⟨c, hc_ball, hc_min⟩ :=
    hball_compact.exists_isMinOn hball_ne hloss_cont.continuousOn
  have hc_dist : dist c (p k) ≤ B := Metric.mem_closedBall.mp hc_ball
  have houtside : ∀ x : Plane, B < dist x (p k) → loss p r (p k) < loss p r x := by
    intro x hx
    have h1 : Real.sqrt (loss p r (p k)) < dist x (p k) - r := by linarith
    have h2 : loss p r (p k) < (dist x (p k) - r) ^ 2 := by
      have hsq : Real.sqrt (loss p r (p k)) ^ 2 < (dist x (p k) - r) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (loss p r (p k))]) h1
      have hloss_nn : 0 ≤ loss p r (p k) :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      rwa [Real.sq_sqrt hloss_nn] at hsq
    have hsingle : (dist x (p k) - r) ^ 2 ≤ loss p r x := by
      unfold loss
      exact Finset.single_le_sum (fun i _ => sq_nonneg (dist x (p i) - r)) (Finset.mem_univ k)
    exact h2.trans_le hsingle
  have hc_global : ∀ x : Plane, loss p r c ≤ loss p r x := by
    intro x
    by_cases hx : dist x (p k) ≤ B
    · exact hc_min (Metric.mem_closedBall.mpr hx)
    · push Not at hx
      have hcpk : loss p r c ≤ loss p r (p k) := hc_min (Metric.mem_closedBall_self hB_pos.le)
      exact hcpk.trans (houtside x hx).le
  refine ⟨⟨c, hc_dist, hc_global⟩, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmesh_ne : (meshIndices B n).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    unfold meshIndices
    refine Finset.mem_product.mpr ⟨?_, ?_⟩ <;>
    · rw [Finset.mem_Icc]
      refine ⟨Int.floor_le_iff.mpr ?_, Int.le_floor.mpr ?_⟩
      · simp; nlinarith
      · simp; nlinarith
  obtain ⟨j, hj_mem, hj_min⟩ :=
    Finset.exists_min_image (meshIndices B n) (fun l => loss p r (meshPoint (p k) n l)) hmesh_ne
  refine ⟨j, hj_mem, fun l hl => hj_min l hl, ?_⟩
  let d : Plane := c - p k
  have hd_norm : ‖d‖ ≤ B := by simpa [d, dist_eq_norm] using hc_dist
  have hd_coord : ∀ i : Fin 2, |d i| ≤ B := fun i =>
    (Real.norm_eq_abs (d i) ▸ PiLp.norm_apply_le d i).trans hd_norm
  let l0 : ℤ × ℤ := (⌊d 0 * n⌋, ⌊d 1 * n⌋)
  have hl0_mem : l0 ∈ meshIndices B n := by
    unfold meshIndices
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h0 := abs_le.mp (hd_coord 0)
      exact ⟨Int.floor_mono (by nlinarith), Int.floor_mono (by nlinarith)⟩
    · rw [Finset.mem_Icc]
      have h1 := abs_le.mp (hd_coord 1)
      exact ⟨Int.floor_mono (by nlinarith), Int.floor_mono (by nlinarith)⟩
  let w : Plane := meshPoint (p k) n l0
  have hcw_coord : ∀ i : Fin 2, |c i - w i| ≤ 1 / (n : ℝ) := by
    intro i
    have hwi : w i = p k i + ((if i = 0 then (l0.1 : ℝ) else (l0.2 : ℝ)) / (n : ℝ)) := by
      fin_cases i <;> simp [w, meshPoint]
    have hci : c i = p k i + d i := by simp [d]
    rw [hci, hwi, add_sub_add_left_eq_sub]
    fin_cases i
    · have hfl : (l0.1 : ℝ) ≤ d 0 * n ∧ d 0 * n < (l0.1 : ℝ) + 1 :=
        ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have hsub : 0 ≤ d 0 - (l0.1 : ℝ) / n ∧ d 0 - (l0.1 : ℝ) / n ≤ 1 / (n : ℝ) := by
        constructor
        · rw [sub_nonneg, div_le_iff₀ hn_pos]; exact hfl.1
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]; linarith
      simpa using abs_le.mpr ⟨by linarith [show (0 : ℝ) < 1 / n by positivity], hsub.2⟩
    · have hfl : (l0.2 : ℝ) ≤ d 1 * n ∧ d 1 * n < (l0.2 : ℝ) + 1 :=
        ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have hsub : 0 ≤ d 1 - (l0.2 : ℝ) / n ∧ d 1 - (l0.2 : ℝ) / n ≤ 1 / (n : ℝ) := by
        constructor
        · rw [sub_nonneg, div_le_iff₀ hn_pos]; exact hfl.1
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]; linarith
      simpa using abs_le.mpr ⟨by linarith [show (0 : ℝ) < 1 / n by positivity], hsub.2⟩
  have hdist_cw : dist w c ≤ 2 / (n : ℝ) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖c - w‖ ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖(c - w) 0‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (c 0 - w 0), show (0 : ℝ) ≤ 1 / n by positivity, hcw_coord 0]) (hcw_coord 0)
      have h1 : ‖(c - w) 1‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (c 1 - w 1), show (0 : ℝ) ≤ 1 / n by positivity, hcw_coord 1]) (hcw_coord 1)
      have hsum2 : (1 / (n : ℝ)) ^ 2 + (1 / (n : ℝ)) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by
        calc (1 / (n : ℝ)) ^ 2 + (1 / (n : ℝ)) ^ 2
            = (1 ^ 2 + 1 ^ 2) / (n : ℝ) ^ 2 := by ring
          _ ≤ (2 ^ 2) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ = (2 / (n : ℝ)) ^ 2 := by ring
      nlinarith
    nlinarith [norm_nonneg (c - w), show (0 : ℝ) ≤ 2 / n by positivity]
  have hinv_le_one : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast hn
  have hloss_wc : loss p r w ≤ loss p r c + A / n := by
    have hdiff : loss p r w - loss p r c ≤ A / n := by
      unfold loss
      rw [← Finset.sum_sub_distrib]
      have hA : A / n = ∑ i, 4 * (B + 1 + dist (p k) (p i) + r) / n := by
        simp [A, Finset.mul_sum, Finset.sum_div]
      rw [hA]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri1 : |dist w (p i) - dist c (p i)| ≤ dist w c := abs_dist_sub_le w c (p i)
      have htri2 : dist c (p i) ≤ B + dist (p k) (p i) := by
        linarith [dist_triangle c (p k) (p i)]
      have htri3 : dist w (p i) ≤ dist w c + dist c (p i) := dist_triangle w c (p i)
      have hsum_bd : |dist w (p i) - r + (dist c (p i) - r)| ≤
          2 * (B + 1 + dist (p k) (p i) + r) := by
        calc |dist w (p i) - r + (dist c (p i) - r)|
            ≤ |dist w (p i) - r| + |dist c (p i) - r| := abs_add_le _ _
          _ ≤ (dist w (p i) + r) + (dist c (p i) + r) := by
              have ha1 := abs_sub_le (dist w (p i)) 0 r
              have ha2 := abs_sub_le (dist c (p i)) 0 r
              have h0r : |0 - r| = r := by rw [zero_sub, abs_neg, abs_of_pos hr]
              simp only [sub_zero, abs_of_nonneg dist_nonneg, h0r] at ha1 ha2
              linarith
          _ ≤ (2 / (n : ℝ) + (B + dist (p k) (p i)) + r) + (B + dist (p k) (p i) + r) := by
              linarith
          _ ≤ 2 * (B + 1 + dist (p k) (p i) + r) := by
              have h2n : 2 / (n : ℝ) ≤ 2 := by
                rw [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
                linarith [hinv_le_one]
              linarith
      have hprod_le : (dist w (p i) - r) ^ 2 - (dist c (p i) - r) ^ 2 ≤
          |(dist w (p i) - r) - (dist c (p i) - r)| *
          |(dist w (p i) - r) + (dist c (p i) - r)| := by
        calc (dist w (p i) - r) ^ 2 - (dist c (p i) - r) ^ 2
            = ((dist w (p i) - r) - (dist c (p i) - r)) *
              ((dist w (p i) - r) + (dist c (p i) - r)) := by ring
          _ ≤ |((dist w (p i) - r) - (dist c (p i) - r)) *
              ((dist w (p i) - r) + (dist c (p i) - r))| := le_abs_self _
          _ = _ := abs_mul _ _
      have hstep1 : |(dist w (p i) - r) - (dist c (p i) - r)| ≤ 2 / (n : ℝ) := by
        have heq : (dist w (p i) - r) - (dist c (p i) - r) = dist w (p i) - dist c (p i) := by ring
        rw [heq]
        exact htri1.trans hdist_cw
      have hprod2 := mul_le_mul hstep1 hsum_bd (abs_nonneg _) (by positivity)
      have hlast : (2 / (n : ℝ)) * (2 * (B + 1 + dist (p k) (p i) + r)) =
          4 * (B + 1 + dist (p k) (p i) + r) / n := by ring
      linarith [hprod_le, hprod2, hlast]
    linarith
  intro x
  calc loss p r (meshPoint (p k) n j)
      ≤ loss p r w := hj_min l0 hl0_mem
    _ ≤ loss p r c + A / n := hloss_wc
    _ ≤ loss p r x + A / n := by linarith [hc_global x]

end OMA.P_mo_47918

theorem OMA.solution : type_of% @OMA.S_mo_47918.main := OMA.P_mo_47918.main_proof
