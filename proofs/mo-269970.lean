import OMAStatements.S_mo_269970
import Mathlib

namespace OMA.X_mo_269970

open Metric Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def anchors (q : ℝ) : Set ℝ := insert 0 (range fun j : ℕ => q ^ j)

noncomputable def height (c q t : ℝ) : ℝ := c * infDist t (anchors q)

noncomputable def rad (c q t : ℝ) : ℝ := max t (height c q t)

noncomputable def metricDist {n : ℕ} (c q : ℝ) (x y : E n) : ℝ :=
  max ‖x - y‖ |height c q ‖x‖ - height c q ‖y‖|

lemma height_zero (c q : ℝ) : height c q 0 = 0 := by
  simp [height, infDist_zero_of_mem (show (0 : ℝ) ∈ anchors q from mem_insert 0 _)]

lemma height_nonneg (c q t : ℝ) (hc : 0 ≤ c) : 0 ≤ height c q t :=
  mul_nonneg hc infDist_nonneg

lemma metricDist_origin {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (q : ℝ) (x : E n) :
    metricDist c q x 0 = rad c q ‖x‖ := by
  rw [metricDist, sub_zero, norm_zero, height_zero, sub_zero, abs_of_nonneg (height_nonneg c q _ hc)]
  rfl

lemma metricDist_upper {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (q : ℝ) (x y : E n) :
    metricDist c q x y ≤ c * ‖x - y‖ := by
  apply max_le
  · exact le_mul_of_one_le_left (norm_nonneg _) hc
  · have h := (lipschitz_infDist_pt (anchors q)).dist_le_mul ‖x‖ ‖y‖
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    change |c * infDist ‖x‖ (anchors q) - c * infDist ‖y‖ (anchors q)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    exact mul_le_mul_of_nonneg_left (h.trans (abs_norm_sub_norm_le x y)) (zero_le_one.trans hc)

lemma midpoint_lower {q : ℝ} (hq : 0 < q) (hq' : q < 1) (j : ℕ) :
    (q ^ j - q ^ (j + 1)) / 2 ≤ infDist ((q ^ j + q ^ (j + 1)) / 2) (anchors q) := by
  apply (le_infDist ⟨0, mem_insert 0 _⟩).mpr
  intro x hx
  rw [Real.dist_eq]
  rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
  · exact (show (q ^ j - q ^ (j + 1)) / 2 ≤ (q ^ j + q ^ (j + 1)) / 2 - 0 by
      nlinarith [pow_pos hq (j + 1)]).trans (le_abs_self _)
  · by_cases hk : k ≤ j
    · have hle : q ^ j ≤ q ^ k := pow_le_pow_of_le_one hq.le hq'.le hk
      exact (show (q ^ j - q ^ (j + 1)) / 2 ≤ -((q ^ j + q ^ (j + 1)) / 2 - q ^ k) by
        linarith).trans (neg_le_abs _)
    · have hle : q ^ k ≤ q ^ (j + 1) := pow_le_pow_of_le_one hq.le hq'.le (by omega)
      exact (show (q ^ j - q ^ (j + 1)) / 2 ≤ (q ^ j + q ^ (j + 1)) / 2 - q ^ k by
        linarith).trans (le_abs_self _)

lemma radial_gap {c q : ℝ} (hc : 1 < c) (hq : 0 < q) (hq' : q < 1)
    (hslope : 1 + q < c * (1 - q)) (j : ℕ) :
    ∃ s m r : ℝ, 0 ≤ s ∧ s < m ∧ m < r ∧ r ≤ q ^ j ∧
      rad c q s = r ∧ r < rad c q m ∧ rad c q r = r := by
  let u := q ^ j
  let v := q ^ (j + 1)
  let m := (u + v) / 2
  let p := c * (u - m)
  let w := (m + p) / 2
  let r := min u w
  have hupos : 0 < u := pow_pos hq _
  have hvpos : 0 < v := pow_pos hq _
  have hvu : v < u := by
    change q ^ (j + 1) < q ^ j
    rw [pow_succ]
    exact mul_lt_of_lt_one_right hupos hq'
  have hvm : v < m := by dsimp [m]; linarith
  have hmu : m < u := by dsimp [m]; linarith
  have hmp : m < p := by
    have h := mul_lt_mul_of_pos_right hslope hupos
    have hv : v = q * u := by dsimp [v, u]; rw [pow_succ, mul_comm]
    change (u + v) / 2 < c * (u - (u + v) / 2)
    rw [hv]
    linear_combination h / 2
  have hmr : m < r := lt_min hmu (by dsimp [w]; linarith)
  have hru : r ≤ u := min_le_left _ _
  have hrp : r < p := (min_le_right _ _).trans_lt (by dsimp [w]; linarith)
  have hheight_m : p ≤ height c q m := by
    have h := mul_le_mul_of_nonneg_left (midpoint_lower hq hq' j) (zero_le_one.trans hc.le)
    change p ≤ c * infDist m (anchors q)
    have hp : p = c * ((q ^ j - q ^ (j + 1)) / 2) := by dsimp [p, m, u, v]; ring
    rw [hp]
    exact h
  have hheight_r : height c q r ≤ r := by
    have h : c * (u - r) ≤ r := by
      rcases le_total u w with huw | hwu
      · dsimp [r]
        rw [min_eq_left huw, sub_self, mul_zero]
        exact hupos.le
      · dsimp [r]
        rw [min_eq_right hwu]
        have hn : 0 < (c - 1) * (p - m) := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hmp)
        have he : w - c * (u - w) = (c - 1) * (p - m) / 2 := by
          dsimp [w, p]
          ring
        linarith
    apply le_trans _ h
    change c * infDist r (anchors q) ≤ c * (u - r)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc.le)
    have hu : u ∈ anchors q := mem_insert_of_mem _ (mem_range_self _)
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hru), neg_sub] using
      (infDist_le_dist_of_mem (x := r) hu)
  have hrv : rad c q v = v := by
    have hv : v ∈ anchors q := mem_insert_of_mem _ (mem_range_self _)
    simp [rad, height, infDist_zero_of_mem hv, max_eq_left hvpos.le]
  have hgap : r < rad c q m := hrp.trans_le (hheight_m.trans (le_max_right _ _))
  have hcont : Continuous (rad c q) :=
    continuous_id.max (continuous_const.mul (continuous_infDist_pt _))
  obtain ⟨s, ⟨hvs, hsm⟩, hsr⟩ := intermediate_value_Icc hvm.le hcont.continuousOn
    (show r ∈ Icc (rad c q v) (rad c q m) from ⟨hrv.symm ▸ (hvm.trans hmr).le, hgap.le⟩)
  have hsmlt : s < m := lt_of_le_of_ne hsm (fun he => hgap.ne' (he ▸ hsr))
  exact ⟨s, m, r, hvpos.le.trans hvs, hsmlt, hmr, hru, hsr, hgap, max_eq_left hheight_r⟩

lemma no_homotopy {n : ℕ} (hn : 2 ≤ n) {c q s m r : ℝ} (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hsm : s < m) (hmr : m < r)
    (h₁ : rad c q s = r) (h₂ : r < rad c q m) (h₃ : rad c q r = r)
    {R : ℝ} (hR : 0 ≤ R) :
    IsEmpty (ContinuousMap.HomotopyEquiv {x : E n | metricDist c q x 0 = r}
      (sphere (0 : E n) R)) := by
  refine ⟨fun e => ?_⟩
  have hn' : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  letI : PathConnectedSpace (sphere (0 : E n) R) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hn' _ hR)
  let i : Fin n := ⟨0, by omega⟩
  let P := {x : E n | metricDist c q x 0 = r}
  have ht (t : ℝ) (ht : 0 ≤ t) (he : rad c q t = r) :
      ∃ x : P, ‖(x : E n)‖ = t := by
    have hn : ‖EuclideanSpace.single i t‖ = t := by
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg ht]
    refine ⟨⟨EuclideanSpace.single i t, ?_⟩, hn⟩
    rw [mem_setOf_eq, metricDist_origin hc, hn, he]
  obtain ⟨x, hx⟩ := ht s hs h₁
  obtain ⟨y, hy⟩ := ht r (hs.trans (hsm.trans hmr).le) h₃
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨p⟩ := PathConnectedSpace.joined (e x) (e y)
  let journey : Path x y := (H.evalAt x).symm.trans ((p.map e.invFun.continuous).trans (H.evalAt y))
  have hconn : IsPreconnected (range (fun t : unitInterval => ‖(journey t : E n)‖)) :=
    isPreconnected_range (continuous_subtype_val.comp journey.continuous).norm
  have hxs : s ∈ range (fun t : unitInterval => ‖(journey t : E n)‖) := ⟨0, by change ‖(journey 0 : E n)‖ = s; rw [journey.source, hx]⟩
  have hyr : r ∈ range (fun t : unitInterval => ‖(journey t : E n)‖) := ⟨1, by change ‖(journey 1 : E n)‖ = r; rw [journey.target, hy]⟩
  obtain ⟨t, ht⟩ := hconn.ordConnected.out hxs hyr ⟨hsm.le, hmr.le⟩
  have hbad : metricDist c q (journey t : E n) 0 = r := (journey t).property
  change ‖(journey t : E n)‖ = m at ht
  rw [metricDist_origin hc, ht] at hbad
  exact h₂.ne' hbad

end OMA.X_mo_269970

open OMA.X_mo_269970

theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  let c : ℝ := 1 + ε
  let q : ℝ := (c - 1) / (2 * (c + 1))
  have hc : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hden : 0 < 2 * (c + 1) := by positivity
  have hq : 0 < q := div_pos (sub_pos.mpr hc) hden
  have hq' : q < 1 := by
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hstrong : 1 + q < c * (1 - q) := by
    have hqeq : q * (2 * (c + 1)) = c - 1 := (div_mul_cancel₀ _ hden.ne')
    nlinarith
  refine ⟨metricDist c q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [metricDist]
  · intro x y h
    have hxy : ‖x - y‖ ≤ 0 := (le_max_left _ _).trans_eq h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hxy (norm_nonneg _)))
  · intro x y
    rw [metricDist, metricDist, norm_sub_rev, abs_sub_comm]
  · intro x y z
    have h : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by simpa only [dist_eq_norm] using dist_triangle x y z
    refine max_le (h.trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
    exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · intro x y
    have h₁ : c⁻¹ * metricDist c q x y ≤ ‖x - y‖ := by
      exact (inv_mul_le_iff₀ hc0).mpr (metricDist_upper hc.le q x y)
    have hd : ‖x - y‖ ≤ metricDist c q x y := le_max_left _ _
    exact ⟨h₁, hd.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hd) hc.le)⟩
  · intro r₀ hr₀
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hr₀ hq'
    obtain ⟨s, m, r, hs, hsm, hmr, hru, h₁, h₂, h₃⟩ := radial_gap hc hq hq' hstrong j
    have hr : 0 < r := hs.trans_lt (hsm.trans hmr)
    refine ⟨r, hr, hru.trans_lt hj, ?_, ?_⟩
    · exact no_homotopy hn hc0.le hs hsm hmr h₁ h₂ h₃ (mul_nonneg hc0.le hr.le)
    · exact no_homotopy hn hc0.le hs hsm hmr h₁ h₂ h₃ (mul_nonneg (inv_nonneg.mpr hc0.le) hr.le)
