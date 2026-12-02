import OMAStatements.S_arxiv_2004_04538
import Mathlib

namespace OMA.W229A
open OMA.S_arxiv_2004_04538 Filter Set
open scoped Topology

lemma sub_vec (a b c d : ℝ) : (!₂[a, b] : Point 2) - !₂[c, d] = !₂[a - c, b - d] := by
  ext i; fin_cases i <;> simp

lemma norm_vec (a b : ℝ) : ‖(!₂[a, b] : Point 2)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq_abs]

lemma fac (x z : Point 2) (a b r : ℝ) (hz : z - x = !₂[a, b]) (hr : 0 < r)
    (hr2 : a ^ 2 + b ^ 2 = r ^ 2) : ‖(!₂[1, 0] : Point 2) - ray x z‖ ^ 2 = 2 - 2 * a / r := by
  have hn : ‖z - x‖ = r := by
    rw [hz, norm_vec, hr2, Real.sqrt_sq hr.le]
  have : (!₂[1, 0] : Point 2) - ray x z = !₂[1 - a / r, -(b / r)] := by
    unfold ray; rw [hn, hz]; ext i; fin_cases i <;> simp <;> field_simp
  rw [this, norm_vec, Real.sq_sqrt (by positivity)]
  field_simp; nlinarith


noncomputable def X : Fin 5 → Point 2 :=
  ![!₂[0, 0], !₂[-22, 0], !₂[-50, 0], !₂[13, 84], !₂[13, -84]]

noncomputable def Y : Point 2 := !₂[1, 0]

lemma X_inj : Function.Injective X := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [X] <;> norm_num at h

lemma Y_mem : Y ∈ Metric.sphere (0 : Point 2) 1 := by
  simp [Y, norm_vec]

lemma prod5 (f : Fin 5 → ℝ) (i : Fin 5) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j, (if j = i then 1 else f j) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; simp
  exact Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])

lemma w1 : weight X Y 1 = 0 := by
  unfold weight
  apply Finset.prod_eq_zero (i := 0) (by simp)
  have := fac (X 1) (X 0) 22 0 22 (by simp [X, sub_vec]) (by norm_num) (by norm_num)
  rw [Y, this]; norm_num

lemma w2 : weight X Y 2 = 0 := by
  unfold weight
  apply Finset.prod_eq_zero (i := 1) (by simp)
  have := fac (X 2) (X 1) 28 0 28 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num)
  rw [Y, this]; norm_num

lemma w0 : weight X Y 0 = 16 * (144 / 85) ^ 2 := by
  unfold weight; rw [prod5]; simp [Fin.prod_univ_five, Y]
  rw [fac (X 0) (X 1) (-22) 0 22 (by simp [X, sub_vec]) (by norm_num) (by norm_num),
    fac (X 0) (X 2) (-50) 0 50 (by simp [X, sub_vec]) (by norm_num) (by norm_num),
    fac (X 0) (X 3) 13 84 85 (by simp [X, sub_vec]) (by norm_num) (by norm_num),
    fac (X 0) (X 4) 13 (-84) 85 (by simp [X, sub_vec]) (by norm_num) (by norm_num)]
  norm_num

lemma w3 : weight X Y 3 = 2 * (196 / 85) * (36 / 13) * (16 / 5) := by
  unfold weight; rw [prod5]; simp [Fin.prod_univ_five, Y]
  rw [fac (X 3) (X 0) (-13) (-84) 85 (by simp [X, sub_vec]) (by norm_num) (by norm_num),
    fac (X 3) (X 1) (-35) (-84) 91 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num),
    fac (X 3) (X 2) (-63) (-84) 105 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num),
    fac (X 3) (X 4) 0 (-168) 168 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma w4 : weight X Y 4 = 2 * (196 / 85) * (36 / 13) * (16 / 5) := by
  unfold weight; rw [prod5]; simp [Fin.prod_univ_five, Y]
  rw [fac (X 4) (X 0) (-13) 84 85 (by simp [X, sub_vec]) (by norm_num) (by norm_num),
    fac (X 4) (X 1) (-35) 84 91 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num),
    fac (X 4) (X 2) (-63) 84 105 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num),
    fac (X 4) (X 3) 0 168 168 (by simp [X, sub_vec]; norm_num) (by norm_num) (by norm_num)]
  norm_num


lemma approx_eq (m : ℕ) (hm : m ≠ 0) :
    approximation X m Y = ((2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) ^ m /
      ((16 * (144 / 85) ^ 2 : ℝ) ^ m + 2 * (2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) ^ m))
      • (X 3 + X 4) := by
  unfold approximation
  rw [Fin.sum_univ_five, Fin.sum_univ_five, w0, w1, w2, w3, w4]
  have hX0 : X 0 = 0 := by ext i; fin_cases i <;> simp [X]
  rw [hX0, zero_pow hm]
  simp only [smul_zero, zero_smul, zero_add, add_zero, smul_add, smul_smul]
  generalize (16 * (144 / 85) ^ 2 : ℝ) ^ m = A
  generalize (2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) ^ m = B
  congr 2 <;> ring

lemma approx_small : ∀ᶠ m in atTop, ‖approximation X m Y‖ < 1 / 2 := by
  have hlt : (2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) / (16 * (144 / 85) ^ 2) < 1 := by
    norm_num
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  have := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 52 by norm_num))
  filter_upwards [this, eventually_ne_atTop 0] with m hm hm0
  have e : X 3 + X 4 = (!₂[26, 0] : Point 2) := by
    ext i; fin_cases i <;> simp [X] <;> norm_num
  rw [approx_eq m hm0, e, norm_smul, norm_vec]
  have hs : Real.sqrt ((26:ℝ) ^ 2 + 0 ^ 2) = 26 := by
    rw [show (26:ℝ) ^ 2 + 0 ^ 2 = 26 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  rw [div_pow] at hm
  have hA : (0:ℝ) < (16 * (144 / 85) ^ 2 : ℝ) ^ m := by positivity
  have hB : (0:ℝ) < (2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) ^ m := by positivity
  generalize (16 * (144 / 85) ^ 2 : ℝ) ^ m = A at *
  generalize (2 * (196 / 85) * (36 / 13) * (16 / 5) : ℝ) ^ m = B at *
  rw [div_lt_iff₀ hA] at hm
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  linarith

lemma hull_ball (z : Point 2) (hz : ‖z‖ < 1) : z ∈ convexHull ℝ (Set.range X) := by
  have h0 : |z 0| < 1 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le z 0) hz
  have h1 : |z 1| < 1 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le z 1) hz
  rw [abs_lt] at h0 h1
  set u := z 0
  set v := z 1
  let w : Fin 3 → ℝ := ![(13 - u) / 63, ((50 + u) / 63 + v / 84) / 2, ((50 + u) / 63 - v / 84) / 2]
  let p : Fin 3 → Point 2 := ![X 2, X 3, X 4]
  have hzs : z = ∑ i, w i • p i := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, w, p, X, u, v] <;> ring
  rw [hzs]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _; fin_cases i <;> simp [w] <;> linarith
  · simp [Fin.sum_univ_three, w]; ring
  · intro i _; apply subset_convexHull; fin_cases i <;> simp [p]

theorem disproof_aux : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := by
  intro h
  have hT := h 5 2 (by norm_num) (by norm_num) X X_inj
  have key : ∀ z : Point 2, ‖z‖ < 1 / 2 →
      ENNReal.ofReal (1 / 2) ≤ Metric.infEDist z (frontier (convexHull ℝ (Set.range X))) := by
    intro z hz
    rw [Metric.le_infEDist]
    intro f hf
    by_contra hlt
    push Not at hlt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hlt
    have hf1 : f ∈ Metric.ball (0 : Point 2) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have := norm_sub_norm_le f z
      rw [dist_eq_norm] at hlt
      have := norm_sub_rev z f
      linarith
    have hint : f ∈ interior (convexHull ℝ (Set.range X)) :=
      interior_maximal (fun y hy => hull_ball y (by simpa using hy)) Metric.isOpen_ball hf1
    exact hf.2 hint
  have ev1 : ∀ᶠ m in atTop, ENNReal.ofReal (1 / 2) ≤ Metric.hausdorffEDist
      (approximation X m '' Metric.sphere 0 1) (frontier (convexHull ℝ (Set.range X))) := by
    filter_upwards [approx_small] with m hm
    exact (key _ hm).trans (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_image_of_mem _ Y_mem))
  have ev2 := hT.eventually (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (1 / 2) by norm_num))
  obtain ⟨m, h1, h2⟩ := (ev1.and ev2).exists
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

end OMA.W229A

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := OMA.W229A.disproof_aux
