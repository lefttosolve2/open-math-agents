import OMAStatements.S_mo_455929
import Mathlib

open Filter Topology
open scoped NNReal

namespace OMA.P455929

/-- The perturbation size. -/
noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma c_pos (n : ℕ) : 0 < c n := by
  unfold c; positivity

lemma c_tendsto : Tendsto c atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The limiting drift. -/
noncomputable def b (y : ℝ) : ℝ := 2 * Real.sqrt (max y 0)

/-- The Lipschitz approximating drifts. -/
noncomputable def bN (n : ℕ) (y : ℝ) : ℝ :=
  2 * Real.sqrt (max y 0 + c n ^ 2) - (if Even n then 2 * c n else 0)

/-- The solutions. -/
noncomputable def Y (n : ℕ) (t : ℝ) : ℝ := if Even n then 0 else t ^ 2 + 2 * c n * t

lemma sqrt_sub_le (c : ℝ) (hc : 0 < c) (A B : ℝ) (hA0 : c ^ 2 ≤ A) (hB0 : c ^ 2 ≤ B) :
    |Real.sqrt A - Real.sqrt B| ≤ |A - B| / (2 * c) := by
  have hsA : c ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hA0
  have hsB : c ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hB0
  have hAnn : 0 ≤ A := le_trans (sq_nonneg c) hA0
  have hBnn : 0 ≤ B := le_trans (sq_nonneg c) hB0
  have key : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
    have h1 := Real.mul_self_sqrt hAnn
    have h2 := Real.mul_self_sqrt hBnn
    nlinarith
  have hsum : 2 * c ≤ Real.sqrt A + Real.sqrt B := by linarith
  have h3 : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
    rw [← key, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt A + Real.sqrt B)]
  rw [le_div_iff₀ (by linarith)]
  calc |Real.sqrt A - Real.sqrt B| * (2 * c)
      ≤ |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |A - B| := h3

lemma sqrt_diff (c : ℝ) (hc : 0 < c) (x x' : ℝ) :
    |Real.sqrt (max x 0 + c ^ 2) - Real.sqrt (max x' 0 + c ^ 2)| ≤ |x - x'| / (2 * c) := by
  have hA0 : c ^ 2 ≤ max x 0 + c ^ 2 := by have := le_max_right x 0; linarith
  have hB0 : c ^ 2 ≤ max x' 0 + c ^ 2 := by have := le_max_right x' 0; linarith
  have hAB : |(max x 0 + c ^ 2) - (max x' 0 + c ^ 2)| ≤ |x - x'| := by
    have h : (max x 0 + c ^ 2) - (max x' 0 + c ^ 2) = max x 0 - max x' 0 := by ring
    rw [h]
    exact abs_max_sub_max_le_abs x x' 0
  have h1 := sqrt_sub_le c hc _ _ hA0 hB0
  have h2 : |(max x 0 + c ^ 2) - (max x' 0 + c ^ 2)| / (2 * c) ≤ |x - x'| / (2 * c) :=
    div_le_div_of_nonneg_right hAB (by linarith)
  exact le_trans h1 h2

lemma bN_lip (n : ℕ) : ∃ K : ℝ≥0, LipschitzWith K (bN n) := by
  have hc := c_pos n
  refine ⟨Real.toNNReal (1 / c n), LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have h := sqrt_diff (c n) hc x x'
  have e : bN n x - bN n x'
      = 2 * (Real.sqrt (max x 0 + c n ^ 2) - Real.sqrt (max x' 0 + c n ^ 2)) := by
    unfold bN; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e2 : 1 / c n * |x - x'| = 2 * (|x - x'| / (2 * c n)) := by
    field_simp
  rw [e2]
  linarith

lemma bN_close (n : ℕ) (y : ℝ) : |b y - bN n y| ≤ 4 * c n := by
  have hc := c_pos n
  have hm0 : 0 ≤ max y 0 := le_max_right _ _
  have h1 : Real.sqrt (max y 0) ≤ Real.sqrt (max y 0 + c n ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (max y 0 + c n ^ 2) ≤ Real.sqrt (max y 0) + c n := by
    have hs := Real.sqrt_nonneg (max y 0)
    have hsq := Real.sq_sqrt hm0
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  unfold b bN
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma unif (K : Set ℝ) : TendstoUniformlyOn bN b atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h4 : Tendsto (fun n => 4 * c n) atTop (𝓝 0) := by
    simpa using c_tendsto.const_mul 4
  filter_upwards [h4.eventually (gt_mem_nhds hε)] with n hn x _
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (bN_close n x) hn

lemma ode (n : ℕ) : Y n 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (Y n) (bN n (Y n t)) (Set.Icc 0 1) t := by
  have hc := c_pos n
  by_cases hn : Even n
  · have hYt : ∀ t, Y n t = 0 := by intro t; simp [Y, hn]
    have hY : Y n = fun _ => (0 : ℝ) := funext hYt
    refine ⟨hYt 0, fun t _ => ?_⟩
    have hb : bN n (Y n t) = 0 := by
      rw [hYt t]
      simp only [bN, hn, if_true, max_self]
      rw [zero_add, Real.sqrt_sq hc.le]; ring
    rw [hb, hY]
    exact hasDerivWithinAt_const _ _ _
  · have hYt : ∀ t, Y n t = t ^ 2 + 2 * c n * t := by intro t; simp [Y, hn]
    have hY : Y n = fun t => t ^ 2 + 2 * c n * t := funext hYt
    refine ⟨by rw [hYt 0]; ring, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    have hb : bN n (Y n t) = 2 * t + 2 * c n := by
      rw [hYt t]
      simp only [bN, hn, if_false]
      have h0 : 0 ≤ t ^ 2 + 2 * c n * t := by positivity
      rw [max_eq_left h0]
      have e : t ^ 2 + 2 * c n * t + c n ^ 2 = (t + c n) ^ 2 := by ring
      rw [e, Real.sqrt_sq (by linarith)]; ring
    rw [hb, hY]
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun t : ℝ => 2 * c n * t) (2 * c n) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * c n)
    exact (h1.add h2).hasDerivWithinAt

lemma nolim : ¬ ∃ y : ℝ, Tendsto (fun n => Y n 1) atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  rw [Metric.tendsto_atTop] at hy
  obtain ⟨N, hN⟩ := hy (1 / 2) (by norm_num)
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  have ev : Even (2 * N) := ⟨N, by ring⟩
  have od : ¬ Even (2 * N + 1) := by
    rintro ⟨k, hk⟩
    omega
  have e1 : Y (2 * N) 1 = 0 := by simp [Y, ev]
  have e2 : Y (2 * N + 1) 1 = 1 + 2 * c (2 * N + 1) := by simp [Y, od]
  rw [e1, Real.dist_eq, abs_lt] at h1
  rw [e2, Real.dist_eq, abs_lt] at h2
  have hc := c_pos (2 * N + 1)
  linarith [h1.1, h1.2, h2.1, h2.2]

end OMA.P455929

theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  exact ⟨OMA.P455929.b, OMA.P455929.bN, OMA.P455929.Y, OMA.P455929.bN_lip,
    fun K _ => OMA.P455929.unif K, OMA.P455929.ode, OMA.P455929.nolim⟩
