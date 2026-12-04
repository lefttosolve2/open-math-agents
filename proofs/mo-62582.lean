import OMAStatements.S_mo_62582

/-!
Proof. With u = sqrt(k^2-1), v = sqrt(2k^2-1): for k > 1 the first expression equals
(sqrt 2 + u/v) k C sqrt C / B with B = (sqrt 2 + u/v)/(sqrt 2 + (u/v)^3) and C = 1/(k+1) + B/k,
a function continuous at k = 1 (u = 0, v = 1, B = 1, C = 3/2). For the second limit, with t = 1/k,
the expression equals H t = (sqrt 2/p + 1/q)(A+1)^2/A, p = sqrt(1-t^2), q = sqrt(2-t^2),
A = (sqrt 2/p + 1/q)/(sqrt 2/p^3 + 1/q^3), continuous at t = 0 with A(0) = 6/5.
-/

namespace MO62582
open OMA.S_mo_62582 Filter
open scoped Topology

noncomputable def B (k : ℝ) : ℝ := (Real.sqrt 2 + u k / v k) / (Real.sqrt 2 + (u k / v k) ^ 3)
noncomputable def C (k : ℝ) : ℝ := 1 / (k + 1) + B k / k
noncomputable def G (k : ℝ) : ℝ := (Real.sqrt 2 + u k / v k) * k * C k * Real.sqrt (C k) / B k

lemma part1_eq (k : ℝ) (hk : 1 < k) :
    value k * (radius k - 1) * Real.sqrt (radius k - 1) = G k := by
  have hu0 : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hv0 : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have hu2 : u k ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hv2 : v k ^ 2 = 2 * k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hr : 0 < u k / v k := div_pos hu0 hv0
  have hB : 0 < B k := by unfold B; positivity
  have hk0 : 0 < k := by linarith
  have hC : 0 < C k := by unfold C; positivity
  have h1 : radius k - k = u k ^ 2 * B k / k := by
    unfold radius B
    field_simp
    ring
  have h2 : radius k - 1 = u k ^ 2 * C k := by
    have : k - 1 = u k ^ 2 / (k + 1) := by rw [hu2]; field_simp; ring
    unfold C
    rw [show radius k - 1 = (radius k - k) + (k - 1) by ring, h1, this]
    field_simp
    ring
  have h3 : Real.sqrt (radius k - 1) = u k * Real.sqrt (C k) := by
    rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
  have h4 : Real.sqrt (2 / (k ^ 2 - 1)) = Real.sqrt 2 / u k := by
    rw [Real.sqrt_div' _ (by nlinarith)]; rfl
  have h5 : Real.sqrt (1 / (2 * k ^ 2 - 1)) = 1 / v k := by
    rw [Real.sqrt_div' _ (by nlinarith), Real.sqrt_one]; rfl
  unfold value G
  rw [h4, h5, h1, h3, h2]
  field_simp

lemma part1 : Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
  have hu : Tendsto u (𝓝 1) (𝓝 0) := by
    have : Continuous u := by unfold u; fun_prop
    simpa [u] using this.tendsto 1
  have hv : Tendsto v (𝓝 1) (𝓝 1) := by
    have : Continuous v := by unfold v; fun_prop
    have h := this.tendsto 1
    rwa [show v 1 = 1 by norm_num [v]] at h
  have hr : Tendsto (fun k => u k / v k) (𝓝 1) (𝓝 0) := by
    have h := hu.div hv one_ne_zero
    rw [zero_div] at h
    exact h
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hB : Tendsto B (𝓝 1) (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := Real.sqrt 2)).add hr).div
      ((tendsto_const_nhds (x := Real.sqrt 2)).add (hr.pow 3)) (by simp)
    rw [show (Real.sqrt 2 + 0) / (Real.sqrt 2 + 0 ^ 3) = 1 by simp [hs.ne']] at h
    exact h
  have hC : Tendsto C (𝓝 1) (𝓝 (3 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).div (tendsto_id.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)).add
      (hB.div tendsto_id one_ne_zero)
    rw [show (1:ℝ) / (1 + 1) + 1 / 1 = 3 / 2 by norm_num] at h
    exact h
  have hG : Tendsto G (𝓝 1) (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
    have h := (((((tendsto_const_nhds (x := Real.sqrt 2)).add hr).mul tendsto_id).mul hC).mul hC.sqrt).div
      hB one_ne_zero
    rw [show (Real.sqrt 2 + 0) * 1 * (3 / 2) * Real.sqrt (3 / 2) / 1
      = Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2) by simp] at h
    exact h
  refine (hG.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (part1_eq k hk).symm

noncomputable def p (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)
noncomputable def q (t : ℝ) : ℝ := Real.sqrt (2 - t ^ 2)
noncomputable def A (t : ℝ) : ℝ := (Real.sqrt 2 / p t + 1 / q t) / (Real.sqrt 2 / p t ^ 3 + 1 / q t ^ 3)
noncomputable def H (t : ℝ) : ℝ := (Real.sqrt 2 / p t + 1 / q t) * (A t + 1) ^ 2 / A t

lemma part2_eq (k : ℝ) (hk : 1 < k) : value k * radius k ^ 2 = H k⁻¹ := by
  have hk0 : 0 < k := by linarith
  have ht : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
  have ht0 : 0 < k⁻¹ := inv_pos.2 hk0
  have hp0 : 0 < p k⁻¹ := Real.sqrt_pos.2 (by nlinarith)
  have hq0 : 0 < q k⁻¹ := Real.sqrt_pos.2 (by nlinarith)
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hA : 0 < A k⁻¹ := by unfold A; positivity
  have hu : u k = k * p k⁻¹ := by
    rw [u, p, ← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0.le]
    congr 1; field_simp
  have hv : v k = k * q k⁻¹ := by
    rw [v, q, ← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0.le]
    congr 1; field_simp
  have h1 : radius k - k = k * A k⁻¹ := by
    unfold radius A; rw [hu, hv]; field_simp; ring
  have h4 : Real.sqrt (2 / (k ^ 2 - 1)) = Real.sqrt 2 / u k := by
    rw [Real.sqrt_div' _ (by nlinarith)]; rfl
  have h5 : Real.sqrt (1 / (2 * k ^ 2 - 1)) = 1 / v k := by
    rw [Real.sqrt_div' _ (by nlinarith), Real.sqrt_one]; rfl
  have h6 : radius k = k * (A k⁻¹ + 1) := by linear_combination h1
  unfold value H
  rw [h4, h5, h1, h6, hu, hv]
  field_simp

lemma part2 : Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hp : Tendsto p (𝓝 0) (𝓝 1) := by
    have : Continuous p := by unfold p; fun_prop
    simpa [p] using this.tendsto 0
  have hq : Tendsto q (𝓝 0) (𝓝 (Real.sqrt 2)) := by
    have : Continuous q := by unfold q; fun_prop
    simpa [q] using this.tendsto 0
  have hN : Tendsto (fun t => Real.sqrt 2 / p t + 1 / q t) (𝓝 0) (𝓝 (Real.sqrt 2 / 1 + 1 / Real.sqrt 2)) :=
    ((tendsto_const_nhds).div hp one_ne_zero).add (tendsto_const_nhds.div hq hs.ne')
  have hD : Tendsto (fun t => Real.sqrt 2 / p t ^ 3 + 1 / q t ^ 3) (𝓝 0)
      (𝓝 (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3)) :=
    ((tendsto_const_nhds).div (hp.pow 3) (by norm_num)).add (tendsto_const_nhds.div (hq.pow 3) (by positivity))
  have hA : Tendsto A (𝓝 0) (𝓝 ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3))) :=
    hN.div hD (by positivity)
  have hH := (hN.mul ((hA.add (tendsto_const_nhds (x := (1:ℝ)))).pow 2)).div hA (by positivity)
  have hval : (Real.sqrt 2 / 1 + 1 / Real.sqrt 2) *
      ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3) + 1) ^ 2 /
      ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3)) =
      121 / (10 * Real.sqrt 2) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
    have hA0 : (Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3) = 6 / 5 := by
      rw [h3]; field_simp; nlinarith
    rw [hA0]; field_simp; nlinarith
  rw [hval] at hH
  have hH' : Tendsto H (𝓝 0) (𝓝 (121 / (10 * Real.sqrt 2))) := hH
  refine (hH'.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  exact (part2_eq k hk).symm

theorem sol : Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) ∧
    Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) :=
  ⟨part1, part2⟩

end MO62582

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := MO62582.sol
