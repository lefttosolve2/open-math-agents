import OMAStatements.S_arxiv_2004_04538

open OMA.S_arxiv_2004_04538
open Filter Set
open scoped Topology

private def pt (a b : ℝ) : Point 2 := WithLp.toLp 2 ![a,b]

private def config : Fin 4 → Point 2 :=
  ![pt 0 0, pt (-1) 0, pt 0 (-10), pt 1 10]

private def east : Point 2 := pt 1 0

private lemma normSq (a : Point 2) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma cfg0 : config 0 = pt 0 0 := rfl
private lemma cfg1 : config 1 = pt (-1) 0 := rfl
private lemma cfg2 : config 2 = pt 0 (-10) := rfl
private lemma cfg3 : config 3 = pt 1 10 := rfl

private lemma cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  by decide +revert

private lemma config_inj : Function.Injective config := by
  intro i j hij
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    rcases cases4 j with rfl | rfl | rfl | rfl <;> try rfl
  all_goals
    have hx := congrArg (fun z : Point 2 => z 0) hij
    have hy := congrArg (fun z : Point 2 => z 1) hij
    norm_num [cfg0, cfg1, cfg2, cfg3, pt] at hx <;>
      norm_num [cfg0, cfg1, cfg2, cfg3, pt] at hy

private lemma east_sphere : east ∈ Metric.sphere (0 : Point 2) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg east), normSq]
  norm_num [east, pt]

private lemma factor (a b : Point 2) (hab : a ≠ b) :
    ‖east - ray a b‖ ^ 2 = 2 - 2 * (b 0 - a 0) / ‖b-a‖ := by
  have hn : ‖b - a‖ ≠ 0 := by simpa [sub_eq_zero] using hab.symm
  have hs := normSq (b-a)
  simp only [PiLp.sub_apply] at hs
  rw [normSq]
  simp [east, pt, ray, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  nlinarith

private lemma length (a b c d : ℝ) :
    ‖pt c d - pt a b‖ = Real.sqrt ((c-a)^2 + (d-b)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (pt c d - pt a b)), normSq]
  simp [pt, PiLp.sub_apply]

private lemma weight_formula (i j : Fin 4) (h : i ≠ j) :
    ‖east - ray (config i) (config j)‖ ^ 2 =
      2 - 2 * (config j 0 - config i 0) / ‖config j - config i‖ :=
  factor _ _ (fun hij => h (config_inj hij))

private lemma fourProducts :
    weight config east 0 = 16 * (1 - 1 / Real.sqrt 101) ∧
    weight config east 1 = 0 ∧
    weight config east 2 = 8 * (1 + 1 / Real.sqrt 101) * (1 - 1 / Real.sqrt 401) ∧
    weight config east 3 =
      8 * (1 + 1 / Real.sqrt 101) * (1 + 2 * (1 / Real.sqrt 104)) * (1 + 1 / Real.sqrt 401) := by
  have h01 := weight_formula 0 1 (by decide)
  have h02 := weight_formula 0 2 (by decide)
  have h03 := weight_formula 0 3 (by decide)
  have h10 := weight_formula 1 0 (by decide)
  have h20 := weight_formula 2 0 (by decide)
  have h21 := weight_formula 2 1 (by decide)
  have h23 := weight_formula 2 3 (by decide)
  have h30 := weight_formula 3 0 (by decide)
  have h31 := weight_formula 3 1 (by decide)
  have h32 := weight_formula 3 2 (by decide)
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [weight, hu]
  have e0 : ({0, 1, 2, 3} : Finset (Fin 4)).erase 0 = {1,2,3} := by decide
  have e1 : ({0, 1, 2, 3} : Finset (Fin 4)).erase 1 = {0,2,3} := by decide
  have e2 : ({0, 1, 2, 3} : Finset (Fin 4)).erase 2 = {0,1,3} := by decide
  have e3 : ({0, 1, 2, 3} : Finset (Fin 4)).erase 3 = {0,1,2} := by decide
  rw [e0, e1, e2, e3]
  have hp (f : Fin 4 → ℝ) (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∏ i ∈ ({a,b,c} : Finset (Fin 4)), f i = f a * (f b * f c) := by
    simp [hab, hac, hbc]
  repeat rw [hp _ _ _ _ (by decide) (by decide) (by decide)]
  rw [h01,h02,h03,h10,h20,h21,h23,h30,h31,h32]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [cfg0, cfg1, cfg2, cfg3, length] <;>
    norm_num [pt] <;> ring

private lemma dominantWeight :
    0 < weight config east 0 ∧
      ∀ i : Fin 4, i ≠ 0 → weight config east i < weight config east 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := fourProducts
  have hr (a b : ℝ) (ha : 0 < a) (h : a^2 < b) : 1 / Real.sqrt b < 1 / a := by
    apply one_div_lt_one_div_of_lt ha
    exact (Real.lt_sqrt ha.le).2 h
  have s101 := hr 10 101 (by norm_num) (by norm_num)
  have s104 := hr 10 104 (by norm_num) (by norm_num)
  have s401 := hr 20 401 (by norm_num) (by norm_num)
  have p101 : 0 < 1 / Real.sqrt 101 := by positivity
  have p104 : 0 < 1 / Real.sqrt 104 := by positivity
  have p401 : 0 < 1 / Real.sqrt 401 := by positivity
  have low : (14 : ℝ) < weight config east 0 := by rw [h0]; linarith
  refine ⟨by linarith, fun i hi => ?_⟩
  rcases cases4 i with rfl | rfl | rfl | rfl
  · exact (hi rfl).elim
  · rw [h1]; linarith
  · rw [h2]
    have hmul : (1 + 1 / Real.sqrt 101) * (1 - 1 / Real.sqrt 401) ≤ 11/10 := by
      apply (mul_le_mul_of_nonneg_left (show 1 - 1 / Real.sqrt 401 ≤ 1 by linarith)
        (show 0 ≤ 1 + 1 / Real.sqrt 101 by positivity)).trans
      linarith
    nlinarith
  · rw [h3, mul_assoc, mul_assoc]
    have hmul : (1 + 2 * (1 / Real.sqrt 104)) * (1 + 1 / Real.sqrt 401) ≤ (6/5)*(21/20) := by
      apply mul_le_mul <;> linarith
    have hmul₂ : (1 + 1 / Real.sqrt 101) *
        ((1 + 2 * (1 / Real.sqrt 104)) * (1 + 1 / Real.sqrt 401)) ≤ (11/10)*((6/5)*(21/20)) := by
      apply mul_le_mul
      · linarith
      · exact hmul
      · positivity
      · norm_num
    nlinarith

private lemma origin_inside : (0 : Point 2) ∈ interior (convexHull ℝ (range config)) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/10)) ?_)
  intro z hz
  have hnorm : ‖z‖ < 1/10 := by simpa using hz
  have hcoord (i : Fin 2) : |z i| < 1/10 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hnorm
  let a : ℝ := (1 + z 1 / 10 - 2 * z 0) / 3
  let b : ℝ := z 0 + a - z 1 / 10
  let c : ℝ := z 0 + a
  have hx := abs_lt.mp (hcoord 0)
  have hy := abs_lt.mp (hcoord 1)
  let w : Fin 3 → ℝ := ![a,b,c]
  let v : Fin 3 → Point 2 := ![config 1,config 2,config 3]
  apply mem_convexHull_of_exists_fintype w v
  · intro i
    fin_cases i <;> simp [w,a,b,c] <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · rw [Fin.sum_univ_three]
    simp [w,a,b,c]
    ring
  · intro i
    fin_cases i
    · exact mem_range_self 1
    · exact mem_range_self 2
    · exact mem_range_self 3
  · ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, w, v, config, pt, a, b, c, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring

private lemma approximate_zero : Tendsto (fun m => approximation config m east) atTop (𝓝 0) := by
  let W := weight config east
  have hpos : 0 < W 0 := dominantWeight.1
  let r (i : Fin 4) := W i / W 0
  have rn (i : Fin 4) : 0 ≤ r i := by
    apply div_nonneg _ hpos.le
    exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have r0 : r 0 = 1 := div_self hpos.ne'
  have hlim (i : Fin 4) (hi : i ≠ 0) :
      Tendsto (fun m : ℕ => r i ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rn i)
      ((div_lt_one hpos).2 (dominantWeight.2 i hi))
  have hsum : Tendsto (fun m : ℕ => ∑ i : Fin 4, r i ^ m) atTop (𝓝 1) := by
    simp only [Fin.sum_univ_succ, r0, one_pow]
    simpa [add_assoc] using (((hlim 1 (by decide)).add (hlim 2 (by decide))).add (hlim 3 (by decide))).const_add 1
  have hvec : Tendsto (fun m : ℕ => ∑ i : Fin 4, r i ^ m • config i) atTop (𝓝 0) := by
    have hc : config 0 = 0 := by ext i; fin_cases i <;> norm_num [config, pt]
    simp only [Fin.sum_univ_succ, r0, one_pow, hc, one_smul, zero_add]
    simpa [add_assoc] using (((hlim 1 (by decide)).smul_const (config 1)).add
      ((hlim 2 (by decide)).smul_const (config 2))).add ((hlim 3 (by decide)).smul_const (config 3))
  have heq (m : ℕ) : approximation config m east =
      (∑ i : Fin 4, r i ^ m)⁻¹ • ∑ i : Fin 4, r i ^ m • config i := by
    have hn : (W 0)^m ≠ 0 := pow_ne_zero _ hpos.ne'
    have hs : (∑ i : Fin 4, r i ^ m) = (W 0 ^ m)⁻¹ * ∑ i : Fin 4, W i ^ m := by
      simp [r, Finset.mul_sum, div_eq_mul_inv, mul_pow, mul_comm]
    have hv : (∑ i : Fin 4, r i ^ m • config i) =
        (W 0 ^ m)⁻¹ • ∑ i : Fin 4, W i ^ m • config i := by
      simp [r, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_pow, mul_comm]
    rw [approximation, hs, hv, mul_inv_rev, inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  simp only [heq]
  simpa using (hsum.inv₀ one_ne_zero).smul hvec

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := by
  intro H
  let boundary := frontier (convexHull ℝ (range config))
  have hnull := H 4 2 (by norm_num) (by norm_num) config config_inj
  have hpos : 0 < Metric.infEDist (0 : Point 2) boundary := by
    apply Metric.infEDist_pos_iff_notMem_closure.mpr
    rw [isClosed_frontier.closure_eq]
    exact fun hb => hb.2 origin_inside
  have ht : Tendsto (fun m => Metric.infEDist (approximation config m east) boundary) atTop
      (𝓝 (Metric.infEDist 0 boundary)) :=
    (Metric.continuous_infEDist (s := boundary)).continuousAt.tendsto.comp approximate_zero
  have hle : Metric.infEDist 0 boundary ≤ 0 :=
    le_of_tendsto_of_tendsto ht hnull (Eventually.of_forall fun m =>
      Metric.infEDist_le_hausdorffEDist_of_mem ⟨east,east_sphere,rfl⟩)
  exact (not_lt_of_ge hle) hpos
