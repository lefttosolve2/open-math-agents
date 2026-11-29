import OMAStatements.S_mo_317546

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317546.main) := by
  intro hmain
  let T : Set (ℝ × ℝ) :=
    convexHull ℝ {OMA.S_mo_317546.toR (0, 0), OMA.S_mo_317546.toR (3, 2), OMA.S_mo_317546.toR (1, 3)}
  have hncol : ¬ Collinear ℝ
      ({OMA.S_mo_317546.toR (0, 0), OMA.S_mo_317546.toR (3, 2), OMA.S_mo_317546.toR (1, 3)} :
        Set (ℝ × ℝ)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    rintro ⟨⟨p0x, p0y⟩, ⟨vx, vy⟩, hv⟩
    obtain ⟨r0, h0⟩ := hv (OMA.S_mo_317546.toR (0, 0)) (by simp)
    obtain ⟨r1, h1⟩ := hv (OMA.S_mo_317546.toR (3, 2)) (by simp)
    obtain ⟨r2, h2⟩ := hv (OMA.S_mo_317546.toR (1, 3)) (by simp)
    simp only [OMA.S_mo_317546.toR, vadd_eq_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq, Int.cast_zero, Int.cast_ofNat, Int.cast_one] at h0 h1 h2
    have e1 : (r1 - r0) * vx = 3 := by rw [sub_mul]; linarith [h0.1, h1.1]
    have e2 : (r1 - r0) * vy = 2 := by rw [sub_mul]; linarith [h0.2, h1.2]
    have e3 : (r2 - r0) * vx = 1 := by rw [sub_mul]; linarith [h0.1, h2.1]
    have e4 : (r2 - r0) * vy = 3 := by rw [sub_mul]; linarith [h0.2, h2.2]
    have hdet : (r1 - r0) * vx * ((r2 - r0) * vy) = (r1 - r0) * vy * ((r2 - r0) * vx) := by ring
    rw [e1, e2, e3, e4] at hdet
    norm_num at hdet
  let U : Set (ℝ × ℝ) := {w | 2 * w.1 < 3 * w.2 ∧ w.2 < 3 * w.1 ∧ w.1 + 2 * w.2 < 7}
  have hUopen : IsOpen U :=
    (isOpen_lt (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd)).inter
      ((isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).inter
        (isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const))
  have hUT : U ⊆ T := by
    intro ⟨x, y⟩ ⟨h1, h2, h3⟩
    let t1 : ℝ := (3 * x - y) / 7
    let t2 : ℝ := (3 * y - 2 * x) / 7
    let t0 : ℝ := (7 - x - 2 * y) / 7
    let s : ℝ := t1 + t2
    have hs : 0 < s := by dsimp only [s, t1, t2]; linarith
    have ha0 : OMA.S_mo_317546.toR (0, 0) ∈ T := subset_convexHull ℝ _ (by simp)
    have hb0 : OMA.S_mo_317546.toR (3, 2) ∈ T := subset_convexHull ℝ _ (by simp)
    have hc0 : OMA.S_mo_317546.toR (1, 3) ∈ T := subset_convexHull ℝ _ (by simp)
    have hq : (t1 / s) • OMA.S_mo_317546.toR (3, 2) + (t2 / s) • OMA.S_mo_317546.toR (1, 3) ∈ T :=
      convex_convexHull ℝ _ hb0 hc0 (div_nonneg (by dsimp only [t1]; linarith) hs.le)
        (div_nonneg (by dsimp only [t2]; linarith) hs.le) (by rw [← add_div, div_self hs.ne'])
    have hw : t0 • OMA.S_mo_317546.toR (0, 0) +
        s • ((t1 / s) • OMA.S_mo_317546.toR (3, 2) + (t2 / s) • OMA.S_mo_317546.toR (1, 3)) ∈ T :=
      convex_convexHull ℝ _ ha0 hq (by dsimp only [t0]; linarith) hs.le
        (by dsimp only [s, t0, t1, t2]; ring)
    have heq : t0 • OMA.S_mo_317546.toR (0, 0) +
        s • ((t1 / s) • OMA.S_mo_317546.toR (3, 2) + (t2 / s) • OMA.S_mo_317546.toR (1, 3)) = (x, y) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
      ext
      · simp [OMA.S_mo_317546.toR, t1, t2]; ring
      · simp [OMA.S_mo_317546.toR, t1, t2]; ring
    rwa [heq] at hw
  have h11 : OMA.S_mo_317546.toR (1, 1) ∈ interior T :=
    interior_maximal hUT hUopen ⟨by norm_num [OMA.S_mo_317546.toR],
      by norm_num [OMA.S_mo_317546.toR], by norm_num [OMA.S_mo_317546.toR]⟩
  let K : Set (ℝ × ℝ) := {w | 2 * w.1 ≤ 3 * w.2 ∧ w.2 ≤ 3 * w.1 ∧ w.1 + 2 * w.2 ≤ 7}
  have hTK : T ⊆ K := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
    · rintro _ (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num [OMA.S_mo_317546.toR]
    · exact ⟨by change 2 * (a * x.1 + b * y.1) ≤ 3 * (a * x.2 + b * y.2); nlinarith [hx.1, hy.1],
        by change a * x.2 + b * y.2 ≤ 3 * (a * x.1 + b * y.1); nlinarith [hx.2.1, hy.2.1],
        by change a * x.1 + b * y.1 + 2 * (a * x.2 + b * y.2) ≤ 7; nlinarith [hx.2.2, hy.2.2]⟩
  obtain ⟨p, hp_int, hp_seg⟩ := hmain (0, 0) (3, 2) (1, 3) hncol ⟨(1, 1), h11⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  have hpt1 : ((p.1 : ℝ) + ε / 2, (p.2 : ℝ)) ∈ K := hTK (hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [OMA.S_mo_317546.toR]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    · simp [OMA.S_mo_317546.toR, hε]))
  have hpt2 : ((p.1 : ℝ), (p.2 : ℝ) + ε / 2) ∈ K := hTK (hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_317546.toR, hε]
    · dsimp only [OMA.S_mo_317546.toR]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith))
  have hi1 : 2 * p.1 < 3 * p.2 := by
    exact_mod_cast (show ((2 * p.1 : ℤ) : ℝ) < ((3 * p.2 : ℤ) : ℝ) by push_cast; linarith [hpt1.1])
  have hi2 : p.2 < 3 * p.1 := by
    exact_mod_cast (show ((p.2 : ℤ) : ℝ) < ((3 * p.1 : ℤ) : ℝ) by push_cast; linarith [hpt2.2.1])
  have hi3 : p.1 + 2 * p.2 < 7 := by
    exact_mod_cast (show ((p.1 + 2 * p.2 : ℤ) : ℝ) < ((7 : ℤ) : ℝ) by push_cast; linarith [hpt1.2.2])
  have hcases : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 2) := by
    rcases p with ⟨x, y⟩
    have : (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases hcases with rfl | rfl | rfl
  · have h := hp_seg (1, 3) (by simp) (1, 2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [OMA.S_mo_317546.toR, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> norm_num⟩
    exact absurd h (by decide)
  · have h := hp_seg (3, 2) (by simp) (2, 2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [OMA.S_mo_317546.toR, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> norm_num⟩
    exact absurd h (by decide)
  · have h := hp_seg (0, 0) (by simp) (1, 1) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [OMA.S_mo_317546.toR, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> norm_num⟩
    exact absurd h (by decide)
