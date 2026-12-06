import OMAStatements.S_mo_368145

open Set Metric
open scoped ContDiff

namespace Mo368145Proof

abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
@[simp] private lemma mkE2_one (x y : ℝ) : mkE2 x y 1 = y := rfl

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_e2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_e2 (u v : E2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_e2]
  rfl

private def quad (v : E2) : ℝ := v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2

private noncomputable def p0 : E2 := mkE2 (1 / 2) (1 / 8)
private noncomputable def p1 : E2 := mkE2 (-1 / 8) (3 / 8)
private noncomputable def p2 : E2 := mkE2 (-3 / 8) (-1 / 2)

private def Uset : Set E2 := {v : E2 | quad v < 1} \ ({p0, p1, p2} : Set E2)

private noncomputable def fLin : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mkE2 (-v 1) (v 0 - v 1)
      map_add' := fun u v => by apply e2_ext <;> (simp; ring)
      map_smul' := fun c v => by apply e2_ext <;> simp; ring }

private noncomputable def gLin : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mkE2 (-v 0 + v 1) (-v 0)
      map_add' := fun u v => by apply e2_ext <;> (simp; ring)
      map_smul' := fun c v => by apply e2_ext <;> simp; ring }

@[simp] private lemma fLin_zero (v : E2) : fLin v 0 = -v 1 := rfl
@[simp] private lemma fLin_one (v : E2) : fLin v 1 = v 0 - v 1 := rfl
@[simp] private lemma gLin_zero (v : E2) : gLin v 0 = -v 0 + v 1 := rfl
@[simp] private lemma gLin_one (v : E2) : gLin v 1 = -v 0 := rfl

private lemma gLin_fLin (v : E2) : gLin (fLin v) = v := by
  apply e2_ext <;> simp

private lemma fLin_gLin (v : E2) : fLin (gLin v) = v := by
  apply e2_ext <;> simp

private lemma quad_fLin (v : E2) : quad (fLin v) = quad v := by
  dsimp only [quad]; simp; ring

private lemma quad_gLin (v : E2) : quad (gLin v) = quad v := by
  dsimp only [quad]; simp; ring

private lemma fLin_p0 : fLin p0 = p1 := by apply e2_ext <;> simp [p0, p1] <;> norm_num
private lemma fLin_p1 : fLin p1 = p2 := by apply e2_ext <;> simp [p1, p2] <;> norm_num
private lemma fLin_p2 : fLin p2 = p0 := by apply e2_ext <;> simp [p2, p0] <;> norm_num

private lemma gLin_p0 : gLin p0 = p2 := by rw [← fLin_p2, gLin_fLin]
private lemma gLin_p1 : gLin p1 = p0 := by rw [← fLin_p0, gLin_fLin]
private lemma gLin_p2 : gLin p2 = p1 := by rw [← fLin_p1, gLin_fLin]

private lemma fLin_mapsTo : MapsTo fLin Uset Uset := by
  intro v ⟨hvq, hvne⟩
  refine ⟨show quad (fLin v) < 1 by rw [quad_fLin]; exact hvq, ?_⟩
  intro hmem
  apply hvne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h
  · right; right; rw [← gLin_fLin v, h, gLin_p0]
  · left; rw [← gLin_fLin v, h, gLin_p1]
  · right; left; rw [← gLin_fLin v, h, gLin_p2]

private lemma gLin_mapsTo : MapsTo gLin Uset Uset := by
  intro v ⟨hvq, hvne⟩
  refine ⟨show quad (gLin v) < 1 by rw [quad_gLin]; exact hvq, ?_⟩
  intro hmem
  apply hvne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h
  · right; left; rw [← fLin_gLin v, h, fLin_p0]
  · right; right; rw [← fLin_gLin v, h, fLin_p1]
  · left; rw [← fLin_gLin v, h, fLin_p2]

private lemma quad_continuous : Continuous quad := by
  unfold quad
  have h0 : Continuous (fun v : E2 => v 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun v : E2 => v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  fun_prop

private lemma uset_isOpen : IsOpen Uset := by
  have h1 : IsOpen {v : E2 | quad v < 1} := isOpen_lt quad_continuous continuous_const
  have h2 : IsClosed ({p0, p1, p2} : Set E2) :=
    (Set.Finite.insert p0 (Set.Finite.insert p1 (Set.finite_singleton p2))).isClosed
  exact h1.sdiff h2

private lemma uset_isBounded : Bornology.IsBounded Uset := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]
  refine ⟨2, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hq : quad v < 1 := hv.1
  have hsq : ‖v‖ ^ 2 ≤ 4 := by
    rw [norm_sq_e2]
    dsimp only [quad] at hq
    nlinarith [sq_nonneg (v 0 - v 1)]
  nlinarith [norm_nonneg v]

private lemma quad_convex_comb {u v : E2} (hu : quad u < 1) (hv : quad v < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    quad ((1 - t) • u + t • v) < 1 := by
  dsimp only [quad] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff : ((1 - t) * u 0 + t * v 0) ^ 2 -
      ((1 - t) * u 0 + t * v 0) * ((1 - t) * u 1 + t * v 1) +
      ((1 - t) * u 1 + t * v 1) ^ 2 =
      (1 - t) * (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) +
      t * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) -
      t * (1 - t) * ((u 0 - v 0) ^ 2 - (u 0 - v 0) * (u 1 - v 1) + (u 1 - v 1) ^ 2) := by
    ring
  rw [hdiff]
  have hpos : 0 ≤ (u 0 - v 0) ^ 2 - (u 0 - v 0) * (u 1 - v 1) + (u 1 - v 1) ^ 2 := by
    nlinarith [sq_nonneg ((u 0 - v 0) - (u 1 - v 1) / 2)]
  have hprod : 0 ≤ t * (1 - t) *
      ((u 0 - v 0) ^ 2 - (u 0 - v 0) * (u 1 - v 1) + (u 1 - v 1) ^ 2) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) hpos
  have hconv : (1 - t) * (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) +
      t * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) < 1 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · linarith
      · nlinarith
  linarith

private lemma joined_segment {u v : E2} (hu : u ∈ Uset) (hv : v ∈ Uset)
    (hmiss : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) • u + t • v ∉ ({p0, p1, p2} : Set E2)) :
    JoinedIn Uset u v := by
  refine ⟨{
    toFun := fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp
  }, fun t => ⟨quad_convex_comb hu.1 hv.1 t.2.1 t.2.2, hmiss t t.2.1 t.2.2⟩⟩

private lemma zero_mem_uset : (0 : E2) ∈ Uset := by
  refine ⟨by simp [quad], ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congr_arg (fun v : E2 => v 0) h; simp [p0] at this
  · have := congr_arg (fun v : E2 => v 0) h; simp [p1] at this; norm_num at this
  · have := congr_arg (fun v : E2 => v 0) h; simp [p2] at this; norm_num at this

private lemma uset_isConnected : IsConnected Uset := by
  have hpc : IsPathConnected Uset := by
    refine ⟨0, zero_mem_uset, fun v hv => ?_⟩
    by_cases hhit : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (1 - t) • (0 : E2) + t • v ∈ ({p0, p1, p2} : Set E2)
    · obtain ⟨t, ht0, ht1, hmem⟩ := hhit
      simp only [smul_zero, zero_add, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have ht_pos : 0 < t := by
        rcases lt_or_eq_of_le ht0 with h | h
        · exact h
        · subst h; simp only [zero_smul] at hmem
          exfalso; exact zero_mem_uset.2 (by simpa using hmem)
      have ht_lt : t < 1 := by
        rcases lt_or_eq_of_le ht1 with h | h
        · exact h
        · subst h; simp only [one_smul] at hmem
          exfalso; exact hv.2 (by simpa using hmem)
      rcases hmem with h0 | h1 | h2
      · -- v = (1/t) • p0, go via w = (1/4, 0)
        have hv0 : v 0 = (1 / 2) / t := by
          have := congr_arg (fun x : E2 => x 0) h0
          simp only [PiLp.smul_apply, smul_eq_mul, p0, mkE2_zero] at this
          field_simp [ht_pos.ne']; linarith
        have hv1 : v 1 = (1 / 8) / t := by
          have := congr_arg (fun x : E2 => x 1) h0
          simp only [PiLp.smul_apply, smul_eq_mul, p0, mkE2_one] at this
          field_simp [ht_pos.ne']; linarith
        let w : E2 := mkE2 (1 / 4) 0
        have hw : w ∈ Uset := by
          refine ⟨by dsimp only [quad, w]; simp; norm_num, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p2] at this; norm_num at this
        have hj1 : JoinedIn Uset 0 w := joined_segment zero_mem_uset hw fun s _ _ hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 1) h; simp [w, p2] at this; norm_num at this
        have hj2 : JoinedIn Uset w v := joined_segment hw hv fun s hs0 hs1 hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          have hv0_pos : 0 < v 0 := by rw [hv0]; positivity
          rcases hm with h | h | h
          · have c0 := congr_arg (fun x : E2 => x 0) h
            have c1 := congr_arg (fun x : E2 => x 1) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p0, mkE2_zero, mkE2_one] at c0 c1
            rw [hv0] at c0; rw [hv1] at c1
            have hst : s = t := by
              have : s * (1 / 8 / t) = 1 / 8 := by linarith
              field_simp [ht_pos.ne'] at this; linarith
            subst hst
            have : (1 - s) * (1 / 4) + s * (1 / 2 / s) = 1 / 2 := c0
            have hcancel : s * (1 / 2 / s) = 1 / 2 := mul_div_cancel₀ _ ht_pos.ne'
            linarith
          · have c0 := congr_arg (fun x : E2 => x 0) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p1, mkE2_zero] at c0
            nlinarith
          · have c0 := congr_arg (fun x : E2 => x 0) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p2, mkE2_zero] at c0
            nlinarith
        exact hj1.trans hj2
      · -- v = (1/t) • p1, go via w = (0, 1/4)
        have hv0 : v 0 = (-1 / 8) / t := by
          have := congr_arg (fun x : E2 => x 0) h1
          simp only [PiLp.smul_apply, smul_eq_mul, p1, mkE2_zero] at this
          field_simp [ht_pos.ne']; linarith
        have hv1 : v 1 = (3 / 8) / t := by
          have := congr_arg (fun x : E2 => x 1) h1
          simp only [PiLp.smul_apply, smul_eq_mul, p1, mkE2_one] at this
          field_simp [ht_pos.ne']; linarith
        let w : E2 := mkE2 0 (1 / 4)
        have hw : w ∈ Uset := by
          refine ⟨by dsimp only [quad, w]; simp; norm_num, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p2] at this; norm_num at this
        have hj1 : JoinedIn Uset 0 w := joined_segment zero_mem_uset hw fun s _ _ hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p2] at this; norm_num at this
        have hj2 : JoinedIn Uset w v := joined_segment hw hv fun s hs0 hs1 hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          have hv0_neg : v 0 < 0 := by rw [hv0]; exact div_neg_of_neg_of_pos (by norm_num) ht_pos
          have hv1_pos : 0 < v 1 := by rw [hv1]; positivity
          rcases hm with h | h | h
          · have c0 := congr_arg (fun x : E2 => x 0) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p0, mkE2_zero] at c0
            nlinarith
          · have c0 := congr_arg (fun x : E2 => x 0) h
            have c1 := congr_arg (fun x : E2 => x 1) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p1, mkE2_zero, mkE2_one] at c0 c1
            rw [hv0] at c0; rw [hv1] at c1
            have hst : s = t := by
              have : s * (-1 / 8 / t) = -1 / 8 := by linarith
              field_simp [ht_pos.ne'] at this; linarith
            subst hst
            have hcancel : s * (3 / 8 / s) = 3 / 8 := mul_div_cancel₀ _ ht_pos.ne'
            linarith
          · have c1 := congr_arg (fun x : E2 => x 1) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p2, mkE2_one] at c1
            nlinarith
        exact hj1.trans hj2
      · -- v = (1/t) • p2, go via w = (0, -1/4)
        have hv0 : v 0 = (-3 / 8) / t := by
          have := congr_arg (fun x : E2 => x 0) h2
          simp only [PiLp.smul_apply, smul_eq_mul, p2, mkE2_zero] at this
          field_simp [ht_pos.ne']; linarith
        have hv1 : v 1 = (-1 / 2) / t := by
          have := congr_arg (fun x : E2 => x 1) h2
          simp only [PiLp.smul_apply, smul_eq_mul, p2, mkE2_one] at this
          field_simp [ht_pos.ne']; linarith
        let w : E2 := mkE2 0 (-1 / 4)
        have hw : w ∈ Uset := by
          refine ⟨by dsimp only [quad, w]; simp; norm_num, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p2] at this; norm_num at this
        have hj1 : JoinedIn Uset 0 w := joined_segment zero_mem_uset hw fun s _ _ hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p0] at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p1] at this; norm_num at this
          · have := congr_arg (fun x : E2 => x 0) h; simp [w, p2] at this; norm_num at this
        have hj2 : JoinedIn Uset w v := joined_segment hw hv fun s hs0 hs1 hm => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          have hv0_neg : v 0 < 0 := by rw [hv0]; exact div_neg_of_neg_of_pos (by norm_num) ht_pos
          have hv1_neg : v 1 < 0 := by rw [hv1]; exact div_neg_of_neg_of_pos (by norm_num) ht_pos
          rcases hm with h | h | h
          · have c0 := congr_arg (fun x : E2 => x 0) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p0, mkE2_zero] at c0
            nlinarith
          · have c1 := congr_arg (fun x : E2 => x 1) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p1, mkE2_one] at c1
            nlinarith
          · have c0 := congr_arg (fun x : E2 => x 0) h
            have c1 := congr_arg (fun x : E2 => x 1) h
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p2, mkE2_zero, mkE2_one] at c0 c1
            rw [hv0] at c0; rw [hv1] at c1
            have hst : s = t := by
              have : s * (-3 / 8 / t) = -3 / 8 := by linarith
              field_simp [ht_pos.ne'] at this; linarith
            subst hst
            have hcancel : s * (-1 / 2 / s) = -1 / 2 := mul_div_cancel₀ _ ht_pos.ne'
            linarith
        exact hj1.trans hj2
    · exact joined_segment zero_mem_uset hv (fun t ht0 ht1 hm => hhit ⟨t, ht0, ht1, hm⟩)
  exact hpc.isConnected

private lemma diag_points_unique (a b : E2) (ha : quad a ≤ 1) (hb : quad b ≤ 1)
    (hab : dist a b ^ 2 = 8) :
    a 0 = a 1 ∧ a 0 ^ 2 = 1 ∧ b 0 = -a 0 ∧ b 1 = -a 1 := by
  rw [dist_sq_e2] at hab
  dsimp only [quad] at ha hb
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (b 0 - b 1),
      sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1)]

private lemma ortho_cases {x0 y0 x1 y1 s : ℝ}
    (hs : s ^ 2 = 1) (hn0 : x0 ^ 2 + y0 ^ 2 = 1) (hn1 : x1 ^ 2 + y1 ^ 2 = 1)
    (hsum0 : x0 + x1 = s) (hsum1 : y0 + y1 = s) :
    (x0 = 1 ∧ y0 = 0 ∧ x1 = 0 ∧ y1 = 1) ∨
    (x0 = 0 ∧ y0 = 1 ∧ x1 = 1 ∧ y1 = 0) ∨
    (x0 = -1 ∧ y0 = 0 ∧ x1 = 0 ∧ y1 = -1) ∨
    (x0 = 0 ∧ y0 = -1 ∧ x1 = -1 ∧ y1 = 0) := by
  have hxy : x0 + y0 = s := by
    have h1 : (s - x0) ^ 2 + (s - y0) ^ 2 = 1 := by
      have hx1 : x1 = s - x0 := by linarith
      have hy1 : y1 = s - y0 := by linarith
      rw [hx1, hy1] at hn1; exact hn1
    have h2 : 2 * s * (x0 + y0) = 2 * s ^ 2 := by nlinarith
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
  have hprod : x0 * y0 = 0 := by
    have hsq : (x0 + y0) ^ 2 = s ^ 2 := by rw [hxy]
    linarith [hn0, hs, hsq]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rcases mul_eq_zero.mp hprod with rfl | rfl
    · right; left; exact ⟨rfl, by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, rfl, by linarith, by linarith⟩
  · rcases mul_eq_zero.mp hprod with rfl | rfl
    · right; right; right; exact ⟨rfl, by linarith, by linarith, by linarith⟩
    · right; right; left; exact ⟨by linarith, rfl, by linarith, by linarith⟩

private lemma isometry_eq_id (φ : AffineIsometry ℝ E2 E2) (hφ : MapsTo φ Uset Uset) :
    ∀ x : E2, φ x = x := by
  have hcl_sub : closure Uset ⊆ {v : E2 | quad v ≤ 1} :=
    closure_minimal (fun v hv => show quad v ≤ 1 from le_of_lt hv.1)
      (isClosed_le quad_continuous continuous_const)
  have hφ_cl : MapsTo φ (closure Uset) (closure Uset) :=
    hφ.closure φ.continuous
  have hmem_diag : ∀ s : ℝ, s = 1 ∨ s = -1 → mkE2 s s ∈ closure Uset := by
    intro s hs
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := max 0 (1 - ε / 4)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨mkE2 (r * s) (r * s), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · dsimp only [quad]; simp
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        nlinarith [sq_nonneg r]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have c0 := congr_arg (fun x : E2 => x 0) h
          have c1 := congr_arg (fun x : E2 => x 1) h
          simp [p0] at c0 c1; linarith
        · have c0 := congr_arg (fun x : E2 => x 0) h
          have c1 := congr_arg (fun x : E2 => x 1) h
          simp [p1] at c0 c1; linarith
        · have c0 := congr_arg (fun x : E2 => x 0) h
          have c1 := congr_arg (fun x : E2 => x 1) h
          simp [p2] at c0 c1; linarith
    · have hd2 : dist (mkE2 s s) (mkE2 (r * s) (r * s)) ^ 2 = 2 * (1 - r) ^ 2 := by
        rw [dist_sq_e2]; simp
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        calc (s - r * s) ^ 2 + (s - r * s) ^ 2 = 2 * (1 - r) ^ 2 * s ^ 2 := by ring
          _ = 2 * (1 - r) ^ 2 := by rw [hs2, mul_one]
      have h1r : 1 - r ≤ ε / 4 := by
        have : 1 - ε / 4 ≤ r := le_max_right _ _
        linarith
      have h1r_nn : 0 ≤ 1 - r := by linarith
      have hd_lt : dist (mkE2 s s) (mkE2 (r * s) (r * s)) ^ 2 < ε ^ 2 := by
        rw [hd2]; nlinarith
      nlinarith [dist_nonneg (x := mkE2 s s) (y := mkE2 (r * s) (r * s))]
  let a : E2 := φ (mkE2 1 1)
  let b : E2 := φ (mkE2 (-1) (-1))
  have ha : quad a ≤ 1 := hcl_sub (hφ_cl (hmem_diag 1 (Or.inl rfl)))
  have hb : quad b ≤ 1 := hcl_sub (hφ_cl (hmem_diag (-1) (Or.inr rfl)))
  have hab_dist : dist a b ^ 2 = 8 := by
    dsimp only [a, b]
    rw [φ.isometry.dist_eq, dist_sq_e2]
    simp; norm_num
  obtain ⟨ha_eq, ha_sq, hb0, hb1⟩ := diag_points_unique a b ha hb hab_dist
  have hφ0 : φ 0 = 0 := by
    have h1 : a = φ.linearIsometry (mkE2 1 1) + φ 0 := by
      have h := φ.map_vadd (0 : E2) (mkE2 1 1)
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    have h2 : b = φ.linearIsometry (mkE2 (-1) (-1)) + φ 0 := by
      have h := φ.map_vadd (0 : E2) (mkE2 (-1) (-1))
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    have h3 : mkE2 (-1) (-1) = -mkE2 1 1 := by apply e2_ext <;> simp
    rw [h3, map_neg] at h2
    apply e2_ext
    · have c1 := congr_arg (fun v : E2 => v 0) h1
      have c2 := congr_arg (fun v : E2 => v 0) h2
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at c1 c2 ⊢
      linarith
    · have c1 := congr_arg (fun v : E2 => v 1) h1
      have c2 := congr_arg (fun v : E2 => v 1) h2
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at c1 c2 ⊢
      linarith
  have hφ_eq_lin : ∀ x : E2, φ x = φ.linearIsometry x := fun x => by
    have h := φ.map_vadd (0 : E2) x
    rw [vadd_eq_add, add_zero, vadd_eq_add, hφ0, add_zero] at h
    exact h
  let L := φ.linearIsometry
  have hL_11 : L (mkE2 1 1) = a := by rw [← hφ_eq_lin]
  let e0 : E2 := mkE2 1 0
  let e1 : E2 := mkE2 0 1
  have he0_norm : (L e0 0) ^ 2 + (L e0 1) ^ 2 = 1 := by
    have := L.norm_map e0
    have hsq : ‖L e0‖ ^ 2 = ‖e0‖ ^ 2 := by rw [this]
    rw [norm_sq_e2, norm_sq_e2] at hsq
    simpa [e0] using hsq
  have he1_norm : (L e1 0) ^ 2 + (L e1 1) ^ 2 = 1 := by
    have := L.norm_map e1
    have hsq : ‖L e1‖ ^ 2 = ‖e1‖ ^ 2 := by rw [this]
    rw [norm_sq_e2, norm_sq_e2] at hsq
    simpa [e1] using hsq
  have hL_sum : L e0 + L e1 = a := by
    rw [← map_add, ← hL_11]; congr 1; apply e2_ext <;> simp [e0, e1]
  have hsum0 : L e0 0 + L e1 0 = a 0 := congr_arg (fun v : E2 => v 0) hL_sum
  have hsum1 : L e0 1 + L e1 1 = a 1 := congr_arg (fun v : E2 => v 1) hL_sum
  have hL_apply : ∀ x : E2, L x = x 0 • L e0 + x 1 • L e1 := fun x => by
    have hx : x = x 0 • e0 + x 1 • e1 := by apply e2_ext <;> simp [e0, e1]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  have hcase := ortho_cases ha_sq he0_norm he1_norm hsum0 (by rw [ha_eq]; exact hsum1)
  rcases hcase with ⟨hx0, hy0, hx1, hy1⟩ | ⟨hx0, hy0, hx1, hy1⟩ |
    ⟨hx0, hy0, hx1, hy1⟩ | ⟨hx0, hy0, hx1, hy1⟩
  · intro x; rw [hφ_eq_lin, hL_apply]
    apply e2_ext <;> simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0, hx1, hy1]
  · -- L = J: q = (1/8, 1/2) ∈ Uset, but φ q = p0 ∉ Uset
    let q : E2 := mkE2 (1 / 8) (1 / 2)
    have hq : q ∈ Uset := by
      refine ⟨by dsimp only [quad, q]; simp; norm_num, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p0] at this
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p1] at this; norm_num at this
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p2] at this; norm_num at this
    have hφq : φ q = p0 := by
      rw [hφ_eq_lin, hL_apply]; apply e2_ext <;>
        simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0, hx1, hy1, q, p0]
    exfalso; exact (hφ hq).2 (by rw [hφq]; exact Or.inl rfl)
  · -- L = -I: q = (-1/2, -1/8) ∈ Uset, but φ q = p0 ∉ Uset
    let q : E2 := mkE2 (-1 / 2) (-1 / 8)
    have hq : q ∈ Uset := by
      refine ⟨by dsimp only [quad, q]; simp; norm_num, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p0] at this; norm_num at this
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p1] at this; norm_num at this
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p2] at this; norm_num at this
    have hφq : φ q = p0 := by
      rw [hφ_eq_lin, hL_apply]; apply e2_ext <;>
        (simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0, hx1, hy1, q, p0]; norm_num)
    exfalso; exact (hφ hq).2 (by rw [hφq]; exact Or.inl rfl)
  · -- L = -J: q = (-1/8, -1/2) ∈ Uset, but φ q = p0 ∉ Uset
    let q : E2 := mkE2 (-1 / 8) (-1 / 2)
    have hq : q ∈ Uset := by
      refine ⟨by dsimp only [quad, q]; simp; norm_num, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p0] at this; norm_num at this
      · have := congr_arg (fun x : E2 => x 1) h; simp [q, p1] at this; norm_num at this
      · have := congr_arg (fun x : E2 => x 0) h; simp [q, p2] at this
    have hφq : φ q = p0 := by
      rw [hφ_eq_lin, hL_apply]; apply e2_ext <;>
        (simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0, hx1, hy1, q, p0]; norm_num)
    exfalso; exact (hφ hq).2 (by rw [hφq]; exact Or.inl rfl)

end Mo368145Proof

open Mo368145Proof in
theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro hall
  let σ₁ : ℝ := (Real.sqrt 5 - 1) / 2
  let σ₂ : ℝ := (Real.sqrt 5 + 1) / 2
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hσ₁_pos : 0 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ_lt : σ₁ < σ₂ := by dsimp only [σ₁, σ₂]; linarith
  have hσ_prod : σ₁ * σ₂ = 1 := by
    dsimp only [σ₁, σ₂]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hσ_sq_sum : σ₁ ^ 2 + σ₂ ^ 2 = 3 := by
    dsimp only [σ₁, σ₂]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hσ_sq_prod : σ₁ ^ 2 * σ₂ ^ 2 = 1 := by nlinarith [hσ_prod]
  have hchar : ∀ x ∈ Uset,
      let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
        fderiv ℝ fLin x (EuclideanSpace.single j (1 : ℝ)) i
      (A.transpose * A).charpoly =
        (Polynomial.X - Polynomial.C (σ₁ ^ 2)) *
        (Polynomial.X - Polynomial.C (σ₂ ^ 2)) := by
    intro x _
    dsimp only
    have hfderiv : fderiv ℝ fLin x = fLin := fLin.fderiv
    have hM : (fun i j : Fin 2 => fderiv ℝ fLin x (EuclideanSpace.single j (1 : ℝ)) i) =
        !![(0 : ℝ), -1; 1, -1] := by
      rw [hfderiv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hM]
    have hG : (!![(0 : ℝ), -1; 1, -1].transpose * !![(0 : ℝ), -1; 1, -1]) =
        !![(1 : ℝ), -1; -1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)
    rw [hG, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have htr : (1 : ℝ) + 2 = σ₁ ^ 2 + σ₂ ^ 2 := by linarith [hσ_sq_sum]
    have hdet : (1 : ℝ) * 2 - (-1) * (-1) = σ₁ ^ 2 * σ₂ ^ 2 := by linarith [hσ_sq_prod]
    rw [htr, hdet, map_add, map_mul]
    ring
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hconj⟩ := hall Uset σ₁ σ₂ fLin gLin
    uset_isOpen uset_isConnected uset_isBounded hσ₁_pos hσ_lt hσ_prod
    fLin_mapsTo gLin_mapsTo (fun x _ => gLin_fLin x) (fun x _ => fLin_gLin x)
    fLin.contDiff.contDiffOn gLin.contDiff.contDiffOn hchar
  have h1 := isometry_eq_id φ₁ hφ₁
  have h2 := isometry_eq_id φ₂ hφ₂
  let x0 : E2 := mkE2 (1 / 4) 0
  have hx0 : x0 ∈ Uset := by
    refine ⟨by dsimp only [quad, x0]; simp; norm_num, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congr_arg (fun x : E2 => x 1) h; simp [x0, p0] at this
    · have := congr_arg (fun x : E2 => x 1) h; simp [x0, p1] at this; norm_num at this
    · have := congr_arg (fun x : E2 => x 1) h; simp [x0, p2] at this; norm_num at this
  have heq := hconj x0 hx0
  rw [h1, h2] at heq
  have c0 := congr_arg (fun x : E2 => x 0) heq
  simp [x0] at c0
