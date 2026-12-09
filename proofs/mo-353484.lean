import OMAStatements.S_mo_353484

open OMA.S_mo_353484
open MeasureTheory Set Filter Topology

namespace MO353484

/-! ## A devil's staircase with a dense family of plateaus -/

/-- A dense sequence of reals (the centres of the plateaus). -/
noncomputable def q : ℕ → ℝ := TopologicalSpace.denseSeq ℝ

/-- Half-lengths of the plateaus. -/
noncomputable def r (n : ℕ) : ℝ := 1 / 8 * (1 / 2) ^ n

lemma r_pos (n : ℕ) : 0 < r n := by unfold r; positivity

/-- The union of the plateau intervals: open, dense, of measure at most `1/2`. -/
def U : Set ℝ := ⋃ n, Ioo (q n - r n) (q n + r n)

lemma U_open : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo

noncomputable def g : ℝ → ℝ := Uᶜ.indicator 1

lemma g_ii (a b : ℝ) : IntervalIntegrable g volume a b := by
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff] at h1 ⊢
  exact h1.indicator U_open.measurableSet.compl

lemma norm_g_le (t : ℝ) : ‖g t‖ ≤ 1 := by
  unfold g
  by_cases ht : t ∈ Uᶜ
  · simp [ht]
  · simp [ht]

/-- The staircase `c(x) = ∫_0^x 1_{Uᶜ}`. -/
noncomputable def c (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, g t

lemma c_cont : Continuous c := intervalIntegral.continuous_primitive g_ii 0

lemma c_sub (x y : ℝ) : c y - c x = ∫ t in x..y, g t := by
  unfold c
  exact intervalIntegral.integral_interval_sub_left (g_ii 0 y) (g_ii 0 x)

lemma c_lip (x y : ℝ) : |c y - c x| ≤ |y - x| := by
  rw [c_sub, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (f := g)
    (C := 1) (fun t _ => norm_g_le t)
  linarith

lemma c_plateau (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (q n - r n) (q n + r n)) : c x = c (q n) := by
  have hq : q n ∈ Ioo (q n - r n) (q n + r n) :=
    ⟨by linarith [r_pos n], by linarith [r_pos n]⟩
  have hz : EqOn g (fun _ => (0 : ℝ)) (uIcc (q n) x) := by
    intro t ht
    have ht' : t ∈ Ioo (q n - r n) (q n + r n) := Set.ordConnected_Ioo.uIcc_subset hq hx ht
    have hU : t ∈ U := mem_iUnion.mpr ⟨n, ht'⟩
    simp [g, hU]
  have h : ∫ t in (q n)..x, g t = 0 := by
    rw [intervalIntegral.integral_congr hz]
    simp
  linarith [c_sub (q n) x]

lemma vol_U : volume U ≤ ENNReal.ofReal (1 / 2) := by
  calc volume U ≤ ∑' n, volume (Ioo (q n - r n) (q n + r n)) := measure_iUnion_le _
    _ = ∑' n, ENNReal.ofReal (1 / 4 * (1 / 2) ^ n) := by
        congr 1
        ext n
        rw [Real.volume_Ioo]
        congr 1
        unfold r
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, 1 / 4 * (1 / 2 : ℝ) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).symm
    _ = ENNReal.ofReal (1 / 2) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

lemma c_incr : c (-1 / 2) < c (1 / 2) := by
  have h := c_sub (-1 / 2) (1 / 2)
  have hI : ∫ t in (-1 / 2 : ℝ)..(1 / 2), g t =
      volume.real (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) := by
    rw [intervalIntegral.integral_of_le (by norm_num), g,
      setIntegral_indicator U_open.measurableSet.compl]
    simp
  have h1 : volume (Ioc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Ioc]; norm_num
  have hsub : Ioc (-1 / 2 : ℝ) (1 / 2) ⊆ (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) ∪ U := by
    intro t ht
    by_cases htU : t ∈ U
    · exact Or.inr htU
    · exact Or.inl ⟨ht, htU⟩
  have h2 : (1 : ENNReal) ≤ volume (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) + ENNReal.ofReal (1 / 2) := by
    calc (1 : ENNReal) = volume (Ioc (-1 / 2 : ℝ) (1 / 2)) := h1.symm
      _ ≤ volume ((Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) ∪ U) := measure_mono hsub
      _ ≤ volume (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) + volume U := measure_union_le _ _
      _ ≤ _ := by gcongr; exact vol_U
  have hne : volume (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at h2
    have : ENNReal.ofReal (1 / 2) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
    exact absurd h2 (not_le.mpr this)
  have hfin : volume (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top)
      (measure_mono inter_subset_left)
  have hpos : 0 < volume.real (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Uᶜ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hne hfin
  linarith

/-! ## Points of the sphere and the map -/

noncomputable def mk (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hz : (Real.sqrt (1 - x ^ 2 - y ^ 2)) ^ 2 = 1 - x ^ 2 - y ^ 2 :=
      Real.sq_sqrt (by linarith)
    have e0 : (!₂[x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
    have e1 : (!₂[x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : EuclideanSpace ℝ (Fin 3)) 1 = y := rfl
    have e2 : (!₂[x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : EuclideanSpace ℝ (Fin 3)) 2 =
        Real.sqrt (1 - x ^ 2 - y ^ 2) := rfl
    rw [e0, e1, e2]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hz, Real.sqrt_eq_one]
    ring⟩

noncomputable def f (P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ × ℝ :=
  (c ((P : EuclideanSpace ℝ (Fin 3)) 0), c ((P : EuclideanSpace ℝ (Fin 3)) 1))

lemma f_mk (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) : f (mk x y h) = (c x, c y) := rfl

lemma mk_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) :
    ((mk x y h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0
      = x := rfl

lemma f_cont : Continuous f := by
  unfold f
  have h0 : Continuous fun P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (P : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h1 : Continuous fun P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (P : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact (c_cont.comp h0).prodMk (c_cont.comp h1)

lemma sphere_xy (P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((P : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((P : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (P : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.mp P.2, Fin.sum_univ_three] at h
  nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 2)]

end MO353484

open MO353484

theorem OMA.solution : type_of% @OMA.S_mo_353484.main := by
  refine ⟨f, f_cont, ?_, ?_⟩
  · have hsq : Ioo (c (-1 / 2)) (c (1 / 2)) ×ˢ Ioo (c (-1 / 2)) (c (1 / 2)) ⊆ range f := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        c_cont.continuousOn (Ioo_subset_Icc_self ha)
      obtain ⟨y, hy, hyb⟩ := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        c_cont.continuousOn (Ioo_subset_Icc_self hb)
      have hxy : x ^ 2 + y ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      exact ⟨mk x y hxy, by rw [f_mk, hxa, hyb]⟩
    have hopen : IsOpen (Ioo (c (-1 / 2)) (c (1 / 2)) ×ˢ Ioo (c (-1 / 2)) (c (1 / 2))) :=
      isOpen_Ioo.prod isOpen_Ioo
    have hlt := c_incr
    refine ⟨((c (-1 / 2) + c (1 / 2)) / 2, (c (-1 / 2) + c (1 / 2)) / 2),
      interior_maximal hsq hopen ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> linarith
  · intro n hn
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hpA : (f ⁻¹' {p}).encard = n := hball (Metric.mem_ball_self hε)
    have hne : (f ⁻¹' {p}).Nonempty := by
      rw [← Set.encard_pos, hpA]
      exact_mod_cast hn
    obtain ⟨P, hP⟩ := hne
    have hPp : f P = p := hP
    have hxy := sphere_xy P
    set x := (P : EuclideanSpace ℝ (Fin 3)) 0 with hxdef
    set y := (P : EuclideanSpace ℝ (Fin 3)) 1 with hydef
    have hx1 : |x| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    have hy1 : |y| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    -- shrink towards the centre
    set t := min (ε / 4) (1 / 2) with htdef
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have htε : t ≤ ε / 4 := min_le_left _ _
    have ht12 : t ≤ 1 / 2 := min_le_right _ _
    set x0 := (1 - t) * x with hx0def
    set y0 := (1 - t) * y with hy0def
    have hx0x : |x0 - x| ≤ t := by
      rw [hx0def, show (1 - t) * x - x = -(t * x) by ring, abs_neg, abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg x]
    have hy0y : |y0 - y| ≤ t := by
      rw [hy0def, show (1 - t) * y - y = -(t * y) by ring, abs_neg, abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg y]
    have hx01 : |x0| ≤ 1 := by
      rw [hx0def, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - t)]
      nlinarith [abs_nonneg x]
    have hm : x0 ^ 2 + y0 ^ 2 + t ≤ 1 := by
      have : x0 ^ 2 + y0 ^ 2 = (1 - t) ^ 2 * (x ^ 2 + y ^ 2) := by
        rw [hx0def, hy0def]; ring
      rw [this]
      nlinarith
    set ρ := min (ε / 4) (t / 4) with hρdef
    have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
    have hρε : ρ ≤ ε / 4 := min_le_left _ _
    have hρt : ρ ≤ t / 4 := min_le_right _ _
    -- a plateau centre close to x0
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt x0
      (show 0 < ρ / 2 by linarith)
    rw [Real.dist_eq] at hk
    set ρ' := min (r k) (ρ / 2) with hρ'def
    have hρ'0 : 0 < ρ' := lt_min (r_pos k) (by linarith)
    have hρ'r : ρ' ≤ r k := min_le_left _ _
    have hρ'ρ : ρ' ≤ ρ / 2 := min_le_right _ _
    have hqk : q k = TopologicalSpace.denseSeq ℝ k := rfl
    -- the target point
    set p1 : ℝ × ℝ := (c (q k), c y0) with hp1def
    have hp1 : p1 ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, ← hPp, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq]
        have h1 := c_lip x (q k)
        have h2 : |q k - x| ≤ |q k - x0| + |x0 - x| := by
          calc |q k - x| = |(q k - x0) + (x0 - x)| := by ring_nf
            _ ≤ |q k - x0| + |x0 - x| := abs_add_le _ _
        have h3 : |q k - x0| < ρ / 2 := by rw [abs_sub_comm, hqk]; exact hk
        show |c (q k) - c x| < ε
        linarith
      · rw [Real.dist_eq]
        have h1 := c_lip y y0
        show |c y0 - c y| < ε
        linarith
    have hfin : (f ⁻¹' {p1}).Finite := by
      have : (f ⁻¹' {p1}).encard = n := hball hp1
      exact Set.finite_of_encard_eq_coe this
    -- the fibre over `p1` contains an arc
    have hJ : Ioo (q k - ρ') (q k + ρ') ⊆
        (fun Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (Q : EuclideanSpace ℝ (Fin 3)) 0) '' (f ⁻¹' {p1}) := by
      intro u hu
      have hu1 : |u - q k| < ρ' := abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hux0 : |u - x0| < ρ := by
        have h3 : |q k - x0| < ρ / 2 := by rw [abs_sub_comm, hqk]; exact hk
        calc |u - x0| = |(u - q k) + (q k - x0)| := by ring_nf
          _ ≤ |u - q k| + |q k - x0| := abs_add_le _ _
          _ < ρ := by linarith
      have huy : u ^ 2 + y0 ^ 2 ≤ 1 := by
        have hb : |u + x0| ≤ 3 := by
          calc |u + x0| = |(u - x0) + 2 * x0| := by ring_nf
            _ ≤ |u - x0| + |2 * x0| := abs_add_le _ _
            _ ≤ 3 := by rw [abs_mul]; norm_num; linarith
        have hdiff : u ^ 2 - x0 ^ 2 ≤ 3 * ρ := by
          have : u ^ 2 - x0 ^ 2 = (u - x0) * (u + x0) := by ring
          rw [this]
          calc (u - x0) * (u + x0) ≤ |(u - x0) * (u + x0)| := le_abs_self _
            _ = |u - x0| * |u + x0| := abs_mul _ _
            _ ≤ ρ * 3 := by
                apply mul_le_mul hux0.le hb (abs_nonneg _) hρ0.le
            _ = 3 * ρ := by ring
        linarith
      refine ⟨mk u y0 huy, ?_, mk_zero u y0 huy⟩
      show f (mk u y0 huy) = p1
      rw [f_mk, hp1def, c_plateau k ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    exact Set.Ioo_infinite (by linarith : q k - ρ' < q k + ρ') ((hfin.image _).subset hJ)
