import OMAStatements.S_mo_134450

namespace OMA134450Aux

open OMA.S_mo_134450 Set Metric Filter
open scoped Topology ENNReal

noncomputable def center (n : ℕ) : ℝ := (1 / 4) ^ (n + 1)

theorem center_pos (n : ℕ) : 0 < center n := by unfold center; positivity

theorem center_succ (n : ℕ) : center (n + 1) = center n / 4 := by
  simp [center, pow_succ, div_eq_mul_inv]

theorem center_decreasing : StrictAnti center :=
  strictAnti_nat_of_succ_lt fun n => by rw [center_succ]; linarith [center_pos n]

theorem center_le (n : ℕ) : center n ≤ 1 / 4 := by
  simpa [center] using center_decreasing.antitone (Nat.zero_le n)

theorem center_gap {i j : ℕ} (h : i < j) : center j ≤ center i / 4 := by
  rw [← center_succ]
  exact center_decreasing.antitone h

theorem center_tendsto : Tendsto center atTop (𝓝 0) := by
  have hc : center = (fun n : ℕ => ((1 / 4 : ℝ) ^ n) * (1 / 4)) := by
    funext n
    exact pow_succ (1 / 4 : ℝ) n
  rw [hc]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (1 / 4)

noncomputable def tent (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - 2 * |x / center n - 1|)

theorem tent_continuous (n : ℕ) : Continuous (tent n) := by unfold tent; fun_prop

theorem tent_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tent n x := le_max_left ..

theorem tent_le_one (n : ℕ) (x : ℝ) : tent n x ≤ 1 := by
  apply max_le zero_le_one
  linarith [abs_nonneg (x / center n - 1)]

theorem tent_center (n : ℕ) : tent n (center n) = 1 := by
  simp [tent, (center_pos n).ne']

theorem tent_pos_iff (n : ℕ) (x : ℝ) :
    0 < tent n x ↔ center n / 2 < x ∧ x < 3 * center n / 2 := by
  have h := center_pos n
  unfold tent
  rw [lt_max_iff, lt_self_iff_false, false_or, sub_pos]
  rw [show 2 * |x / center n - 1| < 1 ↔ |x / center n - 1| < 1 / 2 by
    constructor <;> intro hh <;> linarith, abs_lt]
  constructor
  · intro hh
    have hlow : (1 / 2 : ℝ) < x / center n := by linarith [hh.1]
    have hhigh : x / center n < (3 / 2 : ℝ) := by linarith [hh.2]
    constructor
    · linarith [(lt_div_iff₀ h).mp hlow]
    · linarith [(div_lt_iff₀ h).mp hhigh]
  · intro hh
    have hlow : (1 / 2 : ℝ) < x / center n := (lt_div_iff₀ h).mpr (by linarith [hh.1])
    have hhigh : x / center n < (3 / 2 : ℝ) := (div_lt_iff₀ h).mpr (by linarith [hh.2])
    constructor <;> linarith

theorem tent_eq_zero {n : ℕ} {x : ℝ}
    (h : ¬ (center n / 2 < x ∧ x < 3 * center n / 2)) : tent n x = 0 :=
  le_antisymm (le_of_not_gt fun hp => h ((tent_pos_iff n x).mp hp)) (tent_nonneg n x)

theorem tent_disjoint {i j : ℕ} {x : ℝ} (hij : i ≠ j) (hi : 0 < tent i x) :
    tent j x = 0 := by
  apply tent_eq_zero
  intro hj
  obtain ⟨hiL, hiR⟩ := (tent_pos_iff i x).mp hi
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [center_gap h, center_pos i, hj.2]
  · linarith [center_gap h, center_pos j, hj.1]

theorem tent_separator (i n : ℕ) : tent n (center i / 2) = 0 := by
  apply tent_eq_zero
  rintro ⟨hlo, hhi⟩
  rcases lt_trichotomy i n with h | rfl | h
  · linarith [center_gap h, center_pos i]
  · exact (lt_irrefl _ hlo)
  · linarith [center_decreasing h]

noncomputable def height (x y : ℝ) : ℝ :=
  1 / 4 + (∑' n, tent n x * tent n y) / 4

theorem height_fix_right (i : ℕ) (y : ℝ) (hy : 0 < tent i y) (x : ℝ) :
    height x y = 1 / 4 + tent i x * tent i y / 4 := by
  unfold height
  rw [tsum_eq_single i]
  intro j hj
  rw [tent_disjoint hj.symm hy, mul_zero]

theorem height_fix_no (y : ℝ) (hy : ∀ n, tent n y = 0) (x : ℝ) :
    height x y = 1 / 4 := by simp [height, hy]

theorem height_symm (x y : ℝ) : height x y = height y x := by simp only [height, mul_comm]

theorem height_bounds (x y : ℝ) : 1 / 4 ≤ height x y ∧ height x y ≤ 1 / 2 := by
  by_cases h : ∃ i, 0 < tent i y
  · obtain ⟨i, hi⟩ := h
    rw [height_fix_right i y hi]
    have hm0 := mul_nonneg (tent_nonneg i x) (tent_nonneg i y)
    have hm1 := mul_le_one₀ (tent_le_one i x) (tent_nonneg i y) (tent_le_one i y)
    constructor <;> linarith
  · push Not at h
    rw [height_fix_no y (fun i => (h i).antisymm (tent_nonneg i y))]
    constructor <;> norm_num

theorem height_peak (i : ℕ) : height (center i) (center i) = 1 / 2 := by
  rw [height_fix_right i (center i) (by rw [tent_center]; norm_num), tent_center]
  norm_num

theorem height_gap (i : ℕ) (y : ℝ) : height (center i / 2) y = 1 / 4 := by
  rw [height_symm]
  exact height_fix_no _ (tent_separator i) _

theorem height_continuousAt (x y : ℝ) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => height p.1 p.2) (x, y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (center_tendsto.eventually_lt_const (by linarith : 0 < x / 4))
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), x / 2 < p.1 :=
    continuous_fst.continuousAt.tendsto.eventually_const_lt (by linarith : x / 2 < x)
  let finiteHeight (p : ℝ × ℝ) : ℝ :=
    1 / 4 + (∑ n ∈ Finset.range N, tent n p.1 * tent n p.2) / 4
  have hf : Continuous finiteHeight := by
    change Continuous (fun p : ℝ × ℝ =>
      1 / 4 + (∑ n ∈ Finset.range N, tent n p.1 * tent n p.2) / 4)
    have ht (n : ℕ) := tent_continuous n
    fun_prop
  apply hf.continuousAt.congr
  filter_upwards [hnear] with p hp
  dsimp [finiteHeight, height]
  rw [tsum_eq_sum (s := Finset.range N)]
  intro n hn
  have htail := hN n (by simpa using hn)
  have ht : tent n p.1 = 0 := tent_eq_zero (by
    rintro ⟨_, hh⟩
    linarith)
  rw [ht, zero_mul]

noncomputable def vec3 (x y z : ℝ) : E 3 := WithLp.toLp 2 ![x, y, z]
noncomputable def vec2 (x y : ℝ) : E 2 := WithLp.toLp 2 ![x, y]

theorem continuous_vec3 : Continuous (fun u : ℝ × ℝ × ℝ => vec3 u.1 u.2.1 u.2.2) := by
  change Continuous ((WithLp.toLp 2) ∘ (fun u : ℝ × ℝ × ℝ => ![u.1, u.2.1, u.2.2]))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero] <;> fun_prop

theorem continuous_vec2 : Continuous (fun u : ℝ × ℝ => vec2 u.1 u.2) := by
  change Continuous ((WithLp.toLp 2) ∘ (fun u : ℝ × ℝ => ![u.1, u.2]))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero] <;> fun_prop

noncomputable def graph (x : cube 2) : E 3 := vec3 (x.1 0) (x.1 1) (height (x.1 0) (x.1 1))

def A : Set (E 3) := range graph

theorem A_in_cube : A ⊆ cube 3 := by
  rintro _ ⟨x, rfl⟩ i
  fin_cases i
  · exact x.2 0
  · exact x.2 1
  · have hh := height_bounds (x.1 0) (x.1 1)
    change 0 < height (x.1 0) (x.1 1) ∧ height (x.1 0) (x.1 1) < 1
    constructor <;> linarith [hh.1, hh.2]

theorem graph_continuous : Continuous graph := by
  have hx : Continuous (fun x : cube 2 => x.1 0) := by fun_prop
  have hy : Continuous (fun x : cube 2 => x.1 1) := by fun_prop
  have hh : Continuous (fun x : cube 2 => height (x.1 0) (x.1 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let proj (z : cube 2) : ℝ × ℝ := (z.1 0, z.1 1)
    have hp : ContinuousAt proj x := (hx.prodMk hy).continuousAt
    have hc : ContinuousAt (fun p : ℝ × ℝ => height p.1 p.2) (proj x) :=
      height_continuousAt (x.1 0) (x.1 1) (x.2 0).1
    have hcomp : ContinuousAt ((fun p : ℝ × ℝ => height p.1 p.2) ∘ proj) x :=
      ContinuousAt.comp (f := proj) hc hp
    exact hcomp
  exact continuous_vec3.comp (hx.prodMk (hy.prodMk hh))

noncomputable def graphHomeo : cube 2 ≃ₜ A where
  toFun x := ⟨graph x, mem_range_self _⟩
  invFun y := ⟨vec2 (y.1 0) (y.1 1), by
    obtain ⟨x, hx⟩ := y.2
    change graph x = y.1 at hx
    rw [← hx]
    intro i
    fin_cases i
    · exact x.2 0
    · exact x.2 1⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext
    have hx : (⟨vec2 (graph x 0) (graph x 1), by
      intro i; fin_cases i <;> exact x.2 _⟩ : cube 2) = x := by
      apply Subtype.ext
      ext i
      fin_cases i <;> rfl
    exact congrArg graph hx
  continuous_toFun := graph_continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_vec2.comp (show Continuous (fun y : A => (y.1 0, y.1 1)) by fun_prop)

theorem tent_mono (n : ℕ) : MonotoneOn (tent n) (Iic (center n)) := by
  intro x hx y hy hxy
  have hxd : x / center n ≤ 1 := (div_le_iff₀ (center_pos n)).mpr (by simpa using hx)
  have hyd : y / center n ≤ 1 := (div_le_iff₀ (center_pos n)).mpr (by simpa using hy)
  unfold tent
  rw [abs_of_nonpos (sub_nonpos.mpr hxd), abs_of_nonpos (sub_nonpos.mpr hyd)]
  apply max_le_max_left
  linarith [div_le_div_of_nonneg_right hxy (center_pos n).le]

theorem tent_anti (n : ℕ) : AntitoneOn (tent n) (Ici (center n)) := by
  intro x hx y hy hxy
  have hxd : 1 ≤ x / center n := (le_div_iff₀ (center_pos n)).mpr (by simpa using hx)
  have hyd : 1 ≤ y / center n := (le_div_iff₀ (center_pos n)).mpr (by simpa using hy)
  unfold tent
  rw [abs_of_nonneg (sub_nonneg.mpr hxd), abs_of_nonneg (sub_nonneg.mpr hyd)]
  apply max_le_max_left
  linarith [div_le_div_of_nonneg_right hxy (center_pos n).le]

theorem height_variation (y : ℝ) :
    eVariationOn (fun x => height x y) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 2) := by
  by_cases hy : ∃ i, 0 < tent i y
  · obtain ⟨i, hi⟩ := hy
    have h₀ := (center_pos i).le
    have h₁ : center i ≤ 1 := by linarith [center_le i]
    have hl : MonotoneOn (fun x => height x y) (Icc 0 (center i)) := by
      intro x hx z hz hxz
      simp only [height_fix_right i y hi]
      have h := tent_mono i hx.2 hz.2 hxz
      linarith [mul_le_mul_of_nonneg_right h hi.le]
    have hr : MonotoneOn (fun x => -height x y) (Icc (center i) 1) := by
      intro x hx z hz hxz
      simp only [height_fix_right i y hi]
      have h := tent_anti i hx.1 hz.1 hxz
      linarith [mul_le_mul_of_nonneg_right h hi.le]
    have vl := hl.eVariationOn_eq ⟨le_rfl, h₀⟩ ⟨h₀, le_rfl⟩
    have vr := hr.eVariationOn_eq ⟨le_rfl, h₁⟩ ⟨h₁, le_rfl⟩
    have nv :
        eVariationOn (fun x => -height x y) (Icc (center i) 1) =
          eVariationOn (fun x => height x y) (Icc (center i) 1) := by
      simp only [eVariationOn, edist_neg_neg]
    rw [inter_self] at vl vr
    rw [nv] at vr
    have hsplit := eVariationOn.Icc_add_Icc (fun x => height x y)
      (s := univ) h₀ h₁ (mem_univ (center i))
    simp only [univ_inter] at hsplit
    rw [← hsplit, vl, vr]
    have hleft : ENNReal.ofReal (height (center i) y - height 0 y) ≤ ENNReal.ofReal (1 / 4) :=
      ENNReal.ofReal_mono (by linarith [(height_bounds (center i) y).2, (height_bounds 0 y).1])
    have hright : ENNReal.ofReal (-height 1 y - -height (center i) y) ≤ ENNReal.ofReal (1 / 4) :=
      ENNReal.ofReal_mono (by linarith [(height_bounds (center i) y).2, (height_bounds 1 y).1])
    calc
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hleft hright
      _ = ENNReal.ofReal (1 / 2) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · push Not at hy
    have hz (x : ℝ) := height_fix_no y (fun i => (hy i).antisymm (tent_nonneg i y)) x
    have hv : eVariationOn (fun x => height x y) (Icc (0 : ℝ) 1) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr (by
        intro x hx z hz'
        simp [hz])
    rw [hv]
    exact zero_le

theorem vec3_left_dist (x x' y a b : ℝ) :
    dist (vec3 x y a) (vec3 x' y b) ≤ dist x x' + dist a b := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  change Real.sqrt (dist x x' ^ 2 + dist y y ^ 2 + dist a b ^ 2) ≤ _
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_le_iff]
  have h0 : 0 ≤ dist x x' * dist a b := mul_nonneg dist_nonneg dist_nonneg
  exact ⟨by positivity, by nlinarith [h0]⟩

theorem vec3_right_dist (x y y' a b : ℝ) :
    dist (vec3 x y a) (vec3 x y' b) ≤ dist y y' + dist a b := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  change Real.sqrt (dist x x ^ 2 + dist y y' ^ 2 + dist a b ^ 2) ≤ _
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_le_iff]
  have h0 : 0 ≤ dist y y' * dist a b := mul_nonneg dist_nonneg dist_nonneg
  exact ⟨by positivity, by nlinarith [h0]⟩

theorem slice_variation_le (f : Ioo (0 : ℝ) 1 → E 3) (y : ℝ)
    (hf : ∀ s t : Ioo (0 : ℝ) 1, dist (f s) (f t) ≤
      dist (s : ℝ) (t : ℝ) + dist (height s y) (height t y)) :
    eVariationOn f univ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  let v (i : ℕ) : ℝ := u i
  have hv : Monotone v := fun i j hij => hu hij
  have hvmem (i : ℕ) : v i ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (u i).2
  have h1 := eVariationOn.sum_le (f := (id : ℝ → ℝ)) (n := n) hv hvmem
  have h2 := eVariationOn.sum_le (f := fun x => height x y) (n := n) hv hvmem
  rw [eVariationOn_id_Icc, sub_zero] at h1
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (v (i + 1)) (v i) +
        edist (height (v (i + 1)) y) (height (v i) y)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [edist_dist]
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      exact ENNReal.ofReal_mono (hf (u (i + 1)) (u i))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 (h2.trans (height_variation y))

theorem graph_slices : BoundedSlices graphHomeo := by
  refine ⟨3, by norm_num, fun i x => ?_⟩
  have hbound : ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) < ENNReal.ofReal (3 : ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr (by norm_num)
  apply lt_of_le_of_lt _ hbound
  fin_cases i
  · apply slice_variation_le _ (x.1 1)
    intro s t
    change dist (graph (replaceCoordinate x 0 s)) (graph (replaceCoordinate x 0 t)) ≤ _
    simpa [graph, replaceCoordinate, Function.update] using
      vec3_left_dist s t (x.1 1) (height s (x.1 1)) (height t (x.1 1))
  · apply slice_variation_le _ (x.1 0)
    intro s t
    change dist (graph (replaceCoordinate x 1 s)) (graph (replaceCoordinate x 1 t)) ≤ _
    simpa [graph, replaceCoordinate, Function.update, height_symm (x.1 0)] using
      vec3_right_dist (x.1 0) s t (height s (x.1 0)) (height t (x.1 0))

noncomputable def peak (n : ℕ) : A :=
  graphHomeo ⟨vec2 (center n) (center n), by
    have hn : center n ∈ Ioo (0 : ℝ) 1 := ⟨center_pos n, by linarith [center_le n]⟩
    intro i
    fin_cases i <;> exact hn⟩

theorem peak_first (n : ℕ) : (peak n : E 3) 0 = center n := rfl

theorem peak_height (n : ℕ) : (peak n : E 3) 2 = 1 / 2 := height_peak n

theorem graph_gap (i : ℕ) (y : A) (h : y.1 0 = center i / 2) :
    y.1 2 = 1 / 4 := by
  obtain ⟨z, hz⟩ := y.2
  change graph z = y.1 at hz
  have h0 : z.1 0 = center i / 2 := by
    change graph z 0 = center i / 2
    rw [hz, h]
  rw [← hz]
  change height (z.1 0) (z.1 1) = 1 / 4
  rw [h0, height_gap]

theorem no_uniform_homeo (G : OMA.S_mo_134450.ball 2 ≃ₜ A) : ¬ UniformContinuous G := by
  intro hG
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hG (1 / 8) (by norm_num)
  let pre (n : ℕ) : OMA.S_mo_134450.ball 2 := G.symm (peak n)
  have hmem (n : ℕ) : (pre n : E 2) ∈ closedBall 0 1 := ball_subset_closedBall (pre n).2
  obtain ⟨z, _, σ, hσ, hz⟩ := (isCompact_closedBall (0 : E 2) 1).isSeqCompact hmem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (δ / 2) (by positivity)
  let i := σ N
  let j := σ (N + 1)
  have hij : i < j := hσ (Nat.lt_succ_self N)
  let p := pre i
  let q := pre j
  have hpq : dist q p < δ := by
    change dist (q : E 2) (p : E 2) < δ
    have h₁ : dist (p : E 2) z < δ / 2 := hN N le_rfl
    have h₂ : dist (q : E 2) z < δ / 2 := hN (N+1) (Nat.le_succ N)
    linarith [dist_triangle_right (q : E 2) (p : E 2) z]
  let U := Metric.ball (p : E 2) δ ∩ OMA.S_mo_134450.ball 2
  let inc (u : U) : OMA.S_mo_134450.ball 2 := ⟨u.1, u.2.2⟩
  let first (u : U) : ℝ := (G (inc u) : E 3) 0
  have hU : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hout : Continuous (fun u : U => (G (inc u) : E 3)) :=
    continuous_subtype_val.comp (G.continuous.comp hinc)
  have hfirst : Continuous first := (by fun_prop : Continuous (fun x : E 3 => x 0)).comp hout
  have hconn : IsPreconnected (range first) := isPreconnected_range hfirst
  have hp : center i ∈ range first := by
    refine ⟨⟨p, mem_ball_self hδ, p.2⟩, ?_⟩
    change (G (G.symm (peak i)) : E 3) 0 = center i
    rw [G.apply_symm_apply, peak_first]
  have hq : center j ∈ range first := by
    refine ⟨⟨q, hpq, q.2⟩, ?_⟩
    change (G (G.symm (peak j)) : E 3) 0 = center j
    rw [G.apply_symm_apply, peak_first]
  have hmid : center i / 2 ∈ Icc (center j) (center i) := by
    constructor <;> linarith [center_gap hij, center_pos i]
  obtain ⟨u, hu⟩ := hconn.ordConnected.out hq hp hmid
  have hh : (G (inc u) : E 3) 2 = 1 / 4 := graph_gap i _ hu
  have hpp : (G p : E 3) 2 = 1 / 2 := by
    change (G (G.symm (peak i)) : E 3) 2 = 1 / 2
    rw [G.apply_symm_apply, peak_height]
  have hd := hclose (a := inc u) (b := p) u.2.1
  have hcoord := PiLp.dist_apply_le (G (inc u) : E 3) (G p : E 3) (2 : Fin 3)
  rw [hh, hpp, Real.dist_eq] at hcoord
  change dist (G (inc u) : E 3) (G p : E 3) < 1 / 8 at hd
  norm_num at hcoord
  linarith

end OMA134450Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134450.main) := by
  intro h
  obtain ⟨G, hG, _⟩ := h 2 3 OMA134450Aux.A (by decide) OMA134450Aux.A_in_cube
    ⟨OMA134450Aux.graphHomeo, OMA134450Aux.graph_slices⟩
  exact OMA134450Aux.no_uniform_homeo G hG
