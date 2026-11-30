import OMAStatements.S_mo_503168

-- Problem: mo-503168 (statement written in this run, statements/mo-503168.lean)
-- Credit: @julianibarz

open Set MeasureTheory OMA.S_mo_503168
open scoped Pointwise ENNReal

namespace OMA.Cauchy503168

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] lemma point_one (x y : ℝ) : point x y 1 = y := rfl

lemma point_coord (x : Plane) : point (x 0) (x 1) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

def box (a b c d : ℝ) : Set Plane := {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

lemma mem_box (x : Plane) (a b c d : ℝ) : x ∈ box a b c d ↔
    x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d := Iff.rfl

lemma image_mul_Icc (k a b : ℝ) (hab : a ≤ b) : (fun t => k * t) '' Icc a b =
    Icc (min (k * a) (k * b)) (max (k * a) (k * b)) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hba : k * b ≤ k * a := mul_le_mul_of_nonpos_left hab hk.le
    rw [min_eq_right hba, max_eq_left hba]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_le_mul_of_nonpos_left ht.2 hk.le, mul_le_mul_of_nonpos_left ht.1 hk.le⟩
    · intro hz
      refine ⟨z / k, ⟨(le_div_iff_of_neg hk).2 ?_, (div_le_iff_of_neg hk).2 ?_⟩, ?_⟩
      · simpa [mul_comm] using hz.2
      · simpa [mul_comm] using hz.1
      · change k * (z / k) = z
        rw [mul_comm, div_mul_cancel₀ _ hk.ne]
  · simp only [zero_mul, min_self, max_self, Icc_self]
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      exact mem_singleton 0
    · intro hz
      rw [mem_singleton_iff] at hz
      exact ⟨a, left_mem_Icc.mpr hab, hz.symm⟩
  · have hab' : k * a ≤ k * b := mul_le_mul_of_nonneg_left hab hk.le
    rw [min_eq_left hab', max_eq_right hab']
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_le_mul_of_nonneg_left ht.1 hk.le, mul_le_mul_of_nonneg_left ht.2 hk.le⟩
    · intro hz
      refine ⟨z / k, ⟨(le_div_iff₀ hk).2 ?_, (div_le_iff₀ hk).2 ?_⟩, ?_⟩
      · simpa [mul_comm] using hz.1
      · simpa [mul_comm] using hz.2
      · change k * (z / k) = z
        rw [mul_comm, div_mul_cancel₀ _ hk.ne']

lemma image_box (p q a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (fun x : Plane => p * x 0 + q * x 1) '' box a b c d =
    Icc (min (p * a) (p * b) + min (q * c) (q * d))
      (max (p * a) (p * b) + max (q * c) (q * d)) := by
  rw [← Icc_add_Icc (min_le_max) (min_le_max), ← image_mul_Icc p a b hab,
    ← image_mul_Icc q c d hcd]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact add_mem_add ⟨_, hx.1, rfl⟩ ⟨_, hx.2, rfl⟩
  · intro hz
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_add.mp hz
    exact ⟨point x y, ⟨hx, hy⟩, rfl⟩

lemma abs_sub_endpoints (s t : ℝ) : max s t - min s t = |t - s| := by
  rcases le_total s t with h | h
  · simp [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

lemma volume_proj_box (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (θ : ℝ) :
    volume.real (proj (box a b c d) θ) =
    |Real.sin θ| * (b - a) + |Real.cos θ| * (d - c) := by
  unfold proj
  rw [image_box _ _ _ _ _ _ hab hcd, Real.volume_real_Icc_of_le (add_le_add min_le_max min_le_max)]
  rw [show ∀ (x y z w : ℝ), x + y - (z + w) = (x - z) + (y - w) by intros; ring]
  rw [abs_sub_endpoints, abs_sub_endpoints]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr hcd)]

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma isometry_x (a : ℝ) : Isometry (fun t => point t a) := by
  apply Isometry.of_dist_eq
  intro t u
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist t u ^ 2 + dist a a ^ 2) = dist t u
  simp [Real.sqrt_sq (dist_nonneg : 0 ≤ dist t u)]

lemma isometry_y (a : ℝ) : Isometry (point a) := by
  apply Isometry.of_dist_eq
  intro t u
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist a a ^ 2 + dist t u ^ 2) = dist t u
  simp [Real.sqrt_sq (dist_nonneg : 0 ≤ dist t u)]

lemma hlength_x (a l u : ℝ) :
    μH[1] ((fun t => point t a) '' Icc l u) = ENNReal.ofReal (u - l) := by
  rw [(isometry_x a).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc]

lemma hlength_y (a l u : ℝ) :
    μH[1] (point a '' Icc l u) = ENNReal.ofReal (u - l) := by
  rw [(isometry_y a).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc]

noncomputable def coords : Plane ≃ₜ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.piFinTwo fun _ => ℝ)

lemma coords_apply (x : Plane) : coords x = (x 0, x 1) := rfl

lemma closed_box (a b c d : ℝ) : IsClosed (box a b c d) := by
  change IsClosed (coords ⁻¹' (Icc a b ×ˢ Icc c d))
  exact (isClosed_Icc.prod isClosed_Icc).preimage coords.continuous

lemma compact_box (a b c d : ℝ) : IsCompact (box a b c d) := by
  change IsCompact (coords ⁻¹' (Icc a b ×ˢ Icc c d))
  rw [← coords.image_symm]
  exact (isCompact_Icc.prod isCompact_Icc).image coords.symm.continuous

lemma mem_interior_box (a b c d : ℝ) (x : Plane) : x ∈ interior (box a b c d) ↔
    x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d := by
  change x ∈ interior (coords ⁻¹' (Icc a b ×ˢ Icc c d)) ↔ _
  rw [← coords.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

lemma mem_frontier_box (a b c d : ℝ) (x : Plane) :
    x ∈ frontier (box a b c d) ↔
      x ∈ box a b c d ∧ (x 0 = a ∨ x 0 = b ∨ x 1 = c ∨ x 1 = d) := by
  rw [frontier, (closed_box a b c d).closure_eq, mem_sdiff, mem_interior_box, mem_box]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hn⟩
    refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
    by_contra! hh
    exact hn ⟨⟨lt_of_le_of_ne ha (Ne.symm hh.1), lt_of_le_of_ne hb hh.2.1⟩,
      ⟨lt_of_le_of_ne hc (Ne.symm hh.2.2.1), lt_of_le_of_ne hd hh.2.2.2⟩⟩
  · rintro ⟨hx, h | h | h | h⟩ <;> exact ⟨hx, by simp [h]⟩

lemma segment_length : (μH[1] (frontier (box 0 1 0 0))).toReal = 1 := by
  have he : frontier (box 0 1 0 0) = (fun t => point t 0) '' Icc 0 1 := by
    ext x
    rw [mem_frontier_box, mem_box]
    simp only [Icc_self, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, h0⟩, _⟩
      refine ⟨x 0, hx, ?_⟩
      change point (x 0) 0 = x
      rw [← h0, point_coord]
    · rintro ⟨t, ht, rfl⟩
      simp [ht]
  rw [he, hlength_x]
  norm_num

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma hmeasure_fin_union {ι : Type*} [Fintype ι] (S : ι → Set Plane)
    (hm : ∀ i, MeasurableSet (S i)) (hd : ∀ i j, i ≠ j → (S i ∩ S j).Finite) :
    μH[1] (⋃ i, S i) = ∑ i, μH[1] (S i) := by
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  rw [measure_iUnion₀, tsum_fintype]
  · intro i j hij
    exact (hd i j hij).measure_zero _
  · exact fun i => (hm i).nullMeasurableSet

lemma square_length : (μH[1] (frontier (box 0 1 0 1))).toReal = 4 := by
  let S : Fin 4 → Set Plane := ![point 0 '' Icc 0 1, point 1 '' Icc 0 1,
    (fun t => point t 0) '' Icc 0 1, (fun t => point t 1) '' Icc 0 1]
  have hy (a : ℝ) (x : Plane) : x ∈ point a '' Icc 0 1 ↔ x 0 = a ∧ x 1 ∈ Icc 0 1 := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨ha, ht⟩
      exact ⟨x 1, ht, by rw [← ha, point_coord]⟩
  have hx (a : ℝ) (x : Plane) : x ∈ (fun t => point t a) '' Icc 0 1 ↔
      x 0 ∈ Icc 0 1 ∧ x 1 = a := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, rfl⟩
    · rintro ⟨ht, ha⟩
      exact ⟨x 0, ht, by change point (x 0) a = x; rw [← ha, point_coord]⟩
  have he : frontier (box 0 1 0 1) = ⋃ i, S i := by
    ext x
    rw [mem_frontier_box, mem_box, mem_iUnion]
    constructor
    · rintro ⟨⟨hx', hy'⟩, h | h | h | h⟩
      · exact ⟨0, (hy _ _).mpr ⟨h, hy'⟩⟩
      · exact ⟨1, (hy _ _).mpr ⟨h, hy'⟩⟩
      · exact ⟨2, (hx _ _).mpr ⟨hx', h⟩⟩
      · exact ⟨3, (hx _ _).mpr ⟨hx', h⟩⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [S, hx, hy] at hi
      · exact ⟨⟨by simp [hi.1], hi.2⟩, Or.inl hi.1⟩
      · exact ⟨⟨by simp [hi.1], hi.2⟩, Or.inr (Or.inl hi.1)⟩
      · exact ⟨⟨hi.1, by simp [hi.2]⟩, Or.inr (Or.inr (Or.inl hi.2))⟩
      · exact ⟨⟨hi.1, by simp [hi.2]⟩, Or.inr (Or.inr (Or.inr hi.2))⟩
  have hm : ∀ i, MeasurableSet (S i) := by
    intro i
    fin_cases i
    · exact (isCompact_Icc.image (isometry_y 0).continuous).measurableSet
    · exact (isCompact_Icc.image (isometry_y 1).continuous).measurableSet
    · exact (isCompact_Icc.image (isometry_x 0).continuous).measurableSet
    · exact (isCompact_Icc.image (isometry_x 1).continuous).measurableSet
  have hd : ∀ i j, i ≠ j → (S i ∩ S j).Finite := by
    have both (a b : ℝ) : (point a '' Icc 0 1 ∩ (fun t => point t b) '' Icc 0 1).Finite := by
      apply (finite_singleton (point a b)).subset
      intro x h
      have ha := ((hy a x).mp h.1).1
      have hb := ((hx b x).mp h.2).2
      rw [mem_singleton_iff, ← ha, ← hb, point_coord]
    have yy : (point 0 '' Icc 0 1 ∩ point 1 '' Icc 0 1).Finite := by
      apply finite_empty.subset
      intro x h
      have h0 := ((hy 0 x).mp h.1).1
      have h1 := ((hy 1 x).mp h.2).1
      linarith
    have xx : ((fun t => point t 0) '' Icc 0 1 ∩ (fun t => point t 1) '' Icc 0 1).Finite := by
      apply finite_empty.subset
      intro x h
      have h0 := ((hx 0 x).mp h.1).2
      have h1 := ((hx 1 x).mp h.2).2
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact yy
    | exact xx
    | exact both _ _
    | (rw [inter_comm]; first | exact yy | exact xx | exact both _ _)
  rw [he, hmeasure_fin_union S hm hd, Fin.sum_univ_four]
  change (μH[1] (point 0 '' Icc 0 1) + μH[1] (point 1 '' Icc 0 1) +
    μH[1] ((fun t => point t 0) '' Icc 0 1) + μH[1] ((fun t => point t 1) '' Icc 0 1)).toReal = _
  simp only [hlength_x, hlength_y, sub_zero, ENNReal.ofReal_one]
  norm_num

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma continuous_point {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => point (f t) (g t)) := by
  have h : (fun t => point (f t) (g t)) = fun t => coords.symm (f t, g t) := by
    funext t
    apply coords.injective
    rw [coords.apply_symm_apply, coords_apply, point_zero, point_one]
  rw [h]
  exact coords.symm.continuous.comp (hf.prodMk hg)

lemma continuous_lin (p q : ℝ) : Continuous (fun x : Plane => p * x 0 + q * x 1) := by
  exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
    (continuous_const.mul (EuclideanSpace.proj 1).continuous)

lemma frontier_iUnion_box {k : ℕ} (a b c d : Fin k → ℝ) :
    frontier (⋃ i, box (a i) (b i) (c i) (d i)) ⊆
      ⋃ i, frontier (box (a i) (b i) (c i) (d i)) := by
  let S := fun i => box (a i) (b i) (c i) (d i)
  have hc : IsClosed (⋃ i, S i) := isClosed_iUnion_of_finite fun i => closed_box _ _ _ _
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.frontier_subset hx)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  refine ⟨subset_closure hi, ?_⟩
  intro hint
  exact hx.2 ((interior_mono (subset_iUnion S i)) hint)

-- A fiber through an interior point has distinct first and last points in the compact set.
lemma two_frontier_hits (E : Set Plane) (hE : IsCompact E) (f g : ℝ)
    (hfg : 0 < f ^ 2 + g ^ 2) (x : Plane) (hx : x ∈ interior E) :
    ∃ u ∈ frontier E, ∃ v ∈ frontier E, u ≠ v ∧
      f * u 0 + g * u 1 = f * x 0 + g * x 1 ∧
      f * v 0 + g * v 1 = f * x 0 + g * x 1 := by
  let p : Plane → ℝ := fun w => f * w 0 + g * w 1
  let q : Plane → ℝ := fun w => g * w 0 + -f * w 1
  let S := E ∩ p ⁻¹' {p x}
  have hp : Continuous p := continuous_lin _ _
  have hq : Continuous q := continuous_lin _ _
  have hS : IsCompact S := hE.inter_right (isClosed_singleton.preimage hp)
  have hxS : x ∈ S := ⟨interior_subset hx, rfl⟩
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn ⟨x, hxS⟩ hq.continuousOn
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨x, hxS⟩ hq.continuousOn
  have perturb (w : Plane) (hw : w ∈ interior E) (hwS : w ∈ S) :
      ∃ w₁ ∈ S, ∃ w₂ ∈ S, q w₁ < q w ∧ q w < q w₂ := by
    let z : ℝ → Plane := fun t => point (w 0 + t * g) (w 1 - t * f)
    have hz : Continuous z := continuous_point (by fun_prop) (by fun_prop)
    have hz0 : z 0 = w := by simp [z, point_coord]
    have ho : IsOpen (z ⁻¹' interior E) := isOpen_interior.preimage hz
    have h0 : (0 : ℝ) ∈ z ⁻¹' interior E := by simpa only [mem_preimage, hz0] using hw
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho 0 h0
    have hpz (t : ℝ) : p (z t) = p w := by simp [p, z]; ring
    have hqz (t : ℝ) : q (z t) = q w + t * (f ^ 2 + g ^ 2) := by simp [q, z]; ring
    have hmem (t : ℝ) (ht : |t| < ε) : z t ∈ S := by
      refine ⟨interior_subset (hsub ?_), ?_⟩
      · simpa [Metric.mem_ball, Real.dist_eq] using ht
      · change p (z t) = p x
        exact (hpz t).trans hwS.2
    have hlo : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
    have hhi : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
    refine ⟨z (-(ε / 2)), hmem _ hlo, z (ε / 2), hmem _ hhi, ?_, ?_⟩
    · rw [hqz]; linarith [mul_neg_of_neg_of_pos (show -(ε / 2) < 0 by linarith) hfg]
    · rw [hqz]; linarith [mul_pos (show 0 < ε / 2 by positivity) hfg]
  have huf : u ∈ frontier E := by
    refine ⟨subset_closure hu.1, ?_⟩
    intro hi
    obtain ⟨w, hw, _, _, hlt, _⟩ := perturb u hi hu
    exact (not_lt_of_ge (hmin hw)) hlt
  have hvf : v ∈ frontier E := by
    refine ⟨subset_closure hv.1, ?_⟩
    intro hi
    obtain ⟨_, _, w, hw, _, hlt⟩ := perturb v hi hv
    exact (not_lt_of_ge (hmax hw)) hlt
  have huv : u ≠ v := by
    obtain ⟨w, hw, _, _, hlt, _⟩ := perturb x hx hxS
    exact fun heq => (not_lt_of_ge (hmax hxS)) (lt_of_le_of_lt (heq ▸ hmin hw) hlt)
  exact ⟨u, huf, v, hvf, huv, hu.2, hv.2⟩

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma coordinate_cont (i : Fin 2) : Continuous (fun x : Plane => x i) :=
  (EuclideanSpace.proj i).continuous

lemma slice_measure (E : Set Plane) (hE : IsCompact E) (j : Fin 2) (r : ℝ) :
    μH[1] (E ∩ {x | x j = r}) ≠ ⊤ := by
  let S := E ∩ {x | x j = r}
  have hS : IsCompact S := hE.inter_right (isClosed_singleton.preimage (coordinate_cont j))
  fin_cases j
  · let T := (fun x : Plane => x 1) '' S
    have heq : S = point r '' T := by
      ext x
      constructor
      · intro hx
        have hr : x 0 = r := hx.2
        exact ⟨x 1, ⟨x, hx, rfl⟩, by rw [← hr, point_coord]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hr : x 0 = r := hx.2
        rwa [← hr, point_coord]
    change μH[1] S ≠ ⊤
    rw [heq, (isometry_y r).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
    exact (hS.image (coordinate_cont 1)).measure_ne_top
  · let T := (fun x : Plane => x 0) '' S
    have heq : S = (fun t => point t r) '' T := by
      ext x
      constructor
      · intro hx
        have hr : x 1 = r := hx.2
        refine ⟨x 0, ⟨x, hx, rfl⟩, ?_⟩
        change point (x 0) r = x
        rw [← hr, point_coord]
      · rintro ⟨_, ⟨x, hx, rfl⟩, hx'⟩
        change point (x 0) r = _ at hx'
        have hr : x 1 = r := hx.2
        rw [← hr, point_coord] at hx'
        rwa [← hx']
    change μH[1] S ≠ ⊤
    rw [heq, (isometry_x r).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
    exact (hS.image (coordinate_cont 0)).measure_ne_top

lemma proj_slice_le (S : Set Plane) (p q : ℝ) (j : Fin 2) (r : ℝ)
    (hS : ∀ x ∈ S, x j = r) :
    volume ((fun x : Plane => p * x 0 + q * x 1) '' S) ≤
      ENNReal.ofReal (if j = 0 then |q| else |p|) * μH[1] S := by
  let K : ℝ := if j = 0 then |q| else |p|
  have hK : 0 ≤ K := by dsimp [K]; split <;> positivity
  have hlip : LipschitzOnWith (Real.toNNReal K) (fun x : Plane => p * x 0 + q * x 1) S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hxy := (hS x hx).trans (hS y hy).symm
    rw [Real.coe_toNNReal K hK, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
    fin_cases j
    · change x 0 = y 0 at hxy
      change |p * x 0 + q * x 1 - (p * y 0 + q * y 1)| ≤
        |q| * √(dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2)
      rw [hxy, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq dist_nonneg,
        show p * y 0 + q * x 1 - (p * y 0 + q * y 1) = q * (x 1 - y 1) by ring,
        abs_mul, Real.dist_eq]
    · change x 1 = y 1 at hxy
      change |p * x 0 + q * x 1 - (p * y 0 + q * y 1)| ≤
        |p| * √(dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2)
      rw [hxy, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq dist_nonneg,
        show p * x 0 + q * y 1 - (p * y 0 + q * y 1) = p * (x 0 - y 0) by ring,
        abs_mul, Real.dist_eq]
  have hm := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at hm
  exact hm

lemma slice_inter_finite (E : Set Plane) (i j : Fin 2) (a b : ℝ)
    (hne : (i, a) ≠ (j, b)) :
    ((E ∩ {x | x i = a}) ∩ (E ∩ {x | x j = b})).Finite := by
  by_cases hij : i = j
  · subst j
    apply finite_empty.subset
    intro x hx
    exact (hne (Prod.ext rfl (hx.1.2.symm.trans hx.2.2))).elim
  · fin_cases i <;> fin_cases j
    · contradiction
    · apply (finite_singleton (point a b)).subset
      intro x hx
      have ha : x 0 = a := hx.1.2
      have hb : x 1 = b := hx.2.2
      rw [mem_singleton_iff, ← ha, ← hb, point_coord]
    · apply (finite_singleton (point b a)).subset
      intro x hx
      have ha : x 1 = a := hx.1.2
      have hb : x 0 = b := hx.2.2
      rw [mem_singleton_iff, ← ha, ← hb, point_coord]
    · contradiction

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma image_interior_box (p q a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    Ioo (min (p * a) (p * b) + min (q * c) (q * d))
        (max (p * a) (p * b) + max (q * c) (q * d)) ⊆
      (fun x : Plane => p * x 0 + q * x 1) '' interior (box a b c d) := by
  let f : Plane →ₗ[ℝ] ℝ := p • (EuclideanSpace.proj 0).toLinearMap +
    q • (EuclideanSpace.proj 1).toLinearMap
  let U := interior (box a b c d)
  have hU : U = (fun x : Plane => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext x
    exact mem_interior_box ..
  have hcl : closure U = box a b c d := by
    change closure U = coords ⁻¹' (Icc a b ×ˢ Icc c d)
    rw [show U = coords ⁻¹' (Ioo a b ×ˢ Ioo c d) from hU,
      ← coords.preimage_closure, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  let xy : Plane →ₗ[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).toLinearMap.prod
    (EuclideanSpace.proj 1).toLinearMap
  have hcv : Convex ℝ U := by
    rw [hU]
    exact ((convex_Ioo (𝕜 := ℝ) a b).prod (convex_Ioo c d)).linear_preimage xy
  have hclose := image_closure_subset_closure_image (s := U) (continuous_lin p q)
  rw [hcl, image_box _ _ _ _ _ _ hab.le hcd.le] at hclose
  intro y hy
  have hlo : min (p * a) (p * b) + min (q * c) (q * d) ∈ closure (f '' U) :=
    hclose (left_mem_Icc.mpr (add_le_add min_le_max min_le_max))
  have hhi : max (p * a) (p * b) + max (q * c) (q * d) ∈ closure (f '' U) :=
    hclose (right_mem_Icc.mpr (add_le_add min_le_max min_le_max))
  obtain ⟨l, hly, hl⟩ := mem_closure_iff.mp hlo (Iio y) isOpen_Iio hy.1
  obtain ⟨r, hyr, hr⟩ := mem_closure_iff.mp hhi (Ioi y) isOpen_Ioi hy.2
  exact (hcv.linear_image f).ordConnected.out hl hr (Ioo_subset_Icc_self ⟨hly, hyr⟩)

-- Integrate the multiplicity of a finite family of measurable sets.
lemma two_mul_measure_le_sum {ι : Type*} [Fintype ι] (P : Set ℝ) (S : ι → Set ℝ)
    (hP : MeasurableSet P) (hS : ∀ i, MeasurableSet (S i))
    (h : ∀ y ∈ P, ∃ i j, i ≠ j ∧ y ∈ S i ∧ y ∈ S j) :
    2 * volume P ≤ ∑ i, volume (S i) := by
  classical
  let χ (s : Set ℝ) (c : ℝ≥0∞) := s.indicator (fun _ => c)
  calc
    2 * volume P = ∫⁻ y, χ P 2 y := (lintegral_indicator_const hP 2).symm
    _ ≤ ∫⁻ y, ∑ i, χ (S i) 1 y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ P
      · obtain ⟨i, j, hij, hi, hj⟩ := h y hy
        have hle : ∑ l ∈ ({i, j} : Finset ι), χ (S l) 1 y ≤ ∑ l, χ (S l) 1 y :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simpa [χ, hy, hi, hj, hij, one_add_one_eq_two] using hle
      · simp [χ, hy]
    _ = ∑ i, volume (S i) := by
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hS i))]
      simp only [lintegral_indicator_const (hS _), one_mul]

end OMA.Cauchy503168
namespace OMA.Cauchy503168

noncomputable def axes {k : ℕ} (a b c d : Fin k → ℝ) : Finset (Fin 2 × ℝ) := by
  classical
  exact Finset.univ.biUnion fun i => {(0, a i), (0, b i), (1, c i), (1, d i)}

lemma frontier_cover {k : ℕ} (a b c d : Fin k → ℝ) :
    frontier (⋃ i, box (a i) (b i) (c i) (d i)) ⊆
      ⋃ r : axes a b c d, {x | x r.val.1 = r.val.2} := by
  classical
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_iUnion_box a b c d hx)
  obtain ⟨_, h | h | h | h⟩ := (mem_frontier_box _ _ _ _ _).mp hi
  · exact mem_iUnion.mpr ⟨⟨(0, a i), Finset.mem_biUnion.mpr ⟨i, by simp, by simp⟩⟩, h⟩
  · exact mem_iUnion.mpr ⟨⟨(0, b i), Finset.mem_biUnion.mpr ⟨i, by simp, by simp⟩⟩, h⟩
  · exact mem_iUnion.mpr ⟨⟨(1, c i), Finset.mem_biUnion.mpr ⟨i, by simp, by simp⟩⟩, h⟩
  · exact mem_iUnion.mpr ⟨⟨(1, d i), Finset.mem_biUnion.mpr ⟨i, by simp, by simp⟩⟩, h⟩

-- Discard finitely many projected endpoints and collapsed supporting lines before counting hits.
lemma projection_estimate {ι : Type*} [Fintype ι] (r : ι → Fin 2 × ℝ)
    (E : Set Plane) (hEc : IsCompact E) (hcover : ∀ x ∈ frontier E, ∃ i, x (r i).1 = (r i).2)
    (f g : ℝ) (hfg : 0 < f ^ 2 + g ^ 2)
    (endpoints : Set ℝ) (hends : endpoints.Finite)
    (hE : ∀ y ∈ (fun x : Plane => f * x 0 + g * x 1) '' E, y ∉ endpoints →
      y ∈ (fun x : Plane => f * x 0 + g * x 1) '' interior E) :
    2 * volume ((fun x : Plane => f * x 0 + g * x 1) '' E) ≤
      ∑ i, ENNReal.ofReal (if (r i).1 = 0 then |g| else |f|) *
        μH[1] (frontier E ∩ {x | x (r i).1 = (r i).2}) := by
  classical
  let p : Plane → ℝ := fun x => f * x 0 + g * x 1
  let C (i : ι) : ℝ := if (r i).1 = 0 then f * (r i).2 else g * (r i).2
  let Bad := endpoints ∪ range C
  let G := p '' E \ Bad
  let S (i : ι) := frontier E ∩ {x | x (r i).1 = (r i).2}
  have hGood : MeasurableSet G := (hEc.image (continuous_lin _ _)).measurableSet.diff
    (hends.union (finite_range C)).measurableSet
  have hS (i : ι) : IsCompact (S i) :=
    (hEc.of_isClosed_subset isClosed_frontier hEc.isClosed.frontier_subset).inter_right
      (isClosed_singleton.preimage (coordinate_cont (r i).1))
  have h2 := two_mul_measure_le_sum G (fun i => p '' S i) hGood
    (fun i => ((hS i).image (continuous_lin _ _)).measurableSet) ?_
  swap
  · rintro y ⟨hy, hbad⟩
    obtain ⟨x, hx, hxy⟩ := hE y hy fun h => hbad (Or.inl h)
    obtain ⟨u, hu, v, hv, huv, hpu, hpv⟩ := two_frontier_hits E hEc f g hfg x hx
    have hpu' : p u = y := hpu.trans hxy
    have hpv' : p v = y := hpv.trans hxy
    obtain ⟨i, hi⟩ := hcover u hu
    obtain ⟨j, hj⟩ := hcover v hv
    refine ⟨i, j, ?_, ⟨u, ⟨hu, hi⟩, hpu'⟩, ⟨v, ⟨hv, hj⟩, hpv'⟩⟩
    rintro rfl
    have hnC : y ≠ C i := fun hh => hbad (Or.inr ⟨i, hh.symm⟩)
    by_cases h : (r i).1 = 0
    · rw [h] at hi hj
      have hgn : g ≠ 0 := by
        intro hz
        apply hnC
        simpa [p, C, h, hi, hz] using hpu'.symm
      have h' : g * u 1 = g * v 1 := by
        change f * u 0 + g * u 1 = y at hpu'
        change f * v 0 + g * v 1 = y at hpv'
        rw [hi] at hpu'
        rw [hj] at hpv'
        linarith
      have h1 := (mul_left_cancel₀ hgn h')
      apply huv
      rw [← point_coord u, ← point_coord v, hi, hj, h1]
    · have h' : (r i).1 = 1 := Fin.eq_one_of_ne_zero _ h
      rw [h'] at hi hj
      have hfn : f ≠ 0 := by
        intro hz
        apply hnC
        simpa [p, C, h, hi, hz] using hpu'.symm
      have he : f * u 0 = f * v 0 := by
        change f * u 0 + g * u 1 = y at hpu'
        change f * v 0 + g * v 1 = y at hpv'
        rw [hi] at hpu'
        rw [hj] at hpv'
        linarith
      have h0 := mul_left_cancel₀ hfn he
      apply huv
      rw [← point_coord u, ← point_coord v, hi, hj, h0]
  rw [show volume G = volume (p '' E) from
    measure_sdiff_null ((hends.union (finite_range C)).measure_zero volume)] at h2
  exact h2.trans (Finset.sum_le_sum fun i _ =>
    proj_slice_le (S i) f g (r i).1 (r i).2 (fun x hx => hx.2))

end OMA.Cauchy503168

-- Adapted from proofs/Erdos1043.erdos_1043.variants.weak.R1.H2.lean.
private lemma absCos_half :
    ∫ t in (0 : ℝ)..Real.pi, |Real.cos t| = 2 := by
  have hc : Continuous (fun t : ℝ => |Real.cos t|) := Real.continuous_cos.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
  have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| = 1 := by
    have heq : EqOn (fun t => |Real.cos t|) Real.cos (uIcc 0 (Real.pi / 2)) := by
      intro t ht
      rw [uIcc_of_le (by positivity)] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h2 : ∫ t in (Real.pi / 2)..Real.pi, |Real.cos t| = 1 := by
    have heq : EqOn (fun t => |Real.cos t|) (fun t => -Real.cos t)
        (uIcc (Real.pi / 2) Real.pi) := by
      intro t ht
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1
        (by linarith [ht.2, Real.pi_pos]))
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos,
      Real.sin_pi, Real.sin_pi_div_two]
    norm_num
  linarith

private lemma absCos_full :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t| = 4 := by
  have hc : Continuous (fun t : ℝ => |Real.cos t|) := Real.continuous_cos.abs
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) Real.pi := by
    intro t
    simp [Real.cos_add_pi]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))]
  have hshift : (∫ t in Real.pi..(2 * Real.pi), |Real.cos t|) =
      ∫ t in (0 : ℝ)..Real.pi, |Real.cos t| := by
    simpa [← two_mul] using hp.intervalIntegral_add_eq Real.pi 0
  rw [hshift, absCos_half]
  norm_num

private lemma absSin_full :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t| = 4 := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) (2 * Real.pi) := by
    intro t
    change |Real.cos (t + 2 * Real.pi)| = |Real.cos t|
    rw [show 2 * Real.pi = Real.pi + Real.pi by ring, ← add_assoc, Real.cos_add_pi,
      Real.cos_add_pi, neg_neg]
  simp_rw [← Real.cos_sub_pi_div_two]
  rw [intervalIntegral.integral_comp_sub_right (fun t => |Real.cos t|) (Real.pi / 2)]
  have h := hp.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  rw [zero_add, show -(Real.pi / 2) + 2 * Real.pi = 2 * Real.pi - Real.pi / 2 by ring,
    ← zero_sub (Real.pi / 2)] at h
  rw [h, absCos_full]
namespace OMA.Cauchy503168

lemma square_cauchy : cauchyArea2D (box 0 1 0 1) = 4 := by
  unfold cauchyArea2D
  simp_rw [volume_proj_box 0 1 0 1 zero_le_one zero_le_one, sub_zero, mul_one]
  rw [intervalIntegral.integral_add (Real.continuous_sin.abs.intervalIntegrable _ _)
    (Real.continuous_cos.abs.intervalIntegrable _ _), absSin_full, absCos_full]
  norm_num

lemma segment_cauchy : cauchyArea2D (box 0 1 0 0) = 2 := by
  unfold cauchyArea2D
  simp_rw [volume_proj_box 0 1 0 0 zero_le_one le_rfl, sub_zero, mul_one, mul_zero, add_zero]
  rw [absSin_full]
  norm_num

end OMA.Cauchy503168
namespace OMA.Cauchy503168

lemma proj_union_estimate {k : ℕ} (a b c d : Fin k → ℝ)
    (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i) (f g : ℝ)
    (hfg : 0 < f ^ 2 + g ^ 2) :
    let E := ⋃ i, box (a i) (b i) (c i) (d i)
    2 * volume ((fun x : Plane => f * x 0 + g * x 1) '' E) ≤
      ∑ i : axes a b c d, ENNReal.ofReal (if i.val.1 = 0 then |g| else |f|) *
        μH[1] (frontier E ∩ {x | x i.val.1 = i.val.2}) := by
  dsimp only
  let lo (i : Fin k) := min (f * a i) (f * b i) + min (g * c i) (g * d i)
  let hi (i : Fin k) := max (f * a i) (f * b i) + max (g * c i) (g * d i)
  apply projection_estimate Subtype.val _ (isCompact_iUnion fun i => compact_box _ _ _ _)
    (fun x hx => mem_iUnion.mp (frontier_cover a b c d hx)) f g hfg
    (range lo ∪ range hi) ((finite_range _).union (finite_range _))
  intro y hy hnot
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  have hyi : y ∈ Icc (lo i) (hi i) := by
    rw [← image_box f g _ _ _ _ (hab i).le (hcd i).le]
    exact ⟨x, hxi, hxy⟩
  have hyl : lo i < y := lt_of_le_of_ne hyi.1 (fun h => hnot (Or.inl ⟨i, h⟩))
  have hyh : y < hi i := lt_of_le_of_ne hyi.2 (fun h => hnot (Or.inr ⟨i, h.symm⟩))
  exact image_mono (interior_mono (subset_iUnion (fun i => box (a i) (b i) (c i) (d i)) i))
    (image_interior_box _ _ _ _ _ _ (hab i) (hcd i) ⟨hyl, hyh⟩)

-- Deduplicate supporting lines, add the boundary lengths, and average the projection bound.
lemma rect_union_inequality {k : ℕ} (a b c d : Fin k → ℝ)
    (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i) :
    let E := ⋃ i, box (a i) (b i) (c i) (d i)
    μH[1] (frontier E) < ⊤ ∧ cauchyArea2D E ≤ (μH[1] (frontier E)).toReal := by
  let E := ⋃ i, box (a i) (b i) (c i) (d i)
  let F := frontier E
  let W (i : axes a b c d) := F ∩ {x | x i.val.1 = i.val.2}
  let L (i : axes a b c d) := (μH[1] (W i)).toReal
  let coeff (i : axes a b c d) (θ : ℝ) := if i.val.1 = 0 then |Real.cos θ| else |Real.sin θ|
  let g (θ : ℝ) := ∑ i : axes a b c d, coeff i θ * L i
  let f (θ : ℝ) := volume.real (proj E θ)
  have hE : IsCompact E := isCompact_iUnion fun i => compact_box _ _ _ _
  have hF : IsCompact F := hE.of_isClosed_subset isClosed_frontier hE.isClosed.frontier_subset
  have hW (i : axes a b c d) : μH[1] (W i) ≠ ⊤ := slice_measure F hF i.val.1 i.val.2
  have hcover : F = ⋃ i, W i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_cover a b c d hx)
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
  have hsum : μH[1] F = ∑ i, μH[1] (W i) := by
    rw [hcover]
    apply hmeasure_fin_union W
    · intro i
      exact (hF.inter_right (isClosed_singleton.preimage (coordinate_cont i.val.1))).measurableSet
    · intro i j hij
      exact slice_inter_finite F _ _ _ _ (fun he => hij (Subtype.ext he))
  have hFin : μH[1] F ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.sum_ne_top.mpr fun i _ => hW i
  have hL : (μH[1] F).toReal = ∑ i, L i := by
    rw [hsum, ENNReal.toReal_sum (fun i _ => hW i)]
  have hcoeff (i : axes a b c d) (θ : ℝ) : 0 ≤ coeff i θ := by
    dsimp [coeff]; split <;> positivity
  have hle (θ : ℝ) : 2 * f θ ≤ g θ := by
    have hθ : 0 < (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 := by
      rw [neg_sq, Real.sin_sq_add_cos_sq]; norm_num
    have h := proj_union_estimate a b c d hab hcd (-Real.sin θ) (Real.cos θ) hθ
    simp only [abs_neg] at h
    change 2 * volume (proj E θ) ≤ ∑ i, ENNReal.ofReal (coeff i θ) * μH[1] (W i) at h
    have hsum' : (∑ i, ENNReal.ofReal (coeff i θ) * μH[1] (W i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW i)
    have h' := ENNReal.toReal_mono hsum' h
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW i))] at h'
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcoeff _ _)] at h'
    exact h'
  have hcont (i : axes a b c d) : Continuous (coeff i) := by
    by_cases hi : i.val.1 = 0
    · simpa only [coeff, hi, if_true] using Real.continuous_cos.abs
    · simpa only [coeff, hi, if_false] using Real.continuous_sin.abs
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (hcont i).mul continuous_const
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 4 * ∑ i, L i := by
    dsimp only [g]
    rw [intervalIntegral.integral_finsetSum (f := fun i θ => coeff i θ * L i) (fun i _ =>
      ((hcont i).mul continuous_const).intervalIntegrable _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_mul_const]
    by_cases hi : i.val.1 = 0
    · simp only [coeff, hi, if_true, absCos_full]
    · simp only [coeff, hi, if_false, absSin_full]
  refine ⟨lt_top_iff_ne_top.mpr hFin, ?_⟩
  change (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ≤ (μH[1] F).toReal
  by_cases hf : IntervalIntegrable f volume 0 (2 * Real.pi)
  · have hle' := intervalIntegral.integral_mono_on (by positivity : 0 ≤ 2 * Real.pi)
      (hf.const_mul 2) (hg.intervalIntegrable _ _) (fun θ _ => hle θ)
    rw [intervalIntegral.integral_const_mul, hint, ← hL] at hle'
    linarith
  · rw [intervalIntegral.integral_undef hf, mul_zero]
    exact ENNReal.toReal_nonneg

end OMA.Cauchy503168

theorem OMA.solution : type_of% @OMA.S_mo_503168.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun _ a b c d => Cauchy503168.rect_union_inequality a b c d
  · exact Cauchy503168.square_cauchy
  · exact Cauchy503168.square_length
  · simpa only [Cauchy503168.box, Icc_self, mem_singleton_iff] using Cauchy503168.segment_cauchy
  · simpa only [Cauchy503168.box, Icc_self, mem_singleton_iff] using Cauchy503168.segment_length
