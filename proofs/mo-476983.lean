import OMAStatements.S_mo_476983

open MeasureTheory Set Filter
open scoped ENNReal NNReal Function Topology BigOperators
open OMA.S_mo_476983

namespace OMA.MoBesov

lemma geom (C : ℝ≥0∞) (a : ℝ) (j : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (a * j)) * C = C * (ENNReal.ofReal ((2 : ℝ) ^ a)) ^ j := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _), mul_comm]

lemma upperSeq {u : ℕ → ℝ≥0∞} {C q : ℝ≥0∞} {a : ℝ}
    (hC : C < ⊤) (hq : 1 ≤ q) (h : ∀ j : ℕ, u j ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * j)) * C)
    (ha : a < 0 ∨ (a = 0 ∧ q = ⊤)) :
    (q < ⊤ → (∑' j, (u j) ^ q.toReal) < ⊤) ∧ (q = ⊤ → (⨆ j, u j) < ⊤) := by
  let R := ENNReal.ofReal ((2 : ℝ) ^ a)
  have hu (j : ℕ) : u j ≤ C * R ^ j := (geom C a j) ▸ h j
  constructor
  · intro hqt
    have ha' : a < 0 := ha.resolve_right (fun h' => hqt.ne h'.2)
    have hR : R < 1 := by
      rw [← ENNReal.ofReal_one]
      apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha'
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hqt.ne
    have hRq : R ^ q.toReal < 1 := by
      simpa using (ENNReal.rpow_lt_rpow (x := R) (y := 1) hR hq0)
    have hb (j : ℕ) : u j ^ q.toReal ≤ C ^ q.toReal * (R ^ q.toReal) ^ j := by
      calc
        _ ≤ (C * R ^ j) ^ q.toReal := ENNReal.rpow_le_rpow (hu j) hq0.le
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_natCast R j,
          ← ENNReal.rpow_mul, mul_comm (j : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le hC.ne) (tsum_geometric_lt_top.mpr hRq)
  · intro _
    have ha' : a ≤ 0 := ha.elim le_of_lt (fun h' => h'.1.le)
    have hR : R ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha'
    refine lt_of_le_of_lt (iSup_le fun j => (hu j).trans ?_) hC
    simpa using (mul_le_mul' (le_refl C) (pow_le_one₀ (zero_le : 0 ≤ R) hR (n := j)))

lemma lowerSeq {u : ℕ → ℝ≥0∞} {C q : ℝ≥0∞} {a : ℝ}
    (hC : 0 < C) (hCt : C < ⊤) (hq : 1 ≤ q) (h : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * j)) * C ≤ u j)
    (hu : (q < ⊤ → (∑' j, (u j) ^ q.toReal) < ⊤) ∧ (q = ⊤ → (⨆ j, u j) < ⊤)) :
    a < 0 ∨ (a = 0 ∧ q = ⊤) := by
  by_cases ha : a < 0
  · exact Or.inl ha
  have ha0 : 0 ≤ a := le_of_not_gt ha
  by_cases hqt : q = ⊤
  · refine Or.inr ⟨le_antisymm (le_of_not_gt ?_) ha0, hqt⟩
    intro ha'
    have hR : 1 < ENNReal.ofReal ((2 : ℝ) ^ a) := by
      rw [← ENNReal.ofReal_one]
      apply (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).2
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha'
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((2 : ℝ) ^ a) ^ j) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hR
    have hlim' : Tendsto (fun j : ℕ => C * ENNReal.ofReal ((2 : ℝ) ^ a) ^ j) atTop (𝓝 ⊤) := by
      simpa [ENNReal.mul_top, hC.ne'] using ENNReal.Tendsto.const_mul (a := C) hlim (Or.inr hCt.ne)
    have hh : (⊤ : ℝ≥0∞) ≤ ⨆ j, u j := le_of_tendsto hlim' (Eventually.of_forall fun j =>
      (geom C a j ▸ h j).trans (le_iSup u j))
    exact (not_lt_of_ge hh) (hu.2 hqt)
  · exfalso
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hqt
    have hl (j : ℕ) : C ^ q.toReal ≤ u j ^ q.toReal := by
      apply ENNReal.rpow_le_rpow _ hq0.le
      apply le_trans _ (h j)
      conv_lhs => rw [← one_mul C]
      gcongr
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_nonneg ha0 (Nat.cast_nonneg j))
    have hh := ENNReal.tsum_le_tsum hl
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt (ENNReal.rpow_pos hC hCt.ne))] at hh
    exact (not_lt_of_ge hh) (hu.1 (lt_top_iff_ne_top.mpr hqt))

lemma normScale (p D : ℝ≥0∞) (B t : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) :
    ENNReal.ofReal (B*t) * (D * ENNReal.ofReal t) ^ (p⁻¹).toReal =
      ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * (ENNReal.ofReal B * D ^ (p⁻¹).toReal) := by
  have hα : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_mul hB, ENNReal.mul_rpow_of_nonneg _ _ hα, Real.rpow_add_of_nonneg ht zero_le_one hα,
    Real.rpow_one, ENNReal.ofReal_mul ht, ENNReal.ofReal_rpow_of_nonneg ht hα]
  ac_rfl

lemma scaleDyadic (s α : ℝ) (j : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (s * j)) * ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℝ))) ^ α) =
      ENNReal.ofReal ((2 : ℝ) ^ ((s - α) * j)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

lemma indicatorUpper {d : ℕ} {S : Set (E d)} {f : E d → ℝ} (p : ℝ≥0∞) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ S, |f x| ≤ c) (hz : ∀ x ∉ S, f x = 0) :
    eLpNorm f p volume ≤ ENNReal.ofReal c * volume S ^ (p⁻¹).toReal := by
  calc
    _ ≤ eLpNorm (S.indicator fun _ => c) p volume := by
      apply eLpNorm_mono_enorm
      intro x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc]
        exact ENNReal.ofReal_le_ofReal (h x hx)
      · simp [indicator_of_notMem hx, hz x hx]
    _ ≤ _ := by simpa [← ofReal_norm, Real.norm_of_nonneg hc, one_div] using
        (eLpNorm_indicator_const_le (μ := volume) (s := S) c p)

lemma indicatorLower {d : ℕ} {S : Set (E d)} {f : E d → ℝ} (p : ℝ≥0∞) (hp : p ≠ 0) {c : ℝ}
    (hc : 0 ≤ c) (hS : MeasurableSet S) (hμ : volume S ≠ 0) (h : ∀ x ∈ S, c ≤ |f x|) :
    ENNReal.ofReal c * volume S ^ (p⁻¹).toReal ≤ eLpNorm f p volume := by
  calc
    _ = eLpNorm (S.indicator fun _ => c) p volume := by
      simpa [← ofReal_norm, Real.norm_of_nonneg hc, one_div] using (eLpNorm_indicator_const' (c := c) hS hμ hp).symm
    _ ≤ _ := by
      apply eLpNorm_mono_enorm
      intro x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc]
        exact ENNReal.ofReal_le_ofReal (h x hx)
      · simp [indicator_of_notMem hx]

lemma affineDiff {d : ℕ} (a : AffineMap ℝ (E d) ℝ) (x y : E d) :
    a y - a x = a.linear (y - x) := by
  have h := a.map_vadd x (y - x)
  simp only [vadd_eq_add, sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma affineCont {d : ℕ} (a : AffineMap ℝ (E d) ℝ) : Continuous a := by
  have he : (a : E d → ℝ) = fun x => a.linear.toContinuousLinearMap x + a 0 := funext fun x => by
    simpa using a.map_vadd (0 : E d) x
  rw [he]
  exact a.linear.toContinuousLinearMap.continuous.add continuous_const

lemma selectionBound {d : ℕ} {ι : Type} [Fintype ι] {F : E d → ℝ}
    (a : ι → AffineMap ℝ (E d) ℝ) (hF : Continuous F) (ha : ∀ x, ∃ i, F x = a i x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |F y - F x| ≤ B * ‖y - x‖ := by
  classical
  let K : ι → ℝ := fun i => ‖(a i).linear.toContinuousLinearMap‖
  refine ⟨2 * ∑ i, K i, by positivity, ?_⟩
  intro x y
  let r := ‖y - x‖
  let J : ι → Set ℝ := fun i => Icc (a i x - K i * r) (a i x + K i * r)
  have hcover : F '' Metric.closedBall x r ⊆ ⋃ i, J i := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := ha z
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hzr : ‖z - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzi : |a i z - a i x| ≤ K i * r := by
      rw [affineDiff]
      exact ((a i).linear.toContinuousLinearMap.le_opNorm (z - x)).trans (by gcongr)
    change a i x - K i * r ≤ F z ∧ F z ≤ a i x + K i * r
    rw [hi]
    exact ⟨by linarith [(abs_le.mp hzi).1], by linarith [(abs_le.mp hzi).2]⟩
  have hball : IsPreconnected (Metric.closedBall x r) := (convex_closedBall x r).isPreconnected
  have hx : F x ∈ F '' Metric.closedBall x r := ⟨x, by simp [r], rfl⟩
  have hy : F y ∈ F '' Metric.closedBall x r := ⟨y, by simp [r, dist_eq_norm], rfl⟩
  have hseg : Icc (min (F x) (F y)) (max (F x) (F y)) ⊆ F '' Metric.closedBall x r := by
    rcases le_total (F x) (F y) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using (hball.image F hF.continuousOn).ordConnected.out hx hy
    · simpa only [min_eq_right h, max_eq_left h] using (hball.image F hF.continuousOn).ordConnected.out hy hx
  have hv : volume (Icc (min (F x) (F y)) (max (F x) (F y))) ≤ ∑ i, volume (J i) :=
    (measure_mono (hseg.trans hcover)).trans (measure_iUnion_fintype_le volume _)
  rw [Real.volume_Icc, max_sub_min_eq_abs] at hv
  simp only [J, Real.volume_Icc, show ∀ z k : ℝ, z + k - (z - k) = 2 * k by intros; ring] at hv
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at hv
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ∑ i : ι, 2 * (K i * r))).mp hv
  rw [Finset.mul_sum, Finset.sum_mul]
  simpa only [mul_assoc, abs_sub_comm] using hreal

lemma selectionLocal {d : ℕ} {ι : Type} [Finite ι] {F : E d → ℝ}
    (a : ι → AffineMap ℝ (E d) ℝ) (hF : Continuous F) (ha : ∀ x, ∃ i, F x = a i x)
    {S : Set (E d)} (hS : IsPreconnected S) {x : E d} (hx : x ∈ S)
    (hsep : ∀ i j, a i ≠ a j → ∀ y ∈ S, a i y ≠ a j y) :
    ∃ i, EqOn F (a i) S := by
  classical
  obtain ⟨i, hi⟩ := ha x
  let U : Set (E d) := {y | F y = a i y}
  let V : Set (E d) := ⋃ j : {j // a j ≠ a i}, {y | F y = a j y}
  have hU : IsClosed U := isClosed_eq hF (affineCont _)
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j => isClosed_eq hF (affineCont _)
  have hUV : S ⊆ U ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := ha y
    by_cases hij : a j = a i
    · exact Or.inl (hj.trans (congrArg (fun g : AffineMap ℝ (E d) ℝ => g y) hij))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, hj⟩)
  have he : S ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hiy, hjy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hjy
    exact hsep j i j.property y hy (hj.symm.trans hiy)
  refine ⟨i, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS U V hU hV hUV he with h | h
  · exact h
  · have hx' : x ∈ S ∩ (U ∩ V) := ⟨hx, hi, h hx⟩
    simp [he] at hx'

lemma supportExt {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    {F : E d → ℝ} (hF : IsPiecewiseAffine F) :
    ∃ (G : E d → ℝ) (n : ℕ) (a : (Fin n ⊕ (Unit ⊕ (Fin d × Bool))) × Bool → AffineMap ℝ (E d) ℝ) (R : ℝ),
      Continuous G ∧ EqOn G F Ω ∧ (∀ x, ∃ i, G x = a i x) ∧ (∀ x, R < ‖x‖ → G x = 0) := by
  classical
  obtain ⟨hFc, n, P, a, hcover, hpieces⟩ := hF
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : E d)
  have hR (x : E d) (hx : x ∈ Ω) : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
  have hcompact : IsCompact (Metric.closedBall (0 : E d) R₀) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (hcompact.image hFc).bddAbove
  obtain ⟨N, hN⟩ := (hcompact.image hFc).bddBelow
  let A := max (max M (-N)) 0 + max R₀ 0
  let T (x : E d) := max 0 (A - ‖x.ofLp‖)
  let G (x : E d) := min (max (F x) (-T x)) (T x)
  let b : Fin d → AffineMap ℝ (E d) ℝ := fun k => (PiLp.proj 2 (fun _ : Fin d => ℝ) k).toLinearMap.toAffineMap
  let a' : Fin n ⊕ (Unit ⊕ (Fin d × Bool)) → AffineMap ℝ (E d) ℝ :=
    Sum.elim a (Sum.elim (fun _ => 0) (fun kb => AffineMap.const ℝ (E d) A + if kb.2 then b kb.1 else -b kb.1))
  let K : ℝ≥0 := (↑d : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hK (x : Fin d → ℝ) : ‖WithLp.toLp 2 x‖ ≤ (K : ℝ) * ‖x‖ := by
    have hh := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul x 0
    simpa [K, dist_eq_norm] using hh
  refine ⟨G, n, fun (i, s) => if s then a' i else -a' i, (K : ℝ) * A, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous T := continuous_const.max (continuous_const.sub (PiLp.continuous_ofLp 2 _).norm)
    exact (hFc.max hT.neg).min hT
  · intro x hx
    have hnorm : ‖x.ofLp‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le x)
    have hM' := hM (mem_image_of_mem F (hR₀ hx))
    have hN' := hN (mem_image_of_mem F (hR₀ hx))
    have hT₁ : F x ≤ T x := by
      apply le_max_of_le_right
      dsimp [A]
      linarith [le_max_left (max M (-N)) 0, le_max_left M (-N), le_max_left R₀ 0, hR x hx]
    have hT₂ : -T x ≤ F x := by
      rw [neg_le]
      apply le_max_of_le_right
      dsimp [A]
      linarith [le_max_left (max M (-N)) 0, le_max_right M (-N), le_max_left R₀ 0, hR x hx]
    simp [G, max_eq_left hT₂, min_eq_left hT₁]
  · intro x
    have hx : x ∈ ⋃ i, P i := by rw [hcover]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have heF : F x = a j x := (hpieces j).2 hj
    have hT : ∃ k : Unit ⊕ (Fin d × Bool), T x = a' (Sum.inr k) x := by
      by_cases h : A - ‖x.ofLp‖ ≤ 0
      · exact ⟨Sum.inl (), max_eq_left h⟩
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k : Fin d => ‖x.ofLp k‖₊)
      have hh : ‖x.ofLp‖ = |x.ofLp k| := by
        change (↑‖x.ofLp‖₊ : ℝ) = _
        rw [Pi.nnnorm_def, hk]
        exact Real.norm_eq_abs _
      by_cases hk0 : 0 ≤ x.ofLp k
      · refine ⟨Sum.inr (k, false), ?_⟩
        rw [show T x = A - ‖x.ofLp‖ from max_eq_right (le_of_lt (not_le.mp h)), hh, abs_of_nonneg hk0]
        change A - x.ofLp k = A + -(x.ofLp k)
        ring
      · refine ⟨Sum.inr (k, true), ?_⟩
        rw [show T x = A - ‖x.ofLp‖ from max_eq_right (le_of_lt (not_le.mp h)), hh, abs_of_neg (lt_of_not_ge hk0)]
        change A - -x.ofLp k = A + x.ofLp k
        ring
    obtain ⟨k, hk⟩ := hT
    rcases min_choice (max (F x) (-T x)) (T x) with h | h
    · rcases max_choice (F x) (-T x) with h' | h'
      · exact ⟨(Sum.inl j, true), h.trans (h'.trans heF)⟩
      · exact ⟨(Sum.inr k, false), h.trans (h'.trans (congrArg Neg.neg hk))⟩
    · exact ⟨(Sum.inr k, true), h.trans hk⟩
  · intro x hx
    have hnx := hK x.ofLp
    have hAx : A ≤ ‖x.ofLp‖ := by
      by_contra! hlt
      exact (not_lt_of_ge (hnx.trans (mul_le_mul_of_nonneg_left hlt.le K.coe_nonneg))) hx
    simp [G, T, max_eq_left (sub_nonpos.mpr hAx)]

lemma slab {d : ℕ} (l : E d →L[ℝ] ℝ) (hl : l ≠ 0) (b R A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
      volume {x : E d | ‖x‖ ≤ R ∧ |l x + b| ≤ A * t} ≤ C * ENNReal.ofReal t := by
  classical
  have hv' : ∃ v, l v ≠ 0 := by
    by_contra! hh
    exact hl (ContinuousLinearMap.ext hh)
  obtain ⟨v, hv⟩ := hv'
  let w := (l v)⁻¹ • v
  have hw : l w = 1 := by simp [w, hv]
  let K := l.toLinearMap.ker
  let L : E d ≃ₗ[ℝ] ℝ × K :=
    { toFun := fun x => (l x, ⟨x - l x • w, by simp [K, hw]⟩)
      invFun := fun y => (y.2 : E d) + y.1 • w
      left_inv := by intro x; simp
      right_inv := by
        rintro ⟨r, x⟩
        have hx : l (x : E d) = 0 := x.property
        apply Prod.ext
        · simp [hx, hw]
        · apply Subtype.ext
          simp [hx, hw]
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp only [map_add, Prod.snd_add, Submodule.coe_add, add_smul]
          abel
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp [smul_sub, smul_smul] }
  let e := L.toContinuousLinearEquiv
  let μ : Measure (ℝ × K) := Measure.map e volume
  let ν : Measure (ℝ × K) := (volume : Measure ℝ).prod (volume : Measure K)
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have : ν.IsAddHaarMeasure := by dsimp [ν]; infer_instance
  let c := μ.addHaarScalarFactor ν
  have heq : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  let T : Set K := Metric.closedBall 0 (R + ‖l‖ * R * ‖w‖)
  refine ⟨(c : ℝ≥0∞) * volume T * ENNReal.ofReal (2 * A), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (isCompact_closedBall _ _).measure_lt_top) ENNReal.ofReal_lt_top
  intro t ht
  let I := Icc (-b - A*t) (-b + A*t)
  have hmeas : MeasurableSet (I ×ˢ T) := measurableSet_Icc.prod measurableSet_closedBall
  calc
    _ ≤ volume (e ⁻¹' (I ×ˢ T)) := by
      apply measure_mono
      rintro x ⟨hx, hlx⟩
      refine ⟨?_, ?_⟩
      · change l x ∈ Icc _ _
        have := abs_le.mp hlx
        constructor <;> linarith
      · rw [show T = Metric.closedBall 0 _ by rfl, Metric.mem_closedBall, dist_zero_right]
        change ‖x - l x • w‖ ≤ _
        calc
          _ ≤ ‖x‖ + ‖l x • w‖ := norm_sub_le _ _
          _ ≤ _ := by
            rw [norm_smul]
            gcongr
            exact (l.le_opNorm x).trans (by gcongr)
    _ = μ (I ×ˢ T) := (Measure.map_apply e.continuous.measurable hmeas).symm
    _ = _ := by
      rw [heq, Measure.smul_apply]
      change (c : ℝ≥0∞) * ((volume : Measure ℝ).prod (volume : Measure K)) (I ×ˢ T) = _
      rw [Measure.prod_prod, show I = Icc _ _ by rfl, Real.volume_Icc]
      rw [show -b + A*t - (-b - A*t) = (2*A)*t by ring, ENNReal.ofReal_mul (by positivity)]
      ac_rfl

lemma bulk {d : ℕ} {ι : Type} [Fintype ι] (a : ι → AffineMap ℝ (E d) ℝ) (R : ℝ) :
    ∃ (S : ℝ → Set (E d)) (D : ℝ≥0∞), D < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
      MeasurableSet (S t) ∧ volume (S t) ≤ D * ENNReal.ofReal t ∧
      ∀ x ∉ S t, ‖x‖ ≤ R → ∀ i j, (a i - a j).linear = 0 ∨
      ‖(a i-a j).linear.toContinuousLinearMap‖ * (3*t) < |(a i-a j) x| := by
  classical
  let b (ij : ι × ι) := a ij.1 - a ij.2
  let l (ij : ι × ι) := (b ij).linear.toContinuousLinearMap
  let U (ij : ι × ι) (t : ℝ) := if l ij = 0 then ∅ else
    {x : E d | ‖x‖ ≤ R ∧ |l ij x + b ij 0| ≤ (‖l ij‖*3)*t}
  have hU (ij : ι × ι) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
      volume (U ij t) ≤ C * ENNReal.ofReal t := by
    by_cases h : l ij = 0
    · exact ⟨0, by simp, fun t ht => by simp [U, h]⟩
    · simpa only [U, if_neg h] using slab (l ij) h (b ij 0) R (‖l ij‖*3) (by positivity)
  choose C hC using hU
  refine ⟨fun t => ⋃ ij, U ij t, ∑ ij, C ij, ENNReal.sum_lt_top.mpr (fun ij _ => (hC ij).1), ?_⟩
  intro t ht
  refine ⟨MeasurableSet.iUnion (fun ij => ?_), ?_, ?_⟩
  · unfold U
    split_ifs
    · exact MeasurableSet.empty
    · exact ((isClosed_le continuous_norm continuous_const).inter (isClosed_le
        ((l _).continuous.add continuous_const).abs continuous_const)).measurableSet
  · rw [Finset.sum_mul]
    exact (measure_iUnion_fintype_le volume _).trans (Finset.sum_le_sum (fun ij _ => (hC ij).2 t ht))
  · intro x hx hxR i j
    by_cases h : l (i,j) = 0
    · left
      ext y
      exact congrArg (fun f : E d →L[ℝ] ℝ => f y) h
    · right
      have hxU : x ∉ U (i,j) t := fun hh => hx (mem_iUnion.mpr ⟨(i,j), hh⟩)
      simp only [U, if_neg h, mem_ofPred_eq, hxR, true_and, not_le] at hxU
      have he : (a i-a j) x = l (i,j) x + b (i,j) 0 := by simpa [l, b] using (a i-a j).map_vadd (0 : E d) x
      rw [he]
      simpa only [mul_assoc] using hxU

lemma memLpCompact {d : ℕ} {G : E d → ℝ} {R : ℝ} (hG : Continuous G) (hGz : ∀ x, R < ‖x‖ → G x = 0)
    (p : ℝ≥0∞) : MemLp G p volume := by
  have hS : IsCompact (Metric.closedBall (0 : E d) R) := isCompact_closedBall _ _
  have hSupp : HasCompactSupport G := HasCompactSupport.intro hS (fun x hx => hGz x (by simpa using hx))
  obtain ⟨M, hM⟩ := (hS.image hG.norm).bddAbove
  exact hSupp.memLp_of_bound hG.aestronglyMeasurable (max 0 M) (Eventually.of_forall fun x => by
    by_cases h : ‖x‖ ≤ R
    · exact (hM (mem_image_of_mem (fun x => ‖G x‖) (by simpa using h))).trans (le_max_right _ _)
    · simp [hGz x (lt_of_not_ge h)])

lemma diff3 {d : ℕ} (F : E d → ℝ) (h x : E d) :
    ((fwdDiff h)^[3]) F x =
      ((F (x+h+h+h) - F (x+h+h)) - (F (x+h+h) - F (x+h))) -
        ((F (x+h+h) - F (x+h)) - (F (x+h) - F x)) := rfl

lemma diffLocal {d : ℕ} {F : E d → ℝ} (a : AffineMap ℝ (E d) ℝ) {x h : E d} {t : ℝ}
    (ht : 0 ≤ t) (hh : ‖h‖ ≤ t) (he : EqOn F a (Metric.closedBall x (3*t))) :
    ((fwdDiff h)^[3]) F x = 0 := by
  have h₀ : x ∈ Metric.closedBall x (3*t) := by simpa using (by positivity : 0 ≤ 3*t)
  have h₁ : x+h ∈ Metric.closedBall x (3*t) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith
  have h₂ : x+h+h ∈ Metric.closedBall x (3*t) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    linarith [norm_add_le h h]
  have h₃ : x+h+h+h ∈ Metric.closedBall x (3*t) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    linarith [norm_add_le h (h+h), norm_add_le h h]
  rw [diff3, he h₃, he h₂, he h₁, he h₀]
  simp only [affineDiff, add_sub_cancel_left, sub_self]

lemma diffVan {d : ℕ} {F : E d → ℝ} {R : ℝ} (hF : ∀ x, R < ‖x‖ → F x = 0)
    {h x : E d} (hh : ‖h‖ ≤ 1) (hx : R + 3 < ‖x‖) : ((fwdDiff h)^[3]) F x = 0 := by
  have hb (y : E d) : ‖y‖ ≤ ‖y + h‖ + ‖h‖ := by simpa using norm_sub_le (y+h) h
  simp [diff3, hF x (by linarith), hF (x+h) (by linarith [hb x]),
    hF (x+h+h) (by linarith [hb x, hb (x+h)]), hF (x+h+h+h) (by linarith [hb x, hb (x+h), hb (x+h+h)])]

lemma diffBound {d : ℕ} {F : E d → ℝ} {B : ℝ} (hF : ∀ x y, |F y - F x| ≤ B * ‖y - x‖)
    {h x : E d} {t : ℝ} (hB : 0 ≤ B) (hh : ‖h‖ ≤ t) :
    |((fwdDiff h)^[3]) F x| ≤ (4*B)*t := by
  have hb (y : E d) : |F (y+h) - F y| ≤ B*t := by
    simpa only [add_sub_cancel_left] using (hF y (y+h)).trans (by simpa using mul_le_mul_of_nonneg_left hh hB)
  have hsub (a b : ℝ) : |a-b| ≤ |a| + |b| := by simpa only [Real.norm_eq_abs] using norm_sub_le a b
  rw [diff3]
  refine (hsub _ _).trans ?_
  linarith [hsub (F (x+h+h+h) - F (x+h+h)) (F (x+h+h) - F (x+h)),
    hsub (F (x+h+h) - F (x+h)) (F (x+h) - F x), hb x, hb (x+h), hb (x+h+h)]

lemma sep {d : ℕ} {a b : AffineMap ℝ (E d) ℝ} {x : E d} {t : ℝ}
    (hab : a ≠ b) (hn : (a-b).linear = 0 ∨ ‖(a-b).linear.toContinuousLinearMap‖ * (3*t) < |(a-b) x|) :
    ∀ y ∈ Metric.closedBall x (3*t), a y ≠ b y := by
  intro y hy he
  have hzero : (a-b) y = 0 := sub_eq_zero.mpr he
  have hlin := affineDiff (a-b) x y
  rw [hzero, zero_sub] at hlin
  rcases hn with hz | hl
  · have hx : (a-b) x = 0 := by rwa [hz, LinearMap.zero_apply, neg_eq_zero] at hlin
    apply hab
    ext z
    have hq := affineDiff (a-b) x z
    simp only [hx, hz, LinearMap.zero_apply, sub_zero] at hq
    exact sub_eq_zero.mp hq
  · have hnorm : ‖y-x‖ ≤ 3*t := by simpa [dist_eq_norm] using hy
    have hh := ((a-b).linear.toContinuousLinearMap.le_opNorm (y-x)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    change |(a-b).linear (y-x)| ≤ _ at hh
    rw [← hlin, abs_neg] at hh
    exact (not_lt_of_ge hh) hl

lemma dyadicSmall (j : ℕ) : 0 < (2 : ℝ) ^ (-(j : ℝ)) ∧ (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr (Nat.cast_nonneg j))

set_option maxHeartbeats 2000000 in
lemma globalUpper {d : ℕ} {ι : Type} [Fintype ι] (a : ι → AffineMap ℝ (E d) ℝ) {G : E d → ℝ} {R : ℝ}
    (hGc : Continuous G) (hGa : ∀ x, ∃ i, G x = a i x) (hGz : ∀ x, R < ‖x‖ → G x = 0)
    {p q : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : s < 1 + (p⁻¹).toReal ∨ (s = 1 + (p⁻¹).toReal ∧ q = ⊤)) : IsGlobalBesov p q s G := by
  obtain ⟨B, hB, hb⟩ := selectionBound a hGc hGa
  obtain ⟨S, D, hD, hS⟩ := bulk a (R+3)
  have hα : (p⁻¹).toReal ≤ 1 := by
    have hh : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hh
  have hs3 : s < (3 : ℝ) := by rcases hs with h | ⟨h, _⟩ <;> linarith
  refine ⟨memLpCompact hGc hGz p, 3, by simpa using hs3, ?_⟩
  let C := ENNReal.ofReal (4*B) * D ^ (p⁻¹).toReal
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hD.ne)
  refine upperSeq (a := s - (1 + (p⁻¹).toReal)) hC hq ?_ ?_
  · intro j
    let t := (2 : ℝ) ^ (-(j : ℝ))
    obtain ⟨ht, ht1⟩ := dyadicSmall j
    obtain ⟨_, hvol, hsep⟩ := hS t ht.le
    have hh (h : E d) (hh : ‖h‖ ≤ t) :
        eLpNorm (((fwdDiff h)^[3]) G) p volume ≤ ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * C := by
      have hz : ∀ x ∉ S t, ((fwdDiff h)^[3]) G x = 0 := by
        intro x hx
        by_cases hxR : ‖x‖ ≤ R + 3
        · obtain ⟨i, hi⟩ := selectionLocal a hGc hGa (convex_closedBall x (3*t)).isPreconnected
            (x := x) (by simp [show 0 ≤ 3*t by positivity])
            (fun i j hij => sep hij (hsep x hx hxR i j))
          exact diffLocal (a i) ht.le hh hi
        · exact diffVan hGz (hh.trans ht1) (lt_of_not_ge hxR)
      calc
        _ ≤ ENNReal.ofReal (4*B*t) * volume (S t) ^ (p⁻¹).toReal :=
          indicatorUpper p (by positivity) (fun x _ => diffBound hb hB hh) hz
        _ ≤ ENNReal.ofReal (4*B*t) * (D * ENNReal.ofReal t) ^ (p⁻¹).toReal :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hvol ENNReal.toReal_nonneg)
        _ = _ := normScale p D (4*B) t ht.le (by positivity)
    have hsup : (⨆ h : {v : E d // ‖v‖ ≤ t}, eLpNorm (((fwdDiff h.1)^[3]) G) p volume) ≤
        ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * C := iSup_le fun h => hh h.1 h.2
    calc
      dyadicTerm p s 3 G j ≤ ENNReal.ofReal ((2 : ℝ) ^ (s * j)) * (ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * C) :=
        mul_le_mul' (le_refl (ENNReal.ofReal ((2 : ℝ) ^ (s * j)))) hsup
      _ = _ := by rw [← mul_assoc, scaleDyadic s (1 + (p⁻¹).toReal) j]
  · simpa only [sub_lt_zero, sub_eq_zero] using hs

lemma box {d : ℕ} (i : Fin d) (z : E d) (a b r : ℝ) :
    volume {x : E d | a ≤ x.ofLp i - z.ofLp i ∧ x.ofLp i - z.ofLp i ≤ b ∧
      ∀ k : Fin d, k ≠ i → |x.ofLp k - z.ofLp k| ≤ r} =
      ENNReal.ofReal (b-a) * ENNReal.ofReal (2*r) ^ (d-1) := by
  classical
  let L : Fin d → ℝ := fun k => z.ofLp k + if k = i then a else -r
  let U : Fin d → ℝ := fun k => z.ofLp k + if k = i then b else r
  have h : {x : E d | a ≤ x.ofLp i - z.ofLp i ∧ x.ofLp i - z.ofLp i ≤ b ∧
      ∀ k : Fin d, k ≠ i → |x.ofLp k - z.ofLp k| ≤ r} = WithLp.ofLp ⁻¹' Icc L U := by
    ext x
    constructor
    · rintro ⟨ha, hb, hrest⟩
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases hk : k = i
      · subst k; simp [L]; linarith
      · have := (abs_le.mp (hrest k hk)).1; simp [L, hk]; linarith
      · subst k; simp [U]; linarith
      · have := (abs_le.mp (hrest k hk)).2; simp [U, hk]; linarith
    · rintro ⟨hl, hu⟩
      have hl' := hl i
      have hu' := hu i
      simp [L, U] at hl' hu'
      refine ⟨by linarith, by linarith, fun k hk => abs_le.mpr ?_⟩
      have hl'' := hl k
      have hu'' := hu k
      simp [L, U, hk] at hl'' hu''
      constructor <;> linarith
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hfirst : U i - L i = b-a := by simp [U, L]
  rw [hfirst]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (2*r)), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  · simp
  · intro k hk
    have hki := (Finset.mem_erase.mp hk).1
    simp [L, U, hki, sub_neg_eq_add, two_mul]

lemma boxInside {d : ℕ} {Ω : Set (E d)} {z : E d} (ho : IsOpen Ω) (hz : z ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E d, (∀ k : Fin d, |x.ofLp k - z.ofLp k| < r) → x ∈ Ω := by
  have hO : IsOpen ((WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' Ω) := ho.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO z.ofLp (by simpa using hz)
  refine ⟨r, hr, fun x hx => ?_⟩
  have hm : x.ofLp ∈ Metric.ball z.ofLp r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    simpa only [Real.dist_eq] using hx
  simpa using hsub hm

lemma lastDiff {d : ℕ} {F : E d → ℝ} (h x : E d) (m : ℕ)
    (hz : ∀ k : ℕ, k < m → F (x + k • h) = 0) :
    ((fwdDiff h)^[m]) F x = F (x + m • h) := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ]
  have hh : ∑ k ∈ Finset.range m, ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • F (x + k • h) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz k (Finset.mem_range.mp hk), smul_zero]
  rw [hh]
  simp

lemma hinge {d : ℕ} (i : Fin d) (z : E d) :
    IsPiecewiseAffine (fun x : E d => max 0 (x.ofLp i - z.ofLp i)) := by
  let l : E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  let a : AffineMap ℝ (E d) ℝ := l.toLinearMap.toAffineMap - AffineMap.const ℝ (E d) (z.ofLp i)
  have hcont : Continuous (fun x : E d => x.ofLp i - z.ofLp i) := l.continuous.sub continuous_const
  refine ⟨continuous_const.max hcont, 2, ![{x | a x ≤ 0}, {x | -a x ≤ 0}], ![0, a], ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : a x ≤ 0
    · exact ⟨0, h⟩
    · exact ⟨1, neg_nonpos.mpr (le_of_not_ge h)⟩
  · intro j
    fin_cases j
    · exact ⟨⟨1, fun _ => a, by simp⟩, fun x hx => max_eq_left hx⟩
    · exact ⟨⟨1, fun _ => -a, by simp⟩, fun x hx => max_eq_right (neg_nonpos.mp hx)⟩

lemma lowerDiff {d : ℕ} {Ω : Set (E d)} {z : E d} {G : E d → ℝ}
    (i : Fin d) (hG : EqOn G (fun x => max 0 (x.ofLp i - z.ofLp i)) Ω)
    (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hΩ : ∀ x : E d, (∀ k : Fin d, |x.ofLp k - z.ofLp k| < r) → x ∈ Ω)
    (m : ℕ) (hm : 0 < m) (hδm : (m : ℝ) * δ < r)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ h : E d, ‖h‖ ≤ t ∧ ∃ S : Set (E d), MeasurableSet S ∧
      (volume S = (ENNReal.ofReal (δ/4) * ENNReal.ofReal r ^ (d-1)) * ENNReal.ofReal t) ∧
      ∀ x ∈ S, (δ/4)*t ≤ |((fwdDiff h)^[m]) G x| := by
  classical
  let w := δ*t
  have hw : 0 < w := mul_pos hδ ht
  have hwt : w ≤ t := mul_le_of_le_one_left ht.le hδ1
  have hwr : (m : ℝ) * w < r :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le ht1) (Nat.cast_nonneg m)).trans_lt hδm
  let h : E d := PiLp.single 2 i w
  let a := (1/4 - (m : ℝ)) * w
  let b := (1/2 - (m : ℝ)) * w
  let S : Set (E d) := {x | a ≤ x.ofLp i - z.ofLp i ∧ x.ofLp i - z.ofLp i ≤ b ∧
      ∀ k : Fin d, k ≠ i → |x.ofLp k - z.ofLp k| ≤ r/2}
  refine ⟨h, by simpa [h, abs_of_pos hw] using hwt, S, ?_, ?_, ?_⟩
  · have hc (k : Fin d) : Continuous fun x : E d => x.ofLp k - z.ofLp k :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).sub continuous_const
    have he : S = ({x | a ≤ x.ofLp i - z.ofLp i} ∩ {x | x.ofLp i - z.ofLp i ≤ b}) ∩
        ⋂ k : Fin d, ⋂ _ : k ≠ i, {x | |x.ofLp k - z.ofLp k| ≤ r/2} := by ext x; simp [S, and_assoc]
    rw [he]
    exact ((isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const)).measurableSet.inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (isClosed_le (hc k).abs continuous_const).measurableSet)
  · have hb : b - a = (δ/4)*t := by dsimp [a, b, w]; ring
    change volume {x : E d | _} = _
    rw [box i z a b (r/2), hb, show 2 * (r / 2) = r by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ δ/4)]
    ac_rfl
  · rintro x ⟨hxa, hxb, hxrest⟩
    have hcoord (k : ℕ) (l : Fin d) : (x + k • h).ofLp l - z.ofLp l =
        (x.ofLp l - z.ofLp l) + (k : ℝ) * (if l = i then w else 0) := by
      simp [h, PiLp.single_apply, eq_comm, nsmul_eq_mul]
      ring
    have hci (k : ℕ) : (x + k • h).ofLp i - z.ofLp i = x.ofLp i - z.ofLp i + (k : ℝ)*w := by
      simpa using hcoord k i
    have hmem (k : ℕ) (hk : k ≤ m) : x + k • h ∈ Ω := by
      apply hΩ
      intro l
      by_cases hli : l = i
      · subst l
        rw [hci]
        apply abs_lt.mpr
        have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
        have hmp : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hkp : 0 ≤ (k : ℝ)*w := by positivity
        have hkl : (k : ℝ)*w ≤ (m : ℝ)*w := mul_le_mul_of_nonneg_right hkm hw.le
        have hwp : w ≤ (m : ℝ)*w := by nlinarith
        dsimp [a, b] at hxa hxb
        constructor <;> nlinarith
      · rw [hcoord]
        simpa [hli] using (hxrest l hli).trans_lt (by linarith : r/2 < r)
    have hzero (k : ℕ) (hk : k < m) : G (x + k • h) = 0 := by
      rw [hG (hmem k hk.le)]
      change max 0 ((x + k • h).ofLp i - z.ofLp i) = 0
      rw [hci]
      apply max_eq_left
      have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      have hkw := mul_le_mul_of_nonneg_right hkm hw.le
      dsimp [b] at hxb
      nlinarith
    rw [lastDiff h x m hzero, hG (hmem m le_rfl)]
    change (δ/4)*t ≤ |max 0 ((x + m • h).ofLp i - z.ofLp i)|
    rw [hci, abs_of_nonneg (le_max_left _ _)]
    apply le_max_of_le_right
    dsimp [a] at hxa
    have he : (δ/4)*t = w/4 := by dsimp [w]; ring
    rw [he]
    linarith

set_option maxHeartbeats 2000000 in
lemma hingeLower {d : ℕ} {Ω : Set (E d)} {z : E d} {G : E d → ℝ} (i : Fin d)
    (ho : IsOpen Ω) (hz : z ∈ Ω) (hG : EqOn G (fun x => max 0 (x.ofLp i - z.ofLp i)) Ω)
    {p q : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 0 < s)
    (hGlobal : IsGlobalBesov p q s G) : s < 1 + (p⁻¹).toReal ∨ (s = 1 + (p⁻¹).toReal ∧ q = ⊤) := by
  obtain ⟨r, hr, hΩ⟩ := boxInside ho hz
  obtain ⟨_, m, hm, hseq⟩ := hGlobal
  have hm0 : 0 < m := Nat.cast_pos.mp (hs.trans hm)
  let δ := min 1 (r / (2*(m : ℝ)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδm : (m : ℝ)*δ < r := by
    have hmR : (m : ℝ)*δ ≤ (m : ℝ) * (r / (2*(m : ℝ))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have e : (m : ℝ) * (r / (2*(m : ℝ))) = r / 2 := by field_simp
    rw [e] at hmR
    linarith
  let D := ENNReal.ofReal (δ/4) * ENNReal.ofReal r ^ (d-1)
  have hD0 : 0 < D := by positivity
  have hDt : D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  let C := ENNReal.ofReal (δ/4) * D ^ (p⁻¹).toReal
  have hC0 : 0 < C := ENNReal.mul_pos (by positivity) (ENNReal.rpow_pos (p := (p⁻¹).toReal) hD0 hDt.ne).ne'
  have hCt : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hDt.ne)
  have hl (j : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ ((s - (1 + (p⁻¹).toReal)) * j)) * C ≤ dyadicTerm p s m G j := by
    let t := (2 : ℝ) ^ (-(j : ℝ))
    obtain ⟨ht, ht1⟩ := dyadicSmall j
    obtain ⟨h, hh, S, hS, hv, hbound⟩ := lowerDiff i hG r δ hr hδ (min_le_left _ _) hΩ m hm0 hδm t ht ht1
    have hv' : volume S ≠ 0 := ne_of_gt (by rw [hv]; exact ENNReal.mul_pos hD0.ne' (by positivity))
    have hk := indicatorLower p (ne_of_gt (zero_lt_one.trans_le hp)) (by positivity : 0 ≤ (δ/4)*t) hS hv' hbound
    rw [hv, normScale p D (δ/4) t ht.le (by positivity)] at hk
    let u (v : {v : E d // ‖v‖ ≤ t}) : ℝ≥0∞ := eLpNorm (((fwdDiff v.1)^[m]) G) p volume
    have hsup : ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * C ≤ ⨆ v, u v :=
      hk.trans (le_iSup u ⟨h, hh⟩)
    calc
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (s * j)) * ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal))) * C :=
        congrArg (fun x : ℝ≥0∞ => x * C) (scaleDyadic s (1 + (p⁻¹).toReal) j).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (s * j)) * (ENNReal.ofReal (t ^ (1 + (p⁻¹).toReal)) * C) := mul_assoc _ _ _
      _ ≤ dyadicTerm p s m G j := mul_le_mul' (le_refl (ENNReal.ofReal ((2 : ℝ) ^ (s * j)))) hsup
  simpa only [sub_lt_zero, sub_eq_zero] using lowerSeq hC0 hCt hq hl hseq

end OMA.MoBesov

open OMA.MoBesov

theorem OMA.solution : type_of% @OMA.S_mo_476983.main := by
  intro d hd Ω hB hne ho hc hr p q s hp hq hs
  constructor
  · intro hinc
    obtain ⟨z, hz⟩ := hne
    let i : Fin d := ⟨0, hd⟩
    let F : E d → ℝ := fun x => max 0 (x.ofLp i - z.ofLp i)
    have hPW : Ω.domRestrict F ∈ PW Ω := ⟨F, hinge i z, rfl⟩
    obtain ⟨G, hG, he⟩ := hinc hPW
    exact hingeLower i ho hz (fun x hx => congrFun he ⟨x,hx⟩) hp hq hs hG
  · intro hgood f hf
    obtain ⟨F, hF, rfl⟩ := hf
    obtain ⟨G, n, a, R, hGc, he, hGa, hGz⟩ := supportExt hd hB hF
    exact ⟨G, globalUpper a hGc hGa hGz hp hq hgood, funext fun x => he x.2⟩
