import OMAStatements.S_mo_195686

namespace OMA.P195686

open MeasureTheory Filter Topology Set Metric OMA.S_mo_195686
open scoped ComplexConjugate

private structure Ext (c : ℝ × ℝ → Circle) where
  x : ℝ
  u : Circle

private lemma eqE {c : ℝ × ℝ → Circle} {a b : Ext c} (hx : a.x = b.x) (hu : a.u = b.u) :
    a = b := by cases a; cases b; congr

private lemma c_mul (x y : Circle) : ((x * y : Circle) : ℂ) = (x : ℂ) * (y : ℂ) := rfl

private def mkC (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma coe_mkC (z : ℂ) (hz : ‖z‖ = 1) : (mkC z hz : ℂ) = z := rfl

private lemma c_inv (z : Circle) : ((z⁻¹ : Circle) : ℂ) = conj (z : ℂ) := by
  have hne : (z : ℂ) ≠ 0 := fun h => by have := Circle.norm_coe z; rw [h, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ hne (by rw [← c_mul, mul_inv_cancel, Complex.mul_conj', Circle.norm_coe]; norm_num)

private lemma c_enorm (z : Circle) : ‖(z : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]

private lemma mconj {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : Measurable f) :
    Measurable fun x => conj (f x) := Complex.continuous_conj.measurable.comp hf

private lemma int1 {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)

private lemma c_shift {c : ℝ × ℝ → Circle}
    (hc : ∀ x y z, c (x, y) * c (x + y, z) = c (x, y + z) * c (y, z)) (x a s : ℝ) :
    (c (x, a) : ℂ) * conj (c (x, s) : ℂ) = (c (x + s, a - s) : ℂ) * conj (c (s, a - s) : ℂ) := by
  have h := hc x s (a - s); rw [add_sub_cancel] at h
  have h' : c (x, a) * (c (x, s))⁻¹ = c (x + s, a - s) * (c (s, a - s))⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm (c (s, a - s))⁻¹, ← mul_assoc,
      eq_mul_inv_iff_mul_eq, mul_comm (c (x + s, a - s)), h]
  rw [← c_inv, ← c_inv, ← c_mul, ← c_mul]; exact congrArg Subtype.val h'

private noncomputable def shiftCoc (c : ℝ × ℝ → Circle) (f : ℝ → Circle) : ℝ × ℝ → Circle :=
  fun p => c p * (f p.1)⁻¹ * (f p.2)⁻¹ * f (p.1 + p.2)

private lemma coc_shift {c : ℝ × ℝ → Circle} {f : ℝ → Circle}
    (hc : IsBorel2Cocycle c) (hf : Measurable fun x => (f x : ℂ)) :
    IsBorel2Cocycle (shiftCoc c f) := by
  refine ⟨?_, fun x y z => ?_⟩
  · rw [show (fun p => (shiftCoc c f p : ℂ)) = fun p =>
        (c p : ℂ) * conj (f p.1 : ℂ) * conj (f p.2 : ℂ) * (f (p.1 + p.2) : ℂ) from funext fun p => by
      change ((c p * (f p.1)⁻¹ * (f p.2)⁻¹ * f (p.1 + p.2) : Circle) : ℂ) = _; simp only [c_mul, c_inv]]
    exact ((hc.1.mul (mconj (hf.comp measurable_fst))).mul
      (mconj (hf.comp measurable_snd))).mul (hf.comp (measurable_fst.add measurable_snd))
  · dsimp [shiftCoc]; rw [add_assoc]
    calc _ = (c (x, y) * c (x + y, z)) * (f (x + y) * (f (x + y))⁻¹) *
            (f x)⁻¹ * (f y)⁻¹ * (f z)⁻¹ * f (x + (y + z)) := by ac_rfl
      _ = (c (x, y + z) * c (y, z)) * (f (y + z) * (f (y + z))⁻¹) *
            (f x)⁻¹ * (f y)⁻¹ * (f z)⁻¹ * f (x + (y + z)) := by rw [hc.2 x y z, mul_inv_cancel, mul_inv_cancel]
      _ = _ := by ac_rfl

private lemma small_l1_shift {g : ℝ × ℝ → ℂ} (hg : MemLp g 1 (volume : Measure (ℝ × ℝ))) :
    ∃ δ > 0, ∀ h : ℝ, |h| < δ → ∫⁻ p : ℝ × ℝ, ‖g (p.1 + h, p.2) - g p‖ₑ < ENNReal.ofReal (1 / 2) := by
  let N (f : ℝ × ℝ → ℂ) := eLpNorm f 1 (volume : Measure (ℝ × ℝ))
  let q := ENNReal.ofReal (1 / 6)
  have hq : q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨φ, hφs, hφle, hφc, hφm⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 6)).ne'
  obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let S : Set (ℝ × ℝ) := closedBall 0 (|R| + 2)
  have hSf : volume S ≠ ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) (|R| + 2)).measure_lt_top.ne
  set η : ℝ := 1 / (6 * ((volume S).toReal + 1))
  obtain ⟨δ, hδ, huc⟩ := uniformContinuous_iff.mp (hφs.uniformContinuous_of_continuous hφc) η (by positivity)
  refine ⟨min 1 δ, lt_min one_pos hδ, fun h hh => ?_⟩
  have hh1 : ‖h‖ < 1 := by simpa using hh.trans_le (min_le_left 1 δ)
  have hhδ : ‖h‖ < δ := by simpa using hh.trans_le (min_le_right 1 δ)
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + h, p.2)) volume volume :=
    (measurePreserving_add_right volume h).prod (MeasurePreserving.id volume)
  let gs := g ∘ fun p : ℝ × ℝ => (p.1 + h, p.2)
  let φs := φ ∘ fun p : ℝ × ℝ => (p.1 + h, p.2)
  have hga := hg.aestronglyMeasurable; have hφa := hφm.aestronglyMeasurable
  have h1 : N (gs - φs) ≤ q := by
    rwa [show gs - φs = (g - φ) ∘ _ from rfl, show N ((g - φ) ∘ _) = N (g - φ) from eLpNorm_comp_measurePreserving (hga.sub hφa) hmp]
  have h3 : N (φ - g) ≤ q := by
    rwa [show φ - g = -(g - φ) from by ext; simp, show N (-(g - φ)) = N (g - φ) from eLpNorm_neg _ _ _]
  have h2 : N (φs - φ) < q := by
    rw [show N (φs - φ) = ∫⁻ p, ‖(φs - φ) p‖ₑ from eLpNorm_one_eq_lintegral_enorm]
    have hle : ∫⁻ p, ‖(φs - φ) p‖ₑ ≤ ∫⁻ p, S.indicator (fun _ => ENNReal.ofReal η) p :=
      lintegral_mono fun p => by
        change ‖φ (p.1 + h, p.2) - φ p‖ₑ ≤ _
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (by simpa [dist_eq_norm] using huc (by rw [dist_eq_norm, Prod.norm_def]; simpa using hhδ)))
        · rw [indicator_of_notMem hp]
          have hout : ∀ u : ℝ × ℝ, dist p u < 1 → u ∉ tsupport φ := fun u hu hm => hp <|
            mem_closedBall.mpr (by linarith [dist_triangle p u 0, mem_closedBall.mp (hR hm), le_abs_self R])
          rw [image_eq_zero_of_notMem_tsupport (hout p (by simp)),
            image_eq_zero_of_notMem_tsupport (hout (p.1 + h, p.2) (by rw [dist_eq_norm, Prod.norm_def]; simpa using hh1)),
            sub_self, enorm_zero]
    rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const] at hle
    exact hle.trans_lt (by
      rw [← ENNReal.ofReal_toReal hSf, ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by
        dsimp [η]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith))
  have hm1 := (hga.comp_measurePreserving hmp).sub (hφa.comp_measurePreserving hmp)
  have hm2 := (hφa.comp_measurePreserving hmp).sub hφa
  have hsum : N (gs - g) < ENNReal.ofReal (1 / 2) := calc
    N (gs - g) = N ((gs - φs) + ((φs - φ) + (φ - g))) := by congr 1; ext; simp
    _ ≤ N (gs - φs) + N ((φs - φ) + (φ - g)) := eLpNorm_add_le hm1 (hm2.add (hφa.sub hga)) le_rfl
    _ ≤ N (gs - φs) + (N (φs - φ) + N (φ - g)) := add_le_add le_rfl (eLpNorm_add_le hm2 (hφa.sub hga) le_rfl)
    _ < q + (q + q) := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hq h1) h1
        (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hq h3) h2 h3)
    _ = ENNReal.ofReal (1 / 2) := by
        dsimp [q]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [show N (gs - g) = ∫⁻ p, ‖g (p.1 + h, p.2) - g p‖ₑ from eLpNorm_one_eq_lintegral_enorm] at hsum
  exact hsum

open intervalIntegral in
private lemma local_split_real {a : ℝ → ℝ → ℝ} (ham : Measurable fun p : ℝ × ℝ => a p.1 p.2)
    (hab : ∀ x y, ‖a x y‖ ≤ Real.pi) {r : ℝ} (hr : 0 < r)
    (hac : ∀ x y z, |x| < 3 * r → |y| < 3 * r → |z| < 3 * r → a x y + a (x + y) z = a x (y + z) + a y z) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ x y, |x| < r → |y| < r → a x y = f x + f y - f (x + y) := by
  have hint : ∀ {u : ℝ → ℝ}, Measurable u → (∀ t, ‖u t‖ ≤ Real.pi) → ∀ p q, IntervalIntegrable u volume p q :=
    fun hum hub _ _ => intervalIntegrable_iff.mpr <| IntegrableOn.mono_set
      (Integrable.mono' (integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne) (C := Real.pi))
        hum.aestronglyMeasurable (ae_of_all _ hub)) uIoc_subset_uIcc
  have har : ∀ x p q, IntervalIntegrable (fun t => a x t) volume p q := fun x => hint (by fun_prop) (hab x)
  have hal : ∀ y p q, IntervalIntegrable (fun u => a u y) volume p q := fun y => hint (by fun_prop) (fun u => hab u y)
  let Ga x := ∫ t in (0 : ℝ)..r, a x t
  let Ha x := ∫ u in (0 : ℝ)..x, a u r
  refine ⟨fun x => (Ga x - Ha x) / r, ?_, fun x y hx hy => ?_⟩
  · have h1 : Measurable Ga := by
      rw [show Ga = fun x => ∫ t, a x t ∂(volume.restrict (Ioc 0 r)) from funext fun _ => integral_of_le hr.le]
      exact (ham.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 r))).measurable
    exact (h1.sub (continuous_primitive (hal r) 0).measurable).div_const r
  · have hI1 : r * a x y + Ga (x + y) = (∫ u in y..(y + r), a x u) + Ga y := by
      have hc1 : ∫ t in (0 : ℝ)..r, (a x y + a (x + y) t) = ∫ t in (0 : ℝ)..r, (a x (y + t) + a y t) :=
        integral_congr fun t ht => by
          rw [uIcc_of_le hr.le] at ht
          exact hac x y t (by linarith) (by linarith) (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
      rwa [integral_add intervalIntegrable_const (har (x + y) 0 r), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, integral_add (by simpa using (har x (y + 0) (y + r)).comp_add_left y) (har y 0 r),
        integral_comp_add_left (fun u => a x u) y, add_zero] at hc1
    have hI2 : Ha (x + y) - Ha x - Ha y = (∫ u in y..(y + r), a x u) - Ga x := by
      have hc2 : ∫ t in (0 : ℝ)..y, (a (x + t) r - a t r) = ∫ t in (0 : ℝ)..y, (a x (t + r) - a x t) :=
        integral_congr fun t ht => by
          have hta : |t| < 3 * r := abs_lt.mpr (by rcases mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [abs_lt.mp hy])
          linarith [hac x t r (by linarith) hta (by rw [abs_of_pos hr]; linarith)]
      rw [integral_sub (by simpa using (hal r (x + 0) (x + y)).comp_add_left x) (hal r 0 y),
        integral_sub (by simpa using (har x (0 + r) (y + r)).comp_add_right r) (har x 0 y),
        integral_comp_add_left (fun u => a u r) x, integral_comp_add_right (fun u => a x u) r, add_zero, zero_add] at hc2
      dsimp [Ga, Ha]
      linarith [integral_add_adjacent_intervals (hal r 0 x) (hal r x (x + y)),
        integral_add_adjacent_intervals (har x 0 r) (har x r (y + r)),
        integral_add_adjacent_intervals (har x 0 y) (har x y (y + r))]
    dsimp only; rw [← add_div, ← sub_div, eq_div_iff hr.ne']; linarith

private lemma global_split {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) {s : ℝ}
    (hs : 0 < s) (hloc : ∀ x y, |x| < 2 * s → |y| < 2 * s → c (x, y) = 1) :
    ∃ G : ℝ → Circle, Measurable (fun x => (G x : ℂ)) ∧
      ∀ x y, c (x, y) = (G x)⁻¹ * (G y)⁻¹ * G (x + y) := by
  have h00 : c (0, 0) = 1 := hloc 0 0 (by simpa) (by simpa)
  have h0l : ∀ y, c (0, y) = 1 := fun y => by
    have h := hc.2 0 0 y; simp only [zero_add] at h; exact (mul_right_cancel h.symm).trans h00
  have h0r : ∀ x, c (x, 0) = 1 := fun x => by
    have h := hc.2 x 0 0; simp only [add_zero] at h; exact (mul_left_cancel h).trans h00
  have hneg : ∀ x, c (x, -x) = c (-x, x) := fun x => by
    have h := hc.2 x (-x) x; rwa [add_neg_cancel, neg_add_cancel, h0l, h0r, mul_one, one_mul] at h
  let _ : Group (Ext c) :=
    { one := ⟨0, 1⟩
      mul := fun a b => ⟨a.x + b.x, a.u * b.u * c (a.x, b.x)⟩
      inv := fun a => ⟨-a.x, a.u⁻¹ * (c (a.x, -a.x))⁻¹⟩
      mul_assoc := fun a b d => eqE (add_assoc _ _ _) (by
        change a.u * b.u * c (a.x, b.x) * d.u * c (a.x + b.x, d.x) = a.u * (b.u * d.u * c (b.x, d.x)) * c (a.x, b.x + d.x)
        calc _ = a.u * b.u * d.u * (c (a.x, b.x) * c (a.x + b.x, d.x)) := by ac_rfl
          _ = _ := by rw [hc.2]; ac_rfl)
      one_mul := fun a => eqE (zero_add _) (by change 1 * a.u * c (0, a.x) = a.u; simp [h0l])
      mul_one := fun a => eqE (add_zero _) (by change a.u * 1 * c (a.x, 0) = a.u; simp [h0r])
      inv_mul_cancel := fun a => eqE (neg_add_cancel _) (by
        change a.u⁻¹ * (c (a.x, -a.x))⁻¹ * a.u * c (-a.x, a.x) = 1
        rw [← hneg, mul_right_comm a.u⁻¹, mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel]) }
  have hmx : ∀ a b : Ext c, (a * b).x = a.x + b.x := fun _ _ => rfl
  have hzx : ∀ (a : Ext c) (k : ℤ), (a ^ k).x = (k : ℝ) * a.x := fun a k => by
    induction k using Int.induction_on with
    | zero => simp; rfl
    | succ n ih => rw [zpow_add_one, hmx, ih]; push_cast; ring
    | pred n ih => rw [zpow_sub_one, hmx, ih]; change ((-n : ℤ) : ℝ) * a.x + -a.x = _; push_cast; ring
  let g₀ : Ext c := ⟨s, 1⟩
  have hs2 : |s| < 2 * s := by rw [abs_of_pos hs]; linarith
  have hcm : ∀ t, |t| < 2 * s → Commute g₀ ⟨t, 1⟩ := fun t ht =>
    eqE (add_comm s t) (by change 1 * 1 * c (s, t) = 1 * 1 * c (t, s); rw [hloc s t hs2 ht, hloc t s ht hs2])
  let φ (x : ℝ) : Ext c := g₀ ^ ⌊x / s⌋ * ⟨x - ⌊x / s⌋ * s, 1⟩
  have hφx : ∀ x, (φ x).x = x := fun x => by
    dsimp [φ]; rw [hmx, hzx]; change (⌊x / s⌋ : ℝ) * s + (x - ⌊x / s⌋ * s) = x; ring
  have hrem : ∀ z, 0 ≤ z - (⌊z / s⌋ : ℝ) * s ∧ z - (⌊z / s⌋ : ℝ) * s < s := fun z =>
    ⟨by linarith [(le_div_iff₀ hs).mp (Int.floor_le (z / s))],
     by linarith [(div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z / s))]⟩
  have hfl : ∀ z (k : ℤ), (k : ℝ) * s ≤ z → z < ((k : ℝ) + 1) * s → ⌊z / s⌋ = k := fun z k h1 h2 =>
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hs).mpr h1, (div_lt_iff₀ hs).mpr h2⟩
  have hφa : ∀ x y, φ (x + y) = φ x * φ y := fun x y => by
    set kx := ⌊x / s⌋; set ky := ⌊y / s⌋
    set tx := x - (kx : ℝ) * s; set ty := y - (ky : ℝ) * s
    obtain ⟨htx0, htx1⟩ := hrem x; obtain ⟨hty0, hty1⟩ := hrem y
    have htxa : |tx| < 2 * s := by rw [abs_of_nonneg htx0]; linarith
    have htya : |ty| < 2 * s := by rw [abs_of_nonneg hty0]; linarith
    have hprod : φ x * φ y = g₀ ^ (kx + ky) * ⟨tx + ty, 1⟩ := by
      dsimp [φ]; change g₀ ^ kx * ⟨tx, 1⟩ * (g₀ ^ ky * ⟨ty, 1⟩) = _
      rw [mul_assoc (g₀ ^ kx), ← mul_assoc (⟨tx, 1⟩ : Ext c), ((hcm tx htxa).zpow_left ky).symm.eq,
        mul_assoc (g₀ ^ ky), ← mul_assoc (g₀ ^ kx), ← zpow_add]
      congr 1; exact eqE rfl (by change 1 * 1 * c (tx, ty) = 1; rw [hloc tx ty htxa htya]; simp)
    rw [hprod]
    by_cases hlt : tx + ty < s
    · dsimp [φ]; rw [hfl (x + y) (kx + ky) (by push_cast; linarith) (by push_cast; linarith)]
      congr 2; push_cast; linarith
    · push Not at hlt; dsimp [φ]
      rw [hfl (x + y) (kx + ky + 1) (by push_cast; linarith) (by push_cast; linarith),
        zpow_add_one, mul_assoc, show x + y - ((kx + ky + 1 : ℤ) : ℝ) * s = tx + ty - s by push_cast; linarith]
      congr 1; exact eqE (by change s + (tx + ty - s) = tx + ty; ring)
        (by change 1 * 1 * c (s, tx + ty - s) = 1
            rw [hloc s (tx + ty - s) hs2 (by rw [abs_of_nonneg (by linarith)]; linarith)]; simp)
  refine ⟨fun x => (φ x).u, ?_, fun x y => ?_⟩
  · rw [show (fun x : ℝ => ((φ x).u : ℂ)) = fun x =>
      ((g₀ ^ ⌊x / s⌋).u : ℂ) * (c ((⌊x / s⌋ : ℝ) * s, x - (⌊x / s⌋ : ℝ) * s) : ℂ) from funext fun x => by
        dsimp [φ]; change (((g₀ ^ ⌊x / s⌋).u * 1 * c ((g₀ ^ ⌊x / s⌋).x, x - ⌊x / s⌋ * s) : Circle) : ℂ) = _
        rw [mul_one, hzx]; rfl]
    have hflm := Int.measurable_floor.comp (measurable_id.div_const s)
    have hflr := ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp hflm).mul_const s
    exact ((measurable_from_top (f := fun k : ℤ => ((g₀ ^ k).u : ℂ))).comp hflm).mul
      (hc.1.comp (hflr.prodMk (measurable_id.sub hflr)))
  · have h := congrArg Ext.u (hφa x y)
    change (φ (x + y)).u = (φ x).u * (φ y).u * c ((φ x).x, (φ y).x) at h
    rw [hφx, hφx] at h; dsimp only; rw [h]
    calc c (x, y) = ((φ x).u⁻¹ * (φ x).u) * ((φ y).u⁻¹ * (φ y).u) * c (x, y) := by simp
      _ = _ := by ac_rfl

end OMA.P195686

open OMA.P195686 OMA.S_mo_195686 MeasureTheory Filter Topology Set in
open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_195686.main := by
  intro c hc
  let C (p : ℝ × ℝ) : ℂ := c p
  have hcm : Measurable C := hc.1
  have hcr : ∀ x y, Measurable fun t : ℝ => C (x, y + t) := fun x y =>
    hcm.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let I x := ∫ t, C (x, t) ∂μ
  have hIm : Measurable I := (hcm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  let Φ x y := C (x, y) * I (x + y) * conj (I x) * conj (I y)
  let J x a := ∫ s, C (x + s, a - s) * conj (C (s, a - s)) ∂μ
  have hJ : ∀ x a, J x a = C (x, a) * conj (I x) := fun x a => by
    change (∫ s, C (x + s, a - s) * conj (C (s, a - s)) ∂μ) = _
    rw [show (fun s => C (x + s, a - s) * conj (C (s, a - s))) =
        fun s => C (x, a) * conj (C (x, s)) from funext fun s => (c_shift hc.2 x a s).symm,
      integral_const_mul, ← integral_conj]
  have hΦ : ∀ x y, Φ x y = ∫ t, J x (y + t) * J y t ∂μ := fun x y => by
    simp only [hJ]
    rw [show (fun t => C (x, y + t) * conj (I x) * (C (y, t) * conj (I y))) =
        fun t => (C (x, y) * C (x + y, t)) * (conj (I x) * conj (I y)) from funext fun t => by
          have hcoc : C (x, y) * C (x + y, t) = C (x, y + t) * C (y, t) := by
            simpa only [C, ← c_mul] using congrArg Subtype.val (hc.2 x y t)
          rw [hcoc]; ring,
      integral_mul_const, integral_const_mul]; dsimp [Φ, I]; ring
  have hJn : ∀ x a, ‖J x a‖ ≤ 1 := fun x a =>
    (norm_integral_le_integral_norm _).trans_eq (by simp [C, Circle.norm_coe])
  have hJs : ∀ x a, ‖J x a - 1‖ₑ ≤ ∫⁻ s, ‖C (x + s, a - s) - C (s, a - s)‖ₑ ∂μ := fun x a => by
    let u s := C (x + s, a - s); let v s := C (s, a - s)
    have hmi : Measurable fun s => u s * conj (v s) :=
      (hcm.comp ((measurable_const.add measurable_id).prodMk (measurable_const.sub measurable_id))).mul
        (mconj (hcm.comp (measurable_id.prodMk (measurable_const.sub measurable_id))))
    calc ‖J x a - 1‖ₑ = ‖∫ s, (u s - v s) * conj (v s) ∂μ‖ₑ := by
          change ‖(∫ s, u s * conj (v s) ∂μ) - 1‖ₑ = _
          rw [show (1 : ℂ) = ∫ _s, (1 : ℂ) ∂μ by simp,
            ← integral_sub (int1 hmi fun _ => by simp [u, v, C, Circle.norm_coe]) (integrable_const 1)]
          congr 2; funext s
          have hv : v s * conj (v s) = 1 := by simp [v, C, Complex.mul_conj', Circle.norm_coe]
          linear_combination hv
      _ ≤ ∫⁻ s, ‖(u s - v s) * conj (v s)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = _ := by congr 1; funext s; rw [enorm_mul, RCLike.enorm_conj, c_enorm, mul_one]
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  let g := K.indicator C
  have hgm : Measurable g := hcm.indicator hKm
  have hgmLp : MemLp g 1 (volume : Measure (ℝ × ℝ)) := ⟨hgm.aestronglyMeasurable, by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hle : ∫⁻ p, ‖g p‖ₑ ≤ ∫⁻ p, K.indicator (fun _ => (1 : ENNReal)) p :=
      lintegral_mono fun p => by
        by_cases hp : p ∈ K
        · simp only [g, indicator_of_mem hp, C, c_enorm, le_refl]
        · simp only [g, indicator_of_notMem hp, enorm_zero, zero_le]
    rw [lintegral_indicator hKm, setLIntegral_const, one_mul] at hle
    exact hle.trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  let D h := ∫⁻ p : ℝ × ℝ, ‖g (p.1 + h, p.2) - g p‖ₑ
  have hK : ∀ a b, |a| < 1 → |b| < 1 → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, (s + a, b + t - s) ∈ K :=
    fun a b ha hb s hs t ht => ⟨⟨by linarith [hs.1, (abs_lt.mp ha).1], by linarith [hs.2, (abs_lt.mp ha).2]⟩,
      ⟨by linarith [ht.1, hs.2, (abs_lt.mp hb).1], by linarith [ht.2, hs.1, (abs_lt.mp hb).2]⟩⟩
  have hbd : ∀ x y, |x| < 1 → |y| < 1 → ∫⁻ t, ‖J x (y + t) - 1‖ₑ ∂μ ≤ D x := fun x y hx hy => by
    let F t s := ‖g (s + x, y + t - s) - g (s, y + t - s)‖ₑ
    calc ∫⁻ t, ‖J x (y + t) - 1‖ₑ ∂μ
        ≤ ∫⁻ t, ∫⁻ s, F t s ∂μ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          refine (hJs x (y + t)).trans_eq (lintegral_congr_ae ?_)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have h1 := hK x y hx hy s hs t ht
          have h2 : (s, y + t - s) ∈ K := by simpa using hK 0 y (by norm_num) hy s hs t ht
          simp only [F, g, indicator_of_mem h1, indicator_of_mem h2, add_comm x s]
      _ = ∫⁻ s, ∫⁻ t, F t s ∂μ ∂μ := lintegral_lintegral_swap (by dsimp [F]; fun_prop : Measurable fun p : ℝ × ℝ => F p.1 p.2).aemeasurable
      _ ≤ ∫⁻ s, (∫⁻ v : ℝ, ‖g (s + x, v) - g (s, v)‖ₑ) ∂μ := lintegral_mono fun s => by
          rw [← lintegral_add_right_eq_self (fun v : ℝ => ‖g (s + x, v) - g (s, v)‖ₑ) (y - s),
            show (fun t : ℝ => F t s) = fun t => ‖g (s + x, t + (y - s)) - g (s, t + (y - s))‖ₑ from
              funext fun _ => by dsimp [F]; ring_nf]
          exact setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ s : ℝ, ∫⁻ v : ℝ, ‖g (s + x, v) - g (s, v)‖ₑ := setLIntegral_le_lintegral _ _
      _ = D x := (lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ => ‖g (p.1 + x, p.2) - g p‖ₑ).aemeasurable).symm
  obtain ⟨δ, hδ, hD⟩ := small_l1_shift hgmLp
  let R := min 1 δ
  have hR : 0 < R := lt_min one_pos hδ
  have hΦs : ∀ x y, |x| < R → |y| < R → ‖Φ x y - 1‖ < 1 := fun x y hx hy => by
    have hcy : Measurable fun t : ℝ => C (y, t) := by simpa using hcr y 0
    have hpi : Integrable (fun t => J x (y + t) * J y t) μ :=
      int1 (by simp only [hJ]; exact ((hcr x y).mul measurable_const).mul (hcy.mul measurable_const)) fun t => by
        rw [norm_mul]; exact mul_le_one₀ (hJn _ _) (norm_nonneg _) (hJn _ _)
    have hm1 : Measurable fun t => ‖J x (y + t) - 1‖ₑ := by
      simp only [hJ]; exact (((hcr x y).mul measurable_const).sub measurable_const).enorm
    have hlt : ‖Φ x y - 1‖ₑ < ENNReal.ofReal 1 := calc
      ‖Φ x y - 1‖ₑ = ‖∫ t, (J x (y + t) * J y t - 1) ∂μ‖ₑ := by rw [integral_sub hpi (integrable_const 1), hΦ]; simp
      _ ≤ ∫⁻ t, ‖J x (y + t) * J y t - 1‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t, (‖J x (y + t) - 1‖ₑ + ‖J y t - 1‖ₑ) ∂μ := lintegral_mono fun t => by
          rw [show J x (y + t) * J y t - 1 = (J x (y + t) - 1) * J y t + (J y t - 1) by ring]
          refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [enorm_mul]
          exact mul_le_of_le_one_right zero_le (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hJn _ _))
      _ = (∫⁻ t, ‖J x (y + t) - 1‖ₑ ∂μ) + ∫⁻ t, ‖J y t - 1‖ₑ ∂μ := lintegral_add_left hm1 _
      _ ≤ D x + D y := by
          have hb2 := hbd y 0 (hy.trans_le (min_le_left 1 δ)) (by norm_num); simp only [zero_add] at hb2
          exact add_le_add (hbd x y (hx.trans_le (min_le_left 1 δ)) (hy.trans_le (min_le_left 1 δ))) hb2
      _ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
          ENNReal.add_lt_add (hD x (hx.trans_le (min_le_right 1 δ))) (hD y (hy.trans_le (min_le_right 1 δ)))
      _ = ENNReal.ofReal 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [← ofReal_norm] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hlt
  let b (x : ℝ) : Circle :=
    if h : I x ≠ 0 then mkC (I x / (‖I x‖ : ℂ)) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)])
    else 1
  have hbm : Measurable fun x => (b x : ℂ) := by
    rw [show (fun x => (b x : ℂ)) = fun x => if I x ≠ 0 then I x / (‖I x‖ : ℂ) else 1 from
      funext fun x => by dsimp [b]; split_ifs <;> rfl]
    exact Measurable.ite ((measurableSet_singleton (0 : ℂ)).compl.preimage hIm) (by fun_prop) measurable_const
  let c' := shiftCoc c b
  have hc' : IsBorel2Cocycle c' := coc_shift hc hbm
  let a x y := Complex.arg (c' (x, y) : ℂ)
  have hae : ∀ x y, Complex.exp ((a x y : ℂ) * Complex.I) = (c' (x, y) : ℂ) := fun x y => by
    simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (c' (x, y) : ℂ)
  have has : ∀ x y, |x| < R → |y| < R → |a x y| < Real.pi / 2 := fun x y hx hy => by
    have hsm := hΦs x y hx hy
    have hΦne : Φ x y ≠ 0 := fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at hsm; norm_num at hsm
    have hre : 0 < (Φ x y).re := by
      have := Complex.abs_re_le_norm (Φ x y - 1); rw [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_lt.mp (this.trans_lt hsm)).1]
    have hbv : ∀ u, I u ≠ 0 → (b u : ℂ) = I u / (‖I u‖ : ℂ) := fun u hu => by dsimp [b]; rw [dif_pos hu]; rfl
    have hc'eq : (c' (x, y) : ℂ) = ((‖Φ x y‖⁻¹ : ℝ) : ℂ) * Φ x y := by
      have hn : ‖Φ x y‖ = ‖I (x + y)‖ * ‖I x‖ * ‖I y‖ := by dsimp [Φ, C]; simp [Circle.norm_coe]
      change ((c (x, y) * (b x)⁻¹ * (b y)⁻¹ * b (x + y) : Circle) : ℂ) = _
      rw [c_mul, c_mul, c_mul, c_inv, c_inv, hbv _ (fun h => hΦne (by simp [Φ, h])),
        hbv _ (fun h => hΦne (by simp [Φ, h])), hbv _ (fun h => hΦne (by simp [Φ, h]))]
      simp only [map_div₀, Complex.conj_ofReal, hn]; dsimp [Φ, C]; push_cast; ring
    rw [show a x y = Complex.arg (Φ x y) by
      dsimp [a]; rw [hc'eq, Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hΦne))], abs_lt]
    exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre), Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  let r := R / 6
  have hr_eq : r = R / 6 := rfl
  have hac : ∀ x y z, |x| < 3 * r → |y| < 3 * r → |z| < 3 * r → a x y + a (x + y) z = a x (y + z) + a y z :=
    fun x y z hx hy hz => by
      set u := a x y + a (x + y) z; set v := a x (y + z) + a y z
      have h1 : Complex.exp ((u : ℂ) * Complex.I) = Complex.exp ((v : ℂ) * Complex.I) := by
        dsimp [u, v]; push_cast; simp only [add_mul, Complex.exp_add, hae]
        simpa only [← c_mul] using congrArg Subtype.val (hc'.2 x y z)
      have h2 : Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((u - v : ℝ) : ℂ) * Complex.I = (u : ℂ) * Complex.I - (v : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
      have hΔk : u - v = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at him; linarith
      have hΔa : |u - v| < 2 * Real.pi := by
        have h1 := has x y (by linarith) (by linarith)
        have h2 := has (x + y) z ((abs_add_le x y).trans_lt (by linarith)) (by linarith)
        have h3 := has x (y + z) (by linarith) ((abs_add_le y z).trans_lt (by linarith))
        have h4 := has y z (by linarith) (by linarith)
        rw [abs_lt] at h1 h2 h3 h4 ⊢; dsimp [u, v]; constructor <;> linarith
      have hk0 : k = 0 := by
        by_contra hkne
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        rw [hΔk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hΔa; nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul] at hΔk; linarith
  obtain ⟨f₀, hf₀m, hf₀e⟩ := local_split_real (a := a) (Complex.measurable_arg.comp hc'.1)
    (fun _ _ => Complex.abs_arg_le_pi _) (by positivity : 0 < r) hac
  let e (θ : ℝ) := mkC (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I θ)
  let F x := b x * e (f₀ x)
  have hFm : Measurable fun x => (F x : ℂ) := by
    rw [show (fun x => (F x : ℂ)) = fun x => (b x : ℂ) * Complex.exp ((f₀ x : ℂ) * Complex.I) from funext fun _ => rfl]
    fun_prop
  let c₁ := shiftCoc c F
  have hc₁l : ∀ x y, |x| < 2 * (r / 2) → |y| < 2 * (r / 2) → c₁ (x, y) = 1 := fun x y hx hy => by
    set x1 := e (f₀ x); set x2 := e (f₀ y); set x3 := e (f₀ (x + y))
    have hce : c' (x, y) = x1 * x2 * x3⁻¹ := by
      apply Subtype.ext
      rw [← hae x y, hf₀e x y (by linarith) (by linarith), c_mul, c_mul, c_inv]
      simp only [x1, x2, x3, e, coe_mkC]; rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    have : c₁ (x, y) = c' (x, y) * x1⁻¹ * x2⁻¹ * x3 := by dsimp [c₁, c', F, shiftCoc, x1, x2, x3]; simp only [mul_inv]; ac_rfl
    rw [this, hce]
    calc _ = (x1 * x1⁻¹) * (x2 * x2⁻¹) * (x3⁻¹ * x3) := by ac_rfl
      _ = 1 := by simp
  obtain ⟨G, hGm, hG⟩ := global_split (coc_shift hc hFm) (by positivity : 0 < r / 2) hc₁l
  refine ⟨fun x => F x * (G x)⁻¹, ?_, fun x y => ?_⟩
  · rw [show (fun x => ((F x * (G x)⁻¹ : Circle) : ℂ)) = fun x => (F x : ℂ) * conj (G x : ℂ) from
      funext fun _ => by rw [c_mul, c_inv]]
    exact hFm.mul (mconj hGm)
  · have h := hG x y; dsimp [c₁, shiftCoc] at h
    apply eq_of_mul_inv_eq_one; dsimp only; simp only [mul_inv, inv_inv]
    calc _ = (c (x, y) * (F x)⁻¹ * (F y)⁻¹ * F (x + y)) * G x * G y * (G (x + y))⁻¹ := by ac_rfl
      _ = ((G x)⁻¹ * G x) * ((G y)⁻¹ * G y) * (G (x + y) * (G (x + y))⁻¹) := by rw [h]; ac_rfl
      _ = 1 := by simp
