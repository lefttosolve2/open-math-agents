import OMAStatements.S_mo_269868
namespace OMA.X_mo_269868

open OMA.S_mo_269868
open Set Metric MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff

private theorem localCutoff {n : ℕ} (K : Fin n → Set Plane)
    (hK : ∀ i, IsCompact (K i)) (hD : Pairwise (fun i j => Disjoint (K i) (K j)))
    (i : Fin n) :
    ∃ b : SPlane, (∀ x ∈ K i, b x = 1) ∧
      ∀ j, j ≠ i → ∀ x ∈ K j, b x = 0 := by
  classical
  rcases (K i).eq_empty_or_nonempty with hi | hi
  · exact ⟨0, by simp [hi], by simp⟩
  obtain ⟨R, hR⟩ := (hK i).isBounded.subset_ball (0 : Plane)
  let C : Set Plane := ⋃ j : {j : Fin n // j ≠ i}, K j.val
  let U : Set Plane := ball 0 R ∩ Cᶜ
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun j => (hK j.val).isClosed)
  have hU : IsOpen U := isOpen_ball.inter hC.isOpen_compl
  have hs : K i ⊆ U := by
    intro x hx
    refine ⟨hR hx, ?_⟩
    change x ∉ ⋃ j : {j : Fin n // j ≠ i}, K j.val
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hD j.prop.symm) hx hj
  obtain ⟨f, hf, hdf, hfr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨y, hy, hymin⟩ := (hK i).exists_isMinOn hi hdf.continuous.continuousOn
  have hp : 0 < f y := lt_of_le_of_ne (hfr ⟨y, rfl⟩).1
    (Ne.symm (Function.mem_support.mp (by rw [hf]; exact hs hy)))
  let g : Plane → ℂ := fun x => (Real.smoothTransition (f x / f y) : ℂ)
  have hzero {x} (hx : x ∉ U) : g x = 0 := by
    have hfx : f x = 0 := Function.notMem_support.mp (by rw [hf]; exact hx)
    simp [g, hfx, Real.smoothTransition.zero_of_nonpos]
  have hgs : HasCompactSupport g := by
    apply (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hxu : x ∈ U := by
      by_contra h
      exact (Function.mem_support.mp hx) (hzero h)
    exact ball_subset_closedBall hxu.1
  have hgd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (hdf.div_const (f y)))
  refine ⟨hgs.toSchwartzMap hgd, ?_, ?_⟩
  · intro x hx
    change g x = 1
    simp [g, Real.smoothTransition.one_of_one_le ((one_le_div hp).2 (hymin hx))]
  · intro j hj x hx
    change g x = 0
    exact hzero (fun h => h.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩))

private theorem separateByConstants {n : ℕ} (K : Fin n → Set Plane)
    (hK : ∀ i, IsCompact (K i)) (hD : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ b : SPlane, ∀ i x, x ∈ K i → b x = (i.val : ℂ) := by
  classical
  choose b hb hz using fun i => localCutoff K hK hD i
  refine ⟨∑ i, (i.val : ℂ) • b i, ?_⟩
  intro i x hx
  rw [SchwartzMap.sum_apply, Finset.sum_eq_single i]
  · simp [hb i x hx]
  · intro j _ hji
    simp [hz j i (Ne.symm hji) x hx]
  · simp

private theorem smallBump (q : Plane) (hq : q ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : SPlane, b 0 = 1 ∧ b q = 0 ∧ ∀ x, ‖(𝓕 b) x‖ < ε := by
  classical
  let r := min (‖q‖ / 2) (min (1 / 2) (ε / (2 * (Real.pi + 1))))
  have hr : 0 < r := lt_min (half_pos (norm_pos_iff.mpr hq))
    (lt_min (by norm_num) (div_pos hε (by positivity)))
  have hrq : r ≤ ‖q‖ := (min_le_left _ _).trans (half_le_self (norm_nonneg _))
  have hr1 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε / (2 * (Real.pi + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : r ^ 2 * Real.pi < ε := by
    have h₁ : r ^ 2 ≤ r := by nlinarith
    have h₂ : r * (2 * (Real.pi + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hrε
    have h₃ : r ^ 2 * Real.pi ≤ r * Real.pi :=
      mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le
    nlinarith [mul_pos hr Real.pi_pos]
  let a : ContDiffBump (0 : Plane) := ⟨r / 2, r, half_pos hr, by linarith⟩
  let g : Plane → ℂ := fun x => (a x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp a.contDiff
  have hgc : HasCompactSupport g :=
    a.hasCompactSupport.comp_left (g := Complex.ofRealCLM) Complex.ofRealCLM.map_zero
  let b : SPlane := hgc.toSchwartzMap hg
  refine ⟨b, ?_, ?_, ?_⟩
  · change (a 0 : ℂ) = 1
    simp [a.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]
  · change (a q : ℂ) = 0
    simp [a.zero_of_le_dist (by simpa [a, dist_zero_right] using hrq)]
  · intro x
    have hi : ∫ y, ‖b y‖ ≤ (volume : Measure Plane).real (closedBall 0 r) := by
      let u : Plane → ℝ := (closedBall (0 : Plane) r).indicator (fun _ => 1)
      have hu : Integrable u := (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (isCompact_closedBall (0 : Plane) r).measure_lt_top.ne)
      have hle : ∀ y, ‖b y‖ ≤ u y := by
        intro y
        change ‖(a y : ℂ)‖ ≤ u y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a.nonneg]
        by_cases hy : y ∈ closedBall (0 : Plane) r
        · rw [show u y = 1 from indicator_of_mem hy _]
          exact a.le_one
        · rw [show u y = 0 from indicator_of_notMem hy _]
          exact (a.zero_of_le_dist (not_le.mp (fun hh => hy hh)).le).le
      calc
        ∫ y, ‖b y‖ ≤ ∫ y, u y := integral_mono b.integrable.norm hu hle
        _ = _ := by rw [integral_indicator isClosed_closedBall.measurableSet]; simp
    have hv : (volume : Measure Plane).real (closedBall 0 r) = r ^ 2 * Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    exact (norm_fourier_apply_le_toLp_one b x).trans_lt (by
      rw [norm_toLp_one]
      exact hi.trans_lt (hv ▸ hbound))

private theorem fourierSeparates (q : Plane) (hq : q ≠ 0) :
    SeparatesCompacts ((𝓕 : SPlane → SPlane) '' {f | f 0 = f q}) := by
  classical
  intro n K hK hD
  obtain ⟨b, hb⟩ := separateByConstants K hK hD
  let g : SPlane := 𝓕⁻ b
  let c : ℂ := g 0 - g q
  let ε : ℝ := 1 / (4 * (1 + ‖c‖))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a, ha0, haq, ha⟩ := smallBump q hq ε hε
  let f : SPlane := g - c • a
  have hf : f 0 = f q := by simp [f, c, ha0, haq]
  refine ⟨𝓕 f, ⟨f, hf, rfl⟩, ?_⟩
  have hF : (𝓕 f : SPlane) = b - c • 𝓕 a := by
    rw [show f = g - c • a from rfl, ← fourierTransformCLM_apply ℂ, map_sub, map_smul,
      fourierTransformCLM_apply, fourierTransformCLM_apply]
    exact congrArg (· - c • 𝓕 a) (FourierTransform.fourier_fourierInv_eq b)
  have hsmall (i : Fin n) (x : Plane) (hx : x ∈ K i) :
      ‖(𝓕 f) x - (i.val : ℂ)‖ < 1 / 4 := by
    rw [hF, SchwartzMap.sub_apply, SchwartzMap.smul_apply, hb i x hx, sub_sub_cancel_left,
      norm_neg, norm_smul]
    have h₁ := mul_le_mul_of_nonneg_left (ha x).le (norm_nonneg c)
    have h₂ : ‖c‖ * ε < 1 / 4 := by
      dsimp [ε]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h₁.trans_lt h₂
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hp : ‖(i.val : ℂ) - (j.val : ℂ)‖ < 1 := calc
    ‖(i.val : ℂ) - (j.val : ℂ)‖ ≤
      ‖(i.val : ℂ) - (𝓕 f) x‖ + ‖(𝓕 f) x - (j.val : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 1 := by
      rw [norm_sub_rev (i.val : ℂ)]
      have hj := hsmall j y hy
      rw [he] at hj
      linarith [hsmall i x hx]
  have hr : |(i.val : ℝ) - (j.val : ℝ)| < 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hp
    exact hp
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hh | hh
  · have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hh
    linarith [(abs_lt.mp hr).1]
  · have h : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hh
    linarith [(abs_lt.mp hr).2]

private theorem unequalPointsFail (q : Plane) (hq : q ≠ 0) :
    ¬ SeparatesCompacts {f | f 0 = f q} := by
  classical
  intro h
  let K : Fin 2 → Set Plane := fun i => if i = 0 then {0} else {q}
  have hK (i) : IsCompact (K i) := by unfold K; split <;> exact isCompact_singleton
  have hD : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [K, Ne.symm hq]
  obtain ⟨f, hf, h⟩ := h 2 K hK hD
  have hf' : f 0 = f q := hf
  have hd := Set.disjoint_left.mp (h (i := 0) (j := 1) (by decide))
  apply hd (a := f 0)
  · exact ⟨0, by simp [K], rfl⟩
  · exact ⟨q, by simp [K], hf'.symm⟩

end OMA.X_mo_269868

open OMA.S_mo_269868 OMA.X_mo_269868 SchwartzMap

open scoped FourierTransform

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  intro h
  obtain ⟨q, hq⟩ := exists_ne (0 : Plane)
  let A : Set SPlane := {f | f 0 = f q}
  have hA : IsM1Subalgebra A := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro f hf g hg
      change f 0 + g 0 = f q + g q
      exact congrArg₂ (· + ·) hf hg
    · intro c f hf
      change c • f 0 = c • f q
      exact congrArg (c • ·) hf
    · intro f hf g hg
      change m1 f g 0 = m1 f g q
      simp only [m1, SchwartzMap.pairing_apply]
      exact congrArg₂ (· * ·) hf hg
  exact unequalPointsFail q hq ((h.1 A hA).mpr (fourierSeparates q hq))
