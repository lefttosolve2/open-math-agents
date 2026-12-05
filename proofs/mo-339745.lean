import OMAStatements.S_mo_339745

-- Problem: robust noninjectivity of continuous maps from the sphere to the plane (MathOverflow 339745)
-- Upstream: statements/mo-339745.lean (declaration OMA.S_mo_339745.main)
-- Credit: @oddscope11


open MeasureTheory Set Metric Topology

namespace OMA.K339745

open OMA.S_mo_339745 (Sphere)

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Pl := ℝ × ℝ

/-- A self-map of the sphere contracting a small cap to `p` and fixing everything far from `p`. -/
theorem exists_rho (p : Sphere) (r : ℝ) (hr : 0 < r) (hr4 : 2 * r ≤ 1 / 4) :
    ∃ ρ : C(Sphere, Sphere), (∀ x, dist x p ≤ r → ρ x = p) ∧ (∀ x, 2 * r ≤ dist x p → ρ x = x) ∧
      ∀ x, dist (ρ x) p ≤ 2 * dist x p := by
  let φ : Sphere → ℝ := fun x => max 0 (min 1 (dist x p / r - 1))
  have hφc : Continuous φ := by
    have : Continuous fun x : Sphere => dist x p := continuous_id.dist continuous_const
    fun_prop
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_left _ _
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hφs : ∀ x, dist x p ≤ r → φ x = 0 := by
    intro x hx
    have h1 : dist x p / r ≤ 1 := (div_le_one hr).2 hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hφl : ∀ x, 2 * r ≤ dist x p → φ x = 1 := by
    intro x hx
    have h1 : 2 ≤ dist x p / r := (le_div_iff₀ hr).2 hx
    show max 0 (min 1 (dist x p / r - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let v : Sphere → E3 := fun x => (p : E3) + φ x • ((x : E3) - (p : E3))
  have hvc : Continuous v := by
    have h1 : Continuous fun x : Sphere => (x : E3) := continuous_subtype_val
    exact continuous_const.add (hφc.smul (h1.sub continuous_const))
  have hp : ‖(p : E3)‖ = 1 := by simpa using p.2
  have hvd : ∀ x, ‖v x - (p : E3)‖ ≤ dist x p := by
    intro x
    have : v x - (p : E3) = φ x • ((x : E3) - (p : E3)) := by simp [v]
    rw [this, norm_smul, Real.norm_of_nonneg (hφ0 x), Subtype.dist_eq, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)
  have hv1 : ∀ x, φ x = 1 → v x = x := by
    intro x hx
    simp [v, hx]
  have hv0 : ∀ x, v x ≠ 0 := by
    intro x h0
    rcases le_or_gt (2 * r) (dist x p) with h | h
    · have hx : ‖(x : E3)‖ = 1 := by simpa using x.2
      rw [← hv1 x (hφl x h), h0] at hx
      simp at hx
    · have := hvd x
      rw [h0, zero_sub, norm_neg, hp] at this
      linarith
  refine ⟨⟨fun x => ⟨‖v x‖⁻¹ • v x, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 x))]
  · refine Continuous.subtype_mk ?_ _
    exact (hvc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hv0 x)).smul hvc
  · intro x hx
    apply Subtype.ext
    show ‖v x‖⁻¹ • v x = p
    have : v x = p := by simp [v, hφs x hx]
    rw [this, hp]
    simp
  · intro x hx
    apply Subtype.ext
    show ‖v x‖⁻¹ • v x = x
    have hx1 : ‖(x : E3)‖ = 1 := by simpa using x.2
    rw [hv1 x (hφl x hx), hx1]
    simp
  · intro x
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖‖v x‖⁻¹ • v x - (p : E3)‖ ≤ _
    have hn : ‖v x‖ ≠ 0 := norm_ne_zero_iff.2 (hv0 x)
    have h1 : ‖‖v x‖⁻¹ • v x - v x‖ = |1 - ‖v x‖| := by
      have : ‖v x‖⁻¹ • v x - v x = (‖v x‖⁻¹ - 1) • v x := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (v x)), ← abs_mul,
        abs_of_nonneg (norm_nonneg (v x)), sub_mul, inv_mul_cancel₀ hn, one_mul]
    have h2 : |1 - ‖v x‖| ≤ ‖v x - (p : E3)‖ := by
      rw [← hp, norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    calc ‖‖v x‖⁻¹ • v x - (p : E3)‖
        = ‖(‖v x‖⁻¹ • v x - v x) + (v x - (p : E3))‖ := by congr 1; abel
      _ ≤ ‖‖v x‖⁻¹ • v x - v x‖ + ‖v x - (p : E3)‖ := norm_add_le _ _
      _ ≤ 2 * dist x p := by rw [h1]; linarith [hvd x]

theorem volume_segment (w z : Pl) : volume (segment ℝ w z) = 0 := by
  refine measure_mono_null (t := (line[ℝ, w, z] : Set Pl)) ?_ ?_
  · rw [← convexHull_pair]
    exact convexHull_subset_affineSpan _
  · refine Measure.addHaar_affineSubspace _ _ ?_
    intro h
    have h1 := (collinear_pair ℝ w z).finrank_le_one
    have h2 : vectorSpan ℝ ({w, z} : Set Pl) = ⊤ := by
      rw [← direction_affineSpan, h, AffineSubspace.direction_top]
    rw [h2, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
    omega

theorem perturb (f : C(Sphere, Pl)) (hf : volume (range f) = 0) (p : Sphere) (δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ g : C(Sphere, Pl), volume (range g) = 0 ∧ dist f g < ε ∧
      ∀ y, δ ≤ dist y p → g y ≠ g p := by
  obtain ⟨r0, hr0, hr0f⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := p)) (ε / 4)
    (by linarith)
  let r : ℝ := min (min r0 δ) 1 / 8
  have hm : 0 < min (min r0 δ) 1 := lt_min (lt_min hr0 hδ) one_pos
  have hr : 0 < r := by positivity
  have hm1 : min (min r0 δ) 1 ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min r0 δ) 1 ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : min (min r0 δ) 1 ≤ 1 := min_le_right _ _
  have hrr : r = min (min r0 δ) 1 / 8 := rfl
  obtain ⟨ρ, hρ0, hρ1, hρd⟩ := exists_rho p r hr (by linarith)
  have hdense : Dense (range f)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null hf)
  obtain ⟨z, hz, hzd⟩ := hdense.exists_dist_lt (f p) (show 0 < ε / 4 by linarith)
  let b : Sphere → ℝ := fun x => max 0 (1 - dist x p / r)
  have hbc : Continuous b := by
    have : Continuous fun x : Sphere => dist x p := continuous_id.dist continuous_const
    fun_prop
  have hb0 : ∀ x, 0 ≤ b x := fun x => le_max_left _ _
  have hb1 : ∀ x, b x ≤ 1 := fun x => max_le zero_le_one (by
    have : 0 ≤ dist x p / r := by positivity
    linarith)
  have hbs : ∀ x, r ≤ dist x p → b x = 0 := by
    intro x hx
    have h1 : 1 ≤ dist x p / r := (one_le_div hr).2 hx
    exact max_eq_left (by linarith)
  have hbp : b p = 1 := by simp [b]
  let g : C(Sphere, Pl) := ⟨fun x => f (ρ x) + b x • (z - f p), by
    exact (f.continuous.comp ρ.continuous).add (hbc.smul continuous_const)⟩
  have hgv : ∀ x, g x = f (ρ x) + b x • (z - f p) := fun x => rfl
  have hgp : g p = z := by
    rw [hgv, hρ0 p (by simpa using hr.le), hbp]
    simp
  refine ⟨g, ?_, ?_, ?_⟩
  · refine measure_mono_null (t := range f ∪ segment ℝ (f p) z) ?_
      (measure_union_null hf (volume_segment _ _))
    rintro _ ⟨x, rfl⟩
    rcases le_or_gt r (dist x p) with h | h
    · left
      exact ⟨ρ x, by rw [hgv, hbs x h]; simp⟩
    · right
      rw [hgv, hρ0 x h.le, segment_eq_image']
      exact ⟨b x, ⟨hb0 x, hb1 x⟩, rfl⟩
  · rw [ContinuousMap.dist_lt_iff hε]
    intro x
    have h1 : dist (f x) (f (ρ x)) < ε / 2 := by
      rcases le_or_gt (2 * r) (dist x p) with h | h
      · rw [hρ1 x h, dist_self]
        linarith
      · have a1 := hr0f (x := x) (by linarith)
        have a2 := hr0f (x := ρ x) (by linarith [hρd x])
        have := dist_triangle_right (f x) (f (ρ x)) (f p)
        linarith
    have h2 : dist (f (ρ x)) (g x) ≤ ε / 4 := by
      rw [hgv, dist_self_add_right, norm_smul, Real.norm_of_nonneg (hb0 x)]
      have : ‖z - f p‖ < ε / 4 := by rwa [← dist_eq_norm, dist_comm]
      calc b x * ‖z - f p‖ ≤ 1 * ‖z - f p‖ := mul_le_mul_of_nonneg_right (hb1 x) (norm_nonneg _)
        _ ≤ ε / 4 := by linarith
    have := dist_triangle (f x) (f (ρ x)) (g x)
    linarith
  · intro y hy he
    rw [hgp, hgv, hbs y (by linarith), zero_smul, add_zero] at he
    exact hz ⟨_, he⟩

/-- The maps with null image. -/
def P : Set C(Sphere, Pl) := {f | volume (range f) = 0}

theorem isOpen_sep (x : Sphere) (δ : ℝ) :
    IsOpen {f : C(Sphere, Pl) | ∀ y, δ ≤ dist y x → f y ≠ f x} := by
  let K : Set Sphere := {y | δ ≤ dist y x}
  have hK : IsClosed K := isClosed_le continuous_const (continuous_id.dist continuous_const)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hcl : IsClosed {q : C(Sphere, Pl) × K | q.1 (q.2 : Sphere) = q.1 x} := by
    refine isClosed_eq ?_ ?_
    · exact ContinuousEval.continuous_eval.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · exact (ContinuousEvalConst.continuous_eval_const x).comp continuous_fst
  have h := isClosedMap_fst_of_compactSpace _ hcl
  rw [← isOpen_compl_iff] at h
  convert h using 1
  ext f
  simp only [mem_setOf_eq, mem_compl_iff, mem_image, Prod.exists, not_exists, not_and]
  constructor
  · rintro hf f' ⟨y, hy⟩ he rfl
    exact hf y hy he
  · intro hf y hy he
    exact hf f ⟨y, hy⟩ he rfl

theorem isOpen_inj (f : C(Sphere, Pl)) (δ : ℝ) :
    IsOpen {x : Sphere | ∀ y, δ ≤ dist y x → f y ≠ f x} := by
  have hcl : IsClosed {q : Sphere × Sphere | δ ≤ dist q.2 q.1 ∧ f q.2 = f q.1} := by
    refine (isClosed_le continuous_const (continuous_snd.dist continuous_fst)).inter ?_
    exact isClosed_eq (f.continuous.comp continuous_snd) (f.continuous.comp continuous_fst)
  have h := isClosedMap_fst_of_compactSpace _ hcl
  rw [← isOpen_compl_iff] at h
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_compl_iff, mem_image, Prod.exists, not_exists, not_and]
  constructor
  · rintro hf x' y ⟨hy, he⟩ rfl
    exact hf y hy he
  · intro hf y hy he
    exact hf x y ⟨hy, he⟩ rfl

theorem exists_map : ∃ f : C(Sphere, Pl), Dense {x : Sphere | ∀ y, f y = f x → y = x} := by
  haveI : Nonempty Sphere := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let F : Set C(Sphere, Pl) := closure P
  haveI : CompleteSpace F := isClosed_closure.completeSpace_coe
  haveI : Nonempty F := by
    refine ⟨⟨ContinuousMap.const _ 0, subset_closure ?_⟩⟩
    refine measure_mono_null (t := {0}) ?_ (measure_singleton _)
    rintro _ ⟨x, rfl⟩
    rfl
  let O : ℕ × ℕ → Set F := fun q => ⋃ x ∈ ball (TopologicalSpace.denseSeq Sphere q.1) (1 / ((q.2 : ℝ) + 1)),
    {f : F | ∀ y, 1 / ((q.2 : ℝ) + 1) ≤ dist y x → (f : C(Sphere, Pl)) y ≠ (f : C(Sphere, Pl)) x}
  have hO : ∀ q, IsOpen (O q) := fun q => isOpen_biUnion fun x _ =>
    (isOpen_sep x _).preimage continuous_subtype_val
  have hD : ∀ q, Dense (O q) := by
    intro q
    rw [Metric.dense_iff]
    rintro ⟨f, hf⟩ ε hε
    have hpos : (0 : ℝ) < 1 / ((q.2 : ℝ) + 1) := by positivity
    obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (by linarith)
    obtain ⟨g, hg, hfg, hsep⟩ := perturb f' hf' (TopologicalSpace.denseSeq Sphere q.1)
      (1 / ((q.2 : ℝ) + 1)) (ε / 2) hpos (by linarith)
    refine ⟨⟨g, subset_closure hg⟩, ?_, ?_⟩
    · rw [mem_ball, Subtype.dist_eq, dist_comm]
      have := dist_triangle f f' g
      show dist f g < ε
      linarith
    · exact mem_biUnion (mem_ball_self hpos) hsep
  obtain ⟨⟨f, hfF⟩, hf⟩ := (dense_iInter_of_isOpen hO hD).nonempty
  refine ⟨f, ?_⟩
  let W : ℕ → Set Sphere := fun k => {x | ∀ y, 1 / ((k : ℝ) + 1) ≤ dist y x → f y ≠ f x}
  have hW : ∀ k, IsOpen (W k) := fun k => isOpen_inj f _
  have hWd : ∀ k, Dense (W k) := by
    intro k
    rw [Metric.dense_iff]
    intro a ε hε
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Sphere).exists_dist_lt a
      (show 0 < ε / 2 by linarith)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    let l := max k m
    have hl := mem_iInter.1 hf (j, l)
    obtain ⟨x, hx, hxs⟩ := mem_iUnion₂.1 hl
    refine ⟨x, ?_, ?_⟩
    · have h1 : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by
          have : (m : ℝ) ≤ l := by exact_mod_cast le_max_right k m
          linarith)
      have h2 : dist x (TopologicalSpace.denseSeq Sphere j) < 1 / ((l : ℝ) + 1) := hx
      have := dist_triangle x (TopologicalSpace.denseSeq Sphere j) a
      rw [dist_comm] at hj
      rw [mem_ball]
      linarith
    · intro y hy
      refine hxs y (le_trans ?_ hy)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (k : ℝ) ≤ l := by exact_mod_cast le_max_left k m
      linarith
  refine (dense_iInter_of_isOpen hW hWd).mono ?_
  intro x hx y hy
  by_contra hne
  have hd : 0 < dist y x := dist_pos.2 hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
  exact mem_iInter.1 hx k y hk.le hy

theorem final : ¬ (type_of% @OMA.S_mo_339745.main) := by
  intro H
  obtain ⟨f, hf⟩ := exists_map
  obtain ⟨V, ⟨⟨_, x0, rfl⟩, hx0⟩, hV, hV2⟩ := H f
  let π : Sphere → range f := fun x => ⟨f x, x, rfl⟩
  have hπ : Continuous π := f.continuous.subtype_mk _
  obtain ⟨x, hx, hxV⟩ := hf.exists_mem_open (hV.preimage hπ) ⟨x0, hx0⟩
  obtain ⟨a, b, hab, ha, hb⟩ := hV2 _ hxV
  exact hab ((hx a ha).trans (hx b hb).symm)

end OMA.K339745

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) := OMA.K339745.final
