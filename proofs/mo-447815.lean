import OMAStatements.S_mo_447815

open Set Topology
open scoped ContDiff unitInterval

namespace OMA.Emb447815

open S_mo_447815
open scoped Interval

noncomputable def squash (t z : ℝ) : ℝ := z / Real.sqrt (1 + (t*z)^2)

noncomputable def plus (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1-t)*f x + t*(f 0 + deriv f 0*x)

noncomputable def minus (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f 0+(1-t)*squash t (f x-f 0)+t*deriv f 0*squash 1 x

private theorem squash_arg_pos (t z : ℝ) : 0 < 1 + (t*z)^2 := by positivity

@[simp] theorem squash_at_zero (t : ℝ) : squash t 0 = 0 := by simp [squash]
@[simp] theorem squash_zero (z : ℝ) : squash 0 z = z := by simp [squash]

theorem continuous_squash : Continuous (fun p : ℝ × ℝ => squash p.1 p.2) := by
  unfold squash
  exact continuous_snd.div (Real.continuous_sqrt.comp (by fun_prop)) fun p =>
    (Real.sqrt_pos.2 (squash_arg_pos p.1 p.2)).ne'

theorem squash_smooth (t : ℝ) : ContDiff ℝ ∞ (squash t) := by
  unfold squash
  have h : ContDiff ℝ ∞ (fun z : ℝ => 1+(t*z)^2) := by fun_prop
  exact contDiff_id.div (h.sqrt fun z => (squash_arg_pos t z).ne') fun z =>
    (Real.sqrt_pos.2 (squash_arg_pos t z)).ne'

noncomputable def squashSlope (t z : ℝ) : ℝ :=
  1 / (Real.sqrt (1+(t*z)^2) * (1+(t*z)^2))

theorem squashSlope_pos (t z : ℝ) : 0 < squashSlope t z :=
  one_div_pos.mpr (mul_pos (Real.sqrt_pos.2 (squash_arg_pos t z)) (squash_arg_pos t z))

@[simp] theorem squashSlope_at_zero (t : ℝ) : squashSlope t 0 = 1 := by simp [squashSlope]

theorem squash_hasDerivAt (t z : ℝ) : HasDerivAt (squash t) (squashSlope t z) z := by
  let A : ℝ := 1+(t*z)^2
  let s : ℝ := Real.sqrt A
  have hp : 0 < A := squash_arg_pos t z
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hsq : s^2 = A := Real.sq_sqrt hp.le
  have harg : HasDerivAt (fun y : ℝ => 1 + (t*y)^2) (2*(t*z)*t) z := by
    have hraw := ((hasDerivAt_id z).const_mul t).pow 2
    change HasDerivAt (fun y : ℝ => (t*y)^2)
      ((↑(2 : ℕ) : ℝ)*(t*z)^(2-1 : ℕ)*(t*1)) z at hraw
    norm_num at hraw
    exact hraw.const_add 1
  have raw : HasDerivAt (squash t) ((1*s-z*(2*(t*z)*t/(2*s)))/s^2) z :=
    (hasDerivAt_id z).div (harg.sqrt hp.ne') hs.ne'
  have heq : squashSlope t z = (1*s-z*(2*(t*z)*t/(2*s)))/s^2 := by
    change 1 / (s*A) = (1*s-z*(2*(t*z)*t/(2*s)))/s^2
    calc
      1 / (s*A) = (s^2 - (t*z)^2) / (s*s^2) := by
        rw [hsq, show A-(t*z)^2 = 1 by dsimp [A]; ring]
      _ = _ := by field_simp [hs.ne']
  rwa [heq]

theorem deriv_same_sign {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, deriv f x ≠ 0) (x : ℝ) :
    (0 < deriv f x ∧ 0 < deriv f 0) ∨ (deriv f x < 0 ∧ deriv f 0 < 0) := by
  have hc := hf.continuous_deriv (by decide)
  have cannot (h : (0 : ℝ) ∈ [[deriv f x, deriv f 0]]) : False := by
    obtain ⟨y, _, hy⟩ := intermediate_value_uIcc (a := x) (b := 0) hc.continuousOn h
    exact hn y hy
  rcases lt_or_gt_of_ne (hn x) with hx | hx <;>
    rcases lt_or_gt_of_ne (hn 0) with h0 | h0
  · exact Or.inr ⟨hx, h0⟩
  · exact (cannot <| by rw [uIcc_of_le (hx.le.trans h0.le)]; exact ⟨hx.le, h0.le⟩).elim
  · exact (cannot <| by rw [uIcc_comm, uIcc_of_le (h0.le.trans hx.le)]; exact ⟨h0.le, hx.le⟩).elim
  · exact Or.inl ⟨hx, h0⟩

theorem plus_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (plus f t) := by unfold plus; fun_prop

theorem minus_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (minus f t) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => f x-f 0) := by fun_prop
  have h₁ := (squash_smooth t).comp h
  have h₂ := squash_smooth 1
  unfold minus
  fun_prop

theorem plus_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (plus f t) ((1-t)*deriv f x+t*deriv f 0) x := by
  have h := (hf.differentiable (by decide) x).hasDerivAt
  have hl : HasDerivAt (fun y : ℝ => f 0 + deriv f 0 * y) (deriv f 0) x := by
    have ht := ((hasDerivAt_id x).const_mul (deriv f 0)).const_add (f 0)
    rw [mul_one] at ht
    exact ht
  exact (h.const_mul (1-t)).add (hl.const_mul t)

theorem minus_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (minus f t)
      ((1-t)*(squashSlope t (f x-f 0)*deriv f x) + t*deriv f 0*squashSlope 1 x) x := by
  have h := (hf.differentiable (by decide) x).hasDerivAt.sub_const (f 0)
  have h₁ := (((squash_hasDerivAt t (f x-f 0)).comp x h).const_mul (1-t)).const_add (f 0)
  exact h₁.add ((squash_hasDerivAt 1 x).const_mul (t*deriv f 0))

private theorem weighted_ne_zero {a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : (1-t)*a+t*b ≠ 0 := by
  rcases eq_or_lt_of_le ht.1 with e | hpos
  · simpa [← e] using (h.elim (fun v => v.1.ne') (fun v => v.1.ne))
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le)
      (mul_pos hpos hb)).ne'
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht.2) ha.le) (mul_neg_of_pos_of_neg hpos hb)).ne

theorem plus_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, deriv f x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    deriv (plus f t) x ≠ 0 := by
  rw [(plus_hasDerivAt hf t x).deriv]
  exact weighted_ne_zero ht (deriv_same_sign hf hn x)

theorem minus_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, deriv f x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    deriv (minus f t) x ≠ 0 := by
  rw [(minus_hasDerivAt hf t x).deriv]
  rw [mul_assoc t]
  refine weighted_ne_zero ht ?_
  rcases deriv_same_sign hf hn x with ⟨hx,h0⟩ | ⟨hx,h0⟩
  · exact Or.inl ⟨mul_pos (squashSlope_pos _ _) hx, mul_pos h0 (squashSlope_pos _ _)⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg (squashSlope_pos _ _) hx,
      mul_neg_of_neg_of_pos h0 (squashSlope_pos _ _)⟩

theorem plus_frame {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    plus f t 0 = f 0 ∧ deriv (plus f t) 0 = deriv f 0 := by
  constructor
  · simp [plus]; ring
  · rw [(plus_hasDerivAt hf t 0).deriv]; ring

theorem minus_frame {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    minus f t 0 = f 0 ∧ deriv (minus f t) 0 = deriv f 0 := by
  constructor
  · simp [minus]
  · rw [(minus_hasDerivAt hf t 0).deriv]
    simp only [sub_self, squashSlope_at_zero, one_mul, mul_one]
    ring

@[simp] theorem plus_zero (f : ℝ → ℝ) (x : ℝ) : plus f 0 x = f x := by simp [plus]
@[simp] theorem minus_zero (f : ℝ → ℝ) (x : ℝ) : minus f 0 x = f x := by simp [minus]
@[simp] theorem plus_one (f : ℝ → ℝ) (x : ℝ) :
    plus f 1 x = f 0+deriv f 0*x := by simp [plus]
@[simp] theorem minus_one (f : ℝ → ℝ) (x : ℝ) :
    minus f 1 x = f 0+deriv f 0*squash 1 x := by simp [minus]

def BoundedImage(f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem deriv_sign_uniform {f : ℝ → ℝ} (hc : Continuous (deriv f))
    (hne : ∀ x, deriv f x ≠ 0) :
    (∀ x, 0 < deriv f x) ∨ (∀ x, deriv f x < 0) := by
  have hr := (isPreconnected_range hc).ordConnected
  have noZero : (0 : ℝ) ∉ range (deriv f) := fun ⟨x, hx⟩ ↦ hne x hx
  rcases lt_or_gt_of_ne (hne 0) with h₀ | h₀
  · right
    intro x
    by_contra! hx
    exact noZero (hr.out (mem_range_self 0) (mem_range_self x) ⟨h₀.le, hx⟩)
  · left
    intro x
    by_contra! hx
    exact noZero (hr.out (mem_range_self x) (mem_range_self 0) ⟨hx, h₀.le⟩)

theorem plus_unbounded {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : (∀ x, 0 < deriv f x) ∨ (∀ x, deriv f x < 0)) :
    ¬ BoundedImage (plus f t) := by
  rintro ⟨C, hC⟩
  rcases hs with hs | hs
  · have hd : 0 < t * deriv f 0 := mul_pos ht (hs 0)
    let x := (|C| + |f 0| + 1) / (t * deriv f 0)
    have hx : 0 ≤ x := div_nonneg (by positivity) hd.le
    have hxEq : t * deriv f 0 * x = |C| + |f 0| + 1 :=
      mul_div_cancel₀ _ hd.ne'
    have hmono : f 0 ≤ f x := (strictMono_of_deriv_pos hs).monotone hx
    have hterm := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hmono)
    have hval := (abs_le.mp (hC x)).2
    unfold plus at hval
    nlinarith [le_abs_self C, neg_abs_le (f 0)]
  · have hd : 0 < t * (-deriv f 0) := mul_pos ht (neg_pos.mpr (hs 0))
    let x := (|C| + |f 0| + 1) / (t * (-deriv f 0))
    have hx : 0 ≤ x := div_nonneg (by positivity) hd.le
    have hxEq : t * (-deriv f 0) * x = |C| + |f 0| + 1 :=
      mul_div_cancel₀ _ hd.ne'
    have hanti : f x ≤ f 0 := (strictAnti_of_deriv_neg hs).antitone hx
    have hterm := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hanti)
    have hval := (abs_le.mp (hC x)).1
    unfold plus at hval
    nlinarith [le_abs_self C, le_abs_self (f 0)]

theorem abs_squash_le {t : ℝ} (ht : 0 < t) (z : ℝ) : |squash t z| ≤ 1/t := by
  have hp : 0 < Real.sqrt (1 + (t*z)^2) := Real.sqrt_pos.2 (by positivity)
  unfold squash
  rw [abs_div, abs_of_pos hp, div_le_div_iff₀ hp ht, one_mul]
  calc
    |z| * t = |t*z| := by rw [abs_mul, abs_of_pos ht, mul_comm]
    _ ≤ _ := Real.abs_le_sqrt (by linarith)

theorem minus_bounded (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : BoundedImage (minus f t) := by
  refine ⟨|f 0| + |1-t| * (1/t) + |t*deriv f 0| * 1, fun x ↦ ?_⟩
  unfold minus
  calc
    _ ≤ |f 0 + (1-t)*squash t (f x-f 0)| + |t*deriv f 0*squash 1 x| := abs_add_le _ _
    _ ≤ (|f 0| + |(1-t)*squash t (f x-f 0)|) + |t*deriv f 0*squash 1 x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul (1-t), abs_mul (t*deriv f 0)]
      gcongr
      · exact abs_squash_le ht _
      · simpa using abs_squash_le (t := 1) (by norm_num) x

private noncomputable def datum (f : LineEmbedding) : (ℝ → ℝ) × LineFrame := (f.val, frame f)

private noncomputable abbrev evaluationTopology : TopologicalSpace LineEmbedding :=
  TopologicalSpace.induced datum inferInstance

private noncomputable abbrev topologyWith (S : Set LineEmbedding) : TopologicalSpace LineEmbedding :=
  evaluationTopology ⊓ TopologicalSpace.generateFrom {S}

private theorem datum_continuous (S : Set LineEmbedding) :
    letI := topologyWith S
    Continuous datum :=
  continuous_iff_le_induced.mpr inf_le_left

private theorem open_label (S : Set LineEmbedding) : @IsOpen _ (topologyWith S) S :=
  (TopologicalSpace.le_def.mp (show topologyWith S ≤ TopologicalSpace.generateFrom {S}
    from inf_le_right)) S (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton S))

private theorem continuous_topologyWith {A : Type*} [TopologicalSpace A]
    {S : Set LineEmbedding} {g : A → LineEmbedding}
    (eval : ∀ x, Continuous (fun a ↦ (g a).val x))
    (firstJet : Continuous (frame ∘ g)) (label : IsOpen (g ⁻¹' S)) :
    @Continuous A LineEmbedding _ (topologyWith S) g := by
  apply continuous_inf_rng.mpr
  refine ⟨continuous_induced_rng.2 ?_, continuous_generateFrom_iff.2 ?_⟩
  · exact (continuous_pi_iff.2 eval).prodMk firstJet
  · intro W hW
    rwa [Set.mem_singleton_iff.mp hW]

private theorem reasonable_topologyWith (S : Set LineEmbedding)
    (sectionMap : LineFrame → LineEmbedding)
    (sectionFrame : ∀ b, frame (sectionMap b) = b) (sectionLabel : ∀ b, sectionMap b ∈ S)
    (sectionEval : ∀ x, Continuous (fun b ↦ (sectionMap b).val x))
    (deform : I × LineEmbedding → LineEmbedding)
    (deformZero : ∀ f, deform (0, f) = f)
    (deformOne : ∀ f, deform (1, f) = sectionMap (frame f))
    (deformFrame : ∀ z, frame (deform z) = frame z.2)
    (deformLabel : ∀ z, deform z ∈ S ↔ z.1 ≠ 0 ∨ z.2 ∈ S)
    (deformEval : letI := topologyWith S
      ∀ x, Continuous (fun z ↦ (deform z).val x)) :
    Reasonable (topologyWith S) := by
  letI := topologyWith S
  have cFrame : Continuous frame := (datum_continuous S).snd
  let forward : C(LineEmbedding, LineFrame) := ⟨frame, cFrame⟩
  have cSection : Continuous sectionMap := by
    apply continuous_topologyWith sectionEval
    · convert continuous_id using 1
      funext b
      exact sectionFrame b
    · convert isOpen_univ using 1
      ext b
      simp [sectionLabel b]
  let inverse : C(LineFrame, LineEmbedding) := ⟨sectionMap, cSection⟩
  have hf : Continuous deform := by
    apply continuous_topologyWith deformEval
    · convert cFrame.comp continuous_snd using 1
      funext z
      exact deformFrame z
    · have hpos : IsOpen ((Prod.fst : I × LineEmbedding → I) ⁻¹' ({0}ᶜ : Set I)) :=
        isClosed_singleton.isOpen_compl.preimage continuous_fst
      have hkeep : IsOpen ((Prod.snd : I × LineEmbedding → LineEmbedding) ⁻¹' S) :=
        (open_label S).preimage continuous_snd
      convert hpos.union hkeep using 1
      ext z
      exact deformLabel z
  have right : forward.comp inverse = ContinuousMap.id LineFrame := by
    apply ContinuousMap.ext
    intro b
    exact sectionFrame b
  let H : (ContinuousMap.id LineEmbedding).Homotopy (inverse.comp forward) :=
    { toContinuousMap := ⟨deform, hf⟩
      map_zero_left := deformZero
      map_one_left := deformOne }
  exact ⟨⟨forward, inverse, ⟨H.symm⟩, right ▸ ⟨ContinuousMap.Homotopy.refl _⟩⟩, fun _ ↦ rfl⟩

private theorem same_side_along_homotopy {X : Type*} [TopologicalSpace X] (S : Set X)
    (hS : IsClopen S) {f g : C(X, X)} (H : f.Homotopy g) (x : X) :
    f x ∈ S ↔ g x ∈ S := by
  let curve : C(I, X) :=
    ⟨fun t ↦ H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eq : (curve ⁻¹' S) = ∅ ∨ (curve ⁻¹' S) = univ :=
    isClopen_iff.mp (hS.preimage curve.continuous)
  have atZero : curve 0 = f x := H.map_zero_left x
  have atOne : curve 1 = g x := H.map_one_left x
  rw [← atZero, ← atOne]
  change (0 : I) ∈ curve ⁻¹' S ↔ (1 : I) ∈ curve ⁻¹' S
  rcases eq with eq | eq <;> simp [eq]

private theorem no_reasonable_with_clopen_fiber_split (T : TopologicalSpace LineEmbedding)
    (S : Set LineEmbedding) (hS : @IsClopen _ T S)
    (f g : LineEmbedding) (equal : frame f = frame g) (hf : f ∈ S) (hg : g ∉ S) :
    ¬ Reasonable T := by
  letI := T
  rintro ⟨e, he⟩
  obtain ⟨H⟩ := e.left_inv
  have hF := same_side_along_homotopy S hS H f
  have hG := same_side_along_homotopy S hS H g
  apply hg
  apply hG.mp
  change e.invFun (e g) ∈ S
  rw [he g, ← equal, ← he f]
  exact hF.mpr hf

private theorem affine_derivative (b : LineFrame) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ b.1 + b.2.val * y) b.2.val x := by
  simpa only [id, mul_one] using ((hasDerivAt_id x).const_mul b.2.val).const_add b.1

private noncomputable def affineSection (b : LineFrame) : LineEmbedding :=
  ⟨fun x ↦ b.1 + b.2.val * x, by
    constructor
    · fun_prop
    · intro x
      rw [(affine_derivative b x).deriv]
      exact b.2.property⟩

private theorem affine_frame (b : LineFrame) : frame (affineSection b) = b := by
  apply Prod.ext
  · simp [frame, affineSection]
  · apply Subtype.ext
    exact (affine_derivative b 0).deriv

private noncomputable def stretch (z : I × LineEmbedding) : LineEmbedding :=
  ⟨plus z.2.val z.1.val, plus_smooth z.2.property.1 _,
    plus_deriv_ne_zero z.2.property.1 z.2.property.2 z.1.property⟩

private noncomputable def compress (z : I × LineEmbedding) : LineEmbedding :=
  ⟨minus z.2.val z.1.val, minus_smooth z.2.property.1 _,
    minus_deriv_ne_zero z.2.property.1 z.2.property.2 z.1.property⟩

private theorem stretch_frame (z : I × LineEmbedding) : frame (stretch z) = frame z.2 := by
  obtain ⟨value, slope⟩ := plus_frame z.2.property.1 z.1.val
  exact Prod.ext value (Subtype.ext slope)

private theorem compress_frame (z : I × LineEmbedding) : frame (compress z) = frame z.2 := by
  obtain ⟨value, slope⟩ := minus_frame z.2.property.1 z.1.val
  exact Prod.ext value (Subtype.ext slope)

private theorem stretch_at_zero (f : LineEmbedding) : stretch (0, f) = f := by
  apply Subtype.ext
  funext x
  exact plus_zero f.val x

private theorem compress_at_zero (f : LineEmbedding) : compress (0, f) = f := by
  apply Subtype.ext
  funext x
  exact minus_zero f.val x

private theorem stretch_at_one (f : LineEmbedding) : stretch (1, f) = affineSection (frame f) := by
  apply Subtype.ext
  funext x
  exact plus_one f.val x

private noncomputable def boundedSection (b : LineFrame) : LineEmbedding :=
  compress (1, affineSection b)

private theorem bounded_section_frame (b : LineFrame) : frame (boundedSection b) = b :=
  (compress_frame _).trans (affine_frame b)

private theorem affine_eval (b : LineFrame) (x : ℝ) : (affineSection b).val x = b.1 + b.2.val * x :=
  rfl

private theorem bounded_eval (b : LineFrame) (x : ℝ) :
    (boundedSection b).val x = b.1 + b.2.val * squash 1 x := by
  change minus (affineSection b).val 1 x = _
  rw [minus_one]
  have e := affine_frame b
  change (frame (affineSection b)).1 + (frame (affineSection b)).2.val * squash 1 x = _
  rw [e]

private theorem compress_at_one (f : LineEmbedding) : compress (1, f) = boundedSection (frame f) := by
  apply Subtype.ext
  funext x
  change minus f.val 1 x = (boundedSection (frame f)).val x
  rw [minus_one, bounded_eval]
  rfl

private def boundedEmbeddings : Set LineEmbedding := {f | BoundedImage f.val}

private theorem stretch_unbounded (t : I) (ht : t ≠ 0) (f : LineEmbedding) :
    stretch (t, f) ∈ boundedEmbeddingsᶜ := by
  change ¬ BoundedImage (plus f.val t.val)
  exact plus_unbounded (lt_of_le_of_ne t.property.1 (unitInterval.coe_ne_zero.mpr ht).symm)
    t.property.2 (deriv_sign_uniform (f.property.1.continuous_deriv (by decide)) f.property.2)

private theorem compress_bounded (t : I) (ht : t ≠ 0) (f : LineEmbedding) :
    compress (t, f) ∈ boundedEmbeddings :=
  minus_bounded f.val (lt_of_le_of_ne t.property.1 (unitInterval.coe_ne_zero.mpr ht).symm)

private theorem affine_unbounded (b : LineFrame) : affineSection b ∉ boundedEmbeddings := by
  have h := stretch_unbounded 1 one_ne_zero (affineSection b)
  rw [stretch_at_one, affine_frame] at h
  exact h

private theorem bounded_section_bounded (b : LineFrame) : boundedSection b ∈ boundedEmbeddings :=
  compress_bounded 1 one_ne_zero (affineSection b)

private theorem evaluation_continuous (S : Set LineEmbedding) (x : ℝ) :
    @Continuous LineEmbedding ℝ (topologyWith S) _ (fun f : LineEmbedding ↦ f.val x) := by
  letI := topologyWith S
  exact (continuous_apply x).comp (datum_continuous S).fst

private theorem derivative_continuous (S : Set LineEmbedding) :
    @Continuous LineEmbedding ℝ (topologyWith S) _ (fun f : LineEmbedding ↦ deriv f.val 0) := by
  letI := topologyWith S
  exact continuous_subtype_val.comp (datum_continuous S).snd.snd

private theorem parameter_continuous [TopologicalSpace LineEmbedding] :
    Continuous (fun (z : I × LineEmbedding) ↦ z.1.val) :=
  continuous_subtype_val.comp continuous_fst

private theorem reasonable_stretch : Reasonable (topologyWith boundedEmbeddingsᶜ) := by
  refine reasonable_topologyWith boundedEmbeddingsᶜ affineSection affine_frame affine_unbounded
    ?_ stretch stretch_at_zero stretch_at_one stretch_frame ?_ ?_
  · intro x
    simp only [affine_eval]
    fun_prop
  · intro z
    by_cases ht : z.1 = 0
    · obtain ⟨t, f⟩ := z
      change t = 0 at ht
      subst t
      simp [stretch_at_zero]
    · exact iff_of_true (stretch_unbounded z.1 ht z.2) (Or.inl ht)
  · letI := topologyWith boundedEmbeddingsᶜ
    change ∀ x : ℝ, Continuous (fun z : I × LineEmbedding ↦ (stretch z).val x)
    intro x
    have t : Continuous (fun z : I × LineEmbedding ↦ z.1.val) := parameter_continuous
    have snd : Continuous (fun z : I × LineEmbedding ↦ z.2) := continuous_snd
    have f := (evaluation_continuous boundedEmbeddingsᶜ x).comp snd
    have a := (evaluation_continuous boundedEmbeddingsᶜ 0).comp snd
    have v := (derivative_continuous boundedEmbeddingsᶜ).comp snd
    exact (continuous_const.sub t).mul f |>.add (t.mul (a.add (v.mul continuous_const)))

private theorem reasonable_compress : Reasonable (topologyWith boundedEmbeddings) := by
  refine reasonable_topologyWith boundedEmbeddings boundedSection bounded_section_frame
    bounded_section_bounded ?_ compress compress_at_zero compress_at_one compress_frame ?_ ?_
  · intro x
    simp only [bounded_eval]
    fun_prop
  · intro z
    by_cases ht : z.1 = 0
    · obtain ⟨t, f⟩ := z
      change t = 0 at ht
      subst t
      simp [compress_at_zero]
    · exact iff_of_true (compress_bounded z.1 ht z.2) (Or.inl ht)
  · letI := topologyWith boundedEmbeddings
    change ∀ x : ℝ, Continuous (fun z : I × LineEmbedding ↦ (compress z).val x)
    intro x
    have t : Continuous (fun z : I × LineEmbedding ↦ z.1.val) := parameter_continuous
    have snd : Continuous (fun z : I × LineEmbedding ↦ z.2) := continuous_snd
    have f := (evaluation_continuous boundedEmbeddings x).comp snd
    have a := (evaluation_continuous boundedEmbeddings 0).comp snd
    have v := (derivative_continuous boundedEmbeddings).comp snd
    have clamped := continuous_squash.comp (t.prodMk (f.sub a))
    exact a.add ((continuous_const.sub t).mul clamped) |>.add ((t.mul v).mul continuous_const)

private theorem reasonable_frameTopology : Reasonable frameTopology := by
  letI := frameTopology
  have cFrame : Continuous frame := continuous_induced_dom
  have cSection : Continuous affineSection := continuous_induced_rng.2 (by
    have h : frame ∘ affineSection = id := funext affine_frame
    rw [h]
    exact continuous_id)
  have cStretch : Continuous stretch := continuous_induced_rng.2 (by
    have h : frame ∘ stretch = frame ∘ Prod.snd := funext stretch_frame
    rw [h]
    exact cFrame.comp continuous_snd)
  let f : C(LineEmbedding, LineFrame) := ⟨frame, cFrame⟩
  let g : C(LineFrame, LineEmbedding) := ⟨affineSection, cSection⟩
  have right : f.comp g = ContinuousMap.id LineFrame := ContinuousMap.ext affine_frame
  let H : (ContinuousMap.id LineEmbedding).Homotopy (g.comp f) :=
    { toContinuousMap := ⟨stretch, cStretch⟩
      map_zero_left := stretch_at_zero
      map_one_left := stretch_at_one }
  exact ⟨⟨f, g, ⟨H.symm⟩, right ▸ ⟨ContinuousMap.Homotopy.refl _⟩⟩, fun _ ↦ rfl⟩

private theorem extrema : ReasonableExtrema := by
  refine ⟨reasonable_frameTopology, ?_, ?_⟩
  · intro T hT
    letI := T
    obtain ⟨e, he⟩ := hT
    have forward : (e : LineEmbedding → LineFrame) = frame := funext he
    exact continuous_iff_le_induced.mp (forward ▸ e.continuous)
  · rintro ⟨T, hT, finer⟩
    letI := T
    have inside : IsOpen boundedEmbeddings :=
      TopologicalSpace.le_def.mp (finer _ reasonable_compress) _ (open_label _)
    have outside : IsOpen boundedEmbeddingsᶜ :=
      TopologicalSpace.le_def.mp (finer _ reasonable_stretch) _ (open_label _)
    let b : LineFrame := (0, ⟨1, one_ne_zero⟩)
    exact no_reasonable_with_clopen_fiber_split T boundedEmbeddings ⟨⟨outside⟩, inside⟩
      (boundedSection b) (affineSection b) ((bounded_section_frame b).trans (affine_frame b).symm)
      (bounded_section_bounded b) (affine_unbounded b) hT

end OMA.Emb447815

theorem OMA.solution : type_of% @OMA.S_mo_447815.main := OMA.Emb447815.extrema
