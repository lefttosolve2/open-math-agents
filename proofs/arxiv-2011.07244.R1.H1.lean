import OMAReductions.R_arxiv_2011_07244_R1

/-!
H1 for the planar Henrot–Lucardesi conjecture. A unit-width body contains three
circular caps about its incircle. We transplant an equilateral-model smooth
trial function to these caps using a finite angular dissection, prove exact
preservation of p-energy and mass, and approximate the glued test by smooth
compactly supported tests. The dissection is given explicitly by fifteen
intervals whose endpoint angles agree modulo the dihedral symmetries.
The cap construction follows Bogosel, arXiv:2610.36382. The angular construction
realizes the three-axis case of Dubinin, DOI 10.4213/im9343e, Lemma 2.3.
-/

section

open Set Metric MeasureTheory
open scoped ContDiff
open OMA.S_arxiv_2011_07244
open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

/-- Rayleigh quotients obtained from the precise trial class of the upstream problem. -/
def trialValues (K : Set Plane) (p : ℝ) : Set ℝ :=
  {q | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    q = (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)}

theorem eigenvalue_antitone {S K : Set Plane} (hSK : S ⊆ K)
    (hS : (interior S).Nonempty) (p : ℝ) : firstEigenvalue K p ≤ firstEigenvalue S p := by
  apply le_csInf (trialValues_nonempty hS p)
  rintro q ⟨f, hne, hf, hs, rfl⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · exact ⟨f, hne, hf, hs.trans (interior_mono hSK), rfl⟩

theorem rigid_measurePreserving (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving e volume volume := by
  have he : (e : Plane → Plane) = (fun x => x + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa using e.map_vadd (0 : Plane) x
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

theorem rigid_fderiv_norm (e : Plane ≃ᵃⁱ[ℝ] Plane) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
  have he : HasFDerivAt (e : Plane → Plane) (e.linearIsometryEquiv : Plane →L[ℝ] Plane) x :=
    e.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  rw [((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x he).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

theorem rigid_trial_pullback {K : Set Plane} (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    trialValues K p ⊆ trialValues (e ⁻¹' K) p := by
  rintro q ⟨f, hn, hf, hs, rfl⟩
  refine ⟨f ∘ e, ?_, hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff, ?_, ?_⟩
  · intro hz
    apply hn
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrFun hz x
  · change tsupport (f ∘ e.toHomeomorph) ⊆ interior (e.toHomeomorph ⁻¹' K)
    rw [tsupport_comp_eq_preimage, ← e.toHomeomorph.preimage_interior]
    exact preimage_mono hs
  · simp_rw [rigid_fderiv_norm e hf]
    have h (g : Plane → ℝ) : (∫ x, g (e x)) = ∫ x, g x :=
      (rigid_measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding g
    rw [h (fun x => ‖fderiv ℝ f x‖ ^ p), show (∫ x, |(f ∘ e) x| ^ p) =
      (∫ x, |f x| ^ p) from h (fun x => |f x| ^ p)]

/-- Rigid motions preserve the entire smooth-test infimum, for arbitrary sets. -/
theorem eigenvalue_preimage_rigid (K : Set Plane) (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    firstEigenvalue (e ⁻¹' K) p = firstEigenvalue K p := by
  change sInf (trialValues (e ⁻¹' K) p) = sInf (trialValues K p)
  apply congrArg sInf
  apply Subset.antisymm _ (rigid_trial_pullback e p)
  intro q hq
  have ht := rigid_trial_pullback e.symm p hq
  simpa [← preimage_comp, Function.comp_def] using ht

/-- The union of the three unit-ball hulls, with an arbitrary incircle center and apices. -/
def capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : Set Plane :=
  ⋃ i : Fin 3, {x | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
    a i ∈ closedBall z 1 → x ∈ closedBall z 1}

theorem disk_subset_capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) :
    closedBall c r ⊆ capBody c r a := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, fun _ h _ => h hx⟩

theorem capBody_subset {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {r : ℝ}
    {a : Fin 3 → Plane} (hc : closedBall c r ⊆ K) (ha : ∀ i, a i ∈ K) :
    capBody c r a ⊆ K := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hcover : K ⊆ closedBall y 1 := fun _ hz => dist_le_one hK hz hy
  exact hi y (hc.trans hcover) (hcover (ha i))

theorem eigenvalue_le_inscribed_caps {K : Set Plane} (hK : IsUnitWidthBody K)
    {c : Plane} {r : ℝ} (hr : 0 < r) {a : Fin 3 → Plane}
    (hc : closedBall c r ⊆ K) (ha : ∀ i, a i ∈ K) (p : ℝ) :
    firstEigenvalue K p ≤ firstEigenvalue (capBody c r a) p := by
  apply eigenvalue_antitone (capBody_subset hK hc ha)
  have hball : ball c r ⊆ capBody c r a := ball_subset_closedBall.trans (disk_subset_capBody c r a)
  exact ⟨c, (interior_maximal hball isOpen_ball) (mem_ball_self hr)⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff NNReal
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.SectorTransplant

variable {ι : Type*} [Fintype ι]

/-- Glue the branches on a finite closed cover, keeping a common Lipschitz bound
even on line segments crossing several seams. -/
theorem glue_lipschitz (S : ι → Set Plane) (closed : ∀ i, IsClosed (S i))
    (cover : ⋃ i, S i = univ) (f : ι → Plane → ℝ) {L : ℝ≥0}
    (lip : ∀ i, LipschitzWith L (f i))
    (agree : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x) :
    ∃ w : Plane → ℝ, LipschitzWith L w ∧ ∀ i, EqOn w (f i) (S i) := by
  classical
  have pick (x : Plane) : ∃ i, x ∈ S i := mem_iUnion.mp (cover ▸ mem_univ x)
  let w (x : Plane) := f (pick x).choose x
  have hw (i : ι) : EqOn w (f i) (S i) :=
    fun x hx => agree _ i x (pick x).choose_spec hx
  have wc : Continuous w := (locallyFinite_of_finite S).continuous cover closed fun i =>
    (lip i).continuous.continuousOn.congr (hw i)
  have near (x : Plane) : ∀ᶠ y in 𝓝 x, dist (w y) (w x) ≤ L * dist y x := by
    have avoid (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ S i → x ∈ S i := by
      by_cases hx : x ∈ S i
      · exact Eventually.of_forall fun _ _ => hx
      · filter_upwards [(closed i).isOpen_compl.mem_nhds hx] with y hy
        exact fun hi => False.elim (hy hi)
    filter_upwards [eventually_all.mpr avoid] with y hy
    obtain ⟨i, hi⟩ := pick y
    rw [hw i hi, hw i (hy i hi)]
    exact (lip i).dist_le_mul y x
  refine ⟨w, LipschitzWith.of_dist_le_mul fun x y => ?_, hw⟩
  let path (t : ℝ) := y + t • (x-y)
  have path_cont : Continuous path := by dsimp [path]; fun_prop
  let good := {t : ℝ | dist (w (path t)) (w y) ≤ L * (t * ‖x-y‖)}
  have hclosed : IsClosed good := isClosed_le ((wc.comp path_cont).dist continuous_const)
    (continuous_const.mul (continuous_id.mul continuous_const))
  have zero : (0:ℝ) ∈ good := by simp [good, path]
  have next (t : ℝ) (ht : t ∈ good ∩ Ico 0 1) : good ∈ 𝓝[>] t := by
    have hn := (path_cont.continuousAt.tendsto.eventually (near (path t))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hzt
    have heq : path z - path t = (z-t) • (x-y) := by dsimp [path]; module
    have hpath : dist (path z) (path t) = (z-t)*‖x-y‖ := by
      rw [dist_eq_norm, heq, norm_smul_of_nonneg (sub_nonneg.mpr (le_of_lt hzt))]
    change dist (w (path z)) (w y) ≤ _
    have ht' := ht.1
    change dist (w (path t)) (w y) ≤ _ at ht'
    rw [hpath] at hz
    nlinarith only [hz, ht', dist_triangle (w (path z)) (w (path t)) (w y)]
  have h1 := (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin zero next
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  simpa [good, path, dist_eq_norm] using h1

/-- Integrals of corresponding densities agree under a finite partition by
rigid motions. The seams can be discarded because the open pieces cover a.e. -/
theorem integral_of_rigid_pieces (S : ι → Set Plane) (e : ι → Plane ≃ᵃⁱ[ℝ] Plane)
    (hS : ∀ i, IsOpen (S i)) (hd : Pairwise (Disjoint on S))
    (he : Pairwise (Disjoint on fun i => e i '' S i))
    (hc : ∀ᵐ x : Plane, x ∈ ⋃ i, S i) (hc' : ∀ᵐ x : Plane, x ∈ ⋃ i, e i '' S i)
    {g f : Plane → ℝ} (hf : Integrable f)
    (hag : ∀ i, EqOn g (f ∘ e i) (S i)) : (∫ x, g x) = ∫ x, f x := by
  have hpiece (i : ι) : IntegrableOn g (S i) := by
    have h := ((rigid_measurePreserving (e i)).integrableOn_image
      (e i).toHomeomorph.measurableEmbedding).mp (hf.integrableOn (s := e i '' S i))
    exact h.congr_fun (hag i).symm (hS i).measurableSet
  calc
    _ = ∫ x in ⋃ i, S i, g x := integral_eq_setIntegral hc _
    _ = ∑ i, ∫ x in S i, g x := integral_iUnion_fintype (fun i => (hS i).measurableSet) hd hpiece
    _ = ∑ i, ∫ x in e i '' S i, f x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(rigid_measurePreserving (e i)).setIntegral_image_emb (e i).toHomeomorph.measurableEmbedding]
      exact setIntegral_congr_fun (hS i).measurableSet (hag i)
    _ = ∫ x in ⋃ i, e i '' S i, f x := (integral_iUnion_fintype
      (fun i => ((e i).toHomeomorph.isOpenMap _ (hS i)).measurableSet) he fun _ => hf.integrableOn).symm
    _ = _ := (integral_eq_setIntegral hc' _).symm

/-- Open pieces in the target and their inverse-transplant maps into the source.
Both tilings may omit their seams from the measure calculation. -/
structure Dissection (ι : Type*) where
  piece : ι → Set Plane
  move : ι → Plane ≃ᵃⁱ[ℝ] Plane
  isOpen : ∀ i, IsOpen (piece i)
  disjoint : Pairwise (Disjoint on piece)
  imagesDisjoint : Pairwise (Disjoint on fun i => move i '' piece i)
  closuresCover : ⋃ i, closure (piece i) = univ
  coverAE : ∀ᵐ x : Plane, x ∈ ⋃ i, piece i
  imagesCoverAE : ∀ᵐ x : Plane, x ∈ ⋃ i, move i '' piece i

/-- A smooth trial whose rotated values match at the seams gives a globally
Lipschitz, piecewise smooth trial, with exactly the same mass and energy. -/
theorem transplant (D : Dissection ι) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {p : ℝ} (hp : 0 < p)
    (agree : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      f (D.move i x) = f (D.move j x)) :
    ∃ w : Plane → ℝ, (∃ L, LipschitzWith L w) ∧
      tsupport w ⊆ ⋃ i, closure (D.piece i) ∩ (D.move i) ⁻¹' tsupport f ∧
      (∀ i, EqOn w (f ∘ D.move i) (closure (D.piece i))) ∧
      (∫ x, |w x| ^ p) = (∫ x, |f x| ^ p) ∧
      (∫ x, ‖fderiv ℝ w x‖ ^ p) = (∫ x, ‖fderiv ℝ f x‖ ^ p) := by
  obtain ⟨L, hlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  have lips (i : ι) : LipschitzWith L (f ∘ D.move i) := by
    simpa using hlip.comp (D.move i).isometry.lipschitz
  obtain ⟨w, hw, hwg⟩ := glue_lipschitz _ (fun _ => isClosed_closure) D.closuresCover
    (fun i => f ∘ D.move i) lips agree
  refine ⟨w, ⟨L, hw⟩, ?_, hwg, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i =>
      isClosed_closure.inter ((isClosed_tsupport f).preimage (D.move i).continuous))
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.closuresCover ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, hi, subset_closure (by
      change f (D.move i x) ≠ 0
      simpa only [hwg i hi, comp_apply] using (show w x ≠ 0 from hx))⟩
  · apply integral_of_rigid_pieces _ _ D.isOpen D.disjoint D.imagesDisjoint D.coverAE D.imagesCoverAE
    · exact (hf.continuous.abs.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
        (hc.abs.rpow_const hp.ne')
    · intro i x hx
      change |w x| ^ p = |f (D.move i x)| ^ p
      rw [hwg i (subset_closure hx), comp_apply]
  · apply integral_of_rigid_pieces _ _ D.isOpen D.disjoint D.imagesDisjoint D.coverAE D.imagesCoverAE
    · exact ((hf.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp.le
        ).integrable_of_hasCompactSupport ((hc.fderiv ℝ).norm.rpow_const hp.ne')
    · intro i x hx
      have heq : w =ᶠ[𝓝 x] f ∘ D.move i :=
        Filter.mem_of_superset ((D.isOpen i).mem_nhds hx) fun y hy => hwg i (subset_closure hy)
      change ‖fderiv ℝ w x‖ ^ p = ‖fderiv ℝ f (D.move i x)‖ ^ p
      rw [heq.fderiv_eq, rigid_fderiv_norm (D.move i) hf x]

end BlaschkeLebesgue.SectorTransplant

end

section

open Set Metric MeasureTheory Filter Function
open scoped Topology RealInnerProductSpace
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.PlanarArcs

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

noncomputable def chart : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

noncomputable def ray (t : ℝ) : Plane := chart.symm (Circle.exp t)

noncomputable def phase (x : Plane) : Real.Angle := (chart x).arg

noncomputable def turn (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (chart.trans (_root_.rotation (Circle.exp t))).trans chart.symm

noncomputable def mirror : Plane ≃ₗᵢ[ℝ] Plane :=
  (chart.trans Complex.conjLIE).trans chart.symm

theorem norm_ray (t : ℝ) : ‖ray t‖ = 1 := by
  simp [ray]

theorem turn_ray (s t : ℝ) : turn s (ray t) = ray (s+t) := by
  simp [turn, ray, _root_.rotation_apply, Circle.exp_add]

theorem mirror_ray (t : ℝ) : mirror (ray t) = ray (-t) := by
  change chart.symm (Complex.conjLIE (chart (chart.symm _))) = chart.symm _
  rw [LinearIsometryEquiv.apply_symm_apply, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl

theorem phase_ray (t : ℝ) : phase (ray t) = (t : Real.Angle) := by
  simpa only [phase, ray, LinearIsometryEquiv.apply_symm_apply, Real.Angle.toCircle_coe]
    using Real.Angle.arg_toCircle (t : Real.Angle)

theorem phase_turn (s : ℝ) {x : Plane} (hx : x ≠ 0) :
    phase (turn s x) = (s : Real.Angle) + phase x := by
  have hc : chart x ≠ 0 := by simpa using hx
  change ((chart (chart.symm (_root_.rotation (Circle.exp s) (chart x)))).arg : Real.Angle) = _
  rw [LinearIsometryEquiv.apply_symm_apply, _root_.rotation_apply,
    Complex.arg_mul_coe_angle (Circle.exp s).coe_ne_zero hc]
  simp only [← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle, phase]

theorem eq_norm_smul_ray {x : Plane} {t : ℝ} (h : phase x = (t : Real.Angle)) :
    x = ‖x‖ • ray t := by
  apply chart.injective
  rw [map_smul, ray, LinearIsometryEquiv.apply_symm_apply]
  have harg := congrArg Real.Angle.toCircle h
  change Circle.exp (chart x).arg = Circle.exp t at harg
  rw [← harg, ← chart.norm_map x]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- An open planar angular interval. Taking directions modulo 2π handles a
cut through this sector without changing its topology. -/
def sector (a b : ℝ) : Set Plane :=
  {x | x ≠ 0 ∧ phase x ∈ ((↑) : ℝ → Real.Angle) '' Ioo a b}

theorem isOpen_sector (a b : ℝ) : IsOpen (sector a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, ht⟩
  have ho : IsOpen (((↑) : ℝ → Real.Angle) '' Ioo a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hc : ContinuousAt phase x :=
    (Complex.continuousAt_arg_coe_angle (by simpa using hx)).comp chart.continuous.continuousAt
  exact inter_mem (isOpen_ne.mem_nhds hx) (hc (ho.mem_nhds ht))

theorem mem_closed_sector_of_mem_closure {a b : ℝ} {x : Plane} (hx : x ≠ 0)
    (hc : x ∈ closure (sector a b)) :
    phase x ∈ ((↑) : ℝ → Real.Angle) '' Icc a b := by
  have ht : ContinuousAt phase x := (Complex.continuousAt_arg_coe_angle (by simpa using hx)).comp chart.continuous.continuousAt
  have him : phase x ∈ closure (phase '' sector a b) := mem_closure_image ht hc
  refine closure_minimal ?_ (isCompact_Icc.image Real.Angle.continuous_coe).isClosed him
  rintro _ ⟨y, hy, rfl⟩
  exact image_mono Ioo_subset_Icc_self hy.2

theorem turn_image_sector (s a b : ℝ) : turn s '' sector a b = sector (s+a) (s+b) := by
  ext y
  obtain ⟨x, rfl⟩ := (turn s).surjective y
  rw [(turn s).injective.mem_set_image]
  constructor
  · rintro ⟨hx,t,ht,he⟩
    exact ⟨by simpa using hx, s+t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [phase_turn s hx, Real.Angle.coe_add, he]⟩
  · rintro ⟨h,t,ht,he⟩
    have hx : x ≠ 0 := by simpa using h
    refine ⟨hx,t-s,⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [phase_turn s hx] at he
    rw [Real.Angle.coe_sub, he]
    abel

theorem phase_fiber_null (t : ℝ) : volume {x : Plane | phase x = (t : Real.Angle)} = 0 := by
  let V := Submodule.span ℝ {ray t}
  have hV : V ≠ ⊤ := by
    intro he
    have hdim := finrank_span_singleton (K := ℝ) (v := ray t) (by
      intro hz
      simpa [hz] using norm_ray t)
    change Module.finrank ℝ V = 1 at hdim
    rw [he] at hdim
    simp [Plane] at hdim
  apply measure_mono_null (t := (V : Set Plane)) _ (Measure.addHaar_submodule volume V hV)
  intro x hx
  rw [eq_norm_smul_ray hx]
  exact V.smul_mem _ (Submodule.subset_span (by simp))

theorem angle_eq_phase {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle x y = |(phase y - phase x).toReal| := by
  have hxc : chart x ≠ 0 := by simpa using hx
  have hyc : chart y ≠ 0 := by simpa using hy
  rw [← chart.toLinearIsometry.angle_map x y]
  change InnerProductGeometry.angle (chart x) (chart y) = _
  rw [Complex.orientation.angle_eq_abs_oangle_toReal hxc hyc, Complex.oangle,
    Complex.arg_mul_coe_angle (by simpa using hxc) hyc, Complex.arg_conj_coe_angle]
  simp only [phase, sub_eq_add_neg, add_comm]

theorem wedge_subset {a h : ℝ} {x : Plane} (hx : x ≠ 0)
    (ha : InnerProductGeometry.angle x (ray a) < h) : x ∈ sector (a-h) (a+h) := by
  rw [InnerProductGeometry.angle_comm, angle_eq_phase (by
    intro he
    simpa [he] using norm_ray a) hx, phase_ray] at ha
  let d := (phase x - (a : Real.Angle)).toReal
  have hd : -h < d ∧ d < h := abs_lt.mp ha
  refine ⟨hx, a+d, ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
  dsimp [d]
  rw [Real.Angle.coe_toReal]
  abel

theorem ray_eq_of_coe {s t : ℝ} (h : (s : Real.Angle) = t) : ray s = ray t := by
  have he : Circle.exp s = Circle.exp t := congrArg Real.Angle.toCircle h
  unfold ray
  rw [he]

theorem ray_add_period (t : ℝ) (k : ℤ) : ray (t + k*(2*Real.pi)) = ray t := by
  apply ray_eq_of_coe
  rw [← zsmul_eq_mul, Real.Angle.coe_add, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
    zsmul_zero, add_zero]

theorem sector_disjoint_of_intervals {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2*Real.pi) (hc : 0 ≤ c) (hd : d ≤ 2*Real.pi)
    (h : Disjoint (Ioo a b) (Ioo c d)) : Disjoint (sector a b) (sector c d) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_, s, hs, hxs⟩ ⟨_, t, ht, hxt⟩
  have hm {z : ℝ} (hl : 0 < z) (hu : z < 2*Real.pi) : z ∈ Ico 0 (0+2*Real.pi) := by
    exact ⟨hl.le, by simpa using hu⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi) (a := 0)
    (hm (ha.trans_lt hs.1) (hs.2.trans_le hb)) (hm (hc.trans_lt ht.1) (ht.2.trans_le hd))).mp
    (hxs.trans hxt.symm)
  exact Set.disjoint_left.mp h hs (he ▸ ht)

theorem sector_cover_ae {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (cover : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (a i) (b i)) :
    ∀ᵐ x : Plane, x ∈ ⋃ i, sector (a i) (b i) := by
  have avoid (t : ℝ) : ∀ᵐ x : Plane, phase x ≠ (t : Real.Angle) := by
    exact ae_iff.mpr (by simpa only [not_not] using phase_fiber_null t)
  filter_upwards [ae_all_iff.mpr (fun i : ι => avoid (a i)),
    ae_all_iff.mpr (fun i : ι => avoid (b i)), volume.ae_ne (0 : Plane)] with x hlow hhigh hx
  have hall : phase x ∈ ((↑) : ℝ → Real.Angle) '' Ico 0 (0+2*Real.pi) := by
    exact (AddCircle.coe_image_Ico_eq (2*Real.pi) 0).symm ▸ mem_univ (phase x)
  obtain ⟨t, ht, he⟩ := hall
  obtain ⟨i, hi⟩ := cover t ⟨ht.1, by simpa using ht.2.le⟩
  refine mem_iUnion.mpr ⟨i, hx, t, ⟨hi.1.lt_of_ne ?_,hi.2.lt_of_ne ?_⟩,he⟩
  · rintro h
    exact hlow i (he.symm.trans (congrArg _ h.symm))
  · rintro h
    exact hhigh i (he.symm.trans (congrArg _ h))

/-- The same positive-length intervals may be placed in two orders. Each
piece moves by the rotation taking its left endpoint to its counterpart. -/
noncomputable def dissection {ι : Type*} [Fintype ι] (a b w : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 2*Real.pi)
    (hb : ∀ i, 0 ≤ b i ∧ b i + w i ≤ 2*Real.pi)
    (da : Pairwise (Disjoint on fun i => Ioo (a i) (a i+w i)))
    (db : Pairwise (Disjoint on fun i => Ioo (b i) (b i+w i)))
    (ca : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (a i) (a i+w i))
    (cb : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (b i) (b i+w i)) : Dissection ι := by
  let e (i : ι) := (turn (b i-a i)).toAffineIsometryEquiv
  let S (i : ι) := sector (a i) (a i+w i)
  have imgs (i : ι) : e i '' S i = sector (b i) (b i+w i) := by
    change turn _ '' sector _ _ = _
    rw [turn_image_sector]
    congr 1 <;> ring
  have hca := sector_cover_ae a (fun i => a i+w i) ca
  refine ⟨S, e, fun _ => isOpen_sector .., fun i j h => sector_disjoint_of_intervals
    (ha i).1 (ha i).2 (ha j).1 (ha j).2 (da h), ?_, ?_, hca, ?_⟩
  · intro i j h
    change Disjoint (e i '' S i) (e j '' S j)
    rw [imgs, imgs]
    exact sector_disjoint_of_intervals (hb i).1 (hb i).2 (hb j).1 (hb j).2 (db h)
  · have hd : Dense (⋃ i, S i) := volume.dense_of_ae hca
    rw [← closure_iUnion_of_finite]
    exact hd.closure_eq
  · simpa only [imgs] using sector_cover_ae b (fun i => b i+w i) cb

end BlaschkeLebesgue.PlanarArcs

end

section

open Set

namespace BlaschkeLebesgue.AngularTiling

/-- Two angles differ by a rotation about the origin through a whole chamber
pair, or by such a rotation after reflection across the axis at angle c. -/
def Dihedral (c L x y : ℝ) : Prop :=
  ∃ k : ℤ, y = x + k*(2*L) ∨ y = 2*c-x+k*(2*L)

theorem dihedral_refl (c L x : ℝ) : Dihedral c L x x :=
  ⟨0, Or.inl (by simp)⟩

theorem dihedral_symm {c L x y : ℝ} (h : Dihedral c L x y) : Dihedral c L y x := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨-k, Or.inl (by rw [h, Int.cast_neg]; ring)⟩
  · exact ⟨k, Or.inr (by rw [h]; ring)⟩

theorem dihedral_trans {c L x y z : ℝ} (h : Dihedral c L x y) (h' : Dihedral c L y z) :
    Dihedral c L x z := by
  obtain ⟨j, hj | hj⟩ := h <;> obtain ⟨k, hk | hk⟩ := h'
  · exact ⟨j+k, Or.inl (by rw [hk, hj, Int.cast_add]; ring)⟩
  · exact ⟨k-j, Or.inr (by rw [hk, hj, Int.cast_sub]; ring)⟩
  · exact ⟨j+k, Or.inr (by rw [hk, hj, Int.cast_add]; ring)⟩
  · exact ⟨k-j, Or.inl (by rw [hk, hj, Int.cast_sub]; ring)⟩

/-- Ordered cuts in the two angle charts. A tile translates by the difference
of its paired starting cuts. Marks allow zero-width pieces and the circle's
identified endpoints to be treated uniformly. -/
structure Certificate (n : ℕ) (T c L : ℝ) where
  actual : Fin (n+1) → ℝ
  reference : Fin (n+1) → ℝ
  assign : Equiv.Perm (Fin n)
  actual_mono : Monotone actual
  reference_mono : Monotone reference
  actual_zero : actual 0 = 0
  reference_zero : reference 0 = 0
  actual_end : actual (Fin.last n) = T
  reference_end : reference (Fin.last n) = T
  length_eq : ∀ i, reference (assign i).succ - reference (assign i).castSucc =
    actual i.succ - actual i.castSucc
  mark : Fin (n+1) → ℝ
  collapsed : ∀ i : Fin n, actual i.castSucc = actual i.succ → mark i.castSucc = mark i.succ
  periodicMark : mark 0 = mark (Fin.last n)
  leftOrbit : ∀ i, Dihedral c L (reference (assign i).castSucc) (c + mark i.castSucc)
  rightOrbit : ∀ i, Dihedral c L (reference (assign i).succ) (c + mark i.succ)

namespace Certificate
variable {n : ℕ} {T c L : ℝ} (A : Certificate n T c L)

def move (i : Fin n) (x : ℝ) : ℝ := x + (A.reference (A.assign i).castSucc - A.actual i.castSucc)

theorem move_left (i : Fin n) : A.move i (A.actual i.castSucc) = A.reference (A.assign i).castSucc := by
  dsimp [move]; ring

theorem move_right (i : Fin n) : A.move i (A.actual i.succ) = A.reference (A.assign i).succ := by
  dsimp [move]; linarith [A.length_eq i]

theorem eq_mark {i j : Fin (n+1)} (h : A.actual i = A.actual j) : A.mark i = A.mark j := by
  suffices ha : ∀ j : Fin (n+1), ∀ i ≤ j, A.actual i = A.actual j → A.mark i = A.mark j by
    rcases le_total i j with hij | hji
    · exact ha _ _ hij h
    · exact (ha _ _ hji h.symm).symm
  intro t
  induction t using Fin.induction with
  | zero =>
    intro s hs _
    rw [show s = 0 by exact le_antisymm hs (Fin.zero_le _)]
  | succ k ih =>
    intro s hs he
    by_cases hsk : s = k.succ
    · rw [hsk]
    have hsk' : s ≤ k.castSucc := by
      have hlt := lt_of_le_of_ne hs hsk
      change s.val < k.val + 1 at hlt
      change s.val ≤ k.val
      omega
    have hmid := A.actual_mono hsk'
    have hk := A.actual_mono (Fin.castSucc_le_succ k)
    exact (ih s hsk' (by linarith)).trans (A.collapsed k (by linarith))

private theorem seam_ordered {i j : Fin n} (hij : i < j) {x : ℝ}
    (hi : x ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : x ∈ Icc (A.actual j.castSucc) (A.actual j.succ)) :
    Dihedral c L (A.move i x) (A.move j x) := by
  have hmid := A.actual_mono (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
  have he : x = A.actual i.succ := by linarith [hi.2,hj.1]
  have he' : x = A.actual j.castSucc := by linarith [hi.2,hj.1]
  have hmark := A.eq_mark (he.symm.trans he')
  have h1 := A.rightOrbit i
  rw [← A.move_right, ← he, hmark] at h1
  have h2 := A.leftOrbit j
  rw [← A.move_left, ← he'] at h2
  exact dihedral_trans h1 (dihedral_symm h2)

private theorem seam_wrap {i j : Fin n}
    (hi : (0:ℝ) ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : T ∈ Icc (A.actual j.castSucc) (A.actual j.succ)) :
    Dihedral c L (A.move i 0) (A.move j T) := by
  have hleft := A.actual_mono (Fin.zero_le i.castSucc)
  have hright := A.actual_mono (Fin.le_last j.succ)
  rw [A.actual_zero] at hleft
  rw [A.actual_end] at hright
  have hi' := le_antisymm hi.1 hleft
  have hj' := le_antisymm hright hj.2
  have hmark := (A.eq_mark (hi'.trans A.actual_zero.symm)).trans
    (A.periodicMark.trans (A.eq_mark (A.actual_end.trans hj'.symm)))
  have h1 := A.leftOrbit i
  rw [← A.move_left, hi', hmark] at h1
  have h2 := A.rightOrbit j
  rw [← A.move_right, hj'] at h2
  exact dihedral_trans h1 (dihedral_symm h2)

/-- Pointwise compatibility of the two angular rotations on every seam,
including the seam identified across the chart boundary. -/
theorem seam {i j : Fin n} {x y : ℝ}
    (hi : x ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : y ∈ Icc (A.actual j.castSucc) (A.actual j.succ))
    (h : x = y ∨ x = 0 ∧ y = T ∨ x = T ∧ y = 0) :
    Dihedral c L (A.move i x) (A.move j y) := by
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact A.seam_ordered hij hi hj
    · exact dihedral_refl .. 
    · exact dihedral_symm (A.seam_ordered hji hj hi)
  · exact A.seam_wrap hi hj
  · exact dihedral_symm (A.seam_wrap hj hi)

/-- Every point has a positive-width incident interval, even when some
consecutive cuts coincide and the point is a chart endpoint. -/
theorem cut_cover (f : Fin (n+1) → ℝ) (hspan : f 0 < f (Fin.last n)) {x : ℝ}
    (hx : x ∈ Icc (f 0) (f (Fin.last n))) :
    ∃ i : Fin n, f i.castSucc < f i.succ ∧ x ∈ Icc (f i.castSucc) (f i.succ) := by
  have right (j : Fin (n+1)) : f 0 ≤ x → x < f j →
      ∃ i : Fin n, f i.castSucc ≤ x ∧ x < f i.succ := by
    induction j using Fin.induction with
    | zero => intro h h'; exact False.elim (not_lt_of_ge h h')
    | succ j ih =>
      intro h h'
      by_cases hmid : f j.castSucc ≤ x
      · exact ⟨j, hmid, h'⟩
      · exact ih h (lt_of_not_ge hmid)
  have left (j : Fin (n+1)) : f 0 < x → x ≤ f j →
      ∃ i : Fin n, f i.castSucc < x ∧ x ≤ f i.succ := by
    induction j using Fin.induction with
    | zero => intro h h'; exact False.elim (not_le_of_gt h h')
    | succ j ih =>
      intro h h'
      by_cases hmid : x ≤ f j.castSucc
      · exact ih h hmid
      · exact ⟨j, lt_of_not_ge hmid, h'⟩
  rcases hx.2.lt_or_eq with h | he
  · obtain ⟨i,hi,hj⟩ := right _ hx.1 h
    exact ⟨i, hi.trans_lt hj, hi, hj.le⟩
  · obtain ⟨i,hi,hj⟩ := left _ (hspan.trans_eq he.symm) hx.2
    exact ⟨i, hi.trans_le hj, hi.le, hj⟩

theorem actual_cover (hT : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∃ i : Fin n, A.actual i.castSucc < A.actual i.succ ∧
      x ∈ Icc (A.actual i.castSucc) (A.actual i.succ) := by
  apply cut_cover
  · simpa only [A.actual_zero,A.actual_end] using hT
  · simpa only [A.actual_zero,A.actual_end] using hx

theorem reference_cover (hT : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∃ i : Fin n, A.reference (A.assign i).castSucc < A.reference (A.assign i).succ ∧
      x ∈ Icc (A.reference (A.assign i).castSucc) (A.reference (A.assign i).succ) := by
  obtain ⟨j,hj,hx'⟩ := cut_cover A.reference
    (by simpa only [A.reference_zero,A.reference_end] using hT)
    (by simpa only [A.reference_zero,A.reference_end] using hx)
  exact ⟨A.assign.symm j, by simpa using hj, by simpa using hx'⟩

theorem open_disjoint (f : Fin (n+1) → ℝ) (hf : Monotone f) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Ioo (f i.castSucc) (f i.succ)) (Ioo (f j.castSucc) (f j.succ)) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := hf (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h)
    linarith [hi.2,hj.1]
  · have := hf (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h)
    linarith [hi.1,hj.2]

end Certificate

end BlaschkeLebesgue.AngularTiling

end

section

open Set Metric
open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1
open scoped RealInnerProductSpace

namespace BlaschkeLebesgue.Circumcontacts

/-- Maximum distance of a point of a compact body from a given center. -/
noncomputable def outerRadius (K : Set Plane) (c : Plane) : ℝ :=
  sSup ((dist c) '' K)

lemma radius_attained {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (c : Plane) :
    ∃ a ∈ K, dist c a = outerRadius K c ∧ ∀ y ∈ K, dist c y ≤ outerRadius K c := by
  have hc := hK.image (continuous_const.dist continuous_id : Continuous (dist c))
  obtain ⟨a, ha, he⟩ := hc.sSup_mem (hne.image _)
  exact ⟨a, ha, he, fun y hy => le_csSup hc.bddAbove ⟨y, hy, rfl⟩⟩

lemma outerRadius_continuous {K : Set Plane} (hK : IsCompact K) : Continuous (outerRadius K) :=
  hK.continuous_sSup (f := fun c y => dist c y) (continuous_fst.dist continuous_snd)

lemma inball_outer_bound {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hc : closedBall c r ⊆ K) : outerRadius K c ≤ 1-r := by
  have hne := hK.2.2.1.mono interior_subset
  obtain ⟨y, hy, hey, _⟩ := radius_attained hK.1 hne c
  rw [← hey]
  by_cases hd : dist c y = 0
  · rw [hd]
    linarith [admissible_radius_le_half hK hr hc]
  have hsub : closedBall c r ⊆ closedBall y 1 := fun z hz => dist_le_one hK (hc hz) hy
  linarith [radius_add_dist_le_of_subset hr (lt_of_le_of_ne dist_nonneg (Ne.symm hd)) hsub]

/-- One center supports both extremal disks. The final assertion characterizes
its outer radius among centers in the body. -/
theorem common_center {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, outerRadius K c = 1 - inradius K ∧
      closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1 - inradius K) ∧
      ∀ z ∈ K, outerRadius K c ≤ outerRadius K z := by
  have hn := hK.2.2.1.mono interior_subset
  obtain ⟨c, hc, hmin⟩ := hK.1.exists_isMinOn hn (outerRadius_continuous hK.1).continuousOn
  obtain ⟨a, ha, he, hmax⟩ := radius_attained hK.1 hn c
  have hR : outerRadius K c ≤ 1 := he ▸ dist_le_one hK hc ha
  have hball := ball_complement hK hmax
  have hrad : inradius K = 1 - outerRadius K c := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, le_rfl, c, by simpa using hc⟩
      · rintro r ⟨hr, z, hz⟩
        have hzK := hz (mem_closedBall_self hr)
        have hm : outerRadius K c ≤ outerRadius K z := hmin hzK
        have hbound : outerRadius K z ≤ 1-r := inball_outer_bound hK hr hz
        linarith only [hm,hbound]
    · exact le_csSup
        ⟨1/2, fun r ⟨hr,z,hz⟩ => admissible_radius_le_half hK hr hz⟩
        ⟨sub_nonneg.mpr hR, c, hball⟩
  refine ⟨c, hc, by linarith, hrad.symm ▸ hball, ?_, fun z hz => hmin hz⟩
  intro y hy
  change dist y c ≤ 1 - inradius K
  rw [dist_comm]
  linarith [hmax y hy]


/-- Planar Carathéodory in a form permitting repeated vertices. -/
theorem triangle_of_mem_hull {S : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  classical
  let F := Caratheodory.minCardFinsetOfMemConvexHull hx
  have hF : (F : Set Plane) ⊆ S := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have hm : x ∈ convexHull ℝ (F : Set Plane) := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
  have hn : F.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
  have hd := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx).card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : F → Plane)))
  have hbound : F.card ≤ 3 := by
    change Fintype.card F ≤ _ at hd
    simpa [Plane] using hd.trans (Nat.add_le_add_right hdim 1)
  have choices : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
    have := Finset.card_pos.mpr hn
    omega
  rcases choices with h | h | h
  · obtain ⟨a, hfa⟩ := Finset.card_eq_one.mp h
    rw [hfa] at hF hm
    have ha : a ∈ S := hF (by simp)
    exact ⟨a,ha,a,ha,a,ha,by simpa using hm⟩
  · obtain ⟨a,b,_,hfab⟩ := Finset.card_eq_two.mp h
    rw [hfab] at hF hm
    exact ⟨a,hF (by simp),b,hF (by simp),b,hF (by simp),by simpa using hm⟩
  · obtain ⟨a,b,c,_,_,_,hfabc⟩ := Finset.card_eq_three.mp h
    rw [hfabc] at hF hm
    exact ⟨a,hF (by simp),b,hF (by simp),c,hF (by simp),by simpa using hm⟩

private lemma compact_join {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let blend (p : ℝ × Plane × Plane) := (1-p.1) • p.2.1 + p.1 • p.2.2
  have hc : Continuous blend := by dsimp [blend]; fun_prop
  convert (isCompact_Icc.prod (hS.prod hT)).image hc using 1
  ext x
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hx⟩ := mem_convexJoin.mp h
    rw [segment_eq_image] at hx
    obtain ⟨t,ht,he⟩ := hx
    exact ⟨(t,a,b), ⟨ht,ha,hb⟩,he⟩
  · rintro ⟨⟨t,a,b⟩,⟨ht,ha,hb⟩,rfl⟩
    apply mem_convexJoin.mpr
    refine ⟨a,ha,b,hb,?_⟩
    rw [segment_eq_image]
    exact ⟨t,ht,rfl⟩

theorem compact_planar_hull {S : Set Plane} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  suffices convexHull ℝ S = convexJoin ℝ S (convexJoin ℝ S S) by
    rw [this]; exact compact_join hS (compact_join hS hS)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a,ha,b,hb,c,hc,hm⟩ := triangle_of_mem_hull hx
    rw [← convexJoin_singleton_segment] at hm
    exact convexJoin_mono (singleton_subset_iff.mpr ha) (segment_subset_convexJoin hb hc) hm
  · intro x hx
    obtain ⟨a,ha,y,hy,hxy⟩ := mem_convexJoin.mp hx
    obtain ⟨b,hb,c,hc,hy'⟩ := mem_convexJoin.mp hy
    apply (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S ha) _ hxy
    exact (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S hb) (subset_convexHull ℝ S hc) hy'


/-- The center of a smallest enclosing disk lies in the convex hull of its
contacts. Centers are minimized over the compact convex body itself. -/
theorem center_mem_contact_hull {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {c : Plane} (hc : c ∈ K) (hmin : ∀ z ∈ K, outerRadius K c ≤ outerRadius K z) :
    c ∈ convexHull ℝ {a ∈ K | dist c a = outerRadius K c} := by
  let R := outerRadius K c
  let C := {a ∈ K | dist c a = R}
  let H := convexHull ℝ C
  have hkn : K.Nonempty := ⟨c,hc⟩
  obtain ⟨a, ha, hed, hmax⟩ := radius_attained hK hkn c
  have hCn : C.Nonempty := ⟨a,ha,hed⟩
  have hC : IsCompact C := hK.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  have hH : IsCompact H := compact_planar_hull hC
  have hHK : H ⊆ K := convexHull_min (fun x hx => hx.1) hconv
  change c ∈ H
  by_contra hn
  obtain ⟨q,hq,hnearest⟩ := exists_norm_eq_iInf_of_complete_convex (hCn.mono (subset_convexHull ℝ C))
    hH.isComplete (convex_convexHull ℝ C) c
  let d := q-c
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hq)))
  have hdir (z) (hz : z ∈ C) : ‖d‖ ^ 2 ≤ inner ℝ (z-c) d := by
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ C) hq).mp
      hnearest z (subset_convexHull ℝ C hz)
    rw [show c-q = -d by dsimp [d]; abel, inner_neg_left, ← real_inner_comm d (z-q)] at hproj
    rw [show z-c = z-q+d by dsimp [d]; abel, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  let B := {z ∈ K | inner ℝ (z-c) d ≤ ‖d‖^2/2}
  have hB : IsCompact B := hK.inter_right (isClosed_le
    (show Continuous (fun z : Plane => inner ℝ (z - c) d) by fun_prop) continuous_const)
  have hcB : c ∈ B := ⟨hc, by simp only [sub_self, inner_zero_left]; positivity⟩
  obtain ⟨b,hb,heB,hBm⟩ := radius_attained hB ⟨c,hcB⟩ c
  have hbR : outerRadius B c < R := by
    have hbK := hmax b hb.1
    rw [heB] at hbK
    apply lt_of_le_of_ne hbK
    intro he
    have hbc : b ∈ C := ⟨hb.1, heB.trans he⟩
    have hp := hdir b hbc
    nlinarith only [hp, hb.2, sq_pos_of_pos hdn]
  let t := min (1/2 : ℝ) ((R-outerRadius B c)/(2*‖d‖))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hbR) (by positivity))
  have ht1 : t ≤ (1:ℝ)/2 := min_le_left _ _
  have htd : t*‖d‖ < R - outerRadius B c := by
    have hbnd : t ≤ (R-outerRadius B c)/(2*‖d‖) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 2*‖d‖ by positivity)).mp hbnd
    nlinarith only [hh, hbR]
  let z := c+t • d
  have hzK : z ∈ K := by
    have he : z = (1-t) • c + t • q := by dsimp [z,d]; module
    rw [he]
    exact hconv hc (hHK hq) (by linarith) ht.le (by ring)
  obtain ⟨y,hy,hyfar,_⟩ := radius_attained hK hkn z
  have hyR : R ≤ dist z y := hyfar ▸ hmin z hzK
  by_cases hyB : y ∈ B
  · have hzdist : dist z c = t*‖d‖ := by
      rw [dist_eq_norm, show z-c = t • d by dsimp [z]; abel, norm_smul_of_nonneg ht.le]
    linarith only [hyR, dist_triangle z c y, hzdist, hBm y hyB, htd]
  · have hdpos : ‖d‖^2/2 < inner ℝ (y-c) d := lt_of_not_ge (fun e => hyB ⟨hy,e⟩)
    have hsq : dist z y ^ 2 = dist c y ^ 2 + t^2*‖d‖^2 - 2*t*inner ℝ (y-c) d := by
      rw [dist_comm z y, dist_eq_norm, dist_comm c y, dist_eq_norm,
        show y-z = y-c-t • d by dsimp [z]; abel, norm_sub_square,
        norm_smul_of_nonneg ht.le, real_inner_smul_right]
      ring
    have hstrict : t ^ 2 * ‖d‖^2 < 2*t*inner ℝ (y-c) d := by
      have hA : t * ‖d‖^2 ≤ ‖d‖^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1-t by linarith) (sq_nonneg ‖d‖)]
      have : t*‖d‖^2 < 2*inner ℝ (y-c) d := by linarith
      nlinarith only [mul_lt_mul_of_pos_left this ht]
    have hy1 : dist c y ≤ R := hmax y hy
    have hsq' := sq_le_sq' (by linarith [dist_nonneg (x:=c) (y:=y)] : -dist z y ≤ dist c y)
      (le_trans hy1 hyR)
    linarith only [hsq,hsq',hstrict]

/-- The inner disk and a supporting triangle of outer contacts share a center.
Vertices may repeat in the disk case. -/
theorem common_center_contacts {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1-inradius K) ∧
      ∃ a ∈ K, ∃ b ∈ K, ∃ e ∈ K,
        dist c a = 1-inradius K ∧ dist c b = 1-inradius K ∧ dist c e = 1-inradius K ∧
        c ∈ convexHull ℝ ({a,b,e} : Set Plane) := by
  obtain ⟨c,hc,hR,hin,hout,hmin⟩ := common_center hK
  obtain ⟨a,ha,b,hb,e,he,hmem⟩ := triangle_of_mem_hull
    (center_mem_contact_hull hK.1 hK.2.1 hc hmin)
  exact ⟨c,hc,hin,hout,a,ha.1,b,hb.1,e,he.1,ha.2.trans hR,hb.2.trans hR,he.2.trans hR,hmem⟩


/-- Three unit directions for the inball cap construction. Their outer apices
belong to the body and satisfy the diameter constraint in every pair. -/
theorem normalized_contacts {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1-inradius K) ∧
    ∃ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) ∧ 0 ∈ convexHull ℝ (range u) ∧
      (∀ i j, (1-inradius K) * dist (u i) (u j) ≤ 1) ∧
      (∀ i, c + (1-inradius K) • u i ∈ K) := by
  obtain ⟨c,hc,hin,hout,a,ha,b,hb,e,he,hda,hdb,hde,hmem⟩ := common_center_contacts hK
  let R := 1 - inradius K
  have hp : 0 < R := by dsimp [R]; linarith [inradius_le_half hK]
  let v : Fin 3 → Plane := ![a,b,e]
  let f (x : Plane) := R⁻¹ • (x-c)
  let u := f ∘ v
  have hv (i : Fin 3) : v i ∈ K := by fin_cases i <;> simp_all [v]
  have hd (i : Fin 3) : dist c (v i) = R := by fin_cases i <;> simp_all [v,R]
  have hu (i : Fin 3) : ‖u i‖ = 1 := by
    change ‖R⁻¹ • (v i - c)‖ = 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), ← dist_eq_norm, dist_comm, hd,
      inv_mul_cancel₀ hp.ne']
  have hap (i : Fin 3) : c + R • u i = v i := by
    change c + R • R⁻¹ • (v i-c) = v i
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    abel
  have hset : range v = ({a,b,e} : Set Plane) := by ext y; simp [v]; tauto
  have hpre : convexHull ℝ (range v) ⊆ f ⁻¹' convexHull ℝ (range u) := by
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    · intro x hx y hy s t hs ht hst
      have hblend : f (s • x + t • y) = s • f x + t • f y := by
        dsimp [f]
        have heq : s • x + t • y - c = s • (x-c) + t • (y-c) := by
          have H : s • c + t • c = c := by rw [← add_smul, hst, one_smul]
          rw [smul_sub, smul_sub]
          calc
            s • x + t • y - c = s • x + t • y - (s • c + t • c) := by rw [H]
            _ = _ := by abel
        rw [heq, smul_add, smul_comm R⁻¹ s, smul_comm R⁻¹ t]
      change f (s • x + t • y) ∈ convexHull ℝ (range u)
      rw [hblend]
      exact (convex_convexHull ℝ (range u)) hx hy hs ht hst
  refine ⟨c,hc,hin,hout,u,hu,?_,?_,fun i => hap i ▸ hv i⟩
  · have h := hpre (hset.symm ▸ hmem)
    simpa [f] using h
  · intro i j
    have heq : R*dist (u i) (u j) = dist (v i) (v j) := by
      rw [← hap i, ← hap j, dist_add_left, dist_eq_norm, dist_eq_norm,
        ← smul_sub, norm_smul_of_nonneg hp.le]
    exact heq.trans_le (dist_le_one hK (hv i) (hv j))


/-- For equal norm endpoints the chord midpoint minimizes distance to the origin
along the chord. The inequality below avoids division by the midpoint norm. -/
private lemma midpoint_le_on_chord {a b y : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hy : y ∈ segment ℝ a b) : ‖a+b‖ ≤ 2*‖y‖ := by
  obtain ⟨s,t,_,_,hst,rfl⟩ := hy
  have heq : inner ℝ (a+b) a = inner ℝ (a+b) b := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    ring
  have ht : inner ℝ (a+b) (s • a+t • b) = inner ℝ (a+b) b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq,
      ← add_mul, hst, one_mul]
  have hsq := real_inner_self_eq_norm_sq (a+b)
  rw [inner_add_right, heq] at hsq
  have hle := real_inner_le_norm (a+b) (s • a+t • b)
  rw [ht] at hle
  by_cases hz : ‖a+b‖ = 0
  · rw [hz]; positivity
  · exact le_of_mul_le_mul_left (a:=‖a+b‖) (by nlinarith only [hle, hsq])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

/-- A triangle containing the origin cuts the ray opposite its vertex. -/
private lemma opposite_on_chord {a b e : Plane} (he : ‖e‖ = 1)
    (h0 : 0 ∈ convexHull ℝ ({e,a,b} : Set Plane)) :
    ∃ y ∈ segment ℝ a b, ‖y‖ = -inner ℝ e y := by
  rw [← convexJoin_singleton_segment] at h0
  obtain ⟨e',he',y,hy,s,t,hs,ht,hst,hz⟩ := mem_convexJoin.mp h0
  have he'e : e' = e := he'
  subst e'
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hs1 : s = 1 := by linarith
    rw [hs1,one_smul,zero_smul,add_zero] at hz
    simp [hz] at he
  have hneg : t • y = -(s • e) := by
    calc t • y = (s • e + t • y) - s • e := by abel
         _ = _ := by rw [hz, zero_sub]
  have hnorm := congrArg norm hneg
  simp only [norm_neg,norm_smul_of_nonneg hs,norm_smul_of_nonneg ht,he,mul_one] at hnorm
  have hinner := congrArg (fun w => inner ℝ e w) hneg
  simp only [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
    one_pow,mul_one] at hinner
  exact ⟨y,hy,(mul_left_cancel₀ ht0 (by linarith : t * ‖y‖ = t * (-inner ℝ e y)))⟩

/-- Sharp separation of circumcontact directions, expressed without angles.
For unit vectors the left side is twice the cosine of half their separation. -/
theorem pair_protection {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {R : ℝ} (hR : 0 < R)
    (hd : ∀ i j, R * dist (u i) (u j) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    ‖u i + u j‖ ≤ 2 * (1 / (2*R^2) - 1) := by
  let κ := 1 / (2*R^2) - 1
  have hdot (m n : Fin 3) : -κ ≤ inner ℝ (u m) (u n) := by
    have hdist : dist (u m) (u n) ≤ 1/R :=
      (le_div_iff₀ hR).mpr (by simpa [mul_comm] using hd m n)
    have hs : dist (u m) (u n) ^ 2 ≤ (1/R)^2 := by gcongr
    have hv := norm_sub_square (u m) (u n)
    rw [← dist_eq_norm,hu,hu] at hv
    have hpow : (1/R)^2 = 2*(1/(2*R^2)) := by field_simp
    dsimp [κ]
    linarith
  have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ m : Fin 3, m=k ∨ m=i ∨ m=j := by decide
  obtain ⟨k,hk⟩ := hthird i j hij
  have hsub : range u ⊆ ({u k,u i,u j} : Set Plane) := by
    rintro _ ⟨n,rfl⟩
    rcases hk n with rfl | rfl | rfl <;> simp
  obtain ⟨y,hy,hyop⟩ := opposite_on_chord (hu k) (convexHull_mono hsub h0)
  have hmid := midpoint_le_on_chord (hu i) (hu j) hy
  have hyb : -κ ≤ inner ℝ (u k) y := by
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := hy
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    calc -κ = s*(-κ) + t*(-κ) := by rw [← add_mul,hst,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hdot k i) hs)
           (mul_le_mul_of_nonneg_left (hdot k j) ht)
  change ‖u i + u j‖ ≤ 2*κ
  linarith


/-- The individual unit-ball hull occurring inside the union in H1. -/
def unitBallCap (r : ℝ) (u : Plane) : Set Plane :=
  {x | ∀ z : Plane, closedBall 0 r ⊆ closedBall z 1 →
    (1-r) • u ∈ closedBall z 1 → x ∈ closedBall z 1}

/-- The unit disk tangent to the incircle in direction n excludes every
exterior point on that ray, unless the cap apex itself misses that disk. -/
theorem cap_outer_direction {r t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ht : r < t)
    {u n : Plane} (hu : ‖u‖=1) (hn : ‖n‖=1) (hx : t • n ∈ unitBallCap r u) :
    1/(2*(1-r)^2)-1 < inner ℝ n u := by
  let R := 1-r
  have hR : 0 < R := sub_pos.mpr hr1
  have ht0 := hr.trans_lt ht
  by_contra! h
  have hden : 0 < 2*R^2 := by positivity
  have hineq : (inner ℝ n u + 1) * (2*R^2) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    dsimp [R]; linarith
  let z := -(R • n)
  have hz : dist (0:Plane) z = R := by
    simp [z,norm_smul_of_nonneg hR.le,hn]
  have hinc : closedBall (0:Plane) r ⊆ closedBall z 1 := by
    intro w hw
    have h0 : dist w 0 ≤ r := hw
    change dist w z ≤ 1
    linarith [dist_triangle w 0 z, show r+R=1 by dsimp[R]; ring]
  have hap : R • u ∈ closedBall z 1 := by
    change dist (R • u) (-(R • n)) ≤ 1
    rw [dist_eq_norm, sub_neg_eq_add, ← smul_add, norm_smul_of_nonneg hR.le]
    have hsq : (R*‖u+n‖)^2 ≤ (1:ℝ)^2 := by
      rw [mul_pow, norm_add_sq_real, hu, hn, real_inner_comm n u]
      nlinarith only [hineq]
    exact (sq_le_sq₀ (mul_nonneg hR.le (norm_nonneg _)) zero_le_one).mp hsq
  have hbad := hx z hinc hap
  change dist (t • n) (-(R • n)) ≤ 1 at hbad
  rw [dist_eq_norm,sub_neg_eq_add,← add_smul,norm_smul_of_nonneg (add_nonneg ht0.le hR.le), hn, mul_one] at hbad
  dsimp [R] at hbad
  linarith

/-- Circumcontact caps have disjoint parts strictly outside the common incircle. -/
theorem outer_caps_disjoint {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1) (h0 : 0 ∈ convexHull ℝ (range u))
    (hd : ∀ i j, (1-r) * dist (u i) (u j) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (unitBallCap r (u i) \ closedBall 0 r) (unitBallCap r (u j) \ closedBall 0 r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hnx : r < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx.2
  have hp := hr.trans_lt hnx
  let n := ‖x‖⁻¹ • x
  have hn : ‖n‖ = 1 := by simp [n,norm_smul_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hxray : ‖x‖ • n = x := by dsimp [n]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hi := cap_outer_direction hr hr1 hnx (hu i) hn (hxray.symm ▸ hx.1)
  have hj := cap_outer_direction hr hr1 hnx (hu j) hn (hxray.symm ▸ hy.1)
  have hsum := pair_protection hu h0 (sub_pos.mpr hr1) hd hij
  have hcs := real_inner_le_norm n (u i + u j)
  rw [inner_add_right,hn,one_mul] at hcs
  linarith


/-- Above the disk's outer radius, the three contact directions are distinct. -/
theorem contact_directions_injective {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {R : ℝ} (hR : 1/2 < R)
    (hd : ∀ i j, R * dist (u i) (u j) ≤ 1) : Function.Injective u := by
  intro i j heq
  by_contra hij
  have hp : 0 < R := by linarith
  have h := pair_protection hu h0 hp hd hij
  rw [heq,← two_smul ℝ (u j),norm_smul_of_nonneg (by norm_num : (0:ℝ)≤2),hu, mul_one] at h
  have hn : 2 ≤ 1/(2*R^2) := by linarith
  have hh := (le_div_iff₀ (show 0 < 2*R^2 by positivity)).mp hn
  nlinarith only [hh,mul_pos (show 0 < R-1/2 by linarith) (show 0 < R+1/2 by linarith)]

end BlaschkeLebesgue.Circumcontacts

end

section

open Set Metric OMA.S_arxiv_2011_07244
open OMA.R_arxiv_2011_07244_R1
open BlaschkeLebesgue.Circumcontacts

namespace BlaschkeLebesgue.Caps

/-- Three equally spaced axes on the unit circle. -/
def IsEquilateralFrame (a : Fin 3 → Plane) : Prop :=
  (∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)

/-- Coordinates with the incircle centered at zero. -/
def radialCaps (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  capBody 0 r (fun i => (1 - r) • u i)

theorem preimage_capBody (e : Plane ≃ᵃⁱ[ℝ] Plane) (c : Plane) (r : ℝ) (a : Fin 3 → Plane) :
    e ⁻¹' capBody (e c) r (fun i => e (a i)) = capBody c r a := by
  have hsub (x z : Plane) (s t : ℝ) :
      closedBall (e x) s ⊆ closedBall (e z) t ↔ closedBall x s ⊆ closedBall z t := by
    change closedBall (e.toIsometryEquiv x) s ⊆ closedBall (e.toIsometryEquiv z) t ↔ _
    rw [← e.toIsometryEquiv.image_closedBall x, ← e.toIsometryEquiv.image_closedBall z]
    exact image_subset_image_iff e.injective
  ext x
  simp only [Set.mem_preimage, capBody, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, fun z hz ha => ?_⟩
    have he := h (e z) ((hsub _ _ _ _).mpr hz) (by simpa [mem_closedBall] using ha)
    simpa [mem_closedBall] using he
  · intro hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    intro z hz ha
    obtain ⟨z, rfl⟩ := e.surjective z
    have hb := hi z ((hsub _ _ _ _).mp hz) (by simpa [mem_closedBall] using ha)
    simpa [mem_closedBall] using hb

theorem eigenvalue_le_radialCaps {K : Set Plane} (hK : IsUnitWidthBody K)
    {c : Plane} {r : ℝ} (hr : 0 < r) (u : Fin 3 → Plane)
    (hc : closedBall c r ⊆ K) (hu : ∀ i, c + (1-r) • u i ∈ K) (p : ℝ) :
    firstEigenvalue K p ≤ firstEigenvalue (radialCaps r u) p := by
  let e := AffineIsometryEquiv.vaddConst (𝕜 := ℝ) c
  let a := fun i => (1-r) • u i
  have ht := eigenvalue_le_inscribed_caps hK hr hc hu p
  have hpre := preimage_capBody e 0 r a
  have hval := eigenvalue_preimage_rigid (capBody (e 0) r (fun i => e (a i))) e p
  rw [hpre] at hval
  dsimp [e, a] at hval
  simp only [zero_add] at hval
  exact ht.trans_eq (by simpa only [radialCaps, add_comm c] using hval.symm)

theorem exists_equilateral_frame : ∃ u : Fin 3 → Plane, IsEquilateralFrame u := by
  let u : Fin 3 → Plane := ![WithLp.toLp 2 ![(1:ℝ),0],
    WithLp.toLp 2 ![-(1/2:ℝ),Real.sqrt 3/2], WithLp.toLp 2 ![-(1/2:ℝ),-(Real.sqrt 3/2)]]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨u, ?_, ?_⟩
  · intro i
    fin_cases i <;> rw [EuclideanSpace.norm_eq] <;>
      simp [u, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;>
      norm_num <;> nlinarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      rw [EuclideanSpace.dist_eq]
      congr 1
      norm_num [u, Fin.sum_univ_two, Real.dist_eq, sq_abs] <;> nlinarith

theorem minRadius_pos : 0 < 1 - 1 / Real.sqrt 3 := by
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))

/-- At the smallest admissible radius the three contact directions must already
be equally spaced. -/
theorem frame_at_minRadius {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u))
    (hd : ∀ i j, (1 / Real.sqrt 3) * dist (u i) (u j) ≤ 1) :
    IsEquilateralFrame u := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr : (1 / Real.sqrt 3)^2 = 1 / 3 := by norm_num [div_pow, hs]
  refine ⟨hu, fun i j hij => ?_⟩
  have hsum := pair_protection hu h0 (by positivity : 0 < 1 / Real.sqrt 3) hd hij
  rw [hr] at hsum
  norm_num at hsum
  have hupper : dist (u i) (u j) ≤ Real.sqrt 3 := by
    have hdiv : dist (u i) (u j) / Real.sqrt 3 ≤ 1 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hd i j
    simpa using (div_le_iff₀ (by positivity)).mp hdiv
  apply le_antisymm hupper
  have hadd := norm_add_sq_real (u i) (u j)
  have hsub := norm_sub_sq_real (u i) (u j)
  rw [hu, hu] at hadd hsub
  rw [← dist_eq_norm] at hsub
  have hsum2 : ‖u i + u j‖ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (norm_nonneg (u i + u j)) (sub_nonneg.mpr hsum)]
  nlinarith [dist_nonneg (x := u i) (y := u j), Real.sqrt_nonneg 3]

theorem comparison_at_minRadius {K : Set Plane} (hK : IsUnitWidthBody K)
    (hr : inradius K = 1 - 1 / Real.sqrt 3) (p : ℝ) :
    ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
  obtain ⟨c, _, hb, _, u, hu, h0, hd, ha⟩ := normalized_contacts hK
  refine ⟨u, frame_at_minRadius hu h0 ?_, eigenvalue_le_radialCaps hK
    (hr ▸ minRadius_pos) u hb ha p⟩
  simpa only [hr, sub_sub_cancel] using hd

theorem comparison_at_half {K : Set Plane} (hK : IsUnitWidthBody K)
    (hr : inradius K = 1 / 2) (p : ℝ) :
    ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
  obtain ⟨c, _, hb, _⟩ := normalized_contacts hK
  obtain ⟨u, hu⟩ := exists_equilateral_frame
  refine ⟨u, hu, eigenvalue_le_radialCaps hK (by rw [hr]; norm_num) u hb ?_ p⟩
  intro i
  apply hb
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu.1 i, hr]
  norm_num

/-- The remaining angular inequality involves only models determined by a
radius and three unit vectors. The two endpoint radii are excluded. -/
def AngularBalancing : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 < r → r < 1 / 2 →
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → 0 ∈ convexHull ℝ (range u) →
    (∀ i j, (1-r) * dist (u i) (u j) ≤ 1) →
    ∀ p : ℝ, 1 < p → ∃ v, IsEquilateralFrame v ∧
      firstEigenvalue (radialCaps r u) p ≤ firstEigenvalue (radialCaps r v) p

theorem H1_of_angular_balancing (h : AngularBalancing) : H1 := by
  intro K hK p hp
  have bounds := sharp_inradius_bounds hK
  have result : ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
    rcases eq_or_lt_of_le bounds.1 with he | hlo
    · exact comparison_at_minRadius hK he.symm p
    rcases eq_or_lt_of_le bounds.2 with he | hhi
    · exact comparison_at_half hK he p
    obtain ⟨c, _, hb, _, u, hu, h0, hd, ha⟩ := normalized_contacts hK
    obtain ⟨v, hv, hcomp⟩ := h _ hlo hhi u hu h0 hd p hp
    exact ⟨v, hv, (eigenvalue_le_radialCaps hK (minRadius_pos.trans hlo) u hb ha p).trans hcomp⟩
  obtain ⟨u, hu, hcomp⟩ := result
  exact ⟨u, hu.1, hu.2, hcomp⟩

end BlaschkeLebesgue.Caps

end

section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.SymmetricTrials

variable {ι : Type*} [Fintype ι]

/-- A symmetric smoothing of the finite p-norm, shifted to vanish at the zero vector. -/
noncomputable def powerMean (p ε : ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p) -
    (∑ _i : ι, (0 ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p)

@[simp] lemma powerMean_zero (p ε : ℝ) : powerMean p ε (0 : ι → ℝ) = 0 := by
  simp [powerMean]

lemma powerMean_perm (p ε : ℝ) (y : ι → ℝ) (σ : Equiv.Perm ι) :
    powerMean p ε (y ∘ σ) = powerMean p ε y := by
  unfold powerMean
  rw [show (∑ i, ((y ∘ σ) i ^ 2 + ε ^ 2) ^ (p / 2)) =
    ∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2) from Equiv.sum_comp σ (fun i => (y i ^ 2 + ε ^ 2) ^ (p / 2))]

lemma continuous_powerMean {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    {ε : X → ℝ} (hε : Continuous ε) {y : ι → X → ℝ} (hy : ∀ i, Continuous (y i)) :
    Continuous (fun x => powerMean p (ε x) (fun i => y i x)) := by
  unfold powerMean
  apply Continuous.sub
  · exact (continuous_finsetSum _ fun i _ => ((hy i).pow 2 |>.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))
  · exact (continuous_finsetSum _ fun _ _ => (continuous_const.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))

lemma contDiff_powerMean [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => powerMean p ε (fun i => f i x)) := by
  unfold powerMean
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.rpow_const_of_ne
  · exact ContDiff.sum (fun i _ => (((hf i).pow 2).add contDiff_const).rpow_const_of_ne
      (fun x => by positivity))
  · intro x
    exact (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (by positivity : 0 < f i x ^ 2 + ε ^ 2) _) Finset.univ_nonempty).ne'

private lemma powerMean_as_norm {p : ℝ} (hp : 0 < p) (ε : ℝ) (y : ι → ℝ) :
    powerMean p ε y =
      ‖WithLp.toLp (ENNReal.ofReal p) (fun i => (⟨y i,ε⟩ : ℂ))‖ -
      ‖WithLp.toLp (ENNReal.ofReal p) (fun _ : ι => (⟨0,ε⟩ : ℂ))‖ := by
  have hpr := ENNReal.toReal_ofReal hp.le
  have hpow (s : ℝ) : ‖(⟨s, ε⟩ : ℂ)‖ ^ p = (s ^ 2 + ε ^ 2) ^ (p/2) := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ s*s+ε*ε by nlinarith [sq_nonneg s, sq_nonneg ε])]
    congr 1 <;> ring
  simp only [powerMean, PiLp.norm_eq_sum (by rwa [hpr] : 0 < (ENNReal.ofReal p).toReal),
    hpr, hpow]

private lemma powerMean_lipschitz {p : ℝ} (hp : 1 < p) (ε : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    LipschitzWith 1 (fun y : PiLp (ENNReal.ofReal p) (fun _ : ι => ℝ) => powerMean p ε y.ofLp) := by
  have hp0 : 0 < p := by linarith
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, powerMean_as_norm hp0, powerMean_as_norm hp0,
    sub_sub_sub_cancel_right]
  apply (abs_norm_sub_norm_le _ _).trans_eq
  rw [← dist_eq_norm, PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le]), PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le])]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hxy : (⟨x.ofLp i, ε⟩ : ℂ) - ⟨y.ofLp i, ε⟩ = ↑(x.ofLp i - y.ofLp i) := by
    apply Complex.ext <;> simp
  simp only [dist_eq_norm, hxy, Complex.norm_real]

/-- Pointwise p-energy is subadditive under the smoothed finite norm for every p>1. -/
theorem fderiv_powerMean_energy [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {p ε : ℝ}
    (hp : 1 < p) (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p ≤
      ∑ i, ‖fderiv ℝ (f i) x‖ ^ p := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ q) := ⟨(ENNReal.one_le_ofReal.mpr hp.le)⟩
  let Φ (y : PiLp q (fun _ : ι => ℝ)) := powerMean p ε y.ofLp
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_powerMean p hε (fun i => (PiLp.proj q (𝕜 := ℝ) (fun _ : ι => ℝ) i).contDiff)
  let F (y : E) := WithLp.toLp q (fun i => f i y)
  let D := (PiLp.continuousLinearEquiv q ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x))
  have hF : HasFDerivAt F D x := (PiLp.hasFDerivAt_toLp q _).comp x
    (hasFDerivAt_pi.mpr fun i => ((hf i).differentiable (by simp) x).hasFDerivAt)
  have hD : ‖D‖ ≤ (∑ i, ‖fderiv ℝ (f i) x‖ ^ p) ^ (1/p) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [PiLp.norm_eq_sum (by rwa [hq] : 0 < q.toReal), hq]
    have hv : ‖v‖ = (‖v‖ ^ p) ^ (1/p) := by
      rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
    rw [hv]
    rw [← Real.mul_rpow (by positivity) (by positivity), Finset.sum_mul]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    change ‖fderiv ℝ (f i) x v‖ ^ p ≤ _
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ (f i) x).le_opNorm v) hp0.le
  change ‖fderiv ℝ (Φ ∘ F) x‖ ^ p ≤ _
  rw [fderiv_comp x (hΦ.differentiable (by simp) _) hF.differentiableAt, hF.fderiv]
  have h1 : ‖fderiv ℝ Φ (F x)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := F x) (powerMean_lipschitz hp ε)
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).mp
  rw [← one_div]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using hD)))

private lemma powerMean_vanishes_outside {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ)
    (p ε : ℝ) {x : X} (hx : x ∉ ⋃ i, tsupport (f i)) :
    powerMean p ε (fun i => f i x) = 0 := by
  have h : (fun i => f i x) = 0 := funext fun i =>
    image_eq_zero_of_notMem_tsupport (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  rw [h, powerMean_zero]

theorem tsupport_powerMean_subset {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ) (p ε : ℝ) :
    tsupport (fun x => powerMean p ε (fun i => f i x)) ⊆ ⋃ i, tsupport (f i) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (powerMean_vanishes_outside f p ε h)

private lemma powerMean_zero_parameter {p : ℝ} (hp : 0 < p) (y : ι → ℝ) :
    |powerMean p 0 y| ^ p = ∑ i, |y i| ^ p := by
  have h1 (a : ℝ) : (a^2)^(p/2) = |a|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  simp only [powerMean, zero_pow (by decide : 2 ≠ 0), add_zero, h1,
    Real.zero_rpow (by positivity : p/2 ≠ 0), Finset.sum_const_zero, Real.zero_rpow (by positivity : p⁻¹ ≠ 0),
    sub_zero, abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _),
    one_div, Real.rpow_inv_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hp.ne']

/-- As the regularizer vanishes the p-mass tends to the sum of the original p-masses. -/
theorem tendsto_powerMean_mass {f : ι → Plane → ℝ} (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) (𝓝 0)
      (𝓝 (∑ i, ∫ x, |f i x| ^ p)) := by
  let k := ⋃ i, tsupport (f i)
  have hcompact : IsCompact k := isCompact_iUnion hc
  have H : ContinuousOn (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) univ := by
    apply continuousOn_integral_of_compact_support (k := k) hcompact
    · exact ((continuous_powerMean hp continuous_fst (fun i => (hf i).comp continuous_snd)).abs.rpow_const
        (fun _ => Or.inr hp.le)).continuousOn
    · intro ε x _ hx
      simp [powerMean_vanishes_outside f p ε hx, Real.zero_rpow hp.ne']
  have hI := continuousOn_univ.mp H |>.continuousAt (x := 0) |>.tendsto
  simpa only [powerMean_zero_parameter hp, integral_finsetSum _ (fun i _ =>
     ((hf i).abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
       ((hc i).abs.rpow_const hp.ne'))] using hI

/-- Energy never exceeds the sum of the energies, even before taking a limit. -/
theorem powerMean_energy_le [Nonempty ι] {f : ι → Plane → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    (∫ x, ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p) ≤
      ∑ i, ∫ x, ‖fderiv ℝ (f i) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have intpow {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ p) := by
    exact ((hg.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp0.le
      ).integrable_of_hasCompactSupport ((hs.fderiv ℝ).norm.rpow_const hp0.ne')
  have hs : HasCompactSupport (fun y => powerMean p ε (fun i => f i y)) :=
    (isCompact_iUnion hc).of_isClosed_subset (isClosed_tsupport _) (tsupport_powerMean_subset f p ε)
  rw [← integral_finsetSum _ (fun i _ => intpow (hf i) (hc i))]
  exact integral_mono (intpow (contDiff_powerMean p hε hf) hs)
    (integrable_finsetSum _ fun i _ => intpow (hf i) (hc i)) (fderiv_powerMean_energy hf hp hε)

private lemma test_mass_pos {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hne : f ≠ 0) {p : ℝ} (hp : 0 < p) : 0 < ∫ x, |f x| ^ p := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  exact (hf.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
    ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
      (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'

private lemma orbit_energy (L : Plane ≃ₗᵢ[ℝ] Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : ℝ) : (∫ x, ‖fderiv ℝ (f ∘ L) x‖ ^ p) = ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  have heq (x : Plane) : ‖fderiv ℝ (f ∘ L) x‖ = ‖fderiv ℝ f (L x)‖ := by
    rw [fderiv_comp x (hf.differentiable (by simp) _) L.hasFDerivAt.differentiableAt,
      L.hasFDerivAt.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  simp_rw [heq]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun x => ‖fderiv ℝ f x‖ ^ p)

set_option maxHeartbeats 650000 in
/-- A bounded symmetric domain has smooth invariant trial functions arbitrarily close to its
first variational eigenvalue. The group may be any finite group of linear isometries. -/
theorem exists_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hinv : ∀ g, (L g) ⁻¹' K = K)
    {p a : ℝ} (hp : 1 < p) (ha : firstEigenvalue K p < a) :
    ∃ u : Plane → ℝ, u ≠ 0 ∧ ContDiff ℝ ∞ u ∧ tsupport u ⊆ interior K ∧
      (∀ g x, u (L g x) = u x) ∧
      (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) < a := by
  classical
  have hp0 : 0 < p := by linarith
  let V : Set ℝ := {w | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    w = (∫ x, ‖fderiv ℝ f x‖ ^ p) / ∫ x, |f x| ^ p}
  have hV : V.Nonempty := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨f, hsub, _, hf, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_interior.mem_nhds hx)
    refine ⟨_,f,?_,hf,hsub,rfl⟩
    rintro rfl; simp at hfx
  obtain ⟨_, ⟨f, hne, hf, hs, rfl⟩, hfq⟩ := exists_lt_of_csInf_lt hV (show sInf V < a from ha)
  have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  let m := ∫ x, |f x| ^ p
  let e := ∫ x, ‖fderiv ℝ f x‖ ^ p
  have hm : 0 < m := test_mass_pos hf hc hne hp0
  change e / m < a at hfq
  let fs (g : G) : Plane → ℝ := f ∘ (L g)
  have hcs (g : G) : HasCompactSupport (fs g) := hc.comp_homeomorph (L g).toHomeomorph
  have hfs (g : G) : ContDiff ℝ ∞ (fs g) := hf.comp (L g).contDiff
  let u (ε : ℝ) (x : Plane) := powerMean p ε (fun g => fs g x)
  have hsumMass : (∑ g : G, ∫ x, |fs g x| ^ p) = Fintype.card G * m := by
    have h (g : G) : (∫ x, |fs g x| ^ p) = m :=
      (L g).measurePreserving.integral_comp (L g).toHomeomorph.measurableEmbedding (fun x => |f x| ^ p)
    simp [h]
  have hsumEnergy : (∑ g : G, ∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = Fintype.card G * e := by
    have h (g : G) : (∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = e := orbit_energy (L g) hf p
    simp [h]
  let mass (ε : ℝ) := ∫ x, |u ε x| ^ p
  have hlim : Tendsto mass (𝓝 0) (𝓝 (Fintype.card G * m)) :=
    hsumMass ▸ tendsto_powerMean_mass (fun g => (hfs g).continuous) hcs hp0
  have hpos : 0 < (Fintype.card G : ℝ) * m := mul_pos (by exact_mod_cast Fintype.card_pos) hm
  have hrat : (Fintype.card G * e) / (Fintype.card G * m) < a := by
    rwa [mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℝ) ≠ 0)]
  have hevent := ((tendsto_const_nhds (x := (Fintype.card G : ℝ) * e)).div hlim hpos.ne').eventually_lt_const hrat
  obtain ⟨ε, hε, hmass, hratio⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < mass ε ∧
      Fintype.card G * e / mass ε < a := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, (hlim.eventually_const_lt hpos).filter_mono nhdsWithin_le_nhds,
      hevent.filter_mono nhdsWithin_le_nhds] with ε h1 h2 h3 using ⟨h1,h2,h3⟩
  have henergy : (∫ x, ‖fderiv ℝ (u ε) x‖ ^ p) ≤ Fintype.card G * e :=
    hsumEnergy ▸ powerMean_energy_le hfs hcs hp hε
  refine ⟨u ε, ?_, contDiff_powerMean p hε hfs, ?_, ?_, ?_⟩
  · intro hz
    have hz' : mass ε = 0 := by simp [mass, hz, Real.zero_rpow hp0.ne']
    linarith
  · apply (tsupport_powerMean_subset fs p ε).trans
    apply iUnion_subset
    intro g
    calc
      tsupport (fs g) = (L g).toHomeomorph ⁻¹' tsupport f := tsupport_comp_eq_preimage f (L g).toHomeomorph
      _ ⊆ (L g).toHomeomorph ⁻¹' interior K := preimage_mono hs
      _ = interior K := ((L g).toHomeomorph.preimage_interior K).trans (congrArg interior (hinv g))
  · intro g x
    have h (j : G) : fs j ((L g) x) = fs (j * g) x := by
      change f ((L j) ((L g) x)) = f ((L (j*g)) x)
      rw [map_mul]; rfl
    exact (congrArg (powerMean p ε) (funext h)).trans (powerMean_perm p ε (fun j => fs j x) (Equiv.mulRight g))
  · exact (div_le_div_of_nonneg_right henergy hmass.le).trans_lt hratio

end BlaschkeLebesgue.SymmetricTrials

end

section

open Set Metric MeasureTheory
open scoped ContDiff
open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.Caps

lemma isClosed_capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : IsClosed (capBody c r a) := by
  apply isClosed_iUnion_of_finite
  intro i
  have eq : {x : Plane | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
      a i ∈ closedBall z 1 → x ∈ closedBall z 1} =
      ⋂ z ∈ {z : Plane | closedBall c r ⊆ closedBall z 1 ∧ a i ∈ closedBall z 1},
        closedBall z 1 := by ext x; simp
  rw [eq]
  exact isClosed_biInter (fun _ _ => isClosed_closedBall)

lemma compact_capBody {c : Plane} {r : ℝ} {a : Fin 3 → Plane} (hr : r ≤ 1)
    (ha : ∀ i, a i ∈ closedBall c 1) : IsCompact (capBody c r a) := by
  apply (isCompact_closedBall c 1).of_isClosed_subset (isClosed_capBody c r a)
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact hi c (closedBall_subset_closedBall hr) (ha i)

lemma interior_capBody_nonempty (c : Plane) {r : ℝ} (hr : 0 < r) (a : Fin 3 → Plane) :
    (interior (capBody c r a)).Nonempty := by
  have hb := (isOpen_ball.subset_interior_iff).mpr
    (ball_subset_closedBall.trans (disk_subset_capBody c r a))
  exact ⟨c, hb (mem_ball_self hr)⟩

lemma capBody_map {L : Plane ≃ₗᵢ[ℝ] Plane} {a : Fin 3 → Plane} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i, L (a i) = a (σ i)) {r : ℝ} {x : Plane} (hx : x ∈ capBody 0 r a) :
    L x ∈ capBody 0 r a := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨σ i, ?_⟩
  intro z hz ha
  have hdist (y : Plane) : dist y (L.symm z) = dist (L y) z := by
    rw [← L.dist_map y (L.symm z), L.apply_symm_apply]
  have hx' := hi (L.symm z) (fun y hy => by
    change dist y (L.symm z) ≤ 1
    rw [hdist]
    apply hz
    change dist (L y) 0 ≤ r
    simpa using hy) (by
    change dist (a i) (L.symm z) ≤ 1
    rwa [hdist, hσ])
  change dist (L x) z ≤ 1
  rwa [← hdist x]

lemma capBody_preimage {L : Plane ≃ₗᵢ[ℝ] Plane} {a : Fin 3 → Plane} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i, L (a i) = a (σ i)) (r : ℝ) : L ⁻¹' capBody 0 r a = capBody 0 r a := by
  ext x
  constructor
  · intro hx
    have hs (i) : L.symm (a i) = a (σ.symm i) :=
      L.symm_apply_eq.mpr (by rw [hσ, σ.apply_symm_apply])
    simpa using capBody_map hs (x := L x) hx
  · exact capBody_map hσ

/-- Symmetric near-minimizers for the exact model in H1, for any finite orthogonal
action that permutes the three unit directions. -/
theorem exists_cap_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hL : ∀ g, ∃ σ : Equiv.Perm (Fin 3), ∀ i, L g (u i) = u (σ i))
    {r p a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 1 < p)
    (ha : firstEigenvalue (capBody 0 r (fun i => (1-r) • u i)) p < a) :
    ∃ v : Plane → ℝ, v ≠ 0 ∧ ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior (capBody 0 r (fun i => (1-r) • u i)) ∧
      (∀ g x, v (L g x) = v x) ∧ (∫ x, ‖fderiv ℝ v x‖ ^ p) / (∫ x, |v x| ^ p) < a := by
  apply SymmetricTrials.exists_invariant_trial L (compact_capBody hr1 ?_)
    (interior_capBody_nonempty 0 hr _) _ hp ha
  · intro i
    simpa [mem_closedBall, dist_zero_right, norm_smul, hu, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
      using (show 1-r ≤ 1 by linarith)
  · intro g
    obtain ⟨σ, hs⟩ := hL g
    exact capBody_preimage (σ := σ) (fun i => by simp [map_smul, hs]) r

open scoped RealInnerProductSpace

/-- Two distinct vertices of a unit equilateral frame already span the plane. -/
lemma span_equilateral_frame {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hd : dist (u 0) (u 1) = Real.sqrt 3) : Submodule.span ℝ (range u) = ⊤ := by
  have hg : ⟪u 0, u 1⟫ = -(1/2 : ℝ) := by
    have he := norm_sub_sq_real (u 0) (u 1)
    rw [← dist_eq_norm, hd, Real.sq_sqrt (by norm_num), hu 0, hu 1] at he
    linarith
  let b : Fin 2 → Plane := ![u 0, u 1]
  have hli : LinearIndependent ℝ b := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro f hf i
    have hz : f 0 • u 0 + f 1 • u 1 = 0 := by simpa [b, Fin.sum_univ_two] using hf
    have h0 := congrArg (fun y => ⟪y, u 0⟫) hz
    have h1 := congrArg (fun y => ⟪y, u 1⟫) hz
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      one_pow, inner_zero_left, real_inner_comm (u 0) (u 1), hg] at h0 h1
    fin_cases i
    · change f 0 = 0
      linarith
    · change f 1 = 0
      linarith
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [Plane])
  have hb : range b ⊆ range u := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact top_unique (hspan ▸ Submodule.span_mono (R := ℝ) hb)

abbrev FrameIsometry := Plane ≃ₗᵢ[ℝ] Plane

/-- The graph of the action on the vertices, retaining its finite permutation coordinate. -/
def frameGroup (u : Fin 3 → Plane) : Subgroup (FrameIsometry × Equiv.Perm (Fin 3)) where
  carrier := {z | ∀ i, z.1 (u i) = u (z.2 i)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro x y hx hy i
    change x.1 (y.1 (u i)) = u (x.2 (y.2 i))
    rw [hy i, hx]
  inv_mem' := by
    intro x hx i
    apply x.1.injective
    change x.1 (x.1.symm (u i)) = x.1 (u (x.2.symm i))
    rw [x.1.apply_symm_apply, hx, x.2.apply_symm_apply]

lemma finite_frameGroup {u : Fin 3 → Plane} (hspan : Submodule.span ℝ (range u) = ⊤) :
    Finite (frameGroup u) := by
  apply Finite.of_injective (fun g : frameGroup u => g.val.2)
  intro g h he
  change g.val.2 = h.val.2 at he
  apply Subtype.ext
  apply Prod.ext _ he
  have e : g.val.1.toLinearEquiv.toLinearMap = h.val.1.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on_range hspan
    intro i
    change g.val.1 (u i) = h.val.1 (u i)
    rw [g.property i, h.property i, he]
  exact DFunLike.ext _ _ (fun x => LinearMap.congr_fun e x)

/-- Smooth near-minimizers on the equilateral cap model can be taken simultaneously
invariant under every orthogonal symmetry of the frame. -/
theorem exists_equilateral_cap_invariant_trial {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hd : dist (u 0) (u 1) = Real.sqrt 3) {r p a : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hp : 1 < p)
    (ha : firstEigenvalue (capBody 0 r (fun i => (1-r) • u i)) p < a) :
    ∃ v : Plane → ℝ, v ≠ 0 ∧ ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior (capBody 0 r (fun i => (1-r) • u i)) ∧
      (∀ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)), (∀ i, L (u i) = u (σ i)) →
        ∀ x, v (L x) = v x) ∧ (∫ x, ‖fderiv ℝ v x‖ ^ p) / (∫ x, |v x| ^ p) < a := by
  classical
  let := finite_frameGroup (span_equilateral_frame hu hd)
  let := Fintype.ofFinite (frameGroup u)
  let ρ : frameGroup u →* FrameIsometry :=
    (MonoidHom.fst _ _).comp (frameGroup u).subtype
  obtain ⟨v, hne, hs, ht, hi, hv⟩ := exists_cap_invariant_trial ρ hu
    (fun g => ⟨g.val.2, g.property⟩) hr hr1 hp ha
  exact ⟨v, hne, hs, ht, fun L σ hL => hi ⟨(L, σ), hL⟩, hv⟩

/-- Every permutation of an equilateral frame is realized by an orthogonal transformation. -/
theorem exists_equilateral_frame_symmetry {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hd : ∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) (σ : Equiv.Perm (Fin 3)) :
    ∃ L : FrameIsometry, ∀ i, L (u i) = u (σ i) := by
  have hg {i j : Fin 3} (hne : i ≠ j) : ⟪u i, u j⟫ = -(1/2 : ℝ) := by
    have he := norm_sub_sq_real (u i) (u j)
    rw [← dist_eq_norm, hd _ _ hne, Real.sq_sqrt (by norm_num), hu i, hu j] at he
    linarith
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun _ => rfl⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨L, hL⟩ := ih
    let R := (ℝ ∙ (u i - u j))ᗮ.reflection
    have hi : R (u i) = u j := Submodule.reflection_sub (by rw [hu, hu])
    have hj : R (u j) = u i := by
      rw [← hi]
      exact Submodule.reflection_reflection _ _
    have hs (k : Fin 3) : R (u k) = u (Equiv.swap i j k) := by
      by_cases hki : k = i
      · simpa [hki] using hi
      by_cases hkj : k = j
      · simpa [hkj] using hj
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
        hg hki, hg hkj, sub_self]
    exact ⟨R * L, fun k => by change R (L (u k)) = u (Equiv.swap i j (σ k)); rw [hL, hs]⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric Filter
open scoped Topology
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.Caps

/-- For a closed finite tiling, carrying the source set into the target set on each
piece suffices to transport interior points, provided incident branches identify
interior membership along the seams. -/
theorem interior_of_piecewise_inclusion {ι : Type*} [Finite ι] (D : Dissection ι)
    {source target : Set Plane}
    (hseam : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      D.move i x ∈ interior source → D.move j x ∈ interior source)
    (hsubset : ∀ i x, x ∈ closure (D.piece i) → D.move i x ∈ source → x ∈ target)
    (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i))
    (hx : D.move i x ∈ interior source) : x ∈ interior target := by
  apply mem_interior_iff_mem_nhds.mpr
  have hlocal (j : ι) : ∀ᶠ y in 𝓝 x, y ∈ closure (D.piece j) → y ∈ target := by
    by_cases hj : x ∈ closure (D.piece j)
    · have hjx := hseam i j x hi hj hx
      have openPre : IsOpen (D.move j ⁻¹' interior source) := isOpen_interior.preimage (D.move j).continuous
      filter_upwards [openPre.mem_nhds hjx] with y hy hyn
      exact hsubset j y hyn (interior_subset hy)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy hyn
      exact False.elim (hy hyn)
  filter_upwards [eventually_all.mpr hlocal] with y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.closuresCover ▸ mem_univ y)
  exact hy j hj

/-- A seam isometry permuting the reference axes preserves the interior of their
radial cap model. This provides the seam assumption of the preceding lemma. -/
theorem radialCaps_interior_map {r : ℝ} {v : Fin 3 → Plane} {L : FrameIsometry}
    {σ : Equiv.Perm (Fin 3)} (hs : ∀ i, L (v i) = v (σ i)) {x : Plane}
    (h : x ∈ interior (radialCaps r v)) : L x ∈ interior (radialCaps r v) := by
  have pre : L.toHomeomorph ⁻¹' radialCaps r v = radialCaps r v :=
    capBody_preimage (σ := σ) (fun i => by simp [map_smul, hs]) r
  change x ∈ L.toHomeomorph ⁻¹' interior (radialCaps r v)
  rwa [L.toHomeomorph.preimage_interior, pre]

/-- In the cap dissection certificate, `inside` follows from the geometry of the
closed cap sets and the original pointwise dihedral seam condition. -/
theorem capDissection_interior_of_subset {ι : Type*} [Finite ι] (D : Dissection ι)
    {r : ℝ} {u v : Fin 3 → Plane}
    (hseam : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
        (∀ k, L (v k) = v (σ k)) ∧ L (D.move i x) = D.move j x)
    (hsubset : ∀ i x, x ∈ closure (D.piece i) → D.move i x ∈ radialCaps r v →
      x ∈ radialCaps r u) (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i))
    (hx : D.move i x ∈ interior (radialCaps r v)) : x ∈ interior (radialCaps r u) := by
  apply interior_of_piecewise_inclusion D _ hsubset i x hi hx
  intro j k y hj hk hy
  obtain ⟨L, σ, hσ, he⟩ := hseam j k y hj hk
  rw [← he]
  exact radialCaps_interior_map hσ hy

end BlaschkeLebesgue.Caps

end

section

open Set Function MeasureTheory ContinuousLinearMap Metric Filter
open scoped ContDiff Convolution Topology Pointwise NNReal
open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.TrialMollification

noncomputable def smooth (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) : Plane → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma contDiff_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} (hu : Continuous u) :
    ContDiff ℝ ∞ (smooth φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable

/-- Mollification expands the closed support by at most the outer radius of the kernel. -/
theorem tsupport_smooth_subset (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) :
    tsupport (smooth φ u) ⊆ cthickening φ.rOut (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨t, ht, y, hy, hsum⟩ := support_convolution_subset (L := lsmul ℝ ℝ) hx
  rw [φ.support_normed_eq] at ht
  apply mem_cthickening_of_dist_le x y _ _ (subset_closure hy)
  have hnorm : ‖t‖ < φ.rOut := by simpa [mem_ball] using ht
  simpa [← hsum, dist_eq_norm] using hnorm.le

/-- A probability mollifier preserves the global Lipschitz bound. -/
theorem lipschitz_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} {C : ℝ≥0}
    (h : LipschitzWith C u) : LipschitzWith C (smooth φ u) := by
  have hint : ConvolutionExists (φ.normed volume) u (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, smooth, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, |((lsmul ℝ ℝ) (φ.normed volume t)) (u (x-t)) -
        ((lsmul ℝ ℝ) (φ.normed volume t)) (u (y-t))| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume) (fun t => (lsmul ℝ ℝ (φ.normed volume t)) (u (x-t)) -
          (lsmul ℝ ℝ (φ.normed volume t)) (u (y-t)))
    _ ≤ ∫ t, φ.normed volume t * (C * dist x y) := by
      apply integral_mono ((hint x).sub (hint y)).norm (φ.integrable_normed.mul_const _)
      intro t
      change |φ.normed volume t * u (x-t) - φ.normed volume t * u (y-t)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa [Real.dist_eq] using h.dist_le_mul (x-t) (y-t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The local germ of a mollification only uses values within one kernel radius. -/
lemma smooth_eventuallyEq {φ : ContDiffBump (0 : Plane)} {f g : Plane → ℝ} {x : Plane}
    {r : ℝ} (he : EqOn f g (ball x r)) (hr : φ.rOut < r) :
    smooth φ f =ᶠ[𝓝 x] smooth φ g := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with y hy
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ support (φ.normed volume)
  · rw [φ.support_normed_eq] at ht
    have hb : y-t ∈ ball x r := by
      apply (dist_triangle (y-t) y x).trans_lt
      have hd : dist (y - t) y = dist t 0 := by simp [dist_eq_norm]
      rw [hd]
      exact (add_lt_add ht hy).trans_eq (by ring)
    rw [he hb]
  · simp [notMem_support.mp ht]

/-- Gradients converge at any point locally agreeing with a compactly supported smooth piece. -/
theorem tendsto_fderiv_smooth {φ : ℕ → ContDiffBump (0 : Plane)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) {f g : Plane → ℝ} {x : Plane}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (he : f =ᶠ[𝓝 x] g) :
    Tendsto (fun n => fderiv ℝ (smooth (φ n) f) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  rw [he.fderiv_eq]
  apply Tendsto.congr' _ (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) hφ (hg.continuous_fderiv one_ne_zero) x)
  filter_upwards [hφ.eventually_lt_const hr] with n hn
  rw [(smooth_eventuallyEq hball hn).fderiv_eq]
  have hd := (hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (φ n).integrable_normed.locallyIntegrable hg x).fderiv
  exact hd.symm

private noncomputable def kernel (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private lemma kernel_tendsto : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma kernel_le_one (n : ℕ) : (kernel n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  simp

private lemma compact_tendsto_integral_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Plane → E} {g : Plane → E} {k : Set Plane} (hk : IsCompact k)
    (hf : ∀ n, Continuous (f n)) (ht : ∀ n, tsupport (f n) ⊆ k)
    {M p : ℝ} (hp : 0 < p) (hbound : ∀ n x, ‖f n x‖ ≤ M)
    (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ p) atTop (𝓝 (∫ x, ‖g x‖ ^ p)) := by
  classical
  apply tendsto_integral_of_dominated_convergence (k.indicator (fun _ => M ^ p))
  · exact fun n => ((hf n).norm.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable
  · exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : x ∈ k
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbound n x) hp.le
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (ht n h)),
        norm_zero, Real.zero_rpow hp.ne']
  · filter_upwards [hlim] with x hx
    exact hx.norm.rpow_const (Or.inr hp.le)

/-- Admitting compactly supported Lipschitz tests which locally agree almost everywhere
with smooth compactly supported functions leaves the smooth-test eigenvalue bound valid. -/
theorem eigenvalue_le_piecewise_quotient {K : Set Plane} {u : Plane → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ interior K)
    (hne : u ≠ 0) (hpiece : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧ u =ᶠ[𝓝 x] g) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue K p ≤ (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) := by
  let w := fun n => smooth (kernel n) u
  let k := cthickening 1 (tsupport u)
  have hk : IsCompact k := hc.isCompact.cthickening
  have hts (n) : tsupport (w n) ⊆ k :=
    (tsupport_smooth_subset _ _).trans (cthickening_mono (kernel_le_one n) _)
  have hsm (n) : ContDiff ℝ ∞ (w n) := contDiff_smooth _ hlip.continuous
  have henergy : Tendsto (fun n => ∫ x, ‖fderiv ℝ (w n) x‖ ^ p) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u x‖ ^ p)) := by
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous_fderiv (by simp))
      (fun n => (tsupport_fderiv_subset ℝ).trans (hts n)) hp
      (fun n x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (kernel n) hlip))
    filter_upwards [hpiece] with x hx
    obtain ⟨g, hg, hgk, he⟩ := hx
    exact tendsto_fderiv_smooth kernel_tendsto hg hgk he
  have hmass : Tendsto (fun n => ∫ x, |w n x| ^ p) atTop (𝓝 (∫ x, |u x| ^ p)) := by
    obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hlip.continuous.continuousOn
    have hb (x) : ‖u x‖ ≤ max M 0 := by
      by_cases hx : x ∈ tsupport u
      · exact (hM x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous) hts hp
      (M := max M 0)
    · intro n x
      simpa [w, smooth] using dist_convolution_le (le_max_right M 0)
        ((kernel n).support_normed_eq (μ := volume)).subset (kernel n).nonneg_normed
        (kernel n).integral_normed hlip.continuous.aestronglyMeasurable
        (x₀ := x) (z₀ := 0) (fun y _ => by simpa using hb y)
    · exact Eventually.of_forall
        (ContDiffBump.convolution_tendsto_right_of_continuous kernel_tendsto hlip.continuous)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change u x ≠ 0 at hx
  have hpos : 0 < ∫ y, |u y| ^ p :=
    (hlip.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
        (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hs
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (henergy.div hmass hpos.ne') ?_
  filter_upwards [kernel_tendsto.eventually_lt_const hδ, hmass.eventually_const_lt hpos] with n hn hpositive
  unfold firstEigenvalue
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · refine ⟨w n, ?_, hsm n, (tsupport_smooth_subset _ _).trans ((cthickening_mono hn.le _).trans hδs), rfl⟩
    intro he
    simp [he, Real.zero_rpow hp.ne'] at hpositive

end BlaschkeLebesgue.TrialMollification

end

section

open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1
open BlaschkeLebesgue.SectorTransplant BlaschkeLebesgue.TrialMollification

namespace BlaschkeLebesgue.Caps

/-- The geometric data needed to rotate the equilateral cap model onto the
given cap model. At each seam the two inverse rotations may differ by a
symmetry of the equilateral frame. -/
structure CapDissection (r : ℝ) (u v : Fin 3 → Plane) (n : ℕ) extends Dissection (Fin n) where
  seam : ∀ i j x, x ∈ closure (piece i) → x ∈ closure (piece j) →
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (v k) = v (σ k)) ∧ L (move i x) = move j x
  subset : ∀ i x, x ∈ closure (piece i) → move i x ∈ radialCaps r v →
    x ∈ radialCaps r u

/-- A purely geometric cap dissection gives the nonlinear spectral comparison
for every exponent above one using the original smooth-test definition. -/
theorem eigenvalue_le_of_capDissection {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {u v : Fin 3 → Plane} (hv : IsEquilateralFrame v) {n : ℕ} (D : CapDissection r u v n)
    {p : ℝ} (hp : 1 < p) :
    firstEigenvalue (radialCaps r u) p ≤ firstEigenvalue (radialCaps r v) p := by
  by_contra! hlt
  obtain ⟨f, hne, hf, hs, hinv, hq⟩ := exists_equilateral_cap_invariant_trial hv.1
    (hv.2 0 1 (by decide)) hr hr1 hp hlt
  have hc : HasCompactSupport f :=
    (compact_capBody hr1 (fun i => by
      rw [mem_closedBall, dist_eq_norm, sub_zero, norm_smul_of_nonneg (sub_nonneg.mpr hr1), hv.1 i]
      linarith)).of_isClosed_subset (isClosed_tsupport f) (hs.trans interior_subset)
  have agree i j x (hi : x ∈ closure (D.piece i)) (hj : x ∈ closure (D.piece j)) :
      f (D.move i x) = f (D.move j x) := by
    obtain ⟨L, σ, hσ, hL⟩ := D.seam _ _ _ hi hj
    simpa only [hL] using (hinv L σ hσ (D.move i x)).symm
  have hp' : 0 < p := by linarith
  obtain ⟨w, ⟨C, hlip⟩, hsupp, hwg, hmass, henergy⟩ :=
    transplant D.toDissection hf hc hp' agree
  have hwc : HasCompactSupport w := by
    apply (isCompact_iUnion (fun i : Fin n => (D.move i).toHomeomorph.isCompact_preimage.mpr hc)
      ).of_isClosed_subset (isClosed_tsupport w)
    exact hsupp.trans (iUnion_mono fun _ => inter_subset_right)
  have hinside : tsupport w ⊆ interior (radialCaps r u) := by
    intro x hx
    obtain ⟨i, hi, hy⟩ := mem_iUnion.mp (hsupp hx)
    exact capDissection_interior_of_subset D.toDissection D.seam D.subset _ x hi (hs hy)
  have hwn : w ≠ 0 := by
    intro hz
    have hpos := smoothRayleigh_den_pos hf hc hne hp'
    simp [hz, Real.zero_rpow hp'.ne'] at hmass
    linarith
  have hloc : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ w =ᶠ[𝓝 x] g := by
    filter_upwards [D.coverAE] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨f ∘ D.move i, (hf.comp (D.move i).toAffineIsometry.toContinuousAffineMap.contDiff
      ).of_le (by simp), hc.comp_homeomorph (D.move i).toHomeomorph, ?_⟩
    exact Filter.mem_of_superset ((D.isOpen i).mem_nhds hi) fun y hy => hwg i (subset_closure hy)
  have hb := eigenvalue_le_piecewise_quotient hlip hwc hinside hwn hloc hp'
  rw [hmass, henergy] at hb
  exact (not_lt_of_ge hb) hq

/-- A finite sector construction is the only further input to H1 in this formulation. -/
def HasAngularDissections : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 < r → r < 1 / 2 →
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → 0 ∈ convexHull ℝ (range u) →
    (∀ i j, (1-r) * dist (u i) (u j) ≤ 1) →
    ∃ v, IsEquilateralFrame v ∧ ∃ n, Nonempty (CapDissection r u v n)

theorem H1_of_capDissections (hg : HasAngularDissections) : H1 := by
  apply H1_of_angular_balancing
  intro r hlo hhi u hu h0 hd p hp
  obtain ⟨v, hv, n, ⟨D⟩⟩ := hg r hlo hhi u hu h0 hd
  exact ⟨v, hv, eigenvalue_le_of_capDissection (minRadius_pos.trans hlo) (by linarith) hv D hp⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric InnerProductGeometry
open scoped RealInnerProductSpace
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.Circumcontacts BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.Caps

/-- Half of the angular region reserved for one exterior cap. -/
noncomputable def capHalfAngle (r : ℝ) : ℝ := Real.arccos (1 / (2 * (1-r)^2) - 1)

/-- An exterior cap point lies strictly inside the cone about its apex axis. -/
theorem angle_lt_capHalfAngle {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {u x : Plane}
    (hu : ‖u‖ = 1) (hx : x ∈ unitBallCap r u) (hrx : r < ‖x‖) :
    angle x u < capHalfAngle r := by
  let n := ‖x‖⁻¹ • x
  have hp := hr.trans_lt hrx
  have hn : ‖n‖ = 1 := by simp [n, norm_smul_of_nonneg (inv_nonneg.mpr hp.le), hp.ne']
  have hxray : ‖x‖ • n = x := by dsimp [n]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hdot := cap_outer_direction hr hr1 hrx hu hn (hxray.symm ▸ hx)
  have hupper : inner ℝ n u ≤ 1 := by simpa [hn, hu] using real_inner_le_norm n u
  have hlow : -1 ≤ 1 / (2*(1-r)^2)-1 := by
    linarith [show 0 ≤ 1 / (2*(1-r)^2) by positivity]
  rw [← hxray, angle_smul_left_of_pos n u hp, angle, hn, hu, one_mul, div_one]
  exact Real.arccos_lt_arccos hlow hdot hupper

/-- Pairwise angular separation of the actual contact directions is at least two
half-apertures, including at ratios where sectors meet. -/
theorem two_capHalfAngle_le_contact_angle {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {r : ℝ} (hr : r < 1)
    (hd : ∀ i j, (1-r) * dist (u i) (u j) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    2 * capHalfAngle r ≤ angle (u i) (u j) := by
  let θ := angle (u i) (u j)
  have hθ₀ : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := angle_le_pi _ _
  have hcos : Real.cos (θ/2) ≥ 0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have double := Real.cos_two_mul (θ / 2)
  rw [show 2*(θ/2) = θ by ring] at double
  have hc : Real.cos θ = inner ℝ (u i) (u j) := by simp [θ, cos_angle, hu]
  have hsum := norm_add_sq_real (u i) (u j)
  rw [hu i, hu j, ← hc, double] at hsum
  have hcosnorm : 2 * Real.cos (θ/2) = ‖u i + u j‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    nlinarith only [hsum]
  have hpair := pair_protection hu h0 (sub_pos.mpr hr) hd hij
  have h := Real.arccos_le_arccos (show Real.cos (θ/2) ≤ 1/(2*(1-r)^2)-1 by linarith)
  rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h
  change 2 * Real.arccos _ ≤ θ
  linarith

private lemma move_eq_linear (e : Plane ≃ᵃⁱ[ℝ] Plane) (h : e 0 = 0) (x : Plane) :
    e x = e.linearIsometryEquiv x := by simpa [h] using e.map_vadd (0 : Plane) x

/-- Individual unit-ball hulls transform exactly under a rotation or reflection
taking one apex direction to the other. -/
theorem preimage_unitBallCap {e : Plane ≃ᵃⁱ[ℝ] Plane} (h : e 0 = 0)
    {u v : Plane} (ha : e u = v) (r : ℝ) :
    e ⁻¹' unitBallCap r v = unitBallCap r u := by
  have hcap (a : Plane) : capBody 0 r (fun _ => (1-r) • a) = unitBallCap r a := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi
    · exact fun hx => mem_iUnion.mpr ⟨0, hx⟩
  have hscaled : e ((1-r) • u) = (1-r) • v := by
    rw [move_eq_linear e h, map_smul, ← move_eq_linear e h, ha]
  simpa only [h, hscaled, hcap] using preimage_capBody e 0 r (fun _ => (1-r) • u)

/-- It suffices to designate one source sector for each axis, put its open
angular wedge in that sector, and make the branch carry the prescribed target
axis onto the source axis. No explicit description of the cap profile is needed. -/
theorem capDissection_subset_of_designated_sectors {ι : Type*} (D : Dissection ι)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u v : Fin 3 → Plane} (hv : ∀ k, ‖v k‖ = 1) (hzero : ∀ i, D.move i 0 = 0)
    (sector : Fin 3 → ι) (vertex : Fin 3 → Fin 3)
    (haxis : ∀ k, D.move (sector k) (u (vertex k)) = v k)
    (hwedge : ∀ k y, y ≠ 0 → angle y (v k) < capHalfAngle r →
      y ∈ D.move (sector k) '' D.piece (sector k))
    (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i)) (hx : D.move i x ∈ radialCaps r v) :
    x ∈ radialCaps r u := by
  have hnorm : ‖D.move i x‖ = ‖x‖ := by rw [move_eq_linear _ (hzero i), LinearIsometryEquiv.norm_map]
  by_cases hxr : ‖x‖ ≤ r
  · exact disk_subset_capBody _ _ _ (by simpa [mem_closedBall] using hxr)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  have hrx : r < ‖D.move i x‖ := by simpa [hnorm] using lt_of_not_ge hxr
  have han := angle_lt_capHalfAngle hr hr1 (hv k) hk hrx
  have hwed := hwedge k (D.move i x) (norm_pos_iff.mp (hr.trans_lt hrx)) han
  have heq : i = sector k := by
    by_contra hne
    have hc : D.move i x ∈ closure (D.move i '' D.piece i) := by
      change (D.move i).toHomeomorph x ∈ closure ((D.move i).toHomeomorph '' D.piece i)
      rw [← (D.move i).toHomeomorph.image_closure]
      exact mem_image_of_mem _ hi
    have hd := (D.imagesDisjoint hne).closure_left
      ((D.move (sector k)).toHomeomorph.isOpenMap _ (D.isOpen _))
    exact Set.disjoint_left.mp hd hc hwed
  subst i
  apply mem_iUnion.mpr
  refine ⟨vertex k, ?_⟩
  have he := preimage_unitBallCap (hzero (sector k)) (haxis k) r
  change x ∈ unitBallCap r (u (vertex k))
  rw [← he]
  exact hk

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1
open BlaschkeLebesgue.Caps BlaschkeLebesgue.SectorTransplant InnerProductGeometry
namespace BlaschkeLebesgue.FullComparison

/-- A dissection specified entirely by axes, angles, and plane isometries.
The designated piece for an axis contains its prescribed open angular wedge. -/
structure AxisSectors (u v : Fin 3 → Plane) (α : ℝ) (n : ℕ) extends Dissection (Fin n) where
  fixesOrigin : ∀ i, move i 0 = 0
  sector : Fin 3 → Fin n
  vertex : Fin 3 → Fin 3
  axis : ∀ k, move (sector k) (u (vertex k)) = v k
  wedge : ∀ k y, y ≠ 0 → angle y (v k) < α → y ∈ move (sector k) '' piece (sector k)
  seam : ∀ i j x, x ∈ closure (piece i) → x ∈ closure (piece j) →
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (v k) = v (σ k)) ∧ L (move i x) = move j x

/-- The planar three-axis dissection needed from Dubinin's geometric lemma. -/
def ThreeAxisDissections : Prop :=
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → Function.Injective u →
  ∀ α : ℝ, 0 ≤ α → (∀ i j, i ≠ j → 2*α ≤ angle (u i) (u j)) →
    ∃ v, IsEquilateralFrame v ∧ ∃ n, Nonempty (AxisSectors u v α n)

theorem capDissections_of_threeAxis (h : ThreeAxisDissections) : HasAngularDissections := by
  intro r hlo hhi u hu h0 hd
  have hr : 0 ≤ r := (minRadius_pos.trans hlo).le
  have hr1 : r < 1 := by linarith
  obtain ⟨v, hv, n, ⟨D⟩⟩ := h u hu
    (BlaschkeLebesgue.Circumcontacts.contact_directions_injective hu h0 (by linarith : 1/2 < 1-r) hd)
    (capHalfAngle r) (Real.arccos_nonneg _) (fun _ _ hij => two_capHalfAngle_le_contact_angle hu h0 hr1 hd hij)
  exact ⟨v, hv, n, ⟨⟨D.toDissection, D.seam, capDissection_subset_of_designated_sectors
    D.toDissection hr hr1 hv.1 D.fixesOrigin D.sector D.vertex D.axis D.wedge⟩⟩⟩

end BlaschkeLebesgue.FullComparison

end

section

open Set Metric Function
open scoped RealInnerProductSpace
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.Caps BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.AngularTiling

namespace BlaschkeLebesgue.PolarFrame

noncomputable def frame (c : ℝ) (i : Fin 3) : Plane := ray (c + (i.val:ℝ)*(2*Real.pi/3))

theorem inner_ray (s t : ℝ) : inner ℝ (ray s) (ray t) = Real.cos (t-s) := by
  have hn (q : ℝ) : ray q ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ray]; norm_num)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, norm_ray, norm_ray, mul_one, mul_one,
    angle_eq_phase (hn s) (hn t), phase_ray, phase_ray, Real.cos_abs, Real.Angle.cos_toReal,
    ← Real.Angle.coe_sub, Real.Angle.cos_coe]

theorem frame_equilateral (c : ℝ) : IsEquilateralFrame (frame c) := by
  refine ⟨fun i => norm_ray _, fun i j hij => ?_⟩
  have hcos : Real.cos (2*Real.pi/3) = -(1/2:ℝ) := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos' : Real.cos (4*Real.pi/3) = -(1/2:ℝ) := by
    rw [show 4*Real.pi/3 = -(2*Real.pi/3)+2*Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg, hcos]
  have h : inner ℝ (frame c i) (frame c j) = -(1/2:ℝ) := by
    unfold frame
    rw [inner_ray]
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [Fin.val_zero, Fin.val_one]
    · convert hcos using 2
    · convert hcos' using 2
      ring
    · convert hcos using 2
    · convert hcos using 2
      ring
    · convert hcos' using 2
      ring
    · convert (Real.cos_neg _).trans hcos using 2
      ring
  have hs := norm_sub_sq_real (frame c i) (frame c j)
  rw [h, show ‖frame c i‖ = 1 from norm_ray _, show ‖frame c j‖ = 1 from norm_ray _,
    ← dist_eq_norm] at hs
  nlinarith only [hs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3,
    dist_nonneg (x := frame c i) (y := frame c j)]

theorem mem_frame_orbit (c : ℝ) (k : ℤ) : ray (c+k*(2*Real.pi/3)) ∈ range (frame c) := by
  have hb : 0 ≤ k % 3 ∧ k % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hm : (k:ℝ) = ((k%3:ℤ):ℝ) + 3*((k/3:ℤ):ℝ) := by
    exact_mod_cast (show k = k%3+3*(k/3) by omega)
  have he : c+k*(2*Real.pi/3) = (c+(k%3:ℤ)*(2*Real.pi/3)) + (k/3:ℤ)*(2*Real.pi) := by
    linear_combination (2*Real.pi/3) * hm
  rw [he, ray_add_period]
  have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases cases with hk | hk | hk
  · exact ⟨0, by simp [frame, hk]⟩
  · exact ⟨1, by simp [frame, hk]⟩
  · exact ⟨2, by norm_num [frame, hk]⟩

theorem perm_of_frame_membership {c : ℝ} (L : FrameIsometry)
    (hmap : ∀ i, L (frame c i) ∈ range (frame c)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, L (frame c i) = frame c (σ i) := by
  classical
  choose f hf using hmap
  have hinj : Injective (frame c) := by
    intro i j he
    by_contra hn
    have d := (frame_equilateral c).2 _ _ hn
    rw [he, dist_self] at d
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]
  have fi : Injective f := fun i j he => hinj (L.injective ((hf i).symm.trans ((congrArg _ he).trans (hf j))))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi), fun i => (hf i).symm⟩

set_option maxHeartbeats 550000 in
theorem realize_dihedral {c s t : ℝ} (h : Dihedral c (Real.pi/3) s t) :
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)), (∀ i, L (frame c i) = frame c (σ i)) ∧
      L (ray s) = ray t := by
  obtain ⟨k, h | h⟩ := h
  · let L := turn (k*(2*Real.pi/3))
    have hmem (i : Fin 3) : L (frame c i) ∈ range (frame c) := by
      simp only [L, frame, turn_ray]
      have he : k*(2*Real.pi/3)+(c+(i.val:ℝ)*(2*Real.pi/3)) =
          c + ((k + (i.val:ℤ):ℤ):ℝ)*(2*Real.pi/3) := by push_cast; ring
      rw [he]
      exact mem_frame_orbit c _
    obtain ⟨σ,hσ⟩ := perm_of_frame_membership L hmem
    exact ⟨L, σ, hσ, (turn_ray _ _).trans (congrArg ray (by rw [h]; ring))⟩
  · let L := mirror.trans (turn (2*c + k*(2*Real.pi/3)))
    have hmem (i : Fin 3) : L (frame c i) ∈ range (frame c) := by
      simp only [L, LinearIsometryEquiv.trans_apply, frame, mirror_ray, turn_ray]
      have he : 2*c + k*(2*Real.pi/3) + -(c+(i.val:ℝ)*(2*Real.pi/3)) =
          c + ((k - (i.val:ℤ):ℤ):ℝ)*(2*Real.pi/3) := by push_cast; ring
      rw [he]
      exact mem_frame_orbit c _
    obtain ⟨σ,hσ⟩ := perm_of_frame_membership L hmem
    refine ⟨L, σ, hσ, ?_⟩
    simp only [L, LinearIsometryEquiv.trans_apply, mirror_ray, turn_ray, h]
    congr 1
    ring

end BlaschkeLebesgue.PolarFrame

end

section

open Set Metric MeasureTheory Filter Function
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.PolarFrame
open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.SectorTransplant
open BlaschkeLebesgue.FullComparison BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.SectorCertificate

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {n : ℕ} {c : ℝ}

private theorem cut_bounds {f : Fin (n+1) → ℝ} (hf : Monotone f) (hz : f 0 = 0)
    (he : f (Fin.last n) = 2*Real.pi) (i : Fin (n+1)) : f i ∈ Icc 0 (2*Real.pi) := by
  exact ⟨hz ▸ hf (Fin.zero_le i), he ▸ hf (Fin.le_last i)⟩

noncomputable def tiled (A : Certificate n (2*Real.pi) c (Real.pi/3)) : Dissection (Fin n) := by
  let a (i : Fin n) := A.actual i.castSucc
  let b (i : Fin n) := A.reference (A.assign i).castSucc
  let w (i : Fin n) := A.actual i.succ - a i
  have ea (i : Fin n) : a i+w i = A.actual i.succ := by dsimp [w]; ring
  have eb (i : Fin n) : b i+w i = A.reference (A.assign i).succ := by
    dsimp [b,w,a]; linarith [A.length_eq i]
  refine dissection a b w (fun i => ⟨(cut_bounds A.actual_mono A.actual_zero A.actual_end _).1, ?_⟩)
    (fun i => ⟨(cut_bounds A.reference_mono A.reference_zero A.reference_end _).1, ?_⟩) ?_ ?_ ?_ ?_
  · rw [ea]; exact (cut_bounds A.actual_mono A.actual_zero A.actual_end _).2
  · rw [eb]; exact (cut_bounds A.reference_mono A.reference_zero A.reference_end _).2
  · intro i j hij
    simpa only [a, ea] using Certificate.open_disjoint A.actual A.actual_mono hij
  · intro i j hij
    simpa only [b, eb] using Certificate.open_disjoint A.reference A.reference_mono (A.assign.injective.ne hij)
  · intro t ht
    obtain ⟨i,_,hi⟩ := A.actual_cover (by positivity) ht
    exact ⟨i, by simpa only [ea] using hi⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := A.reference_cover (by positivity) ht
    exact ⟨i, by simpa only [eb] using hi⟩

theorem tiled_piece (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).piece i = sector (A.actual i.castSucc) (A.actual i.succ) := by
  change sector _ (_+(_-_)) = _
  congr 1
  ring

theorem tiled_move (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).move i = (turn (A.reference (A.assign i).castSucc - A.actual i.castSucc)).toAffineIsometryEquiv := rfl

theorem tiled_image (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).move i '' (tiled A).piece i =
      sector (A.reference (A.assign i).castSucc) (A.reference (A.assign i).succ) := by
  rw [tiled_piece, tiled_move]
  change turn _ '' sector _ _ = _
  rw [turn_image_sector]
  congr 1 <;> linarith [A.length_eq i]

private theorem chart_identifications {x y : ℝ} (hx : x ∈ Icc 0 (2*Real.pi))
    (hy : y ∈ Icc 0 (2*Real.pi)) (he : (x : Real.Angle) = y) :
    x=y ∨ x=0 ∧ y=2*Real.pi ∨ x=2*Real.pi ∧ y=0 := by
  have eqco {s t : ℝ} (hs : s ∈ Ico 0 (2*Real.pi)) (ht : t ∈ Ico 0 (2*Real.pi))
      (h : (s : Real.Angle) = t) : s=t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi) (a := 0)
      (by simpa using hs) (by simpa using ht)).mp h
  have hz : (0:ℝ) ∈ Ico 0 (2*Real.pi) := ⟨le_rfl,by positivity⟩
  rcases hx.2.lt_or_eq with h | h <;> rcases hy.2.lt_or_eq with h' | h'
  · exact Or.inl (eqco ⟨hx.1,h⟩ ⟨hy.1,h'⟩ he)
  · exact Or.inr (Or.inl ⟨eqco ⟨hx.1,h⟩ hz (by simpa [h'] using he),h'⟩)
  · exact Or.inr (Or.inr ⟨h,eqco ⟨hy.1,h'⟩ hz (by simpa [h] using he.symm)⟩)
  · exact Or.inl (h.trans h'.symm)

theorem tiled_seam (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i j : Fin n) (x : Plane)
    (hi : x ∈ closure ((tiled A).piece i)) (hj : x ∈ closure ((tiled A).piece j)) :
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (frame c k) = frame c (σ k)) ∧ L ((tiled A).move i x) = (tiled A).move j x := by
  by_cases hx : x = 0
  · refine ⟨1, Equiv.refl _, fun _ => rfl, ?_⟩
    simp [hx,tiled_move]
  rw [tiled_piece] at hi hj
  obtain ⟨s,hs,hps⟩ := mem_closed_sector_of_mem_closure hx hi
  obtain ⟨t,ht,hpt⟩ := mem_closed_sector_of_mem_closure hx hj
  have bounds {k : Fin n} {z : ℝ} (hz : z ∈ Icc (A.actual k.castSucc) (A.actual k.succ)) :
      z ∈ Icc 0 (2*Real.pi) :=
    ⟨(cut_bounds A.actual_mono A.actual_zero A.actual_end _).1.trans hz.1,
      hz.2.trans (cut_bounds A.actual_mono A.actual_zero A.actual_end _).2⟩
  have hD := A.seam hs ht (chart_identifications (bounds hs) (bounds ht) (hps.trans hpt.symm))
  obtain ⟨L,σ,hσ,hL⟩ := realize_dihedral hD
  have hm (k : Fin n) {z : ℝ} (hz : (z:Real.Angle) = phase x) :
      (tiled A).move k x = ‖x‖ • ray (A.move k z) := by
    rw [tiled_move]
    change turn _ x = _
    conv_lhs => rw [eq_norm_smul_ray hz.symm]
    rw [map_smul,turn_ray, Certificate.move, add_comm z]
  refine ⟨L,σ,hσ,?_⟩
  rw [hm i hps,hm j hpt,map_smul,hL]

end BlaschkeLebesgue.SectorCertificate

end

section

open Set Metric InnerProductGeometry
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.PlanarArcs

namespace BlaschkeLebesgue.AxisNormalization

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A placement of three consecutive distinct input axes in a circle chart.
The origin of angles is the first input axis. -/
private structure Presentation (u : Fin 3 → Plane) (a b d : ℝ) where
  motion : Plane ≃ₗᵢ[ℝ] Plane
  vertices : Equiv.Perm (Fin 3)
  atZero : motion (ray 0) = u (vertices 0)
  atFirst : motion (ray a) = u (vertices 1)
  atSecond : motion (ray (a+b)) = u (vertices 2)
  first_pos : 0 < a
  second_pos : 0 < b
  third_pos : 0 < d
  total : a+b+d = 2*Real.pi

private noncomputable def reindex (f : Fin 3 → Fin 3) (hf : Function.Bijective f) := Equiv.ofBijective f hf

private theorem ray_sub_period (x : ℝ) : ray (x - 2*Real.pi) = ray x := by
  simpa [sub_eq_add_neg] using ray_add_period x (-1 : ℤ)

private noncomputable def rotate {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    Presentation u b d a where
  motion := (turn a).trans P.motion
  vertices := (reindex ![1,2,0] (by decide)).trans P.vertices
  atZero := by
    change P.motion (turn a (ray 0)) = u (P.vertices 1)
    simpa [turn_ray] using P.atFirst
  atFirst := by
    change P.motion (turn a (ray b)) = u (P.vertices 2)
    rw [turn_ray, P.atSecond]
  atSecond := by
    change P.motion (turn a (ray (b+d))) = u (P.vertices 0)
    rw [turn_ray, ← add_assoc, P.total]
    have he := ray_add_period 0 (1:ℤ)
    simpa using (congrArg P.motion (by simpa using he : ray (2*Real.pi) = ray 0)).trans P.atZero
  first_pos := P.second_pos
  second_pos := P.third_pos
  third_pos := P.first_pos
  total := by linarith [P.total]

/-- Reverse the cyclic order while leaving the first gap fixed. -/
private noncomputable def flip {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    Presentation u a d b where
  motion := (mirror.trans (turn a)).trans P.motion
  vertices := (reindex ![1,0,2] (by decide)).trans P.vertices
  atZero := by
    change P.motion (turn a (mirror (ray 0))) = u (P.vertices 1)
    simpa [mirror_ray, turn_ray] using P.atFirst
  atFirst := by
    change P.motion (turn a (mirror (ray a))) = u (P.vertices 0)
    simpa [mirror_ray, turn_ray] using P.atZero
  atSecond := by
    change P.motion (turn a (mirror (ray (a+d)))) = u (P.vertices 2)
    rw [mirror_ray,turn_ray,show a + -(a+d) = (a+b) - 2*Real.pi by linarith [P.total],
      ray_sub_period, P.atSecond]
  first_pos := P.first_pos
  second_pos := P.third_pos
  third_pos := P.second_pos
  total := by linarith [P.total]

private theorem sort_gaps {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    ∃ A B D, A ≤ B ∧ B ≤ D ∧ Nonempty (Presentation u A B D) := by
  have place {x y z : ℝ} (Q : Presentation u x y z) (hy : x ≤ y) (hz : x ≤ z) :
      ∃ A B D, A ≤ B ∧ B ≤ D ∧ Nonempty (Presentation u A B D) := by
    rcases le_total y z with h | h
    · exact ⟨x,y,z,hy,h,⟨Q⟩⟩
    · exact ⟨x,z,y,hz,h,⟨flip Q⟩⟩
  rcases le_total a b with h | h
  · rcases le_total a d with h' | h'
    · exact place P h h'
    · exact place (rotate (rotate P)) h' (h'.trans h)
  · rcases le_total b d with h' | h'
    · exact place (rotate P) h' h
    · exact place (rotate (rotate P)) (h'.trans h) h'

private theorem initial_presentation {u : Fin 3 → Plane} (hu : ∀ k, ‖u k‖ = 1)
    (hinj : Function.Injective u) :
    ∃ a b d, Nonempty (Presentation u a b d) := by
  let θ := (phase (u 0)).toReal
  have unitRay (i : Fin 3) {t : ℝ} (he : phase (u i) = (t : Real.Angle)) : ray t = u i := by
    simpa only [hu, one_smul] using (eq_norm_smul_ray he).symm
  have base : ray θ = u 0 := unitRay 0 (Real.Angle.coe_toReal _).symm
  have lift (i : Fin 3) :
      ∃ s ∈ Ico 0 (2*Real.pi), ray (θ+s) = u i := by
    have hall : phase (u i) - (θ : Real.Angle) ∈ ((↑) : ℝ → Real.Angle) '' Ico 0 (0+2*Real.pi) :=
      (AddCircle.coe_image_Ico_eq (2*Real.pi) 0).symm ▸ mem_univ _
    obtain ⟨s, hs, he⟩ := hall
    refine ⟨s, by simpa using hs, unitRay i ?_⟩
    rw [Real.Angle.coe_add, he]
    abel
  obtain ⟨s, hs, h1⟩ := lift 1
  obtain ⟨t, ht, h2⟩ := lift 2
  have nonzero (i : Fin 3) (hi : i ≠ 0) {z : ℝ} (he : ray (θ+z) = u i) : z ≠ 0 := by
    intro hz
    rw [hz, add_zero, base] at he
    exact hi (hinj he.symm)
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (nonzero 1 (by decide) h1).symm
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (nonzero 2 (by decide) h2).symm
  have hne : s ≠ t := by
    intro h
    have eq : u 1 = u 2 := by rw [← h1, ← h2, h]
    exact (by decide : (1:Fin 3) ≠ 2) (hinj eq)
  have make (x y : ℝ) (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 0)
      (hσx : ray (θ+x) = u (σ 1)) (hσy : ray (θ+y) = u (σ 2))
      (hx : 0 < x) (hxy : x < y) (hy : y < 2*Real.pi) :
      Nonempty (Presentation u x (y-x) (2*Real.pi-y)) := by
    refine ⟨⟨turn θ, σ, ?_, ?_, ?_, hx, sub_pos.mpr hxy, sub_pos.mpr hy, by ring⟩⟩
    · simpa [turn_ray, h0] using base
    · simpa only [turn_ray] using hσx
    · simp only [turn_ray, add_sub_cancel] 
      convert hσy using 2
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s,t-s,2*Real.pi-t,make s t (Equiv.refl _) rfl h1 h2 hs' h ht.2⟩
  · exact ⟨t,s-t,2*Real.pi-s,make t s (reindex ![0,2,1] (by decide)) rfl h2 h1 ht' h hs.2⟩

/-- Positive gaps in ascending order together with the rigid orientation and
the matching permutation of the three input axes. -/
structure NormalizedAxes (u : Fin 3 → Plane) (α : ℝ) where
  g₀ : ℝ
  g₁ : ℝ
  g₂ : ℝ
  first_pos : 0 < g₀
  first_le_second : g₀ ≤ g₁
  second_le_third : g₁ ≤ g₂
  total : g₀+g₁+g₂ = 2*Real.pi
  aperture : α ≤ g₀/2
  place : Plane ≃ₗᵢ[ℝ] Plane
  vertex : Equiv.Perm (Fin 3)
  maps : ∀ i : Fin 3, place (ray (g₀/2 + ![0,g₀,g₀+g₁] i)) = u (vertex i)

theorem normalize_axes {u : Fin 3 → Plane} (hu : ∀ k, ‖u k‖ = 1) (hinj : Function.Injective u)
    {α : ℝ} (hsep : ∀ i j, i ≠ j → 2*α ≤ angle (u i) (u j)) : Nonempty (NormalizedAxes u α) := by
  obtain ⟨a,b,d,⟨P⟩⟩ := initial_presentation hu hinj
  obtain ⟨g₀,g₁,g₂,h01,h12,⟨Q⟩⟩ := sort_gaps P
  have ray_ne (s : ℝ) : ray s ≠ 0 := by intro he; simpa [he] using norm_ray s
  have hang := angle_eq_phase (ray_ne 0) (ray_ne g₀)
  rw [phase_ray, phase_ray, Real.Angle.coe_zero, sub_zero,
    Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨Q.first_pos.le, by linarith [Q.total, Real.pi_pos]⟩] at hang
  have hlow := hsep _ _ (Q.vertices.injective.ne (by decide : (0:Fin 3) ≠ 1))
  have himage : angle (Q.motion (ray 0)) (Q.motion (ray g₀)) = angle (ray 0) (ray g₀) :=
    Q.motion.toLinearIsometry.angle_map _ _
  rw [← Q.atZero, ← Q.atFirst, himage, hang] at hlow
  refine ⟨⟨g₀,g₁,g₂,Q.first_pos,h01,h12,Q.total,by linarith,
    (turn (-(g₀/2))).trans Q.motion, Q.vertices, ?_⟩⟩
  intro i
  change Q.motion (turn _ (ray _)) = _
  rw [turn_ray, neg_add_cancel_left]
  fin_cases i
  · exact Q.atZero
  · exact Q.atFirst
  · exact Q.atSecond

end BlaschkeLebesgue.AxisNormalization

end

section

open Set

namespace BlaschkeLebesgue.AngularTiling

noncomputable section

/-- Reference slots in cyclic order are C₀ L₀ H₀ H₁ L₁ C₁ L₂ H₂ H₃ L₃ C₂ L₄ H₄ H₅ L₅.
A cap C has full width s. A low tile L has width l and a high tile H has width h.
The numerical tables are cumulative lengths in these three units. -/
private def refCut (s l h : ℝ) : Fin 16 → ℝ :=
  ![0, s, s+l, s+l+h,
    s+l+2*h, s+2*l+2*h, 2*s+2*l+2*h, 2*s+3*l+2*h,
    2*s+3*l+3*h, 2*s+3*l+4*h, 2*s+4*l+4*h, 3*s+4*l+4*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]

private def cut (long : Bool) (s l h : ℝ) : Fin 16 → ℝ :=
  if long then
    ![0, s, 2*s, 2*s+l,
    2*s+l+h, 2*s+l+2*h, 2*s+2*l+2*h, 2*s+3*l+2*h,
    2*s+4*l+2*h, 3*s+4*l+2*h, 3*s+5*l+2*h, 3*s+5*l+3*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]
  else
    ![0, s, 2*s, 2*s+l,
    2*s+2*l, 3*s+2*l, 3*s+3*l, 3*s+3*l+h,
    3*s+3*l+2*h, 3*s+3*l+3*h, 3*s+3*l+4*h, 3*s+4*l+4*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]

/-- Slot-to-slot matching. The first two actual caps touch at the shortest gap. -/
private def order (long : Bool) : Fin 15 → Fin 15 :=
  if long then ![0, 5, 1, 2, 3, 4, 6, 9, 10, 11, 7, 8, 12, 13, 14]
  else ![0, 5, 1, 4, 10, 6, 2, 3, 7, 8, 9, 11, 12, 13, 14]

private def permutation (long : Bool) : Equiv.Perm (Fin 15) :=
  Equiv.ofBijective (order long) (by cases long <;> decide)

private def refMark (a b d : ℝ) : Fin 16 → ℝ :=
  ![a, a, a+d, a+b, a+d, a, a, a+d,
    a+b, a+d, a, a, a+d, a+b, a+d, a]

private def mark (long : Bool) (a b d : ℝ) : Fin 16 → ℝ :=
  if long then ![a, a, a, a+d, a+b, a+d, a, a+d,
    a, a, a+d, a+b, a+d, a+b, a+d, a]
  else ![a, a, a, a+d, a, a, a+d, a+b,
    a+d, a+b, a+d, a, a+d, a+b, a+d, a]

private theorem ref_mono {s l h : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    Monotone (refCut s l h) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i <;> norm_num [refCut, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> linarith

private theorem cut_mono (long : Bool) {s l h : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    Monotone (cut long s l h) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  cases long <;> fin_cases i <;> norm_num [cut, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> linarith

private theorem ref_orbit (a b d : ℝ) (i : Fin 16) :
    Dihedral a (a+b) (refCut (2*a) d (b-d) i) (a + refMark a b d i) := by
  apply dihedral_symm
  fin_cases i
  · exact ⟨0, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨3, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨3, Or.inr (by norm_num [refCut, refMark]; ring)⟩

private def certificate (long : Bool) {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdb : d ≤ b) :
    Certificate 15 (6*(a+b)) a (a+b) where
  actual := cut long (2*a) d (b-d)
  reference := refCut (2*a) d (b-d)
  assign := permutation long
  actual_mono := cut_mono _ (by linarith) hd (by linarith)
  reference_mono := ref_mono (by linarith) hd (by linarith)
  actual_zero := by cases long <;> rfl
  reference_zero := rfl
  actual_end := by cases long <;> norm_num [cut, Fin.last] <;> ring
  reference_end := by norm_num [refCut, Fin.last]; ring
  length_eq := by
    intro i
    cases long <;> fin_cases i <;>
      norm_num [cut, refCut, permutation, order, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> ring
  mark := mark long a b d
  collapsed := by
    intro i
    cases long <;> fin_cases i <;> norm_num [cut, mark, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> intro he <;> linarith
  periodicMark := by cases long <;> rfl
  leftOrbit := by
    intro i
    have hm : refMark a b d (permutation long i).castSucc = mark long a b d i.castSucc := by
      cases long <;> fin_cases i <;> rfl
    simpa only [hm] using ref_orbit a b d (permutation long i).castSucc
  rightOrbit := by
    intro i
    have hm : refMark a b d (permutation long i).succ = mark long a b d i.succ := by
      cases long <;> fin_cases i <;> rfl
    simpa only [hm] using ref_orbit a b d (permutation long i).succ

/-- The concrete tile paired to each of the three full reference cap neighborhoods. -/
private def capSlot (long : Bool) : Fin 3 → Fin 15 :=
  if long then ![0,1,8] else ![0,1,4]

/-- In the chart beginning at the first cap's left boundary, actual cap left
endpoints are 0,g₀,g₀+g₁. Each cap is a single full interval of length g₀.
The corresponding reference cuts start at thirds of a full revolution. -/
structure ThreeGapTiling (g₀ g₁ : ℝ) where
  data : Certificate 15 (2*Real.pi) (g₀/2) (Real.pi/3)
  cap : Fin 3 → Fin 15
  actual_left : ∀ k, data.actual (cap k).castSucc = ![0,g₀,g₀+g₁] k
  actual_right : ∀ k, data.actual (cap k).succ = ![0,g₀,g₀+g₁] k + g₀
  reference_left : ∀ k, data.reference (data.assign (cap k)).castSucc = (k.val : ℝ)*(2*Real.pi/3)
  reference_right : ∀ k, data.reference (data.assign (cap k)).succ = (k.val : ℝ)*(2*Real.pi/3)+g₀

private def changeParameters {n : ℕ} {T c L T' L' : ℝ} (A : Certificate n T c L)
    (hT : T = T') (hL : L = L') : Certificate n T' c L' where
  actual := A.actual
  reference := A.reference
  assign := A.assign
  actual_mono := A.actual_mono
  reference_mono := A.reference_mono
  actual_zero := A.actual_zero
  reference_zero := A.reference_zero
  actual_end := A.actual_end.trans hT
  reference_end := A.reference_end.trans hT
  length_eq := A.length_eq
  mark := A.mark
  collapsed := A.collapsed
  periodicMark := A.periodicMark
  leftOrbit i := hL ▸ A.leftOrbit i
  rightOrbit i := hL ▸ A.rightOrbit i

private theorem make_tiling (long : Bool) {g₀ g₁ b d : ℝ} (hg₀ : 0 ≤ g₀) (hd : 0 ≤ d)
    (hdb : d ≤ b) (hb : b = Real.pi/3-g₀/2)
    (hgap : g₁-g₀ = (if long then 2*b else 0) + 2*d) : Nonempty (ThreeGapTiling g₀ g₁) := by
  let A := certificate long (a := g₀/2) (by linarith) hd hdb
  let D := changeParameters A (show 6*(g₀/2+b) = 2*Real.pi by linarith)
    (show g₀/2+b = Real.pi/3 by linarith)
  have hslot (k : Fin 3) : D.assign (capSlot long k) = (![0,5,10] : Fin 3 → Fin 15) k := by
    cases long <;> fin_cases k <;> rfl
  refine ⟨⟨D, capSlot long, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro k
    try rw [hslot]
    cases long <;> fin_cases k <;>
      norm_num [D, A, changeParameters, certificate, cut, refCut, permutation, order, capSlot,
        Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hgap ⊢ <;> linarith

/-- A complete finite circular interval tiling for three sorted gaps.
Zero residual lengths, equal gaps and coincident turning heights are allowed. -/
theorem three_gap_certificate {g₀ g₁ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₀₁ : g₀ ≤ g₁) (h₁₂ : g₁ ≤ g₂)
    (hsum : g₀+g₁+g₂ = 2*Real.pi) : Nonempty (ThreeGapTiling g₀ g₁) := by
  let b := Real.pi/3-g₀/2
  by_cases h : g₁-g₀ ≤ 2*b
  · apply make_tiling false (d := (g₁-g₀)/2) (b := b) h₀ (by linarith) (by linarith) rfl
    norm_num; ring
  · have hδ : (g₁-g₀)/2-b ≤ b := by dsimp [b] at *; linarith
    apply make_tiling true (d := (g₁-g₀)/2-b) (b := b) h₀ (by linarith) hδ rfl
    simp; ring

end

end BlaschkeLebesgue.AngularTiling

end

section

open Set Metric MeasureTheory Filter Function
open OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.PolarFrame
open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.SectorTransplant
open BlaschkeLebesgue.FullComparison BlaschkeLebesgue.Caps
open BlaschkeLebesgue.SectorCertificate

namespace BlaschkeLebesgue.SectorCoordinates

/-- The first, second, and third axes in the chart whose first two gaps are g and h. -/
noncomputable def axes (g h : ℝ) (k : Fin 3) : Plane := ray (g/2 + ![0,g,g+h] k)

noncomputable def ofGaps {g h α : ℝ} (A : ThreeGapTiling g h) (ha : α ≤ g/2) :
    AxisSectors (axes g h) (frame (g/2)) α 15 where
  toDissection := tiled A.data
  fixesOrigin i := by rw [tiled_move]; change turn _ 0 = 0; exact map_zero _
  sector := A.cap
  vertex := id
  axis k := by
    rw [tiled_move]
    change turn _ (ray _) = ray _
    rw [turn_ray, A.actual_left, A.reference_left]
    simp only [id_eq]
    congr 1
    ring
  wedge k y hy hyang := by
    rw [tiled_image, A.reference_left, A.reference_right]
    let q := (k.val:ℝ)*(2*Real.pi/3)
    have hy' : InnerProductGeometry.angle y (ray (g/2+q)) < g/2 := hyang.trans_le ha
    change y ∈ sector q (q+g)
    simpa only [show g/2+q-g/2=q by ring, show g/2+q+g/2=q+g by ring]
      using wedge_subset hy hy'
  seam := tiled_seam A.data

noncomputable def pullback {ι : Type*} (D : Dissection ι) (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    Dissection ι := by
  let S (i : ι) := e ⁻¹' D.piece i
  let f (i : ι) := e.trans (D.move i)
  have imgs (i : ι) : f i '' S i = D.move i '' D.piece i := by
    change (D.move i ∘ e) '' (e ⁻¹' D.piece i) = _
    rw [Set.image_comp, image_preimage_eq _ e.surjective]
  refine ⟨S, f, fun i => (D.isOpen i).preimage e.continuous,
    fun i j hij => (D.disjoint hij).preimage e, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change Disjoint (f i '' S i) (f j '' S j)
    rw [imgs, imgs]
    exact D.imagesDisjoint hij
  · change ⋃ i, closure (e.toHomeomorph ⁻¹' D.piece i) = univ
    simp_rw [← e.toHomeomorph.preimage_closure]
    rw [← preimage_iUnion,D.closuresCover,preimage_univ]
  · have hp := (rigid_measurePreserving e).quasiMeasurePreserving.tendsto_ae.eventually D.coverAE
    filter_upwards [hp] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  · simpa only [imgs] using D.imagesCoverAE

theorem pullback_image {ι : Type*} (D : Dissection ι) (e : Plane ≃ᵃⁱ[ℝ] Plane) (i : ι) :
    (pullback D e).move i '' (pullback D e).piece i = D.move i '' D.piece i := by
  change (D.move i ∘ e) '' (e ⁻¹' D.piece i) = _
  rw [Set.image_comp, image_preimage_eq _ e.surjective]

noncomputable def changeAxes {n : ℕ} {u v u' : Fin 3 → Plane} {α : ℝ}
    (D : AxisSectors u v α n) (L : FrameIsometry) (σ : Equiv.Perm (Fin 3))
    (hu : ∀ k, L (u k) = u' (σ k)) : AxisSectors u' v α n where
  toDissection := pullback D.toDissection L.symm.toAffineIsometryEquiv
  fixesOrigin i := by
    change D.move i (L.symm 0) = 0
    rw [map_zero, D.fixesOrigin]
  sector := D.sector
  vertex k := σ (D.vertex k)
  axis k := by
    change D.move (D.sector k) (L.symm (u' (σ (D.vertex k)))) = _
    rw [← hu, LinearIsometryEquiv.symm_apply_apply, D.axis]
  wedge k y hy ha := by
    rw [pullback_image]
    exact D.wedge k y hy ha
  seam i j x hi hj := by
    change x ∈ closure (L.symm.toHomeomorph ⁻¹' D.piece i) at hi
    change x ∈ closure (L.symm.toHomeomorph ⁻¹' D.piece j) at hj
    rw [← L.symm.toHomeomorph.preimage_closure] at hi hj
    exact D.seam i j (L.symm x) hi hj

end BlaschkeLebesgue.SectorCoordinates

end

section

open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.PolarFrame BlaschkeLebesgue.SectorCoordinates
open BlaschkeLebesgue.AxisNormalization BlaschkeLebesgue.Caps BlaschkeLebesgue.FullComparison

namespace BlaschkeLebesgue.CompleteH1

theorem three_axis_dissections : ThreeAxisDissections := by
  intro u hu hinj α _ hgap
  obtain ⟨N⟩ := normalize_axes hu hinj hgap
  obtain ⟨A⟩ := three_gap_certificate N.first_pos.le N.first_le_second N.second_le_third N.total
  exact ⟨frame (N.g₀/2), frame_equilateral _, 15,
    ⟨changeAxes (ofGaps A N.aperture) N.place N.vertex N.maps⟩⟩

theorem H1_proved : OMA.R_arxiv_2011_07244_R1.H1 :=
  H1_of_capDissections (capDissections_of_threeAxis three_axis_dissections)

end BlaschkeLebesgue.CompleteH1

end

theorem OMA.solution : OMA.R_arxiv_2011_07244_R1.H1 :=
  BlaschkeLebesgue.CompleteH1.H1_proved
