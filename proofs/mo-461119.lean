import OMAStatements.S_mo_461119
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

open scoped ComplexConjugate

namespace MO461119

noncomputable def cayley (w z : ℂ) : ℂ := (z - w) / (z - conj w)

private theorem sub_conj_ne_zero {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    z - conj w ≠ 0 := by
  change 0 < w.im at hw
  change 0 < z.im at hz
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

private theorem norm_lt_one_of_mem {ζ : ℂ} (hζ : ζ ∈ unitDisc) : ‖ζ‖ < 1 := by
  simpa [unitDisc, Metric.mem_ball, dist_zero_right] using hζ

private theorem one_sub_ne_zero {ζ : ℂ} (hζ : ζ ∈ unitDisc) : 1 - ζ ≠ 0 := by
  intro h
  have hζ' := norm_lt_one_of_mem hζ
  have hEq : ζ = 1 := (sub_eq_zero.mp h).symm
  simpa [hEq] using hζ'

theorem uncayley_mapsTo {w : ℂ} (hw : w ∈ halfPlane) :
    Set.MapsTo (uncayley w) unitDisc halfPlane := by
  intro ζ hζ
  have hn : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr (one_sub_ne_zero hζ)
  have hsq : ‖ζ‖ ^ 2 < 1 := by
    simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg ζ) (zero_le_one : (0 : ℝ) ≤ 1)).mpr (norm_lt_one_of_mem hζ)
  have him : (uncayley w ζ).im = w.im * (1 - ‖ζ‖ ^ 2) / Complex.normSq (1 - ζ) := by
    rw [uncayley, Complex.div_im, ← sub_div, Complex.sq_norm]
    simp only [Complex.normSq_apply ζ, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    congr 1 <;> ring
  change 0 < w.im at hw
  change 0 < (uncayley w ζ).im
  rw [him]
  exact div_pos (mul_pos hw (sub_pos.mpr hsq)) hn

theorem cayley_mapsTo {w : ℂ} (hw : w ∈ halfPlane) :
    Set.MapsTo (cayley w) halfPlane unitDisc := by
  intro z hz
  have hn := norm_pos_iff.mpr (sub_conj_ne_zero hw hz)
  have hsq : ‖z - conj w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * z.im * w.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    ring
  change 0 < w.im at hw
  change 0 < z.im at hz
  have hpos : 0 < 4 * z.im * w.im := by positivity
  have hlt : ‖z - w‖ < ‖z - conj w‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  simpa [unitDisc, Metric.mem_ball, dist_zero_right, cayley, norm_div] using
    (div_lt_one hn).mpr hlt

theorem uncayley_cayley {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    uncayley w (cayley w z) = z := by
  have h₁ := sub_conj_ne_zero hw hz
  have h₂ := one_sub_ne_zero (cayley_mapsTo hw hz)
  unfold uncayley
  apply (div_eq_iff h₂).2
  dsimp only [cayley]
  field_simp [h₁] <;> ring

theorem cayley_uncayley {w ζ : ℂ} (hw : w ∈ halfPlane) (hζ : ζ ∈ unitDisc) :
    cayley w (uncayley w ζ) = ζ := by
  have h₁ := one_sub_ne_zero hζ
  have h₂ := sub_conj_ne_zero hw (uncayley_mapsTo hw hζ)
  unfold cayley
  apply (div_eq_iff h₂).2
  dsimp only [uncayley]
  field_simp [h₁] <;> ring

theorem cayley_differentiableOn {w : ℂ} (hw : w ∈ halfPlane) :
    DifferentiableOn ℂ (cayley w) halfPlane := by
  intro z hz
  have hId : DifferentiableWithinAt ℂ (id : ℂ → ℂ) halfPlane z :=
    differentiableWithinAt_id
  exact (hId.sub (differentiableWithinAt_const w)).div
    (hId.sub (differentiableWithinAt_const (conj w))) (sub_conj_ne_zero hw hz)

theorem uncayley_differentiableOn {w : ℂ} (_hw : w ∈ halfPlane) :
    DifferentiableOn ℂ (uncayley w) unitDisc := by
  intro ζ hζ
  have hId : DifferentiableWithinAt ℂ (id : ℂ → ℂ) unitDisc ζ :=
    differentiableWithinAt_id
  exact ((differentiableWithinAt_const w).sub
    ((differentiableWithinAt_const (conj w)).mul hId)).div
    ((differentiableWithinAt_const (1 : ℂ)).sub hId) (one_sub_ne_zero hζ)

theorem cayley_self {w : ℂ} (_hw : w ∈ halfPlane) : cayley w w = 0 := by simp [cayley]

theorem uncayley_zero (w : ℂ) : uncayley w 0 = w := by simp [uncayley]

theorem norm_cayley_eq_tanh (a b : UpperHalfPlane) :
    ‖cayley (a : ℂ) (b : ℂ)‖ = Real.tanh (dist a b / 2) := by
  rw [dist_comm a b, UpperHalfPlane.tanh_half_dist b a]
  simp only [cayley, norm_div, Complex.dist_eq]

theorem dist_le_iff_norm_cayley_le (a b c d : UpperHalfPlane) :
    dist a b ≤ dist c d ↔ ‖cayley (a : ℂ) (b : ℂ)‖ ≤ ‖cayley (c : ℂ) (d : ℂ)‖ := by
  rw [norm_cayley_eq_tanh, norm_cayley_eq_tanh, ← Real.artanh_le_artanh_iff
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).symm

end MO461119

open Filter Set Topology
open scoped UpperHalfPlane

namespace MO461119

/-- The vertical hyperbolic geodesic with the indicated real coordinate. -/
noncomputable def verticalPoint (a t : ℝ) : ℍ :=
  ⟨⟨a, Real.exp t⟩, Real.exp_pos t⟩

theorem isometry_verticalPoint (a : ℝ) : Isometry (verticalPoint a) :=
  UpperHalfPlane.isometry_vertical_line a

/-- A holomorphic isometric disc containing a diagonal real geodesic is contained in the complex
diagonal. The image condition is used to lift a sequence on the real geodesic to the source disc. -/
theorem eq_coords_of_contains_vertical (f : ℂ → ℂ × ℂ)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (F : ℍ → ℍ × ℍ)
    (hF : ∀ z : ℍ, f (z : ℂ) = (((F z).1 : ℂ), ((F z).2 : ℂ)))
    (hIso : Isometry F)
    (hline : ∀ t : ℝ, ∃ z : ℍ, F z = (verticalPoint 0 t, verticalPoint 0 t)) :
    ∀ z : ℍ, (f (z : ℂ)).1 = (f (z : ℂ)).2 := by
  classical
  choose pre hpre using hline
  let parameter (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let path (t : ℝ) : ℍ × ℍ := (verticalPoint 0 t, verticalPoint 0 t)
  have hparameter : Tendsto parameter atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Continuous path :=
    (isometry_verticalPoint 0).continuous.prodMk (isometry_verticalPoint 0).continuous
  have hpath : Tendsto (path ∘ parameter) atTop (𝓝 (path 0)) :=
    hc.continuousAt.tendsto.comp hparameter
  have hlift : Tendsto (pre ∘ parameter) atTop (𝓝 (pre 0)) := by
    apply hIso.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hpre, path] using hpath
  have hlimit : Tendsto (fun n : ℕ => (pre (parameter n) : ℂ)) atTop (𝓝 (pre 0 : ℂ)) :=
    UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp hlift
  have hac : (pre 0 : ℂ) ∈ closure
      ({z : ℂ | (f z).1 = (f z).2} \ {(pre 0 : ℂ)}) := by
    apply mem_closure_of_tendsto hlimit
    apply Eventually.of_forall
    intro n
    refine ⟨?_, ?_⟩
    · change (f (pre (parameter n) : ℂ)).1 = (f (pre (parameter n) : ℂ)).2
      rw [hF, hpre]
    · intro heq
      have hsame := UpperHalfPlane.coe_injective (Set.mem_singleton_iff.mp heq)
      have himage := congrArg (fun z : ℍ => (F z).1) hsame
      have hsameV : verticalPoint 0 (parameter n) = verticalPoint 0 0 := by
        simpa only [hpre, Prod.fst] using himage
      have hzero := (isometry_verticalPoint 0).injective hsameV
      have hpositive : 0 < parameter n := by
        exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      exact hpositive.ne' hzero
  have h₁ := hf.fst.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have h₂ := hf.snd.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hconnected : IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hall := h₁.eqOn_of_preconnected_of_mem_closure h₂ hconnected (pre 0).im_pos hac
  exact fun z => hall z.im_pos

end MO461119

open Set Metric
open scoped UpperHalfPlane ComplexConjugate ENNReal BigOperators

namespace MO461119

noncomputable section

private lemma coe_asHalfPlane {z : ℂ} (h : z ∈ halfPlane) :
    (asHalfPlane z : ℂ) = z := by
  classical
  simp [asHalfPlane, h]

@[simp] private lemma asHalfPlane_coe (z : ℍ) : asHalfPlane z = z := by
  apply UpperHalfPlane.ext
  exact coe_asHalfPlane z.im_pos

private lemma i_mem : Complex.I ∈ halfPlane := UpperHalfPlane.I.im_pos

def toUnitDisc (z : ℍ) : ↥unitDisc := ⟨cayley Complex.I z, cayley_mapsTo i_mem z.im_pos⟩

@[simp] lemma from_to (z : ℍ) : fromUnitDisc (toUnitDisc z) = z := by
  apply UpperHalfPlane.ext
  exact (coe_asHalfPlane (uncayley_mapsTo i_mem (toUnitDisc z).property)).trans
    (uncayley_cayley i_mem z.im_pos)

@[simp] lemma to_from (z : ↥unitDisc) : toUnitDisc (fromUnitDisc z) = z := by
  apply Subtype.ext
  change cayley Complex.I (asHalfPlane (uncayley Complex.I z)) = z
  rw [coe_asHalfPlane (uncayley_mapsTo i_mem z.property), cayley_uncayley i_mem z.property]

private lemma schwarzPickH {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g halfPlane)
    (hmap : MapsTo g halfPlane halfPlane) (a b : ℍ) :
    dist (asHalfPlane (g a)) (asHalfPlane (g b)) ≤ dist a b := by
  let v : ℂ → ℂ := cayley (g a) ∘ g ∘ uncayley a
  have hm₁ := uncayley_mapsTo (w := (a : ℂ)) a.im_pos
  have hm₂ := cayley_mapsTo (w := g a) (hmap a.im_pos)
  have hv : DifferentiableOn ℂ v unitDisc :=
    (cayley_differentiableOn (hmap a.im_pos)).comp
      (hg.comp (uncayley_differentiableOn a.im_pos) hm₁) (hmap.comp hm₁)
  have hmapv : MapsTo v unitDisc unitDisc := hm₂.comp (hmap.comp hm₁)
  have hzero : v 0 = 0 := by
    simpa only [v, Function.comp_apply, uncayley_zero] using cayley_self (hmap a.im_pos)
  have hb : ‖cayley (a : ℂ) b‖ < 1 :=
    mem_ball_zero_iff.mp (cayley_mapsTo a.im_pos b.im_pos)
  have hnorm := Complex.norm_le_norm_of_mapsTo_ball hv
    (fun z hz => ball_subset_closedBall (hmapv hz)) hzero hb
  apply (dist_le_iff_norm_cayley_le _ _ _ _).2
  simpa only [v, Function.comp_apply, uncayley_cayley a.im_pos b.im_pos,
    coe_asHalfPlane (hmap a.im_pos), coe_asHalfPlane (hmap b.im_pos)] using hnorm

lemma halfPlaneProduct_domain : IsOpen halfPlaneProduct ∧ IsConnected halfPlaneProduct := by
  have hopen : IsOpen halfPlane := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hc : Convex ℝ halfPlane := convex_halfSpace_im_gt 0
  exact ⟨hopen.prod hopen, ⟨⟨(Complex.I, Complex.I), ⟨i_mem, i_mem⟩⟩,
    (hc.prod hc).isPreconnected⟩⟩

def embedProduct (q : ℍ × ℍ) : Point := (q.1, q.2)

private def asProduct (x : Point) : ℍ × ℍ := (asHalfPlane x.1, asHalfPlane x.2)

@[simp] private lemma asProduct_embed (q : ℍ × ℍ) : asProduct (embedProduct q) = q := by
  simp [asProduct, embedProduct]

private lemma embed_asProduct {x : Point} (hx : x ∈ halfPlaneProduct) :
    embedProduct (asProduct x) = x := by
  exact Prod.ext (coe_asHalfPlane hx.1) (coe_asHalfPlane hx.2)

private lemma disc_contraction {f : ℂ → Point} (hf : IsDisc halfPlaneProduct f)
    (a b : ↥unitDisc) : dist (asProduct (f a)) (asProduct (f b)) ≤ poincare a b := by
  have hi := cayley_mapsTo i_mem
  have hd := cayley_differentiableOn i_mem
  have hp := hf.1.comp hd hi
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · have h1 := schwarzPickH (differentiable_fst.comp_differentiableOn hp)
      (fun z hz => (hf.2 (hi hz)).1) (fromUnitDisc a) (fromUnitDisc b)
    change dist (asHalfPlane (f (toUnitDisc (fromUnitDisc a))).1)
      (asHalfPlane (f (toUnitDisc (fromUnitDisc b))).1) ≤ poincare a b at h1
    simpa only [to_from, asProduct] using h1
  · have h2 := schwarzPickH (differentiable_snd.comp_differentiableOn hp)
      (fun z hz => (hf.2 (hi hz)).2) (fromUnitDisc a) (fromUnitDisc b)
    change dist (asHalfPlane (f (toUnitDisc (fromUnitDisc a))).2)
      (asHalfPlane (f (toUnitDisc (fromUnitDisc b))).2) ≤ poincare a b at h2
    simpa only [to_from, asProduct] using h2

private lemma chain_lower {x y : Point} {l : ℝ}
    (h : DiscChain halfPlaneProduct x y l) : dist (asProduct x) (asProduct y) ≤ l := by
  induction h with
  | nil x => simp
  | cons f hf a b tail ih =>
    exact (dist_triangle _ (asProduct (f b)) _).trans
      (add_le_add (disc_contraction hf a b) ih)

private lemma scaled_disc {r : ℂ} (hr : ‖r‖ ≤ 1) :
    MapsTo (r * ·) unitDisc unitDisc := by
  intro z hz
  apply mem_ball_zero_iff.mpr
  change ‖r * z‖ < 1
  rw [norm_mul]
  calc
    ‖r‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg z)
    _ < 1 := by simpa using (mem_ball_zero_iff.mp hz : ‖z‖ < 1)

private lemma scaled_differentiable (w r : ℂ) (hw : w ∈ halfPlane) (hr : ‖r‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => uncayley w (r * z)) unitDisc :=
  (uncayley_differentiableOn hw).comp (by fun_prop) (scaled_disc hr)

private lemma chain_upper_aux (x y : ℍ × ℍ) (a b : ℍ) (h : dist a b = dist x y) :
    DiscChain halfPlaneProduct (embedProduct x) (embedProduct y) (dist x y) := by
  let c := cayley (a : ℂ) b
  by_cases hc : c = 0
  · have hab : dist a b ≤ dist a a := (dist_le_iff_norm_cayley_le _ _ _ _).2 (by
      simp [← show c = cayley (a : ℂ) b from rfl, hc, cayley_self a.im_pos])
    rw [dist_self] at hab
    have he : x = y := dist_eq_zero.mp (by simpa [h] using le_antisymm hab dist_nonneg)
    subst y
    simpa using DiscChain.nil (D := halfPlaneProduct) (embedProduct x)
  have h₁ : ‖cayley (x.1 : ℂ) y.1‖ ≤ ‖c‖ :=
    (dist_le_iff_norm_cayley_le _ _ _ _).1 (by rw [h, Prod.dist_eq]; exact le_max_left ..)
  have h₂ : ‖cayley (x.2 : ℂ) y.2‖ ≤ ‖c‖ :=
    (dist_le_iff_norm_cayley_le _ _ _ _).1 (by rw [h, Prod.dist_eq]; exact le_max_right ..)
  let r₁ := cayley (x.1 : ℂ) y.1 / c
  let r₂ := cayley (x.2 : ℂ) y.2 / c
  have hr₁ : ‖r₁‖ ≤ 1 := by
    change ‖cayley (x.1 : ℂ) y.1 / c‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]
    exact h₁
  have hr₂ : ‖r₂‖ ≤ 1 := by
    change ‖cayley (x.2 : ℂ) y.2 / c‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]
    exact h₂
  let f : ℂ → Point := fun z => (uncayley x.1 (r₁ * z), uncayley x.2 (r₂ * z))
  have hf : IsDisc halfPlaneProduct f := by
    refine ⟨(scaled_differentiable _ _ x.1.im_pos hr₁).prodMk
      (scaled_differentiable _ _ x.2.im_pos hr₂), ?_⟩
    exact fun z hz => ⟨uncayley_mapsTo x.1.im_pos (scaled_disc hr₁ hz),
      uncayley_mapsTo x.2.im_pos (scaled_disc hr₂ hz)⟩
  let z₀ : ↥unitDisc := ⟨0, mem_ball_zero_iff.mpr (by norm_num)⟩
  let z₁ : ↥unitDisc := ⟨c, cayley_mapsTo a.im_pos b.im_pos⟩
  have hzero : fromUnitDisc z₀ = UpperHalfPlane.I := by
    change asHalfPlane (uncayley Complex.I 0) = UpperHalfPlane.I
    rw [uncayley_zero]
    exact asHalfPlane_coe UpperHalfPlane.I
  have hcost : poincare z₀ z₁ = dist x y := by
    rw [poincare, hzero, ← h]
    apply le_antisymm
    · exact (dist_le_iff_norm_cayley_le _ _ _ _).2 (by
        change ‖(toUnitDisc (fromUnitDisc z₁) : ℂ)‖ ≤ ‖c‖
        rw [to_from])
    · exact (dist_le_iff_norm_cayley_le _ _ _ _).2 (by
        change ‖c‖ ≤ ‖(toUnitDisc (fromUnitDisc z₁) : ℂ)‖
        rw [to_from])
  have hf₀ : f z₀ = embedProduct x := by simp [f, z₀, embedProduct, uncayley_zero]
  have hf₁ : f z₁ = embedProduct y := by
    simp [f, z₁, r₁, r₂, div_mul_cancel₀ _ hc, embedProduct,
      uncayley_cayley x.1.im_pos y.1.im_pos, uncayley_cayley x.2.im_pos y.2.im_pos]
  simpa only [hf₀, hf₁, hcost, add_zero] using (DiscChain.cons f hf z₀ z₁ (DiscChain.nil (f z₁)))

private lemma chain_upper (x y : ℍ × ℍ) :
    DiscChain halfPlaneProduct (embedProduct x) (embedProduct y) (dist x y) := by
  by_cases h : dist x.1 y.1 ≤ dist x.2 y.2
  · exact chain_upper_aux x y x.2 y.2 (by rw [Prod.dist_eq, max_eq_right h])
  · exact chain_upper_aux x y x.1 y.1 (by rw [Prod.dist_eq, max_eq_left (le_of_not_ge h)])

lemma kobayashi_halfPlaneProduct (x y : ℍ × ℍ) :
    kobayashi halfPlaneProduct (embedProduct x) (embedProduct y) = dist x y := by
  have hu := chain_upper x y
  have hl : ∀ l ∈ {l | DiscChain halfPlaneProduct (embedProduct x) (embedProduct y) l},
      dist x y ≤ l := by
    intro l hh
    simpa only [asProduct_embed] using chain_lower hh
  exact le_antisymm (csInf_le ⟨dist x y, hl⟩ hu) (le_csInf ⟨_, hu⟩ hl)

def conjugateSecond (z : Point) : Point := (z.1, -conj z.2)

private def reflect (z : ℍ) : ℍ := ⟨-conj (z : ℂ), by simpa using z.im_pos⟩

private lemma reflect_dist (z w : ℍ) : dist (reflect z) (reflect w) = dist z w := by
  simp [UpperHalfPlane.dist_eq, reflect, Complex.dist_conj_conj]

private lemma conjugateSecond_mem {z : Point} (hz : z ∈ halfPlaneProduct) :
    conjugateSecond z ∈ halfPlaneProduct := by
  exact ⟨hz.1, by simpa [halfPlane, conjugateSecond] using hz.2⟩

private lemma conjugateSecond_involutive : Function.Involutive conjugateSecond := by
  intro z
  simp [conjugateSecond]

private lemma conjugateSecond_bijective : BijOn conjugateSecond halfPlaneProduct halfPlaneProduct :=
  ⟨fun _ hz => conjugateSecond_mem hz,
    conjugateSecond_involutive.injective.injOn,
    fun z hz => ⟨conjugateSecond z, conjugateSecond_mem hz, conjugateSecond_involutive z⟩⟩

private lemma conjugateSecond_isometry {x y : Point}
    (hx : x ∈ halfPlaneProduct) (hy : y ∈ halfPlaneProduct) :
    kobayashi halfPlaneProduct (conjugateSecond x) (conjugateSecond y) =
      kobayashi halfPlaneProduct x y := by
  obtain ⟨a, rfl⟩ : ∃ a, embedProduct a = x := ⟨asProduct x, embed_asProduct hx⟩
  obtain ⟨b, rfl⟩ : ∃ b, embedProduct b = y := ⟨asProduct y, embed_asProduct hy⟩
  change kobayashi _ (embedProduct (a.1, reflect a.2)) (embedProduct (b.1, reflect b.2)) = _
  rw [kobayashi_halfPlaneProduct, kobayashi_halfPlaneProduct, Prod.dist_eq, Prod.dist_eq,
    reflect_dist]

private lemma conjugateSecond_length :
    PreservesKobayashiLength halfPlaneProduct halfPlaneProduct conjugateSecond := by
  intro a b g hg
  simp only [kobayashiLength, Function.comp_apply, conjugateSecond_isometry (hg _) (hg _)]

private def diagonalDisc (z : ℂ) : Point := (uncayley Complex.I z, uncayley Complex.I z)

private lemma diagonal_bridge (z : ↥unitDisc) :
    diagonalDisc z = embedProduct (fromUnitDisc z, fromUnitDisc z) := by
  have h := coe_asHalfPlane (uncayley_mapsTo i_mem z.property)
  exact Prod.ext h.symm h.symm

private lemma diagonal_geodesic : IsComplexGeodesic halfPlaneProduct diagonalDisc := by
  refine ⟨⟨(uncayley_differentiableOn i_mem).prodMk (uncayley_differentiableOn i_mem),
    fun z hz => ⟨uncayley_mapsTo i_mem hz, uncayley_mapsTo i_mem hz⟩⟩, ?_⟩
  intro a b
  rw [diagonal_bridge, diagonal_bridge, kobayashi_halfPlaneProduct, Prod.dist_eq, max_self, poincare]

private def verticalDiagonal (a t : ℝ) : Point :=
  embedProduct (verticalPoint a t, verticalPoint a t)

private lemma vertical_real_geodesic (a : ℝ) : IsRealGeodesic halfPlaneProduct (verticalDiagonal a) := by
  refine ⟨fun t => ⟨(verticalPoint a t).im_pos, (verticalPoint a t).im_pos⟩, ?_⟩
  intro s t
  rw [verticalDiagonal, verticalDiagonal, kobayashi_halfPlaneProduct, Prod.dist_eq, max_self]
  exact (isometry_verticalPoint a).dist_eq s t

private lemma vertical_runs (a : ℝ) : RunsIn (verticalDiagonal a) diagonalDisc := by
  intro t
  refine ⟨toUnitDisc (verticalPoint a t), (toUnitDisc _).property, ?_⟩
  simp only [diagonal_bridge, from_to, verticalDiagonal]

private lemma fixes_vertical_zero (t : ℝ) :
    conjugateSecond (verticalDiagonal 0 t) = verticalDiagonal 0 t := by
  refine Prod.ext rfl (Complex.ext
    (by simp [conjugateSecond, verticalDiagonal, embedProduct, verticalPoint])
    (by simp [conjugateSecond, verticalDiagonal, embedProduct, verticalPoint])
    )

private lemma no_common_image : ¬ ∃ f, IsComplexGeodesic halfPlaneProduct f ∧
    RunsIn (conjugateSecond ∘ verticalDiagonal 0) f ∧
    RunsIn (conjugateSecond ∘ verticalDiagonal 1) f := by
  rintro ⟨f, hf, hzero, hone⟩
  let g : ℂ → Point := f ∘ cayley Complex.I
  have gdiff : DifferentiableOn ℂ g halfPlane :=
    hf.1.1.comp (cayley_differentiableOn i_mem) (cayley_mapsTo i_mem)
  have gmap : MapsTo g halfPlane halfPlaneProduct := hf.1.2.comp (cayley_mapsTo i_mem)
  let G : ℍ → ℍ × ℍ := asProduct ∘ g ∘ (↑)
  have hbridge (x : ℍ) : embedProduct (G x) = f (toUnitDisc x) :=
    embed_asProduct (gmap x.im_pos)
  have hG : Isometry G := Isometry.of_dist_eq fun x y => by
    rw [← kobayashi_halfPlaneProduct (G x) (G y), hbridge, hbridge, hf.2]
    simp [poincare]
  have hline (t : ℝ) : ∃ z, G z = (verticalPoint 0 t, verticalPoint 0 t) := by
    obtain ⟨w, hw, he⟩ := hzero t
    let d : ↥unitDisc := ⟨w, hw⟩
    refine ⟨fromUnitDisc d, ?_⟩
    have h' := hbridge (fromUnitDisc d)
    rw [to_from] at h'
    change embedProduct (G (fromUnitDisc d)) = f w at h'
    rw [← he, Function.comp_apply, fixes_vertical_zero, verticalDiagonal] at h'
    simpa only [asProduct_embed] using congrArg asProduct h'
  have hdiag := eq_coords_of_contains_vertical g gdiff G
    (fun z => (hbridge z).symm) hG hline
  obtain ⟨w, hw, he⟩ := hone 0
  let d : ↥unitDisc := ⟨w, hw⟩
  have hd := hdiag (fromUnitDisc d)
  change (f (toUnitDisc (fromUnitDisc d))).1 =
    (f (toUnitDisc (fromUnitDisc d))).2 at hd
  rw [to_from] at hd
  change (f w).1 = (f w).2 at hd
  rw [← he] at hd
  have hre := congrArg Complex.re hd
  norm_num [Function.comp_apply, conjugateSecond, verticalDiagonal, embedProduct, verticalPoint]
    at hre

/-- A bijective Kobayashi length isometry of the open product of two half-planes
can send two real geodesics in a common complex geodesic to geodesics
with no common complex geodesic. -/
theorem kobayashi_counterexample : OMA.S_mo_461119.Claim := by
  refine ⟨halfPlaneProduct_domain.1, halfPlaneProduct_domain.2,
    conjugateSecond, verticalDiagonal 0, verticalDiagonal 1, diagonalDisc,
    conjugateSecond_bijective, conjugateSecond_length, vertical_real_geodesic 0,
    vertical_real_geodesic 1, ?_, diagonal_geodesic, vertical_runs 0, vertical_runs 1,
    no_common_image⟩
  intro h
  have hre := congrArg (fun g : ℝ → Point => (g 0).1.re) h
  norm_num [verticalDiagonal, embedProduct, verticalPoint] at hre

end

end MO461119

theorem OMA.solution : type_of% @OMA.S_mo_461119.main :=
  MO461119.kobayashi_counterexample
