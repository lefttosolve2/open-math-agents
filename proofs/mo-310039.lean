import OMAStatements.S_mo_310039

/-
Crux: In dimension three there is a smooth equivariant modification obtained
by blowing up the invariant projective line in the first exceptional plane.
More precisely, for every universe u there exist a connected analytic complex
three-manifold X of universe u, a proper modification f : X → Affine 3
admitting a continuous holomorphic lift of Torus 3, and a continuous map
P : X → (Fin 3 → Fin 3 → ℂ) such that for every x with f x ≠ 0, P x is
the Hermitian projector onto ℂ ∙ f x, and for every b : ℂ there exist distinct
x₀ x₁ : X over 0 with P x₀ = P x₁ the projector onto ℂ ∙ (1,b,0).
-/

open OMA.S_mo_310039
open Set Filter Topology
open scoped Manifold ContDiff Matrix

namespace OMA.Mo310039

noncomputable section

private abbrev Coord := Affine 3
private abbrev ProjMat := Fin 3 → Fin 3 → ℂ

private def normTotal (a : Coord) : ℝ := ∑ i, Complex.normSq (a i)

private theorem normTotal_pos {a : Coord} (ha : a ≠ 0) : 0 < normTotal a := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  exact (Complex.normSq_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (a j)) (Finset.mem_univ i))

private theorem normTotal_smul (c : ℂ) (a : Coord) :
    normTotal (c • a) = Complex.normSq c * normTotal a := by
  simp [normTotal, Complex.normSq_mul, Finset.mul_sum]

private def proj (a : Coord) : ProjMat :=
  fun i j => (a i * star (a j)) / (normTotal a : ℂ)

private theorem continuous_proj : ContinuousOn proj ({0}ᶜ : Set Coord) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply ContinuousOn.div
  · exact (continuous_apply i).continuousOn.mul
      (continuous_star.continuousOn.comp (continuous_apply j).continuousOn (mapsTo_univ _ _))
  · have h : Continuous normTotal := by
      unfold normTotal
      fun_prop
    exact Complex.continuous_ofReal.comp_continuousOn h.continuousOn
  · intro a ha
    exact_mod_cast (normTotal_pos (show a ≠ 0 from ha)).ne'

private theorem proj_smul {c : ℂ} (hc : c ≠ 0) (a : Coord) : proj (c • a) = proj a := by
  ext i j
  simp only [proj, Pi.smul_apply, smul_eq_mul, normTotal_smul, Complex.ofReal_mul, star_mul]
  rw [show (Complex.normSq c : ℂ) = c * star c from (Complex.mul_conj c).symm]
  rw [show c * a i * (star (a j) * star c) = (c * star c) * (a i * star (a j)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hc (star_ne_zero.mpr hc))

private theorem proj_diag {a : Coord} (ha : a ≠ 0) (i : Fin 3) :
    proj a i i ≠ 0 ↔ a i ≠ 0 := by
  have hd : (normTotal a : ℂ) ≠ 0 := by exact_mod_cast (normTotal_pos ha).ne'
  simp [proj, div_eq_zero_iff, hd, mul_eq_zero]

private def ratio (P : ProjMat) (j i : Fin 3) : ℂ := P j i / P i i

private theorem ratio_proj (a : Coord) {i : Fin 3} (hi : a i ≠ 0) (j : Fin 3) :
    ratio (proj a) j i = a j / a i := by
  have ha : a ≠ 0 := fun h => hi (congrFun h i)
  have hd : (normTotal a : ℂ) ≠ 0 := by exact_mod_cast (normTotal_pos ha).ne'
  have hs : star (a i) ≠ 0 := star_ne_zero.mpr hi
  unfold ratio proj
  field_simp

private def parallel (a b : Coord) : Prop :=
  ∀ i j, a i * b j = a j * b i

private theorem parallel_smul (a b : Coord) {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    parallel (r • a) (s • b) ↔ parallel a b := by
  unfold parallel
  simp only [Pi.smul_apply, smul_eq_mul]
  have reorder (x y : ℂ) : r * x * (s * y) = (r * s) * (x * y) := by ring
  simp only [reorder, mul_right_inj' (mul_ne_zero hr hs)]

private theorem eq_smul_of_parallel {a b : Coord} (h : parallel a b) {i : Fin 3}
    (hi : b i ≠ 0) : a = (a i / b i) • b := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  exact (eq_div_iff hi).2 (h j i)

private def squareMap (z : Coord) : Coord := ![z 0 ^ 2, z 1 ^ 2, z 2]

private theorem squareMap_ne_zero {z : Coord} (hz : z ≠ 0) : squareMap z ≠ 0 := by
  intro h
  apply hz
  ext i
  fin_cases i
  · have h0 : z 0 ^ 2 = 0 := congrFun h 0
    simpa using h0
  · have h1 : z 1 ^ 2 = 0 := congrFun h 1
    simpa using h1
  · exact congrFun h 2

private def weighted (z a : Coord) : Coord :=
  ![z 0 * a 0, z 1 * a 1, a 2]

private def admissible (z a d : Coord) : Prop :=
  parallel z a ∧ parallel (weighted z a) d ∧ a 0 ^ 2 * d 1 = a 1 ^ 2 * d 0

private theorem admissible_smul (z a d : Coord) {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    admissible z (r • a) (s • d) ↔ admissible z a d := by
  have hw : weighted z (r • a) = r • weighted z a := by
    ext i
    fin_cases i <;> simp [weighted, mul_left_comm]
  have hp : parallel z (r • a) ↔ parallel z a := by
    simpa using parallel_smul z a one_ne_zero hr
  unfold admissible
  rw [hw, hp, parallel_smul _ _ hr hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  have reorder (x y : ℂ) : (r * x) ^ 2 * (s * y) = (r ^ 2 * s) * (x ^ 2 * y) := by ring
  simp only [reorder, mul_right_inj' (mul_ne_zero (pow_ne_zero _ hr) hs)]

private abbrev Sphere := ↥(Metric.sphere (0 : Coord) 1)

private instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem sphere_ne_zero (a : Sphere) : (a : Coord) ≠ 0 := by
  have ha := a.property
  rw [Metric.mem_sphere, dist_zero_right] at ha
  exact norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)

private def unitRep (a : Coord) (ha : a ≠ 0) : Sphere :=
  ⟨(↑‖a‖ : ℂ)⁻¹ • a, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]⟩

private abbrev Ambient := Coord × (ProjMat × ProjMat)

private def pack (z a d : Coord) : Ambient := (z, proj a, proj d)

private def repMap (p : Coord × (Sphere × Sphere)) : Ambient :=
  pack p.1 p.2.1 p.2.2

private def repSet : Set (Coord × (Sphere × Sphere)) :=
  {p | admissible p.1 p.2.1 p.2.2}

private def modelSet : Set Ambient := repMap '' repSet

universe u

private structure Model : Type u where
  val : Ambient
  property : val ∈ modelSet

private theorem Model.ext {x y : Model.{u}} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private instance : TopologicalSpace Model.{u} := TopologicalSpace.induced Model.val inferInstance

private theorem embedding_val : IsEmbedding (Model.val : Model.{u} → Ambient) :=
  IsEmbedding.induced (fun _ _ h => Model.ext h)

private theorem continuous_val : Continuous (Model.val : Model.{u} → Ambient) :=
  embedding_val.continuous

private instance : T2Space Model.{u} := embedding_val.t2Space

private instance : SecondCountableTopology Model.{u} := embedding_val.secondCountableTopology

private theorem mem_modelSet (p : Ambient) :
    p ∈ modelSet ↔ ∃ z a d : Coord, a ≠ 0 ∧ d ≠ 0 ∧ admissible z a d ∧ pack z a d = p := by
  constructor
  · rintro ⟨⟨z,a,d⟩, h, rfl⟩
    exact ⟨z,a,d,sphere_ne_zero _,sphere_ne_zero _,h,rfl⟩
  · rintro ⟨z,a,d,ha,hd,h,rfl⟩
    have hra : (↑‖a‖ : ℂ)⁻¹ ≠ 0 := by simp [ha]
    have hrd : (↑‖d‖ : ℂ)⁻¹ ≠ 0 := by simp [hd]
    refine ⟨(z,unitRep a ha,unitRep d hd), (admissible_smul z a d hra hrd).2 h, ?_⟩
    simp [repMap, pack, unitRep, proj_smul hra, proj_smul hrd]

private theorem isClosed_repSet : IsClosed repSet := by
  let D := Coord × (Sphere × Sphere)
  have hz : Continuous (Prod.fst : D → Coord) := continuous_fst
  have ha : Continuous (fun x : D => (x.2.1 : Coord)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hd : Continuous (fun x : D => (x.2.2 : Coord)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hz' (i : Fin 3) : Continuous (fun x : D => x.1 i) := (continuous_apply i).comp hz
  have ha' (i : Fin 3) : Continuous (fun x : D => (x.2.1 : Coord) i) :=
    (continuous_apply i).comp ha
  have hd' (i : Fin 3) : Continuous (fun x : D => (x.2.2 : Coord) i) :=
    (continuous_apply i).comp hd
  have hw (i : Fin 3) : Continuous (fun x : D => weighted x.1 x.2.1 i) := by
    fin_cases i
    exact (hz' 0).mul (ha' 0)
    exact (hz' 1).mul (ha' 1)
    exact ha' 2
  unfold repSet admissible parallel
  simp only [setOf_and, setOf_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((hz' i).mul (ha' j)) ((hz' j).mul (ha' i))).inter
    ((isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((hw i).mul (hd' j)) ((hw j).mul (hd' i))).inter
      (isClosed_eq (((ha' 0).pow 2).mul (hd' 1)) (((ha' 1).pow 2).mul (hd' 0))))

private theorem proper_repMap : IsProperMap repMap := by
  have hP : Continuous (fun a : Sphere => proj a) :=
    continuous_proj.comp_continuous continuous_subtype_val (fun a h => sphere_ne_zero a (mem_singleton_iff.1 h))
  exact isProperMap_id.prodMap (hP.prodMap hP).isProperMap

private theorem isClosed_modelSet : IsClosed modelSet :=
  proper_repMap.isClosedMap _ isClosed_repSet

private def base (x : Model.{u}) : Coord := x.val.1

private theorem proper_base : IsProperMap (base : Model.{u} → Coord) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_fst.comp continuous_val, ?_⟩
  intro K hK
  have hC : IsCompact (repSet ∩ ((Prod.fst : Coord × (Sphere × Sphere) → Coord) ⁻¹' K)) :=
    (isProperMap_fst_of_compactSpace.isCompact_preimage hK).inter_left isClosed_repSet
  let D := ↥(repSet ∩ ((Prod.fst : Coord × (Sphere × Sphere) → Coord) ⁻¹' K))
  let φ (x : D) : Model.{u} := ⟨repMap x.val, mem_image_of_mem _ x.property.1⟩
  have he : base ⁻¹' K = φ '' univ := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,he⟩ := x.property
      refine ⟨⟨p,hp,?_⟩,mem_univ _,Model.ext he⟩
      change p.1 ∈ K
      rw [show p.1 = base x from congrArg Prod.fst he]
      exact hx
    · rintro ⟨x,-,rfl⟩
      exact x.property.2
  rw [he]
  have : CompactSpace D := isCompact_iff_compactSpace.mp hC
  exact isCompact_univ.image (continuous_induced_rng.mpr
    (proper_repMap.continuous.comp continuous_subtype_val))

private inductive Patch
  | last
  | radial (swap : Bool)
  | normal (swap : Bool)

private def pivot (b : Bool) : Fin 3 := if b then 1 else 0

private def frame (b : Bool) (r s t : ℂ) : Coord :=
  if b then ![s,r,t] else ![r,s,t]

private theorem frame_self (b : Bool) (a : Coord) :
    frame b (a (pivot b)) (a (pivot (!b))) (a 2) = a := by
  cases b <;> ext i <;> fin_cases i <;> rfl

private def aPivot : Patch → Fin 3
  | .last => 2
  | .radial b | .normal b => pivot b

private def dPivot : Patch → Fin 3
  | .radial b => pivot b
  | _ => 2

private def firstParam : Patch → Coord → Coord
  | .last, w => ![w 1,w 2,1]
  | .radial b, w => frame b 1 (w 1) (w 0 * w 2)
  | .normal b, w => frame b 1 (w 1) (w 0)

private def secondParam : Patch → Coord → Coord
  | .last, w => ![w 0 * w 1 ^ 2,w 0 * w 2 ^ 2,1]
  | .radial b, w => frame b 1 (w 1 ^ 2) (w 2)
  | .normal b, w => frame b (w 2) (w 2 * w 1 ^ 2) 1

private def radialParam : Patch → Coord → ℂ
  | .normal _, w => w 0 * w 2
  | _, w => w 0

private def baseParam (k : Patch) (w : Coord) : Coord :=
  radialParam k w • firstParam k w

private theorem firstParam_pivot (k : Patch) (w : Coord) :
    firstParam k w (aPivot k) = 1 := by
  cases k with
  | last => rfl
  | radial b | normal b => cases b <;> rfl

private theorem secondParam_pivot (k : Patch) (w : Coord) :
    secondParam k w (dPivot k) = 1 := by
  cases k with
  | last => rfl
  | radial b | normal b => cases b <;> rfl

private theorem firstParam_ne (k : Patch) (w : Coord) : firstParam k w ≠ 0 := by
  intro h
  have h' := congrFun h (aPivot k)
  rw [firstParam_pivot] at h'
  exact one_ne_zero h'

private theorem secondParam_ne (k : Patch) (w : Coord) : secondParam k w ≠ 0 := by
  intro h
  have h' := congrFun h (dPivot k)
  rw [secondParam_pivot] at h'
  exact one_ne_zero h'

private theorem parallel_multiples (r : ℂ) (a : Coord) : parallel (r • a) a := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem admissible_param (k : Patch) (w : Coord) :
    admissible (baseParam k w) (firstParam k w) (secondParam k w) := by
  refine ⟨parallel_multiples _ _, ?_, ?_⟩
  · have hw : weighted (baseParam k w) (firstParam k w) =
        (match k with | .last => 1 | _ => w 0) • secondParam k w := by
      cases k with
      | last =>
        ext i
        fin_cases i <;> simp [weighted, baseParam, radialParam, firstParam, secondParam] <;> ring
      | radial b | normal b =>
        cases b <;> ext i <;> fin_cases i <;>
          simp [weighted, baseParam, radialParam, firstParam, secondParam, frame] <;> ring
    rw [hw]
    exact parallel_multiples _ _
  · cases k with
    | last => simp [firstParam, secondParam]; ring
    | radial b | normal b => cases b <;> simp [firstParam, secondParam, frame] <;> ring

private def injectPatch (k : Patch) (w : Coord) : Model.{u} :=
  ⟨pack (baseParam k w) (firstParam k w) (secondParam k w),
    (mem_modelSet _).2 ⟨_,_,_,firstParam_ne k w,secondParam_ne k w,admissible_param k w,rfl⟩⟩

private def patchSource (k : Patch) : Set Model.{u} :=
  {x | x.val.2.1 (aPivot k) (aPivot k) ≠ 0 ∧ x.val.2.2 (dPivot k) (dPivot k) ≠ 0}

private theorem injectPatch_mem (k : Patch) (w : Coord) :
    injectPatch k w ∈ patchSource k :=
  ⟨(proj_diag (firstParam_ne k w) _).2 (by rw [firstParam_pivot]; exact one_ne_zero),
    (proj_diag (secondParam_ne k w) _).2 (by rw [secondParam_pivot]; exact one_ne_zero)⟩

private def extract (k : Patch) (z a d : Coord) : Coord :=
  match k with
  | .last => ![z 2,a 0,a 1]
  | .radial b => ![z (pivot b),a (pivot (!b)),d 2]
  | .normal b => ![a 2,a (pivot (!b)),d (pivot b)]

private def scanPatch (k : Patch) (x : Model.{u}) : Coord :=
  extract k (base x) (fun j => ratio x.val.2.1 j (aPivot k))
    (fun j => ratio x.val.2.2 j (dPivot k))

private theorem extract_param (k : Patch) (w : Coord) :
    extract k (baseParam k w) (firstParam k w) (secondParam k w) = w := by
  cases k with
  | last => ext i; fin_cases i <;>
      simp [extract, baseParam, radialParam, firstParam, secondParam]
  | radial b | normal b =>
    cases b <;> ext i <;> fin_cases i <;>
      simp [extract, baseParam, radialParam, firstParam, secondParam, frame, pivot]

private theorem scan_inject (k : Patch) (w : Coord) : scanPatch k (injectPatch k w) = w := by
  have ha (j : Fin 3) := ratio_proj (firstParam k w)
    (show firstParam k w (aPivot k) ≠ 0 by rw [firstParam_pivot]; exact one_ne_zero) j
  have hd (j : Fin 3) := ratio_proj (secondParam k w)
    (show secondParam k w (dPivot k) ≠ 0 by rw [secondParam_pivot]; exact one_ne_zero) j
  simp only [firstParam_pivot, div_one] at ha
  simp only [secondParam_pivot, div_one] at hd
  change extract k (baseParam k w) (fun j => ratio (proj (firstParam k w)) j (aPivot k))
    (fun j => ratio (proj (secondParam k w)) j (dPivot k)) = w
  rw [funext ha, funext hd]
  exact extract_param k w

private theorem reconstruct (k : Patch) (z a d : Coord) (h : admissible z a d)
    (ha : a (aPivot k) = 1) (hd : d (dPivot k) = 1) :
    let w := extract k z a d
    baseParam k w = z ∧ firstParam k w = a ∧ secondParam k w = d := by
  have hz := eq_smul_of_parallel h.1 (show a (aPivot k) ≠ 0 by rw [ha]; exact one_ne_zero)
  have hw := eq_smul_of_parallel h.2.1 (show d (dPivot k) ≠ 0 by rw [hd]; exact one_ne_zero)
  simp only [ha, hd, div_one] at hz hw
  cases k with
  | last =>
    change z = z 2 • a at hz
    have ha' : a 2 = 1 := ha
    have hd' : d 2 = 1 := hd
    have h2 : weighted z a 2 = 1 := ha'
    change weighted z a = weighted z a 2 • d at hw
    rw [h2, one_smul] at hw
    have hf : firstParam .last (extract .last z a d) = a := by
      ext i
      fin_cases i <;> simp [firstParam, extract, ha']
    refine ⟨?_,hf,?_⟩
    · rw [baseParam, hf]
      exact hz.symm
    · rw [← hw]
      ext i
      fin_cases i
      · have hz0 := congrFun hz 0
        simp [secondParam, extract, weighted, hz0, pow_two, mul_assoc]
      · have hz1 := congrFun hz 1
        simp [secondParam, extract, weighted, hz1, pow_two, mul_assoc]
      · exact ha'.symm
  | radial b =>
    change a (pivot b) = 1 at ha
    change d (pivot b) = 1 at hd
    have hw0 : weighted z a (pivot b) = z (pivot b) := by
      cases b
      · change z 0 * a 0 = z 0
        change a 0 = 1 at ha
        rw [ha, mul_one]
      · change z 1 * a 1 = z 1
        change a 1 = 1 at ha
        rw [ha, mul_one]
    change weighted z a = weighted z a (pivot b) • d at hw
    rw [hw0] at hw
    have h2 : a 2 = z (pivot b) * d 2 := congrFun hw 2
    have hs : d (pivot (!b)) = a (pivot (!b)) ^ 2 := by
      cases b
      · change a 0 = 1 at ha
        change d 0 = 1 at hd
        simpa [pivot, ha, hd] using h.2.2
      · change a 1 = 1 at ha
        change d 1 = 1 at hd
        simpa [pivot, ha, hd] using h.2.2.symm
    have hf : firstParam (.radial b) (extract (.radial b) z a d) = a := by
      change frame b 1 (a (pivot (!b))) (z (pivot b) * d 2) = a
      rw [← ha, ← h2, frame_self]
    refine ⟨?_,hf,?_⟩
    · rw [baseParam, hf]
      exact hz.symm
    · change frame b 1 (a (pivot (!b)) ^ 2) (d 2) = d
      rw [← hd, ← hs, frame_self]
  | normal b =>
    change a (pivot b) = 1 at ha
    have hw0 : weighted z a (pivot b) = z (pivot b) := by
      cases b
      · change z 0 * a 0 = z 0
        change a 0 = 1 at ha
        rw [ha, mul_one]
      · change z 1 * a 1 = z 1
        change a 1 = 1 at ha
        rw [ha, mul_one]
    have h2 : z (pivot b) = a 2 * d (pivot b) :=
      hw0.symm.trans (congrFun hw (pivot b))
    have hs : d (pivot (!b)) = d (pivot b) * a (pivot (!b)) ^ 2 := by
      cases b
      · change a 0 = 1 at ha
        simpa [pivot, ha, mul_comm] using h.2.2
      · change a 1 = 1 at ha
        simpa [pivot, ha, mul_comm] using h.2.2.symm
    have hf : firstParam (.normal b) (extract (.normal b) z a d) = a := by
      change frame b 1 (a (pivot (!b))) (a 2) = a
      rw [← ha, frame_self]
    refine ⟨?_,hf,?_⟩
    · rw [baseParam, hf]
      change (a 2 * d (pivot b)) • a = z
      rw [← h2]
      exact hz.symm
    · change d 2 = 1 at hd
      change frame b (d (pivot b)) (d (pivot b) * a (pivot (!b)) ^ 2) 1 = d
      rw [← hd, ← hs, frame_self]

private theorem inject_scan (k : Patch) (x : Model.{u}) (hx : x ∈ patchSource k) :
    injectPatch k (scanPatch k x) = x := by
  obtain ⟨z,a,d,ha,hd,h,hx'⟩ := (mem_modelSet _).1 x.property
  have hi : a (aPivot k) ≠ 0 := by
    apply (proj_diag ha _).1
    have hh := hx.1
    change x.val.2.1 (aPivot k) (aPivot k) ≠ 0 at hh
    rw [← hx'] at hh
    exact hh
  have hj : d (dPivot k) ≠ 0 := by
    apply (proj_diag hd _).1
    have hh := hx.2
    change x.val.2.2 (dPivot k) (dPivot k) ≠ 0 at hh
    rw [← hx'] at hh
    exact hh
  let a' : Coord := (a (aPivot k))⁻¹ • a
  let d' : Coord := (d (dPivot k))⁻¹ • d
  have hscan : scanPatch k x = extract k z a' d' := by
    unfold scanPatch base
    rw [← hx']
    congr 1
    · ext j
      simp [pack, ratio_proj a hi, a', div_eq_mul_inv, mul_comm]
    · ext j
      simp [pack, ratio_proj d hj, d', div_eq_mul_inv, mul_comm]
  have hA : a' (aPivot k) = 1 := inv_mul_cancel₀ hi
  have hD : d' (dPivot k) = 1 := inv_mul_cancel₀ hj
  obtain ⟨hz,haa,hdd⟩ := reconstruct k z a' d'
    ((admissible_smul z a d (inv_ne_zero hi) (inv_ne_zero hj)).2 h) hA hD
  apply Model.ext
  change pack _ _ _ = _
  rw [hscan, hz, haa, hdd, ← hx']
  simp [pack, a', d', proj_smul (inv_ne_zero hi), proj_smul (inv_ne_zero hj)]

private theorem patch_cover (x : Model.{u}) : ∃ k, x ∈ patchSource k := by
  obtain ⟨z,a,d,ha,hd,h,hx⟩ := (mem_modelSet _).1 x.property
  have choosePatch (k : Patch) (hi : a (aPivot k) ≠ 0) (hj : d (dPivot k) ≠ 0) :
      x ∈ patchSource k := by
    change x.val.2.1 (aPivot k) (aPivot k) ≠ 0 ∧ x.val.2.2 (dPivot k) (dPivot k) ≠ 0
    rw [← hx]
    exact ⟨(proj_diag ha _).2 hi,(proj_diag hd _).2 hj⟩
  by_cases h2 : a 2 ≠ 0
  · have hd2 : d 2 ≠ 0 := by
      intro h0
      apply hd
      ext i
      have he := h.2.1 2 i
      change a 2 * d i = weighted z a i * d 2 at he
      rw [h0,mul_zero,mul_eq_zero] at he
      exact he.resolve_left h2
    exact ⟨.last,choosePatch .last h2 hd2⟩
  · push_neg at h2
    have handle (b : Bool) (hb : a (pivot b) ≠ 0) : ∃ k, x ∈ patchSource k := by
      by_cases hd2 : d 2 ≠ 0
      · exact ⟨.normal b,choosePatch (.normal b) hb hd2⟩
      · by_cases hdb : d (pivot b) ≠ 0
        · exact ⟨.radial b,choosePatch (.radial b) hb hdb⟩
        · exfalso
          apply hd
          push_neg at hd2 hdb
          have hh : d (pivot (!b)) = 0 := by
            cases b
            · change a 0 ≠ 0 at hb
              change d 0 = 0 at hdb
              have he := h.2.2
              rw [hdb, mul_zero, mul_eq_zero] at he
              exact he.resolve_left (pow_ne_zero _ hb)
            · change a 1 ≠ 0 at hb
              change d 1 = 0 at hdb
              have he := h.2.2.symm
              rw [hdb, mul_zero, mul_eq_zero] at he
              exact he.resolve_left (pow_ne_zero _ hb)
          rw [← frame_self b d, hdb, hh, hd2]
          cases b <;> ext i <;> fin_cases i <;> rfl
    by_cases h0 : a 0 ≠ 0
    · exact handle false h0
    · apply handle true
      intro h1
      apply ha
      ext i
      fin_cases i
      · exact not_ne_iff.mp h0
      · exact h1
      · exact h2

private theorem diff_firstParam (k : Patch) : ContDiff ℂ ω (firstParam k) := by
  apply contDiff_pi.mpr
  intro i
  cases k with
  | last => fin_cases i <;> simp [firstParam] <;> fun_prop
  | radial b | normal b =>
    cases b <;> fin_cases i <;>
      simp [firstParam, frame] <;> fun_prop

private theorem diff_secondParam (k : Patch) : ContDiff ℂ ω (secondParam k) := by
  apply contDiff_pi.mpr
  intro i
  cases k with
  | last => fin_cases i <;> simp [secondParam] <;> fun_prop
  | radial b | normal b =>
    cases b <;> fin_cases i <;> simp [secondParam, frame] <;> fun_prop

private theorem diff_baseParam (k : Patch) : ContDiff ℂ ω (baseParam k) := by
  have hr : ContDiff ℂ ω (radialParam k) := by
    cases k <;> unfold radialParam <;> fun_prop
  exact hr.smul (diff_firstParam k)

private theorem diff_extract (k : Patch) {S : Set Coord} {z a d : Coord → Coord}
    (hz : ContDiffOn ℂ ω z S) (ha : ContDiffOn ℂ ω a S) (hd : ContDiffOn ℂ ω d S) :
    ContDiffOn ℂ ω (fun w => extract k (z w) (a w) (d w)) S := by
  have hz' := contDiffOn_pi.mp hz
  have ha' := contDiffOn_pi.mp ha
  have hd' := contDiffOn_pi.mp hd
  apply contDiffOn_pi.mpr
  intro i
  cases k <;> fin_cases i <;> first | exact hz' _ | exact ha' _ | exact hd' _

private theorem diff_scan (k : Patch) {S : Set Coord} {z a d : Coord → Coord}
    (hz : ContDiffOn ℂ ω z S) (ha : ContDiffOn ℂ ω a S) (hd : ContDiffOn ℂ ω d S)
    (hA : ∀ w ∈ S, a w (aPivot k) ≠ 0) (hD : ∀ w ∈ S, d w (dPivot k) ≠ 0) :
    ContDiffOn ℂ ω (fun w => extract k (z w) (fun j => a w j / a w (aPivot k))
      (fun j => d w j / d w (dPivot k))) S := by
  apply diff_extract k hz
  · exact contDiffOn_pi.2 fun j => ((contDiffOn_pi.1 ha) j).div
      ((contDiffOn_pi.1 ha) (aPivot k)) hA
  · exact contDiffOn_pi.2 fun j => ((contDiffOn_pi.1 hd) j).div
      ((contDiffOn_pi.1 hd) (dPivot k)) hD

private theorem scan_pack (k : Patch) (x : Model.{u}) {z a d : Coord}
    (hx : pack z a d = x.val) (ha : a (aPivot k) ≠ 0) (hd : d (dPivot k) ≠ 0) :
    scanPatch k x = extract k z (fun j => a j / a (aPivot k)) (fun j => d j / d (dPivot k)) := by
  simp only [scanPatch, base, ← hx, pack, ratio_proj _ ha, ratio_proj _ hd]

private theorem cont_injectPatch (k : Patch) : Continuous (injectPatch k) := by
  apply continuous_induced_rng.mpr
  have hA := continuous_proj.comp_continuous (diff_firstParam k).continuous
    (fun w h => firstParam_ne k w (mem_singleton_iff.1 h))
  have hD := continuous_proj.comp_continuous (diff_secondParam k).continuous
    (fun w h => secondParam_ne k w (mem_singleton_iff.1 h))
  exact (diff_baseParam k).continuous.prodMk (hA.prodMk hD)

private theorem cont_projA (j i : Fin 3) :
    Continuous (fun x : Model.{u} => x.val.2.1 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp
    (continuous_fst.comp (continuous_snd.comp continuous_val)))

private theorem cont_projD (j i : Fin 3) :
    Continuous (fun x : Model.{u} => x.val.2.2 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp
    (continuous_snd.comp (continuous_snd.comp continuous_val)))

private def patch (k : Patch) : OpenPartialHomeomorph Model.{u} Coord where
  toFun := scanPatch k
  invFun := injectPatch k
  source := patchSource k
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun w _ => injectPatch_mem k w
  left_inv' := inject_scan k
  right_inv' := fun w _ => scan_inject k w
  open_source := (isOpen_ne.preimage (cont_projA _ _)).inter (isOpen_ne.preimage (cont_projD _ _))
  open_target := isOpen_univ
  continuousOn_invFun := (cont_injectPatch k).continuousOn
  continuousOn_toFun := by
    have ha (j : Fin 3) : ContinuousOn (fun x : Model.{u} => ratio x.val.2.1 j (aPivot k))
        (patchSource k) :=
      (cont_projA _ _).continuousOn.div (cont_projA _ _).continuousOn (fun _ hx => hx.1)
    have hd (j : Fin 3) : ContinuousOn (fun x : Model.{u} => ratio x.val.2.2 j (dPivot k))
        (patchSource k) :=
      (cont_projD _ _).continuousOn.div (cont_projD _ _).continuousOn (fun _ hx => hx.2)
    have hz (j : Fin 3) : ContinuousOn (fun x : Model.{u} => base x j) (patchSource k) :=
      ((continuous_apply j).comp proper_base.continuous).continuousOn
    apply continuousOn_pi.mpr
    intro i
    cases k <;> fin_cases i <;> first | exact ha _ | exact hd _ | exact hz _

private instance : ChartedSpace Coord Model.{u} where
  atlas := range patch
  chartAt := fun x => patch (Classical.choose (patch_cover x))
  mem_chart_source := fun x => Classical.choose_spec (patch_cover x)
  chart_mem_atlas := fun _ => mem_range_self _

private theorem patch_mem (k : Patch) : patch k ∈ atlas Coord Model.{u} := mem_range_self k

private instance : IsManifold 𝓘(ℂ, Coord) ω Model.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.range_id, Set.inter_univ, Set.preimage_id_eq, id_eq]
  change ContDiffOn ℂ ω (fun w => scanPatch l (injectPatch k w))
    ((patch k : OpenPartialHomeomorph Model.{u} Coord).symm ≫ₕ patch l).source
  have hh (w : Coord) (hw : w ∈ ((patch k : OpenPartialHomeomorph Model.{u} Coord).symm ≫ₕ patch l).source) :
      firstParam k w (aPivot l) ≠ 0 ∧ secondParam k w (dPivot l) ≠ 0 := by
    have hs : (injectPatch k w : Model.{u}) ∈ patchSource l := hw.2
    exact ⟨(proj_diag (firstParam_ne k w) _).1 hs.1,
      (proj_diag (secondParam_ne k w) _).1 hs.2⟩
  refine (diff_scan l (diff_baseParam k).contDiffOn (diff_firstParam k).contDiffOn
    (diff_secondParam k).contDiffOn (fun w hw => (hh w hw).1)
    (fun w hw => (hh w hw).2)).congr ?_
  intro w hw
  exact scan_pack l _ rfl (hh w hw).1 (hh w hw).2

private def exceptionalImages {X Y : Type*} (q : X → Y) : Set Y :=
  {y | ∃ a b, q a = y ∧ q b = y ∧ a ≠ b}

private theorem step_exceptional {n : ℕ} {X Y : ComplexManifold n} {q : X → Y} {p : Y}
    (h : IsPointBlowup q p) : exceptionalImages q ⊆ {p} := by
  rintro y ⟨a,b,ha,hb,hab⟩
  by_contra hy
  apply hab
  exact h.2.1.2.1.2.1 (show q a ∉ ({p} : Set Y) by rwa [ha])
    (show q b ∉ ({p} : Set Y) by rwa [hb]) (ha.trans hb.symm)

private theorem exceptional_comp {X Y Z : Type*} (q : X → Y) (r : Y → Z) :
    exceptionalImages (r ∘ q) ⊆ exceptionalImages r ∪ r '' exceptionalImages q := by
  rintro z ⟨a,b,ha,hb,hab⟩
  by_cases he : q a = q b
  · exact Or.inr ⟨q a, ⟨a,b,rfl,he.symm,hab⟩, ha⟩
  · exact Or.inl ⟨q a,q b,ha,hb,he⟩

private theorem first_factor {X : ComplexManifold.{u} 3} {f : X → Coord}
    (h : IsIteratedPointBlowup X f) :
    BiholomorphicOn (n := 3) f univ univ ∨
    ∃ (B Y : ComplexManifold.{u} 3) (g : Y → Coord) (q : B → Y) (p : Y) (r : X → B),
      BiholomorphicOn (n := 3) g univ univ ∧ g p = 0 ∧ IsPointBlowup q p ∧
      Continuous r ∧ (exceptionalImages r).Finite ∧ f = g ∘ q ∘ r := by
  induction h with
  | base iso => exact Or.inl iso
  | @step X Y f prev q p hp act lift fix blow ih =>
    rcases ih with iso | ⟨B,Y₀,g,q₀,p₀,r,hg,hp₀,hq₀,hr,hfin,he⟩
    · refine Or.inr ⟨X,Y,f,q,p,id,iso,hp,blow,continuous_id,?_ ,rfl⟩
      exact finite_empty.subset (by rintro _ ⟨a,b,ha,hb,hab⟩; exact hab (ha.trans hb.symm))
    · subst f
      refine Or.inr ⟨B,Y₀,g,q₀,p₀,r ∘ q,hg,hp₀,hq₀,hr.comp blow.1.continuous,?_,rfl⟩
      exact (hfin.union (((finite_singleton p).subset (step_exceptional blow)).image r)).subset
        (exceptional_comp q r)

private theorem first_coordinates {Y : ComplexManifold 3} {g : Y → Coord} {p : Y}
    (hg : BiholomorphicOn (n := 3) g univ univ) (hp : g p = 0) :
    ∃ (F : Coord → Coord) (L : Coord →L[ℂ] Coord),
      (∀ y, F (g y) = chartAt Coord p y) ∧ HasFDerivAt F L 0 ∧ Function.Injective L := by
  rcases hg with ⟨hg,hbij,inv,hinv,hmap,hright⟩
  have hl (y : Y) : inv (g y) = y :=
    hbij.2.1 (mem_univ _) (mem_univ _) (hright (mem_univ _))
  let c := chartAt Coord p
  let F := c ∘ inv
  let G := g ∘ c.symm
  have hinv0 : inv 0 = p := hp ▸ hl p
  have hF0 : F 0 = c p := congrArg c hinv0
  have hpS : p ∈ c.source := mem_chart_source Coord p
  have hc : ContMDiffAt 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω c (inv 0) := by
    rw [hinv0]
    exact (contMDiffOn_chart (x := p)).contMDiffAt (c.open_source.mem_nhds hpS)
  have hc' : ContMDiffAt 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω c.symm (c p) :=
    (contMDiffOn_chart_symm (x := p)).contMDiffAt (c.open_target.mem_nhds (c.map_source hpS))
  have hF : ContDiffAt ℂ ω F 0 :=
    (hc.comp 0 ((contMDiffOn_univ.mp hinv) 0)).contDiffAt
  have hG : ContDiffAt ℂ ω G (F 0) := by
    rw [hF0]
    exact (((contMDiffOn_univ.mp hg) (c.symm (c p))).comp (c p) hc').contDiffAt
  have hnear : ∀ᶠ z in 𝓝 (0 : Coord), inv z ∈ c.source := by
    apply ((contMDiffOn_univ.mp hinv).continuous.continuousAt (x := 0)).eventually
    rw [hinv0]
    exact c.open_source.mem_nhds hpS
  have hcomp : G ∘ F =ᶠ[𝓝 (0 : Coord)] id := by
    filter_upwards [hnear] with z hz
    change g (c.symm (c (inv z))) = z
    rw [c.left_inv hz]
    exact hright (mem_univ z)
  have hDF := (hF.differentiableAt (by simp)).hasFDerivAt
  have hDG := (hG.differentiableAt (by simp)).hasFDerivAt
  have hi := (hDG.comp 0 hDF).congr_of_eventuallyEq hcomp.symm
  have he := hi.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : Coord))
  refine ⟨F,_, fun y => congrArg c (hl y),hDF,?_⟩
  intro a b hab
  have ha := DFunLike.congr_fun he a
  have hb := DFunLike.congr_fun he b
  exact ha.symm.trans ((congrArg _ hab).trans hb)

private theorem limit_direction {B Y : ComplexManifold 3} {q : B → Y} {p : Y}
    (hq : IsPointBlowup q p) :
    ∃ d : B → Coord,
      (∀ a b, q a = p → q b = p → proj (d a) = proj (d b) → a = b) ∧
      ∀ (γ : ℂ → B) (v : Coord), q (γ 0) = p → ContinuousAt γ 0 → v ≠ 0 →
        HasDerivAt (fun s => chartAt Coord p (q (γ s))) v 0 →
        proj (d (γ 0)) = proj v := by
  let c := chartAt Coord p
  obtain ⟨_,_,d,hdir,hchart⟩ := hq
  have hp : p ∈ c.source := mem_chart_source Coord p
  have hsrc {a : B} (ha : q a = p) : q a ∈ c.source := by rw [ha]; exact hp
  have hnon {a : B} (ha : q a = p) : d a ≠ 0 := (hdir a (hsrc ha)).1
  have find_i {a : Coord} (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  refine ⟨d, ?_, ?_⟩
  · intro a b ha hb hab
    obtain ⟨i,hi⟩ := find_i (hnon ha)
    have hj : d b i ≠ 0 := (proj_diag (hnon hb) i).1
      (hab ▸ (proj_diag (hnon ha) i).2 hi)
    apply (hchart i).2.2.1.2.1 ⟨hsrc ha,hi⟩ ⟨hsrc hb,hj⟩
    ext j
    by_cases hji : j = i
    · simp [hji, ha, hb]
    · simp only [if_neg hji]
      rw [← ratio_proj _ hi, ← ratio_proj _ hj, hab]
  · intro γ v hγq hγ hv hder
    obtain ⟨i,hi⟩ := find_i (hnon hγq)
    let U : Set B := {a | q a ∈ c.source ∧ d a i ≠ 0}
    let χ (a : B) : Coord := fun j =>
      if j = i then (c (q a) - c p) i else d a j / d a i
    let δ (s : ℂ) : Coord := fun j => if j = i then 1 else χ (γ s) j
    have hU : IsOpen U := (hchart i).1
    have hγU : γ 0 ∈ U := ⟨hsrc hγq,hi⟩
    have hevent : ∀ᶠ s in 𝓝[≠] (0 : ℂ), γ s ∈ U :=
      (hγ.eventually (hU.mem_nhds hγU)).filter_mono nhdsWithin_le_nhds
    have hχ : ContinuousAt (χ ∘ γ) 0 :=
      (((hchart i).2.1.continuousOn.continuousAt (hU.mem_nhds hγU))).comp hγ
    have hδ : ContinuousAt δ 0 := by
      apply continuousAt_pi.mpr
      intro j
      by_cases hj : j = i
      · simpa [δ,hj] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) 0)
      · simpa [δ,hj, Function.comp_def] using
          ((continuous_apply j).continuousAt.comp hχ)
    have hδeq (s : ℂ) (hs : γ s ∈ U) :
        δ s = (d (γ s) i)⁻¹ • d (γ s) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [δ, hs.2]
      · simp [δ, χ, hj, div_eq_mul_inv, mul_comm]
    let vfun (s : ℂ) : Coord := s⁻¹ • (c (q (γ s)) - c p)
    have hlim : Tendsto vfun (𝓝[≠] (0 : ℂ)) (𝓝 v) := by
      simpa [vfun, c, hγq] using hder.tendsto_slope_zero
    have hpar : parallel v (δ 0) := by
      intro j k
      have hj := (continuous_apply j).continuousAt.tendsto.comp hlim
      have hk := (continuous_apply k).continuousAt.tendsto.comp hlim
      have hj' : Tendsto (fun s => δ s j) (𝓝[≠] (0 : ℂ)) (𝓝 (δ 0 j)) :=
        (continuous_apply j).continuousAt.tendsto.comp
        (hδ.tendsto.mono_left nhdsWithin_le_nhds)
      have hk' : Tendsto (fun s => δ s k) (𝓝[≠] (0 : ℂ)) (𝓝 (δ 0 k)) :=
        (continuous_apply k).continuousAt.tendsto.comp
        (hδ.tendsto.mono_left nhdsWithin_le_nhds)
      apply tendsto_nhds_unique (hj.mul hk')
      apply (hk.mul hj').congr'
      filter_upwards [hevent] with s hs
      obtain ⟨t,ht⟩ := (hdir (γ s) hs.1).2
      change c (q (γ s)) - c p = t • d (γ s) at ht
      change vfun s k * δ s j = vfun s j * δ s k
      simp only [vfun, ht, hδeq s hs, Pi.smul_apply, smul_eq_mul]
      ring
    have hδi : δ 0 i ≠ 0 := by simp [δ]
    have he := eq_smul_of_parallel hpar hδi
    have hn : v i / δ 0 i ≠ 0 := by
      intro h
      exact hv (by simpa [h] using he)
    calc
      proj (d (γ 0)) = proj (δ 0) := by
        rw [hδeq 0 hγU, proj_smul (inv_ne_zero hi)]
      _ = proj v := by
        rw [he, proj_smul hn]

private theorem line_obstruction {X : ComplexManifold 3} {f : X → Coord}
    (curve : ℂ → ℂ → ℂ → X)
    (hcont : ∀ b c, Continuous (curve b c))
    (hbase : ∀ b c s, f (curve b c s) = ![s,s*b,s^2*c])
    (hpair : ∀ b, curve b 0 0 ≠ curve b 1 0) :
    ¬ IsIteratedPointBlowup X f := by
  intro hf
  rcases first_factor hf with hIso | ⟨B,Y,g,q,p,r,hg,hp,hq,hr,hfin,he⟩
  · apply hpair 0
    apply hIso.2.1.2.1 (mem_univ _) (mem_univ _)
    rw [hbase,hbase]
    simp
  · obtain ⟨F,L,hF,hL,hLinj⟩ := first_coordinates hg hp
    obtain ⟨d,hdis,hlim⟩ := limit_direction hq
    let w (b : ℂ) : Coord := ![1,b,0]
    have hw (b : ℂ) : w b ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hgp : Function.Injective g := fun a b h =>
      hg.2.1.2.1 (mem_univ a) (mem_univ b) h
    have eqbase (b c s : ℂ) : f (curve b c s) = g (q (r (curve b c s))) := congrFun he _
    have hq0 (b c : ℂ) : q (r (curve b c 0)) = p := by
      apply hgp
      rw [hp, ← eqbase, hbase]
      ext i
      fin_cases i <;> simp
    have hn (b : ℂ) : L (w b) ≠ 0 := fun h => hw b (hLinj (by simpa using h))
    have hone (b c : ℂ) : proj (d (r (curve b c 0))) = proj (L (w b)) := by
      have hc : HasDerivAt (fun s : ℂ => (![s,s*b,s^2*c] : Coord)) (w b) 0 := by
        apply hasDerivAt_pi.2
        intro i
        fin_cases i
        · exact hasDerivAt_id' 0
        · simpa [w] using (hasDerivAt_id' (x := (0 : ℂ))).mul_const b
        · simpa [w] using ((hasDerivAt_id' (x := (0 : ℂ))).pow 2).mul_const c
      have hz : (![0, (0 : ℂ)*b, (0 : ℂ)^2*c] : Coord) = 0 := by
        ext i
        fin_cases i <;> simp
      have hh := (show HasFDerivAt F L (![0, (0 : ℂ)*b, (0 : ℂ)^2*c] : Coord) by
        rw [hz]; exact hL).comp_hasDerivAt 0 hc
      have hEq : (F ∘ fun s : ℂ => (![s,s*b,s^2*c] : Coord)) =
          fun s => chartAt Coord p (q (r (curve b c s))) := by
        funext s
        change F ![s,s*b,s^2*c] = _
        rw [← hbase, eqbase]
        exact hF _
      rw [hEq] at hh
      exact hlim (r ∘ curve b c) _ (hq0 b c) (hr.comp (hcont b c)).continuousAt (hn b) hh
    have hsame (b : ℂ) : r (curve b 0 0) = r (curve b 1 0) := by
      apply hdis _ _ (hq0 b 0) (hq0 b 1)
      rw [hone,hone]
    have hib : Function.Injective (fun b => r (curve b 0 0)) := by
      intro b c hbc
      obtain ⟨i,hi⟩ : ∃ i, L (w c) i ≠ 0 := by
        by_contra! h
        exact hn c (funext h)
      change r (curve b 0 0) = r (curve c 0 0) at hbc
      have hpj : proj (L (w b)) = proj (L (w c)) := by
        rw [← hone b 0, ← hone c 0, hbc]
      have hj := (proj_diag (hn b) i).1 (hpj.symm ▸ (proj_diag (hn c) i).2 hi)
      have hratio : ∀ j, L (w b) j / L (w b) i = L (w c) j / L (w c) i := by
        intro j
        rw [← ratio_proj _ hj, ← ratio_proj _ hi, hpj]
      have heq : L (w b) = (L (w b) i / L (w c) i) • L (w c) := by
        ext j
        have h := hratio j
        change L (w b) j = (L (w b) i / L (w c) i) * L (w c) j
        field_simp at h ⊢
        linear_combination h
      rw [← map_smul] at heq
      have heq := hLinj heq
      have hfirst : L (w b) i / L (w c) i = 1 := by
        have h := congrFun heq 0
        simpa [w] using h.symm
      rw [hfirst,one_smul] at heq
      exact congrFun heq 1
    have hs : Set.range (fun b => r (curve b 0 0)) ⊆ exceptionalImages r := by
      rintro _ ⟨b,rfl⟩
      exact ⟨curve b 0 0,curve b 1 0,rfl,(hsame b).symm,hpair b⟩
    exact (Set.infinite_range_of_injective hib) (hfin.subset hs)

private theorem mdiff_from_patches {N : Type*} [TopologicalSpace N] [ChartedSpace Coord N]
    [IsManifold 𝓘(ℂ, Coord) ω N] (h : Model.{u} → N)
    (hh : ∀ k, ContMDiff 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω (h ∘ injectPatch k)) :
    ContMDiff 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω h := by
  intro x
  obtain ⟨k,hk⟩ := patch_cover x
  have ha := contMDiffAt_of_mem_maximalAtlas
    (I := 𝓘(ℂ, Coord)) (n := ω) (IsManifold.subset_maximalAtlas (patch_mem k)) hk
  apply ((hh k (scanPatch k x)).comp x ha).congr_of_eventuallyEq
  filter_upwards [(patch k).open_source.mem_nhds hk] with y hy
  exact (congrArg h (inject_scan k y hy)).symm

private theorem mdiff_base : ContMDiff 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω (base : Model.{u} → Coord) :=
  mdiff_from_patches _ fun k => (diff_baseParam k).contMDiff

private theorem mdiff_packed {S : Set Coord} {f : Coord → Model.{u}} {z a d : Coord → Coord}
    (hf : ∀ w ∈ S, pack (z w) (a w) (d w) = (f w).val)
    (hz : ContDiffOn ℂ ω z S) (ha : ContDiffOn ℂ ω a S) (hd : ContDiffOn ℂ ω d S)
    (hA : ∀ w ∈ S, a w ≠ 0) (hD : ∀ w ∈ S, d w ≠ 0) :
    ContMDiffOn 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω f S := by
  have hcont : ContinuousOn f S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    exact ((hz.continuousOn.prodMk
      ((continuous_proj.comp ha.continuousOn (fun w hw h => hA w hw (mem_singleton_iff.1 h))).prodMk
       (continuous_proj.comp hd.continuousOn (fun w hw h => hD w hw (mem_singleton_iff.1 h))))).congr
      (fun w hw => (hf w hw).symm)).domRestrict
  apply contMDiffOn_iff_target.2
  refine ⟨hcont, ?_⟩
  intro y
  let k := Classical.choose (patch_cover y)
  rw [contMDiffOn_iff_contDiffOn, extChartAt_source]
  change ContDiffOn ℂ ω (fun w => scanPatch k (f w)) (S ∩ f ⁻¹' patchSource k)
  have hn (w : Coord) (hw : w ∈ S ∩ f ⁻¹' patchSource k) :
      a w (aPivot k) ≠ 0 ∧ d w (dPivot k) ≠ 0 := by
    have hs : f w ∈ patchSource k := hw.2
    change (f w).val.2.1 (aPivot k) (aPivot k) ≠ 0 ∧
      (f w).val.2.2 (dPivot k) (dPivot k) ≠ 0 at hs
    rw [← hf w hw.1] at hs
    exact ⟨(proj_diag (hA w hw.1) _).1 hs.1, (proj_diag (hD w hw.1) _).1 hs.2⟩
  refine (diff_scan k (hz.mono inter_subset_left) (ha.mono inter_subset_left)
    (hd.mono inter_subset_left) (fun w hw => (hn w hw).1)
    (fun w hw => (hn w hw).2)).congr ?_
  intro w hw
  exact scan_pack k _ (hf w hw.1) (hn w hw).1 (hn w hw).2

private theorem admissible_graph (z : Coord) : admissible z z (squareMap z) := by
  have h : weighted z z = squareMap z := by
    ext i
    fin_cases i <;> simp [weighted, squareMap, pow_two]
  refine ⟨?_,?_,?_⟩
  · intro i j; exact mul_comm _ _
  · rw [h]
    intro i j
    exact mul_comm _ _
  · simp [squareMap, mul_comm]

private def graph (z : Coord) : Model.{u} :=
  if hz : z = 0 then injectPatch .last 0 else
    ⟨pack z z (squareMap z),
      (mem_modelSet _).2 ⟨_,_,_,hz,squareMap_ne_zero hz,admissible_graph z,rfl⟩⟩

private theorem graph_val {z : Coord} (hz : z ≠ 0) :
    (graph z).val = pack z z (squareMap z) := by simp [graph,hz]

private theorem base_graph (z : Coord) : base (graph z) = z := by
  classical
  by_cases hz : z = 0
  · subst z
    simp [graph, base, injectPatch, pack, baseParam, radialParam]
  · exact congrArg Prod.fst (graph_val hz)

private theorem find_nonzero {a : Coord} (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra! h
  exact ha (funext h)

private theorem graph_base {x : Model.{u}} (hx : base x ≠ 0) : graph (base x) = x := by
  obtain ⟨z,a,d,ha,hd,h,he⟩ := (mem_modelSet _).1 x.property
  have hz : z ≠ 0 := fun h => hx ((congrArg Prod.fst he).symm.trans h)
  obtain ⟨i,hi⟩ := find_nonzero ha
  obtain ⟨j,hj⟩ := find_nonzero hd
  let r := z i / a i
  have hza : z = r • a := eq_smul_of_parallel h.1 hi
  have hr : r ≠ 0 := by
    intro h
    exact hz (by simpa [h] using hza)
  have haa : a = r⁻¹ • z := by
    rw [hza, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hw : weighted z a = r⁻¹ • squareMap z := by
    rw [haa]
    ext j
    fin_cases j <;> simp [squareMap, weighted, pow_two, mul_left_comm]
  let s := weighted z a j / d j
  have hwd : weighted z a = s • d := eq_smul_of_parallel h.2.1 hj
  have hs : s ≠ 0 := by
    intro h0
    have hzero : (r⁻¹ : ℂ) • squareMap z = 0 := by simpa [hw,h0] using hwd
    exact squareMap_ne_zero hz ((smul_eq_zero.mp hzero).resolve_left (inv_ne_zero hr))
  have hp₁ : proj z = proj a := by
    conv_lhs => rw [hza]
    exact proj_smul hr a
  have hp₂ : proj (squareMap z) = proj d := by
    calc
      proj (squareMap z) = proj (r⁻¹ • squareMap z) := (proj_smul (inv_ne_zero hr) _).symm
      _ = proj (s • d) := by rw [← hw, hwd]
      _ = proj d := proj_smul hs d
  apply Model.ext
  have hb : base x = z := (congrArg Prod.fst he).symm
  rw [graph_val hx, hb, ← he]
  simp [pack,hp₁,hp₂]

private theorem diff_squareMap : ContDiff ℂ ω squareMap := by
  apply contDiff_pi.2
  intro i
  fin_cases i <;> simp [squareMap] <;> fun_prop

private theorem mdiff_graph :
    ContMDiffOn 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω (graph : Coord → Model.{u}) {0}ᶜ :=
  mdiff_packed (fun _ h => (graph_val (fun e => h (mem_singleton_iff.2 e))).symm)
    contDiff_id.contDiffOn contDiff_id.contDiffOn diff_squareMap.contDiffOn
    (fun _ h e => h (mem_singleton_iff.2 e))
    (fun _ h => squareMap_ne_zero (fun e => h (mem_singleton_iff.2 e)))

private theorem dense_regular : Dense {x : Model.{u} | base x ≠ 0} := by
  intro x
  obtain ⟨k,hk⟩ := patch_cover x
  let w := scanPatch k x
  let τ (t : ℂ) : Coord := ![w 0 + t, w 1, w 2 + t]
  let γ := injectPatch k ∘ τ
  have hτ : Continuous τ := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [τ] <;> fun_prop
  have hγ : Continuous γ := (cont_injectPatch k).comp hτ
  let T : Set ℂ := {-w 0}ᶜ ∩ {-w 2}ᶜ
  have hT : Dense T := (dense_compl_singleton _).inter_of_isOpen_right
    (dense_compl_singleton _) isOpen_compl_singleton
  have hγ0 : γ 0 = x := by
    have hτ0 : τ 0 = w := by
      ext i
      fin_cases i <;> simp [τ]
    exact (congrArg (injectPatch k) hτ0).trans (inject_scan k x hk)
  have hnot (t : ℂ) (ht : t ∈ T) : base (γ t) ≠ 0 := by
    have h0 : w 0 + t ≠ 0 := fun h => ht.1 (mem_singleton_iff.2 (eq_neg_of_add_eq_zero_right h))
    have h2 : w 2 + t ≠ 0 := fun h => ht.2 (mem_singleton_iff.2 (eq_neg_of_add_eq_zero_right h))
    intro h
    have he := congrFun h (aPivot k)
    change radialParam k (τ t) * firstParam k (τ t) (aPivot k) = 0 at he
    rw [firstParam_pivot, mul_one] at he
    cases k
    · exact h0 he
    · exact h0 he
    · exact (mul_ne_zero h0 h2) he
  refine closure_mono (s := γ '' T) ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    exact hnot t ht
  ·
    exact image_closure_subset_closure_image hγ ⟨0,hT 0,hγ0⟩

private instance : ConnectedSpace Model.{u} := by
  let w : Coord := ![1,1,1]
  have h0 : w ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hc (k : Patch) : base (injectPatch k w) = w := by
    change baseParam k w = w
    cases k with
    | last => ext i; fin_cases i <;> simp [w,baseParam,radialParam,firstParam]
    | radial b | normal b =>
      cases b <;> ext i <;> fin_cases i <;> simp [w,baseParam,radialParam,firstParam,frame]
  have hmem : (graph w : Model.{u}) ∈ ⋂ k, range (injectPatch k) := by
    apply mem_iInter.2
    intro k
    refine ⟨w,?_⟩
    have h := graph_base (x := injectPatch k w) (by rw [hc k]; exact h0)
    rw [hc k] at h
    exact h.symm
  have hall : (⋃ k, range (injectPatch k)) = (univ : Set Model.{u}) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := patch_cover x
    exact mem_iUnion.2 ⟨k,scanPatch k x,inject_scan k x hk⟩
  have hpre := isPreconnected_iUnion ⟨_,hmem⟩
    (fun k => isPreconnected_range (cont_injectPatch k))
  rw [hall] at hpre
  exact { isPreconnected_univ := hpre, toNonempty := ⟨graph w⟩ }

private def counterManifold : ComplexManifold.{u} 3 where
  carrier := Model.{u}
  topology := inferInstance
  charts := inferInstance
  analytic := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  connected := inferInstance

private def arc (b c s : ℂ) : counterManifold :=
  injectPatch (.radial false) ![s,b,c]

private theorem arc_cont (b c : ℂ) : Continuous (arc b c) := by
  apply (cont_injectPatch _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem arc_base (b c s : ℂ) : base (arc b c s) = ![s,s*b,s^2*c] := by
  ext i
  fin_cases i <;> simp [arc, base, injectPatch, pack, baseParam,
    radialParam,firstParam,frame,pow_two,mul_assoc]

private theorem arc_pair (b : ℂ) : arc b 0 0 ≠ arc b 1 0 := by
  intro h
  have he := congrArg (scanPatch (.radial false)) h
  change scanPatch (.radial false) (injectPatch (.radial false) ![0,b,0]) =
    scanPatch (.radial false) (injectPatch (.radial false) ![0,b,1]) at he
  rw [scan_inject,scan_inject] at he
  exact zero_ne_one (congrFun he 2)

private theorem modification : IsProperModification (X := counterManifold) base := by
  let E : Set counterManifold := base ⁻¹' ({0} : Set Coord)
  let S : Set Coord := {0}
  have hClosed : IsClosed E := isClosed_singleton.preimage proper_base.continuous
  have hmap : MapsTo (base : counterManifold → Coord) Eᶜ Sᶜ := fun _ h => h
  refine ⟨proper_base, (fun z => ⟨graph z,base_graph z⟩), mdiff_base, E,S,
    proper_base.isCompact_preimage isCompact_singleton, ?_,?_,isCompact_singleton,?_,?_,
    fun _ h => h, ?_,?_⟩
  · unfold IsNowhereDense
    rw [hClosed.closure_eq, interior_eq_empty_iff_dense_compl]
    exact dense_regular
  · intro x
    refine ⟨univ,isOpen_univ,mem_univ _,3,fun i x => base x i, ?_,?_⟩
    · intro i
      exact (((contDiff_apply ℂ ℂ i).contMDiff).comp mdiff_base).contMDiffOn
    · intro y _
      change (base y ∈ ({0} : Set Coord)) ↔ _
      simp only [mem_singleton_iff]
      exact ⟨fun h i => congrFun h i,funext⟩
  · unfold IsNowhereDense
    rw [isClosed_singleton.closure_eq, interior_eq_empty_iff_dense_compl]
    exact dense_compl_singleton _
  · intro x
    refine ⟨univ,isOpen_univ,mem_univ _,3,fun i x => x i, ?_,?_⟩
    · intro i
      exact (contDiff_apply ℂ ℂ i).contMDiff.contMDiffOn
    · intro y _
      simp only [S,mem_singleton_iff]
      exact ⟨fun h i => congrFun h i,funext⟩
  · refine ⟨mdiff_base.contMDiffOn, ⟨hmap, ?_, ?_⟩, graph, mdiff_graph, ?_, ?_⟩
    · intro x hx y hy h
      exact (graph_base (fun e => hx (mem_singleton_iff.2 e))).symm.trans
        ((congrArg graph h).trans (graph_base (fun e => hy (mem_singleton_iff.2 e))))
    · intro z hz
      exact ⟨graph z,fun h => hz (by change base (graph z) ∈ S at h; rwa [base_graph] at h),base_graph z⟩
    · intro z hz
      exact fun h => hz (by change base (graph z) ∈ S at h; rwa [base_graph] at h)
    · intro z _
      exact base_graph z
  · intro z hz
    have e : z = 0 := hz
    subst z
    refine ⟨arc 0 0 0,arc 0 1 0,?_,?_,arc_pair 0⟩ <;>
      rw [arc_base] <;> ext i <;> fin_cases i <;> simp

private def rotCoord (m z : Coord) : Coord := fun i => m i * z i

private def rotMat (m : Coord) (P : ProjMat) : ProjMat :=
  fun i j => m i * star (m j) * P i j

private theorem proj_rot (m a : Coord) (hm : ∀ i, Complex.normSq (m i) = 1) :
    proj (rotCoord m a) = rotMat m (proj a) := by
  have h : normTotal (rotCoord m a) = normTotal a := by
    simp [normTotal, rotCoord, Complex.normSq_mul, hm]
  ext i j
  simp only [proj, rotMat, rotCoord, star_mul, h]
  rw [← mul_div_assoc]
  congr 1
  ring

private theorem parallel_rot (m a d : Coord) (h : parallel a d) :
    parallel (rotCoord m a) (rotCoord m d) := by
  intro i j
  change m i * a i * (m j * d j) = m j * a j * (m i * d i)
  calc
    _ = (m i * m j) * (a i * d j) := by ring
    _ = (m i * m j) * (a j * d i) := by rw [h i j]
    _ = _ := by ring

private theorem admissible_rot (m z a d : Coord) (h : admissible z a d) :
    admissible (rotCoord m z) (rotCoord m a) (rotCoord (squareMap m) d) := by
  have he : weighted (rotCoord m z) (rotCoord m a) =
      rotCoord (squareMap m) (weighted z a) := by
    ext i
    fin_cases i <;> simp [weighted, rotCoord, squareMap] <;> ring
  refine ⟨parallel_rot _ _ _ h.1, he ▸ ?_, ?_⟩
  · exact parallel_rot _ _ _ h.2.1
  · simp only [rotCoord, squareMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (m 0 ^ 2 * m 1 ^ 2) * h.2.2

private def torusCoeff (t : Torus 3) : Coord := fun i => (t i : ℂ)

private theorem coeff_norm (t : Torus 3) (i : Fin 3) :
    Complex.normSq (torusCoeff t i) = 1 :=
  Circle.normSq_coe _

private theorem sqCoeff_norm (t : Torus 3) (i : Fin 3) :
    Complex.normSq (squareMap (torusCoeff t) i) = 1 := by
  fin_cases i <;> simp [squareMap, pow_two, Complex.normSq_mul, coeff_norm]

private theorem coeff_one (i : Fin 3) : torusCoeff 1 i = 1 := rfl

private theorem coeff_mul (t s : Torus 3) (i : Fin 3) :
    torusCoeff (t*s) i = torusCoeff t i * torusCoeff s i := rfl

private theorem sqCoeff_one (i : Fin 3) : squareMap (torusCoeff 1) i = 1 := by
  fin_cases i <;> simp [squareMap,coeff_one]

private theorem sqCoeff_mul (t s : Torus 3) (i : Fin 3) :
    squareMap (torusCoeff (t*s)) i =
      squareMap (torusCoeff t) i * squareMap (torusCoeff s) i := by
  fin_cases i <;> simp [squareMap,coeff_mul,mul_pow]

private def rotData (t : Torus 3) (p : Ambient) : Ambient :=
  (rotCoord (torusCoeff t) p.1, rotMat (torusCoeff t) p.2.1,
    rotMat (squareMap (torusCoeff t)) p.2.2)

private theorem rotData_pack (t : Torus 3) (z a d : Coord) :
    rotData t (pack z a d) =
      pack (rotCoord (torusCoeff t) z) (rotCoord (torusCoeff t) a)
        (rotCoord (squareMap (torusCoeff t)) d) := by
  simp [rotData, pack, proj_rot _ _ (coeff_norm t), proj_rot _ _ (sqCoeff_norm t)]

private theorem rotCoord_ne (m a : Coord) (hm : ∀ i, Complex.normSq (m i) = 1) (ha : a ≠ 0) :
    rotCoord m a ≠ 0 := by
  obtain ⟨i,hi⟩ := find_nonzero ha
  have hmi : m i ≠ 0 := by
    intro h
    simpa [h] using hm i
  exact fun h => mul_ne_zero hmi hi (congrFun h i)

private def rotate (t : Torus 3) (x : Model.{u}) : Model.{u} :=
  ⟨rotData t x.val, by
    obtain ⟨z,a,d,ha,hd,h,hx⟩ := (mem_modelSet _).1 x.property
    rw [← hx, rotData_pack]
    exact (mem_modelSet _).2 ⟨_,_,_,
      rotCoord_ne _ _ (coeff_norm t) ha, rotCoord_ne _ _ (sqCoeff_norm t) hd,
      admissible_rot _ _ _ _ h,rfl⟩⟩

private def torusAction : MulAction (Torus 3) Model.{u} where
  smul := rotate
  one_smul x := by
    apply Model.ext
    change rotData 1 x.val = _
    rw [show rotData 1 x.val = (x.val.1, x.val.2.1, x.val.2.2) by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
        (funext fun i => funext fun j => ?_))
      · change torusCoeff 1 i * x.val.1 i = x.val.1 i
        rw [coeff_one, one_mul]
      · change torusCoeff 1 i * star (torusCoeff 1 j) * x.val.2.1 i j = x.val.2.1 i j
        simp [coeff_one]
      · change squareMap (torusCoeff 1) i * star (squareMap (torusCoeff 1) j) *
            x.val.2.2 i j = x.val.2.2 i j
        simp [sqCoeff_one]]
  mul_smul t s x := by
    apply Model.ext
    change rotData (t*s) x.val = rotData t (rotData s x.val)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
      (funext fun i => funext fun j => ?_))
    · simp only [rotData, rotCoord, coeff_mul, mul_assoc]
    · simp only [rotData, rotMat, coeff_mul, star_mul]
      ring
    · simp only [rotData, rotMat, sqCoeff_mul, star_mul]
      ring

private theorem cont_rotate : Continuous (fun tx : Torus 3 × Model.{u} => rotate tx.1 tx.2) := by
  let D := Torus 3 × Model.{u}
  have hm : Continuous torusCoeff := continuous_pi
    (fun i => continuous_subtype_val.comp (continuous_apply i))
  have hm' : Continuous (squareMap ∘ torusCoeff) := diff_squareMap.continuous.comp hm
  have h₁ (i : Fin 3) : Continuous (fun x : D => torusCoeff x.1 i) :=
    (continuous_apply i).comp (hm.comp continuous_fst)
  have h₂ (i : Fin 3) : Continuous (fun x : D => squareMap (torusCoeff x.1) i) :=
    (continuous_apply i).comp (hm'.comp continuous_fst)
  have hz (i : Fin 3) : Continuous (fun x : D => base x.2 i) :=
    (continuous_apply i).comp (proper_base.continuous.comp continuous_snd)
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · exact continuous_pi fun i => (h₁ i).mul (hz i)
  · apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_pi fun j =>
        ((h₁ i).mul (continuous_star.comp (h₁ j))).mul ((cont_projA i j).comp continuous_snd)
    · exact continuous_pi fun i => continuous_pi fun j =>
        ((h₂ i).mul (continuous_star.comp (h₂ j))).mul ((cont_projD i j).comp continuous_snd)

private theorem diff_rotCoord (m : Coord) : ContDiff ℂ ω (rotCoord m) :=
  contDiff_pi.2 fun i => contDiff_const.mul (contDiff_apply ℂ ℂ i)

private theorem mdiff_rotate (t : Torus 3) :
    ContMDiff 𝓘(ℂ, Coord) 𝓘(ℂ, Coord) ω (rotate t : Model.{u} → Model.{u}) := by
  apply mdiff_from_patches
  intro k
  apply contMDiffOn_univ.1
  refine mdiff_packed (fun w _ => (rotData_pack t _ _ _).symm)
    (((diff_rotCoord _).comp (diff_baseParam k)).contDiffOn)
    (((diff_rotCoord _).comp (diff_firstParam k)).contDiffOn)
    (((diff_rotCoord _).comp (diff_secondParam k)).contDiffOn)
    (fun w _ => rotCoord_ne _ _ (coeff_norm t) (firstParam_ne k w))
    (fun w _ => rotCoord_ne _ _ (sqCoeff_norm t) (secondParam_ne k w))

private theorem lifted : ∃ a : MulAction (Torus 3) counterManifold, IsLift (X := counterManifold) base a := by
  refine ⟨torusAction, ?_⟩
  letI : MulAction (Torus 3) counterManifold := torusAction
  change ContinuousSMul (Torus 3) counterManifold ∧ _ ∧ _
  exact ⟨⟨cont_rotate⟩,mdiff_rotate,fun _ _ _ => rfl⟩

end

end OMA.Mo310039

open OMA.Mo310039 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310039.main) := by
  intro h
  exact line_obstruction arc arc_cont arc_base arc_pair (h counterManifold base modification lifted)
