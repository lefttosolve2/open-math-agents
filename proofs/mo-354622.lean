import OMAStatements.S_mo_354622

/-
Crux. For every finite discrete group K and every homomorphism a : K →* ℝˣ,
give G = ℝ ⋊ K the multiplication (u, k)(v, l) = (u + a(k)v, kl).
Let H = {(0, k) | k ∈ K} and Γ = {(2πm, 1) | m ∈ ℤ}. For every x, y ∈ G/H,
there exists γ ∈ Γ with γ • y = x if and only if Circle.exp (t x) =
Circle.exp (t y), where t is the translation coordinate on G/H.
-/

open OMA.S_mo_354622
open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace GeometryUniqueness

variable {K : Type} [Group K]

abbrev V := E 1
abbrev L := Multiplicative V

def act (a : K →* ℝˣ) : K →* MulAut L where
  toFun k :=
    { toFun := fun x => Multiplicative.ofAdd ((a k : ℝ) • x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((a k)⁻¹ : ℝ) • x.toAdd)
      left_inv := fun x => by simp [smul_smul]
      right_inv := fun x => by simp [smul_smul]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd ((a k : ℝ) • (x.toAdd + y.toAdd)) = _
        rw [smul_add]
        rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((a 1 : ℝ) • x.toAdd) = x
    simp
  map_mul' k l := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((a (k * l) : ℝ) • x.toAdd) =
      Multiplicative.ofAdd ((a k : ℝ) • ((a l : ℝ) • x.toAdd))
    simp [smul_smul]

abbrev G (a : K →* ℝˣ) := SemidirectProduct L K (act a)

variable (a : K →* ℝˣ)

def left (g : G a) : V := g.left.toAdd

def right (g : G a) : K := g.right

def pack (x : V) (k : K) : G a := ⟨Multiplicative.ofAdd x, k⟩

@[simp] theorem left_pack (x : V) (k : K) : left a (pack a x k) = x := rfl
@[simp] theorem right_pack (x : V) (k : K) : right a (pack a x k) = k := rfl
@[simp] theorem pack_left_right (g : G a) : pack a (left a g) (right a g) = g := by cases g; rfl
@[simp] theorem left_one : left a (1 : G a) = 0 := rfl
@[simp] theorem right_one : right a (1 : G a) = 1 := rfl

theorem left_mul (g h : G a) :
    left a (g * h) = left a g + (a (right a g) : ℝ) • left a h := rfl

theorem right_mul (g h : G a) : right a (g * h) = right a g * right a h := rfl

theorem left_inv (g : G a) :
    left a g⁻¹ = (a (right a g)⁻¹ : ℝ) • (-left a g) := rfl

theorem right_inv (g : G a) : right a g⁻¹ = (right a g)⁻¹ := rfl

def H : Subgroup (G a) := (SemidirectProduct.inr : K →* G a).range

theorem mem_H (g : G a) : g ∈ H a ↔ left a g = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    rfl
  · intro hg
    refine ⟨right a g, ?_⟩
    change pack a 0 (right a g) = g
    rw [← hg, pack_left_right]

def coord : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

theorem coord_injective : Injective coord := by
  intro x y h
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

def vector (t : ℝ) : V := WithLp.toLp 2 (fun _ => t)

@[simp] theorem coord_vector (t : ℝ) : coord (vector t) = t := rfl

def lattice (m : ℤ) : V := vector ((m : ℝ) * (2 * Real.pi))

def latticeHom : Multiplicative ℤ →* G a where
  toFun m := pack a (lattice m.toAdd) 1
  map_one' := by
    change pack a (lattice 0) 1 = pack a 0 1
    congr 1
    apply coord_injective
    simp [lattice]
  map_mul' m n := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (lattice (m.toAdd + n.toAdd)) =
          Multiplicative.ofAdd (left a (pack a (lattice m.toAdd) 1 *
            pack a (lattice n.toAdd) 1))
      congr 1
      apply coord_injective
      simp [left_mul, lattice, add_mul]
    · change (1 : K) = right a (pack a (lattice m.toAdd) 1 * pack a (lattice n.toAdd) 1)
      simp [right_mul]

def Γ : Subgroup (G a) := (latticeHom a).range

variable [TopologicalSpace K]

def prodEquiv : G a ≃ V × K where
  toFun g := (left a g, right a g)
  invFun g := pack a g.1 g.2
  left_inv := pack_left_right a
  right_inv := by rintro ⟨x, k⟩; rfl

instance : TopologicalSpace (G a) := TopologicalSpace.induced (prodEquiv a) inferInstance

def prodHomeomorph : G a ≃ₜ V × K where
  toEquiv := prodEquiv a
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (show Continuous (id : V × K → V × K) from continuous_id)

theorem continuous_left : Continuous (left a) :=
  continuous_fst.comp (prodHomeomorph a).continuous

theorem continuous_right : Continuous (right a) :=
  continuous_snd.comp (prodHomeomorph a).continuous

theorem continuous_pack (k : K) : Continuous (fun x => pack a x k) :=
  (prodHomeomorph a).symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem coset_eq_iff (g h : G a) :
    (QuotientGroup.mk g : G a ⧸ H a) = QuotientGroup.mk h ↔ left a g = left a h := by
  rw [QuotientGroup.eq, mem_H, left_mul, left_inv, right_inv]
  rw [← smul_add, smul_eq_zero]
  simp only [Units.ne_zero, false_or, neg_add_eq_zero]

def line : (G a ⧸ H a) ≃ₜ V where
  toFun := Quotient.lift (left a) (fun g h hgh => (coset_eq_iff a g h).mp (Quotient.sound hgh))
  invFun x := QuotientGroup.mk (pack a x 1)
  left_inv := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (coset_eq_iff a _ _).mpr rfl
  right_inv := fun _ => rfl
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_left a)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk _).continuous.comp (continuous_pack a 1)

@[simp] theorem line_mk (g : G a) : line a (QuotientGroup.mk g) = left a g := rfl

theorem line_smul (m : Multiplicative ℤ) (x : G a ⧸ H a) :
    line a ((⟨latticeHom a m, ⟨_, rfl⟩⟩ : Γ a) • x) =
      lattice m.toAdd + line a x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change left a (pack a (lattice m.toAdd) 1 * g) = _
  simp [left_mul]

theorem orbit_iff (x y : G a ⧸ H a) :
    MulAction.orbitRel (Γ a) _ x y ↔
      Circle.exp (coord (line a x)) = Circle.exp (coord (line a y)) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨g, ⟨m, rfl⟩⟩, hm⟩
    refine ⟨m.toAdd, ?_⟩
    have eq := congrArg (coord ∘ line a) hm
    change coord (line a ((⟨latticeHom a m, ⟨m, rfl⟩⟩ : Γ a) • y)) = coord (line a x) at eq
    rw [line_smul] at eq
    simpa [lattice, add_comm] using eq.symm
  · rintro ⟨m, hm⟩
    refine ⟨⟨latticeHom a (Multiplicative.ofAdd m), ⟨_, rfl⟩⟩, ?_⟩
    apply (line a).injective
    apply coord_injective
    rw [line_smul]
    simpa [lattice, add_comm] using hm.symm

def coordHomeo : V ≃ₜ ℝ where
  toFun := coord
  invFun := vector
  left_inv := fun x => coord_injective (coord_vector (coord x))
  right_inv := coord_vector
  continuous_toFun := coord.continuous
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi fun _ => continuous_id)

def circleMap : C(G a ⧸ H a, Circle) where
  toFun x := Circle.exp (coord (line a x))
  continuous_toFun := Circle.exp.continuous.comp (coord.continuous.comp (line a).continuous)

theorem circleMap_quotient : IsQuotientMap (circleMap a) :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).comp (coordHomeo.isQuotientMap.comp (line a).isQuotientMap)

def identify : DoubleQuotient (H a) (Γ a) ≃ₜ Circle :=
  (Homeomorph.Quotient.congrRight (orbit_iff a)).trans (circleMap_quotient a).homeomorph

theorem identify_mk (g : G a) :
    identify a (doubleQuotientMk (H a) (Γ a) g) = Circle.exp (coord (left a g)) := rfl

theorem free (γ : Γ a) (x : G a ⧸ H a) (h : γ • x = x) : γ = 1 := by
  obtain ⟨g, ⟨m, rfl⟩⟩ := γ
  have eq := congrArg (line a) h
  change line a ((⟨latticeHom a m, ⟨m, rfl⟩⟩ : Γ a) • x) = line a x at eq
  rw [line_smul] at eq
  have hz : lattice m.toAdd = 0 := add_right_cancel (eq.trans (zero_add _).symm)
  apply Subtype.ext
  change pack a (lattice m.toAdd) 1 = pack a 0 1
  rw [hz]

theorem compactH [Finite K] : IsCompact (H a : Set (G a)) :=
  (Set.finite_range (SemidirectProduct.inr : K →* G a)).isCompact

def latticeIndex (g : Γ a) : ℤ := g.property.choose.toAdd

theorem latticeIndex_spec (g : Γ a) :
    pack a (lattice (latticeIndex a g)) 1 = g.val := g.property.choose_spec

theorem discreteΓ : DiscreteTopology (Γ a) := by
  apply DiscreteTopology.of_continuous_injective (f := latticeIndex a)
  · rw [Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff]
    have eq (g : Γ a) : (latticeIndex a g : ℝ) = coord (left a g.val) / (2 * Real.pi) := by
      rw [← latticeIndex_spec a g, left_pack]
      simp [lattice, Real.pi_ne_zero]
    simp only [Function.comp_def, eq]
    exact (coord.continuous.comp ((continuous_left a).comp continuous_subtype_val)).div_const _
  · intro g h eq
    apply Subtype.ext
    rw [← latticeIndex_spec a g, ← latticeIndex_spec a h, eq]

variable [DiscreteTopology K]

def sheet (k : K) : OpenPartialHomeomorph (G a) V where
  toFun := left a
  invFun x := pack a x k
  source := right a ⁻¹' {k}
  target := univ
  map_source' := fun _ _ => trivial
  map_target' := fun _ _ => by simp
  left_inv' g hg := by
    change right a g = k at hg
    simp [← hg]
  right_inv' := fun _ _ => rfl
  open_source := (isOpen_discrete _).preimage (continuous_right a)
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_left a).continuousOn
  continuousOn_invFun := (continuous_pack a k).continuousOn

instance : ChartedSpace V (G a) where
  atlas := range (sheet a)
  chartAt g := sheet a (right a g)
  mem_chart_source := fun _ => rfl
  chart_mem_atlas := fun _ => ⟨_, rfl⟩

instance : IsManifold 𝓘(ℝ, V) ∞ (G a) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  exact contDiff_id.contDiffOn

@[simp] theorem chart_apply (x y : G a) :
    extChartAt 𝓘(ℝ, V) x y = left a y := rfl

@[simp] theorem chart_symm_apply (x : G a) (y : V) :
    (extChartAt 𝓘(ℝ, V) x).symm y = pack a y (right a x) := rfl

theorem contMDiff_left : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (left a) := by
  intro g
  rw [contMDiffAt_iff, extChartAt_model_space_eq_id]
  exact ⟨(continuous_left a).continuousAt, contDiff_id.contDiffWithinAt⟩

theorem continuous_into {X : Type*} [TopologicalSpace X] {f : X → G a}
    (hl : Continuous (left a ∘ f)) (hr : Continuous (right a ∘ f)) : Continuous f :=
  (prodHomeomorph a).isEmbedding.continuous_iff.mpr (hl.prodMk hr)

instance : LieGroup 𝓘(ℝ, V) ∞ (G a) where
  contMDiff_mul := by
    intro p
    rw [contMDiffAt_iff, extChartAt_prod]
    constructor
    · apply Continuous.continuousAt
      apply continuous_into a
      · simp only [Function.comp_def, left_mul]
        exact ((continuous_left a).comp continuous_fst).add
          (((continuous_of_discreteTopology (f := fun k : K => (a k : ℝ))).comp
            ((continuous_right a).comp continuous_fst)).smul
            ((continuous_left a).comp continuous_snd))
      · simp only [Function.comp_def, right_mul]
        exact (continuous_of_discreteTopology (f := fun x : K × K => x.1 * x.2)).comp
          (((continuous_right a).comp continuous_fst).prodMk
            ((continuous_right a).comp continuous_snd))
    · have h : ContDiff ℝ ∞ (fun x : V × V => x.1 + (a (right a p.1) : ℝ) • x.2) :=
        contDiff_fst.add (contDiff_snd.const_smul (a (right a p.1) : ℝ))
      change ContDiffWithinAt ℝ ∞
        (fun x : V × V => left a (pack a x.1 (right a p.1) * pack a x.2 (right a p.2)))
        (range (𝓘(ℝ, V).prod 𝓘(ℝ, V))) (left a p.1, left a p.2)
      simpa only [left_mul, left_pack, right_pack] using
        h.contDiffWithinAt (s := range (𝓘(ℝ, V).prod 𝓘(ℝ, V)))
          (x := (left a p.1, left a p.2))
  contMDiff_inv := by
    intro g
    rw [contMDiffAt_iff]
    constructor
    · apply Continuous.continuousAt
      apply continuous_into a
      · simp only [Function.comp_def, left_inv]
        exact ((continuous_of_discreteTopology (f := fun k : K => (a k⁻¹ : ℝ))).comp
          (continuous_right a)).smul
          (continuous_left a).neg
      · simp only [Function.comp_def, right_inv]
        exact (continuous_of_discreteTopology (f := fun k : K => k⁻¹)).comp (continuous_right a)
    · have h : ContDiff ℝ ∞ (fun x : V => (a (right a g)⁻¹ : ℝ) • (-x)) :=
        contDiff_id.neg.const_smul (a (right a g)⁻¹ : ℝ)
      change ContDiffWithinAt ℝ ∞
        (fun x : V => left a (pack a x (right a g))⁻¹) (range 𝓘(ℝ, V)) (left a g)
      simpa only [left_inv, left_pack, right_pack] using
        h.contDiffWithinAt (s := range 𝓘(ℝ, V)) (x := left a g)

def presentation [Finite K] : ModelPresentation 1 Circle where
  G := G a
  hausdorff := (prodHomeomorph a).isEmbedding.t2Space
  secondCountable := (prodHomeomorph a).secondCountableTopology
  dim := 1
  H := H a
  Γ := Γ a
  compactH := compactH a
  discreteGamma := discreteΓ a
  simplyConnected := (line a).toHomotopyEquiv.simplyConnectedSpace
  freeGamma := free a
  identify := identify a
  smoothProjection := by
    simp only [identify_mk]
    exact contMDiff_circleExp.comp (coord.contMDiff.comp (contMDiff_left a))

def translations : PUnit.{1} →* ℝˣ := 1

def reflections : ℤˣ →* ℝˣ := Units.map (Int.castRingHom ℝ).toMonoidHom

theorem translations_comm (x y : G translations) : x * y = y * x := by
  apply SemidirectProduct.ext
  · change left translations (x * y) = left translations (y * x)
    have h (k : PUnit.{1}) : (translations k : ℝ) = 1 := rfl
    simp only [left_mul, h, one_smul, add_comm]
  · exact Subsingleton.elim _ _

theorem reflections_noncomm :
    pack reflections (vector 1) 1 * pack reflections 0 (-1) ≠
      pack reflections 0 (-1) * pack reflections (vector 1) 1 := by
  intro h
  have he := congrArg (coord ∘ left reflections) h
  have hr : (reflections (-1) : ℝ) = -1 := by
    change (((-1 : ℤˣ) : ℤ) : ℝ) = -1
    norm_num
  norm_num [Function.comp_def, left_mul, hr] at he

end GeometryUniqueness

open GeometryUniqueness in
theorem OMA.solution : type_of% @OMA.S_mo_354622.main := by
  refine ⟨1, Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, presentation translations, presentation reflections, ?_⟩
  rintro ⟨f, hf⟩
  let F : Diffeomorph 𝓘(ℝ, E 1) 𝓘(ℝ, E 1) (G translations) (G reflections) ∞ := f
  let φ : G translations → G reflections := F
  have hφ (x y : G translations) : φ (x * y) = φ x * φ y := hf x y
  have hs : Surjective φ := F.toEquiv.surjective
  obtain ⟨x, hx⟩ := hs (pack reflections (vector 1) 1)
  obtain ⟨y, hy⟩ := hs (pack reflections 0 (-1))
  apply reflections_noncomm
  rw [← hx, ← hy, ← hφ, ← hφ, translations_comm]
