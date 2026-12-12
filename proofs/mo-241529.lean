import OMAStatements.S_mo_241529
import Mathlib
-- Credit: @pankajarm
open Function Set Topology
open scoped LinearAlgebra.Projectivization
open OMA.S_mo_241529

namespace OMA.X169w7C

noncomputable def projMat (v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => v i * v j / (∑ l, v l ^ 2)

theorem exists_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : ∃ m, v m ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

theorem sumsq_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < ∑ l, v l ^ 2 := by
  obtain ⟨m, hm⟩ := exists_ne hv
  calc 0 < v m ^ 2 := by positivity
    _ ≤ ∑ l, v l ^ 2 := Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ m)

theorem projMat_smul (v : Fin 3 → ℝ) (t : ℝ) (ht : t ≠ 0) : projMat (t • v) = projMat v := by
  funext i j
  simp only [projMat, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ l, (t * v l) ^ 2 = t ^ 2 * ∑ l, v l ^ 2 := by
    rw [Finset.mul_sum]; congr 1; ext l; ring
  have h2 : t * v i * (t * v j) = t ^ 2 * (v i * v j) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

noncomputable def projLift : RealProjectivePlane → Fin 3 → Fin 3 → ℝ :=
  Projectivization.lift (fun v => projMat v.1) (fun a b t h => by
    have ht : t ≠ 0 := by
      rintro rfl
      exact a.2 (by rw [h, zero_smul])
    rw [h, projMat_smul _ _ ht])

theorem projLift_continuous : Continuous projLift := by
  rw [continuous_coinduced_dom]
  show Continuous fun v : {v : Fin 3 → ℝ // v ≠ 0} => projMat v.1
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Continuous.div ?_ ?_ (fun v => (sumsq_pos v.2).ne')
  · exact ((continuous_apply i).comp continuous_subtype_val).mul
      ((continuous_apply j).comp continuous_subtype_val)
  · exact continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp continuous_subtype_val).pow 2

theorem projLift_injective : Injective projLift := by
  intro x y hxy
  induction x using Projectivization.ind with
  | h v hv =>
  induction y using Projectivization.ind with
  | h w hw =>
  have h : projMat v = projMat w := hxy
  obtain ⟨m, hm⟩ := exists_ne hv
  have hS := sumsq_pos hv
  have hT := sumsq_pos hw
  have hmm := congrFun (congrFun h m) m
  simp only [projMat] at hmm
  have hwm : w m ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at hmm
    have : v m * v m / (∑ l, v l ^ 2) > 0 := by positivity
    linarith
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨w m * (∑ l, v l ^ 2) / ((∑ l, w l ^ 2) * v m), ?_⟩
  funext i
  have hi := congrFun (congrFun h i) m
  simp only [projMat] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hi ⊢
  linear_combination (-1 : ℝ) * hi

instance t2RP : T2Space RealProjectivePlane :=
  T2Space.of_injective_continuous projLift_injective projLift_continuous

instance coordCCS (k : ℕ) : ContinuousConstSMul (Perm k) (Coord k) :=
  ⟨fun σ => continuous_pi fun i => continuous_apply (σ.symm i)⟩

instance configCCS {P : Type*} [TopologicalSpace P] (k : ℕ) :
    ContinuousConstSMul (Perm k) (Config P k) :=
  ⟨fun σ => by
    show Continuous fun x : Config P k =>
      (⟨x.val ∘ σ.symm, x.property.comp σ.symm.injective⟩ : Config P k)
    have hc : Continuous fun x : Config P k => x.val ∘ σ.symm := by
      refine continuous_pi fun i => ?_
      show Continuous fun x : Config P k => x.val (σ.symm i)
      exact (continuous_apply _).comp continuous_subtype_val
    exact Continuous.subtype_mk hc _⟩

theorem orb_eq_iff {H X : Type*} [Group H] [MulAction H X] (a b : X) :
    orbitMk H a = orbitMk H b ↔ ∃ h : H, h • b = a := by
  rw [Quotient.eq]
  exact MulAction.mem_orbit_iff

theorem assoc_of_slice {k : ℕ} {Z : Type*} [MulAction (Perm k) Z] [TopologicalSpace Z]
    [ContinuousConstSMul (Perm k) Z]
    (hslice : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ h : Perm k, ∀ u ∈ U, h • u ∈ U → h = 1) :
    Associated (Perm k) Z (Coord k) := by
  have hfree : ∀ (h : Perm k) (z : Z), h • z = z → h = 1 := by
    intro h z hz
    obtain ⟨U, -, hzU, hU⟩ := hslice z
    exact hU h z hzU (by rw [hz]; exact hzU)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (MulAction.isOpenQuotientMap_quotientMk (Γ := Perm k)
      (T := Z × Coord k)).isQuotientMap.continuous_iff.2 ?_
    exact continuous_quot_mk.comp continuous_fst
  · intro z
    constructor
    · intro v w hvw
      have := congrArg Subtype.val hvw
      simp only at this
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 this
      simp only [Prod.smul_mk, Prod.mk.injEq] at hh
      have h1 := hfree h z hh.1
      subst h1
      rw [one_smul] at hh
      exact hh.2.symm
    · rintro ⟨t, ht⟩
      induction t using Quotient.inductionOn' with
      | h p =>
      obtain ⟨z', v'⟩ := p
      have ht' : orbitMk (Perm k) z' = orbitMk (Perm k) z := ht
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 ht'.symm
      refine ⟨h • v', Subtype.ext ?_⟩
      show orbitMk (Perm k) (z, h • v') = orbitMk (Perm k) (z', v')
      rw [orb_eq_iff]
      exact ⟨h, by rw [Prod.smul_mk, hh]⟩
  · intro z
    obtain ⟨U, hUo, hzU, hU⟩ := hslice z
    refine ⟨U, hUo, hzU, ?_, ?_, ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_quot_mk.comp continuous_subtype_val) ?_ ?_
      · intro u u' huu
        obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 huu
        have h1 := hU h u'.1 u'.2 (by rw [hh]; exact u.2)
        subst h1
        rw [one_smul] at hh
        exact Subtype.ext hh.symm
      · intro O hO
        have : (fun u : U => orbitMk (Perm k) u.val) '' O =
            Quotient.mk (MulAction.orbitRel (Perm k) Z) '' (Subtype.val '' O) := by
          rw [Set.image_image]
        rw [this]
        exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hUo.isOpenMap_subtype_val O hO)
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_quot_mk.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)) ?_ ?_
      · intro u u' huu
        obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 huu
        simp only [Prod.smul_mk, Prod.mk.injEq] at hh
        have h1 := hU h u'.1.1 u'.1.2 (by rw [hh.1]; exact u.1.2)
        subst h1
        simp only [one_smul] at hh
        exact Prod.ext (Subtype.ext hh.1.symm) hh.2.symm
      · intro O hO
        have : (fun uv : U × Coord k => orbitMk (Perm k) (uv.1.val, uv.2)) '' O =
            Quotient.mk (MulAction.orbitRel (Perm k) (Z × Coord k)) '' (Prod.map Subtype.val id '' O) := by
          rw [Set.image_image]; rfl
        rw [this]
        exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
          ((hUo.isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO)
    · ext t
      induction t using Quotient.inductionOn' with
      | h p =>
      obtain ⟨z', v'⟩ := p
      constructor
      · rintro ⟨⟨u, v⟩, huv⟩
        refine ⟨u.1, u.2, ?_⟩
        have : orbitMk (Perm k) (u.1, v) = orbitMk (Perm k) (z', v') := huv
        obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 this
        simp only [Prod.smul_mk, Prod.mk.injEq] at hh
        show orbitMk (Perm k) u.1 = orbitMk (Perm k) z'
        rw [orb_eq_iff]
        exact ⟨h, hh.1⟩
      · rintro ⟨u, huU, hu⟩
        have hu' : orbitMk (Perm k) u = orbitMk (Perm k) z' := hu
        obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 hu'
        refine ⟨(⟨u, huU⟩, h • v'), ?_⟩
        show orbitMk (Perm k) (u, h • v') = orbitMk (Perm k) (z', v')
        rw [orb_eq_iff]
        exact ⟨h, by rw [Prod.smul_mk, hh]⟩
  · intro z z' hzz
    obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 hzz
    refine ⟨LinearEquiv.funCongrLeft ℝ ℝ (h : Fin k ≃ Fin k), fun v => ?_⟩
    rw [orb_eq_iff]
    refine ⟨h, ?_⟩
    rw [Prod.smul_mk, hh]
    congr 1
    funext i
    show v (h (h.symm i)) = v i
    rw [Equiv.apply_symm_apply]

end OMA.X169w7C

namespace OMA.X169w7C

section Slice

variable {G P : Type*} [Group G] [MulAction G P] {k : ℕ}

def gx (g : G) (x : Config P k) : Config P k :=
  ⟨fun i => g • x.val i, (MulAction.injective g).comp x.property⟩

theorem gx_one (x : Config P k) : gx (1 : G) x = x :=
  Subtype.ext (funext fun _ => one_smul _ _)

theorem gx_mul (a b : G) (x : Config P k) : gx a (gx b x) = gx (a * b) x :=
  Subtype.ext (funext fun _ => (mul_smul _ _ _).symm)

theorem gx_comm (g : G) (h : Perm k) (x : Config P k) : gx g (h • x) = h • gx g x := rfl

theorem perm_free (h : Perm k) (x : Config P k) (hx : h • x = x) : h = 1 := by
  have hv : x.val ∘ h.symm = x.val := congrArg Subtype.val hx
  ext i
  have := congrFun hv (h i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  exact congrArg Fin.val (x.property this).symm

end Slice

theorem inv_slice {G E P : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E]
    [TopologicalSpace P] [T2Space P] [MulAction G P] [ContinuousSMul G P]
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) (k : ℕ) (z0 : E × Config P k) :
    ∃ U : Set (E × Config P k), IsOpen U ∧ z0 ∈ U ∧
      (∀ (g : G) (z : E × Config P k), z ∈ U → (g • z.1, gx g z.2) ∈ U) ∧
      (∀ (h : Perm k) (z : E × Config P k), z ∈ U → (z.1, h • z.2) ∈ U → h = 1) := by
  have cgx : Continuous (fun p : G × Config P k => gx p.1 p.2) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_smul.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  let A : Set (G × ((E × E) × (Config P k × Config P k))) :=
    ⋃ h : {h : Perm k // h ≠ 1},
      {p | p.1 • p.2.1.2 = p.2.1.1 ∧ gx p.1 p.2.2.2 = h.1 • p.2.2.1}
  have hA : IsClosed A := by
    refine isClosed_iUnion_of_finite fun h => ?_
    refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)
    · exact continuous_smul.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_snd)))
    · exact continuous_fst.comp (continuous_fst.comp continuous_snd)
    · exact cgx.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
        continuous_snd)))
    · exact (continuous_const_smul h.1).comp (continuous_fst.comp (continuous_snd.comp
        continuous_snd))
  have hC : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace A hA
  let ψ : (E × Config P k) × (E × Config P k) → (E × E) × (Config P k × Config P k) :=
    fun ab => ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))
  have hψ : Continuous ψ := by fun_prop
  have hopen : IsOpen (ψ ⁻¹' (Prod.snd '' A)ᶜ) := hC.isOpen_compl.preimage hψ
  have hz0 : (z0, z0) ∈ ψ ⁻¹' (Prod.snd '' A)ᶜ := by
    rintro ⟨⟨g, q⟩, hq, hq'⟩
    simp only at hq'
    subst hq'
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq, ψ] at hq
    obtain ⟨⟨h, hne⟩, h1, h2⟩ := hq
    have hg := hfree g z0.1 h1
    subst hg
    rw [gx_one] at h2
    have := perm_free h z0.2 h2.symm
    exact hne this
  obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := isOpen_prod_iff.1 hopen z0 z0 hz0
  let O := u ∩ v
  let gact : G → E × Config P k → E × Config P k := fun g z => (g • z.1, gx g z.2)
  have cg : ∀ g : G, Continuous (gact g) := fun g =>
    (continuous_const_smul g).prodMap (cgx.comp (continuous_const.prodMk continuous_id))
  refine ⟨⋃ g : G, gact g ⁻¹' O, isOpen_iUnion fun g => (hu.inter hv).preimage (cg g),
    Set.mem_iUnion.2 ⟨1, ?_⟩, ?_, ?_⟩
  · show (1 • z0.1, gx 1 z0.2) ∈ O
    rw [one_smul, gx_one]
    exact ⟨hzu, hzv⟩
  · intro g' z hz
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hz
    refine Set.mem_iUnion.2 ⟨g * g'⁻¹, ?_⟩
    show ((g * g'⁻¹) • g' • z.1, gx (g * g'⁻¹) (gx g' z.2)) ∈ O
    rw [smul_smul, gx_mul, inv_mul_cancel_right]
    exact hg
  · intro h z hz hhz
    by_contra hne
    obtain ⟨g1, hg1⟩ := Set.mem_iUnion.1 hz
    obtain ⟨g2, hg2⟩ := Set.mem_iUnion.1 hhz
    have hmem : (gact g2 (z.1, h • z.2), gact g1 z) ∈ ψ ⁻¹' (Prod.snd '' A)ᶜ :=
      huv ⟨hg2.1, hg1.2⟩
    apply hmem
    refine ⟨(g2 * g1⁻¹, ψ (gact g2 (z.1, h • z.2), gact g1 z)), ?_, rfl⟩
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨h⁻¹, inv_ne_one.2 hne⟩, ?_, ?_⟩
    · show (g2 * g1⁻¹) • g1 • z.1 = g2 • z.1
      rw [smul_smul, inv_mul_cancel_right]
    · show gx (g2 * g1⁻¹) (gx g1 z.2) = h⁻¹ • gx g2 (h • z.2)
      rw [gx_mul, inv_mul_cancel_right, gx_comm, smul_smul, inv_mul_cancel, one_smul]

end OMA.X169w7C

namespace OMA.X169w7C

theorem exists_homeo1 (H E Z : Type*) [Group H] [MulAction H Z] [TopologicalSpace E]
    [TopologicalSpace Z] [ContinuousConstSMul H Z] :
    letI : MulAction H (E × Z) := actOnSecond
    ∃ e : Orb H (E × Z) ≃ₜ E × Orb H Z, ∀ a x, e (orbitMk H (a, x)) = (a, orbitMk H x) := by
  letI : MulAction H (E × Z) := actOnSecond
  let f : Orb H (E × Z) → E × Orb H Z := Quotient.lift (fun z => (z.1, orbitMk H z.2)) (by
    rintro ⟨a, x⟩ ⟨b, y⟩ hab
    obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 (Quotient.sound hab)
    change (b, h • y) = (a, x) at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact congrArg (Prod.mk b) ((orb_eq_iff _ _).2 ⟨h, rfl⟩))
  let g : E × Orb H Z → Orb H (E × Z) := fun p => Quotient.lift
    (fun x => orbitMk H (p.1, x)) (by
      intro x y hxy
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 (Quotient.sound hxy)
      show orbitMk H (p.1, x) = orbitMk H (p.1, y)
      rw [orb_eq_iff]
      exact ⟨h, by
        show (p.1, h • y) = (p.1, x)
        rw [hh]⟩) p.2
  have hf : Continuous f := Continuous.quotient_lift
    (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)) _
  have hq : IsQuotientMap (Prod.map id (Quotient.mk (MulAction.orbitRel H Z)) :
      E × Z → E × Orb H Z) :=
    (IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
      MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  have hg : Continuous g := hq.continuous_iff.2 continuous_quot_mk
  have hl : Function.LeftInverse g f := by
    intro t
    induction t using Quotient.inductionOn' with
    | h z => rfl
  have hr : Function.RightInverse g f := by
    rintro ⟨a, q⟩
    induction q using Quotient.inductionOn' with
    | h x => rfl
  exact ⟨⟨⟨f, g, hl, hr⟩, hf, hg⟩, fun a x => rfl⟩

theorem exists_homeo2 (H E Z V : Type*) [Group H] [MulAction H Z] [MulAction H V]
    [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace V]
    [ContinuousConstSMul H Z] [ContinuousConstSMul H V] :
    letI : MulAction H (E × Z) := actOnSecond
    ∃ e : Orb H ((E × Z) × V) ≃ₜ E × Orb H (Z × V),
      ∀ a x v, e (orbitMk H ((a, x), v)) = (a, orbitMk H (x, v)) := by
  letI : MulAction H (E × Z) := actOnSecond
  let f : Orb H ((E × Z) × V) → E × Orb H (Z × V) :=
    Quotient.lift (fun z => (z.1.1, orbitMk H (z.1.2, z.2))) (by
    rintro ⟨⟨a, x⟩, v⟩ ⟨⟨b, y⟩, w⟩ hab
    obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 (Quotient.sound hab)
    change ((b, h • y), h • w) = ((a, x), v) at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
    exact congrArg (Prod.mk b) ((orb_eq_iff _ _).2 ⟨h, rfl⟩))
  let g : E × Orb H (Z × V) → Orb H ((E × Z) × V) := fun p => Quotient.lift
    (fun x => orbitMk H ((p.1, x.1), x.2)) (by
      intro x y hxy
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 (Quotient.sound hxy)
      show orbitMk H ((p.1, x.1), x.2) = orbitMk H ((p.1, y.1), y.2)
      rw [orb_eq_iff]
      exact ⟨h, by
        show ((p.1, h • y.1), h • y.2) = ((p.1, x.1), x.2)
        rw [← hh]
        rfl⟩) p.2
  have hf : Continuous f := Continuous.quotient_lift
    ((continuous_fst.comp continuous_fst).prodMk (continuous_quot_mk.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) _
  have hq : IsQuotientMap (Prod.map id (Quotient.mk (MulAction.orbitRel H (Z × V))) :
      E × (Z × V) → E × Orb H (Z × V)) :=
    (IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
      MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  have hg : Continuous g := hq.continuous_iff.2 (continuous_quot_mk.comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
  have hl : Function.LeftInverse g f := by
    intro t
    induction t using Quotient.inductionOn' with
    | h z => rfl
  have hr : Function.RightInverse g f := by
    rintro ⟨a, q⟩
    induction q using Quotient.inductionOn' with
    | h x => rfl
  exact ⟨⟨⟨f, g, hl, hr⟩, hf, hg⟩, fun a x v => rfl⟩

end OMA.X169w7C

namespace OMA.X169w7C

theorem diag_gen {G E P : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E]
    [TopologicalSpace P] [T2Space P] [MulAction G P] [ContinuousSMul G P]
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) (k : ℕ) : Diagram G E P k := by
  unfold Diagram
  intro X H V Y r hr
  letI : MulAction G X := configAction G P k
  letI : MulAction H (E × X) := actOnSecond
  letI : MulAction H Y := quotientAction (fun (_g : G) (_h : H) (_x : E × X) => rfl)
  have cgx : Continuous (fun p : G × X => gx p.1 p.2) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_smul.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  haveI c2 : ContinuousConstSMul H (E × X) := ⟨fun h => by
    show Continuous fun z : E × X => (z.1, h • z.2)
    exact continuous_fst.prodMk ((continuous_const_smul h).comp continuous_snd)⟩
  haveI c1 : ContinuousConstSMul G X := ⟨fun g => by
    show Continuous fun x : X => gx g x
    exact cgx.comp (continuous_const.prodMk continuous_id)⟩
  have hqG : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G (E × X))) :=
    MulAction.isOpenQuotientMap_quotientMk
  haveI c3 : ContinuousConstSMul H Y := ⟨fun h => by
    refine hqG.isQuotientMap.continuous_iff.2 ?_
    exact continuous_quot_mk.comp (continuous_const_smul h)⟩
  refine ⟨?_, ?_, exists_homeo1 H E X, exists_homeo2 H E X V, ?_, fun z v => rfl⟩
  · apply assoc_of_slice
    intro z
    obtain ⟨U, hUo, hzU, -, hUh⟩ := inv_slice (P := P) hfree k z
    exact ⟨U, hUo, hzU, fun h u hu hhu => hUh h u hu hhu⟩
  · apply assoc_of_slice
    intro y
    induction y using Quotient.inductionOn' with
    | h z =>
    obtain ⟨U, hUo, hzU, hUg, hUh⟩ := inv_slice (P := P) hfree k z
    have hpre : Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹'
        (Quotient.mk (MulAction.orbitRel G (E × X)) '' U) = U := by
      ext w
      constructor
      · rintro ⟨u, hu, huw⟩
        obtain ⟨g, hg⟩ := (orb_eq_iff u w).1 huw
        have := hUg g⁻¹ u hu
        have hw : w = g⁻¹ • u := by rw [← hg, inv_smul_smul]
        rw [hw]
        exact this
      · intro hw
        exact ⟨w, hw, rfl⟩
    refine ⟨Quotient.mk (MulAction.orbitRel G (E × X)) '' U, ?_, ⟨z, hzU, rfl⟩, ?_⟩
    · exact hqG.isQuotientMap.isOpen_preimage.1 (by rw [hpre]; exact hUo)
    · rintro h y ⟨u, hu, rfl⟩ ⟨u', hu', hu'eq⟩
      obtain ⟨g, hg⟩ := (orb_eq_iff u' (h • u)).1 hu'eq
      have hmem : h • u ∈ U := by
        have := hUg g⁻¹ u' hu'
        have hw : h • u = g⁻¹ • u' := by rw [← hg, inv_smul_smul]
        rw [hw]
        exact this
      exact hUh h u hu hmem
  · have hprojc : Continuous (projection H (E × X) V) :=
      (MulAction.isOpenQuotientMap_quotientMk (Γ := H)
        (T := (E × X) × V)).isQuotientMap.continuous_iff.2
        (continuous_quot_mk.comp continuous_fst)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Continuous.subtype_mk
      apply Continuous.prodMk hprojc
      exact (MulAction.isOpenQuotientMap_quotientMk (Γ := H)
        (T := (E × X) × V)).isQuotientMap.continuous_iff.2
        (continuous_quot_mk.comp ((continuous_quot_mk.comp continuous_fst).prodMk
          continuous_snd))
    · intro O hO
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨t, htO, rfl⟩
      induction t using Quotient.inductionOn' with
      | h p =>
      obtain ⟨z0, v0⟩ := p
      have hW : IsOpen (Quotient.mk (MulAction.orbitRel H ((E × X) × V)) ⁻¹' O) :=
        hO.preimage continuous_quot_mk
      obtain ⟨N1, N2, hN1, hN2, hz0, hv0, hN⟩ := isOpen_prod_iff.1 hW z0 v0 htO
      obtain ⟨U, hUo, hzU, hUg, hUh⟩ := inv_slice (P := P) hfree k z0
      let A1 : Set (Orb H (E × X)) := Quotient.mk (MulAction.orbitRel H (E × X)) '' (N1 ∩ U)
      let A2 : Set (Orb H (Y × V)) := Quotient.mk (MulAction.orbitRel H (Y × V)) ''
        ((Quotient.mk (MulAction.orbitRel G (E × X)) '' (N1 ∩ U)) ×ˢ N2)
      have hA1 : IsOpen A1 :=
        MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hN1.inter hUo)
      have hA2 : IsOpen A2 :=
        MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
          ((hqG.isOpenMap _ (hN1.inter hUo)).prod hN2)
      refine ⟨(fun p : OMA.S_mo_241529.Pullback (orbitMap r hr) (projection H Y V) => p.val.1) ⁻¹' A1 ∩
        (fun p : OMA.S_mo_241529.Pullback (orbitMap r hr) (projection H Y V) => p.val.2) ⁻¹' A2, ?_, ?_, ?_⟩
      · rintro ⟨⟨a, t'⟩, hp⟩ ⟨⟨z, hzN, rfl⟩, ⟨⟨y, v⟩, ⟨⟨w, hwN, rfl⟩, hv⟩, rfl⟩⟩
        have hp' : orbitMk H (r z) = orbitMk H (r w) := hp
        obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 hp'
        have hh' : orbitMk G (h • w) = orbitMk G z := hh
        obtain ⟨g, hg⟩ := (orb_eq_iff _ _).1 hh'
        have hmem : h • w ∈ U := by
          rw [← hg]
          exact hUg g z hzN.2
        have h1 := hUh h w hwN.2 hmem
        subst h1
        have hrw : r w = r z := by
          have := hh
          rwa [one_smul] at this
        refine ⟨orbitMk H (z, v), hN ⟨hzN.1, hv⟩, Subtype.ext ?_⟩
        show (orbitMk H z, orbitMk H (r z, v)) = (orbitMk H z, orbitMk H (r w, v))
        rw [hrw]
      · exact (hA1.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (hA2.preimage (continuous_snd.comp continuous_subtype_val))
      · exact ⟨⟨z0, ⟨hz0, hzU⟩, rfl⟩, ⟨(r z0, v0), ⟨⟨z0, ⟨hz0, hzU⟩, rfl⟩, hv0⟩, rfl⟩⟩
    · intro t t' htt
      induction t using Quotient.inductionOn' with
      | h p =>
      induction t' using Quotient.inductionOn' with
      | h p' =>
      obtain ⟨z, v⟩ := p
      obtain ⟨z', v'⟩ := p'
      have h1 : orbitMk H z = orbitMk H z' := congrArg (fun q => q.val.1) htt
      have h2 : orbitMk H (r z, v) = orbitMk H (r z', v') := congrArg (fun q => q.val.2) htt
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 h1
      obtain ⟨h', hh'⟩ := (orb_eq_iff _ _).1 h2
      simp only [Prod.smul_mk, Prod.mk.injEq] at hh'
      have h3 : orbitMk G (h' • z') = orbitMk G (h • z') := by
        rw [hh]
        exact hh'.1
      obtain ⟨g, hg⟩ := (orb_eq_iff _ _).1 h3
      have hg1 : g • z'.1 = z'.1 := congrArg Prod.fst hg
      have := hfree g _ hg1
      subst this
      rw [one_smul] at hg
      have hx : h • z'.2 = h' • z'.2 := congrArg Prod.snd hg
      have h4 : h'⁻¹ * h = 1 := perm_free _ z'.2 (by rw [mul_smul, hx, inv_smul_smul])
      have hhh : h' = h := inv_mul_eq_one.1 h4
      subst hhh
      show orbitMk H (z, v) = orbitMk H (z', v')
      rw [orb_eq_iff]
      exact ⟨h', by rw [Prod.smul_mk, hh, hh'.2]⟩
    · rintro ⟨⟨a, t⟩, hat⟩
      induction a using Quotient.inductionOn' with
      | h z =>
      induction t using Quotient.inductionOn' with
      | h p =>
      obtain ⟨y, v⟩ := p
      induction y using Quotient.inductionOn' with
      | h w =>
      have hat' : orbitMk H (r z) = orbitMk H (r w) := hat
      obtain ⟨h, hh⟩ := (orb_eq_iff _ _).1 hat'
      refine ⟨orbitMk H (z, h • v), Subtype.ext ?_⟩
      show (orbitMk H z, orbitMk H (r z, h • v)) = (orbitMk H z, orbitMk H (r w, v))
      congr 1
      rw [orb_eq_iff]
      exact ⟨h, by
        show (h • r w, h • v) = (r z, h • v)
        rw [hh]⟩

theorem sol : ∀ (G E : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E]
      [MulAction G RealProjectivePlane] [ContinuousSMul G RealProjectivePlane],
      (∀ (g : G) (e : E), g • e = e → g = 1) →
      ∀ k : ℕ, Diagram G E RealProjectivePlane k := by
  intro G E _ _ _ _ _ _ _ _ _ hfree k
  exact diag_gen hfree k

end OMA.X169w7C

theorem OMA.solution : type_of% @OMA.S_mo_241529.main := OMA.X169w7C.sol
