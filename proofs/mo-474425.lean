import OMAStatements.S_mo_474425
import Mathlib
-- Credit: @pankajarm
open scoped unitInterval
open WeakDual
open scoped unitInterval
open Real

namespace OMA.P474425

/-- Parametrisation of the circle by the unit interval. -/
noncomputable def eI : C(I, Circle) :=
  Circle.exp.comp ⟨fun t : I => 2 * π * (t : ℝ), by fun_prop⟩

theorem eI_apply (t : I) : eI t = Circle.exp (2 * π * (t : ℝ)) := rfl

theorem eI_zero : eI 0 = 1 := by simp [eI_apply]

theorem eI_one : eI 1 = 1 := by simp [eI_apply]

theorem no_contraction (h : C(I × Circle, Circle)) (h0 : ∀ w, h (0, w) = 1)
    (h1 : ∀ w, h (1, w) = w) : False := by
  have cov := Circle.isCoveringMap_exp
  let K : C(I × I, Circle) := ⟨fun p => h (p.2, eI p.1), by fun_prop⟩
  let γ : C(I, Circle) := ⟨fun s => h (s, 1), by fun_prop⟩
  have γ0 : γ 0 = Circle.exp 0 := by simp [γ, h0, Circle.exp_zero]
  let f := cov.liftPath γ 0 γ0
  have hf : ∀ s, Circle.exp (f s) = h (s, 1) := fun s =>
    (congr_fun (cov.liftPath_lifts γ 0 γ0) s)
  have H_0 : ∀ a, K (0, a) = Circle.exp (f a) := by
    intro a; rw [hf]; simp [K, eI_zero]
  let Λ := cov.liftHomotopy K f H_0
  have hΛ : ∀ t s, Circle.exp (Λ (t, s)) = h (s, eI t) := fun t s =>
    congr_fun (cov.liftHomotopy_lifts K f H_0) (t, s)
  let d : I → ℝ := fun s => Λ (1, s) - Λ (0, s)
  have hd : Continuous d := by
    have := Λ.continuous
    fun_prop
  have d0 : d 0 = 0 := by
    have := cov.eq_of_comp_eq (g₁ := fun t : I => Λ (t, 0)) (g₂ := fun _ : I => Λ (0, 0))
      (by fun_prop) continuous_const (by ext t; simp only [Function.comp_apply, hΛ, h0]) 0 rfl
    have := congr_fun this 1
    simp only [d]; rw [this, sub_self]
  have d1 : d 1 = 2 * π := by
    have := cov.eq_of_comp_eq (g₁ := fun t : I => Λ (t, 1))
      (g₂ := fun t : I => Λ (0, 1) + 2 * π * (t : ℝ))
      (by fun_prop) (by fun_prop) (by
        ext t
        simp only [Function.comp_apply, hΛ, h1, Circle.exp_add, eI_apply, eI_zero]
        simp) 0 (by simp)
    have := congr_fun this 1
    simp only [d]; rw [this]; simp
  have hmem : π ∈ Set.Icc (d 0) (d 1) := by
    rw [d0, d1]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) 1 hd hmem
  have he : Circle.exp (Λ (1, s)) = Circle.exp (Λ (0, s)) := by
    rw [hΛ, hΛ, eI_one, eI_zero]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
  have : (Λ (1, s) - Λ (0, s)) = π := hs
  have h2 : ((2 * m - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  have h3 : (2 * m - 1 : ℤ) = 0 := by
    have := mul_eq_zero.mp h2
    rcases this with h | h
    · exact_mod_cast h
    · exact absurd h Real.pi_ne_zero
  omega

end OMA.P474425

namespace OMA.P474425

theorem eI_surj : Function.Surjective eI := by
  intro z
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Set.Ioc (-π) π, Circle.exp θ = z :=
    Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  have hp := Real.pi_pos
  rcases le_or_gt 0 θ with h | h
  · refine ⟨⟨θ / (2 * π), ?_, ?_⟩, ?_⟩
    · positivity
    · rw [div_le_one (by positivity)]; linarith [hθ.2]
    · rw [eI_apply]; congr 1; simp only; field_simp
  · refine ⟨⟨θ / (2 * π) + 1, ?_, ?_⟩, ?_⟩
    · have : -π / (2 * π) < θ / (2 * π) := by
        apply div_lt_div_of_pos_right hθ.1 (by positivity)
      have h2 : -π / (2 * π) = -1/2 := by field_simp
      linarith
    · have : θ / (2 * π) < 0 := div_neg_of_neg_of_pos h (by positivity)
      linarith
    · rw [eI_apply]
      show Circle.exp (2 * π * (θ / (2 * π) + 1)) = _
      rw [show 2 * π * (θ / (2 * π) + 1) = θ + 2 * π by field_simp]
      exact Circle.exp_add_two_pi θ

theorem eI_eq {t t' : I} (h : eI t = eI t') :
    t = t' ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  rw [eI_apply, eI_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hp := Real.pi_pos
  have hm' : (t : ℝ) = t' + m := by
    have : 2 * π * ((t : ℝ) - t' - m) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  have ht0 := t.2.1; have ht1 := t.2.2; have ht0' := t'.2.1; have ht1' := t'.2.2
  have hle : (m : ℝ) ≤ 1 := by linarith
  have hge : (-1 : ℝ) ≤ m := by linarith
  have hle' : m ≤ 1 := by exact_mod_cast hle
  have hge' : -1 ≤ m := by exact_mod_cast hge
  have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl | rfl
  · right
    push_cast at hm'
    refine ⟨Or.inl (Subtype.ext ?_), Or.inr (Subtype.ext ?_)⟩
    · rw [Set.Icc.coe_zero]; linarith
    · rw [Set.Icc.coe_one]; linarith
  · left; push_cast at hm'; exact Subtype.ext (by simpa using hm')
  · right
    push_cast at hm'
    refine ⟨Or.inr (Subtype.ext ?_), Or.inl (Subtype.ext ?_)⟩
    · rw [Set.Icc.coe_one]; linarith
    · rw [Set.Icc.coe_zero]; linarith

theorem descend {T : Type*} [TopologicalSpace T] (G : C(I × I, T))
    (hG : ∀ s, G (s, 0) = G (s, 1)) :
    ∃ G' : C(I × Circle, T), ∀ s t, G' (s, eI t) = G (s, t) := by
  let q : I × I → I × Circle := fun p => (p.1, eI p.2)
  have hqc : Continuous q := by fun_prop
  have hqs : Function.Surjective q := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := eI_surj z
    exact ⟨(s, t), rfl⟩
  have hQ : Topology.IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous hqs hqc
  have wd : ∀ p p', q p = q p' → G p = G p' := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [q, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have e01 : ∀ u : I, (u = 0 ∨ u = 1) → G (s, u) = G (s, 0) := by
      rintro u (rfl | rfl)
      · rfl
      · exact (hG s).symm
    rcases eI_eq h with rfl | ⟨h1, h2⟩
    · rfl
    · rw [e01 t h1, e01 t' h2]
  let g : I × Circle → T := fun z => G (Function.surjInv hqs z)
  have hg : g ∘ q = G := by
    funext p
    exact wd _ _ (Function.surjInv_eq hqs (q p))
  have hgc : Continuous g := by
    rw [hQ.continuous_iff, hg]; exact G.continuous
  exact ⟨⟨g, hgc⟩, fun s t => congr_fun hg (s, t)⟩

section Loops

variable {X : Type*} [TopologicalSpace X] (x : X)

/-- The loop in `X` obtained from a based map of the circle. -/
noncomputable def toPath (f : C(Circle, X)) (hf : f 1 = x) : Path x x where
  toContinuousMap := f.comp eI
  source' := by simp [eI_zero, hf]
  target' := by simp [eI_one, hf]

theorem toPath_apply (f : C(Circle, X)) (hf : f 1 = x) (t : I) :
    toPath x f hf t = f (eI t) := rfl

theorem loop_surj (γ : Path x x) : ∃ f : C(Circle, X), ∃ hf : f 1 = x, toPath x f hf = γ := by
  obtain ⟨G', hG'⟩ := descend (T := X) ⟨fun p => γ p.2, by fun_prop⟩ (by simp)
  let f : C(Circle, X) := G'.comp ⟨fun z => ((0 : I), z), by fun_prop⟩
  have hf : f 1 = x := by
    have := hG' 0 0
    simp only [ContinuousMap.coe_mk, Path.source] at this
    rw [← eI_zero]; exact this
  refine ⟨f, hf, ?_⟩
  ext t
  rw [toPath_apply]
  exact hG' 0 t

theorem loop_homotopic (f g : C(Circle, X)) (hf : f 1 = x) (hg : g 1 = x) :
    (toPath x f hf).Homotopic (toPath x g hg) ↔
      ∃ Γ : C(I × Circle, X), (∀ z, Γ (0, z) = f z) ∧ (∀ z, Γ (1, z) = g z) ∧
        ∀ s, Γ (s, 1) = x := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨G', hG'⟩ := descend (T := X) F.toContinuousMap (by
      intro s
      show F (s, 0) = F (s, 1)
      rw [F.source, F.target])
    refine ⟨G', ?_, ?_, ?_⟩
    · intro z
      obtain ⟨t, rfl⟩ := eI_surj z
      rw [hG']
      show F (0, t) = _
      rw [F.apply_zero]; rfl
    · intro z
      obtain ⟨t, rfl⟩ := eI_surj z
      rw [hG']
      show F (1, t) = _
      rw [F.apply_one]; rfl
    · intro s
      rw [← eI_zero, hG']
      exact F.source s
  · rintro ⟨Γ, h0, h1, hb⟩
    refine ⟨{ toFun := fun p => Γ (p.1, eI p.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun t => by simp [h0, toPath_apply]
              map_one_left := fun t => by simp [h1, toPath_apply]
              prop' := ?_ }⟩
    intro s t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    have he : eI t = 1 := by rcases ht with rfl | rfl; exacts [eI_zero, eI_one]
    simp [he, hb, toPath_apply, hf]

end Loops

end OMA.P474425

namespace OMA.P474425

open CategoryTheory

theorem map_bij {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (h : C(X, Y)) x) := by
  have hFG : FundamentalGroupoid.map (h : C(X, Y)) ⋙ FundamentalGroupoid.map (h.symm : C(Y, X)) =
      𝟭 _ := by
    rw [← FundamentalGroupoid.map_comp,
      show (h.symm : C(Y, X)).comp (h : C(X, Y)) = ContinuousMap.id X by ext; simp,
      FundamentalGroupoid.map_id]
  have hGF : FundamentalGroupoid.map (h.symm : C(Y, X)) ⋙ FundamentalGroupoid.map (h : C(X, Y)) =
      𝟭 _ := by
    rw [← FundamentalGroupoid.map_comp,
      show (h : C(X, Y)).comp (h.symm : C(Y, X)) = ContinuousMap.id Y by ext; simp,
      FundamentalGroupoid.map_id]
  let e : FundamentalGroupoid X ≌ FundamentalGroupoid Y :=
    CategoryTheory.Equivalence.mk (FundamentalGroupoid.map (h : C(X, Y))) (FundamentalGroupoid.map (h.symm : C(Y, X)))
      (eqToIso hFG.symm) (eqToIso hGF)
  have ff : (FundamentalGroupoid.map (h : C(X, Y))).FullyFaithful := e.fullyFaithfulFunctor
  constructor
  · intro p q hpq
    exact ff.map_injective hpq
  · intro r
    exact ⟨ff.preimage r, ff.map_preimage r⟩

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
noncomputable def homeoPi1 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (h x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (h : C(X, Y)) x) (map_bij h x)

theorem homeoPi1_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (x : X) (p : FundamentalGroup X x) : homeoPi1 h x p = FundamentalGroup.map (h : C(X, Y)) x p :=
  rfl

theorem homeoPi1' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (x : X) (y : Y) (hxy : h x = y) : Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) := by
  subst hxy; exact ⟨homeoPi1 h x⟩

end OMA.P474425

namespace OMA.P474425

open OMA.S_mo_474425

section Chars

variable {A : Type*} [CStarAlgebra A] {Y : Type*} [TopologicalSpace Y]

theorem evalCont (b : A) : Continuous fun χ : characterSpace ℂ A => χ b :=
  (WeakDual.eval_continuous b).comp continuous_subtype_val

theorem contCh {T : Type*} [TopologicalSpace T] {f : T → characterSpace ℂ A}
    (h : ∀ b, Continuous fun t => f t b) : Continuous f :=
  continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval h)

/-- The character at a point attached to a homomorphism into a function algebra. -/
noncomputable def charOf (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm ((ContinuousMap.evalAlgHom ℂ ℂ y).comp φ.toAlgHom)

theorem charOf_apply (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) (b : A) : charOf φ y b = φ b y := rfl

/-- The map to the character space attached to a homomorphism into a function algebra. -/
noncomputable def loopOf (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) : C(Y, characterSpace ℂ A) :=
  ⟨charOf φ, contCh fun b => (φ b).continuous⟩

theorem loopOf_apply (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) (b : A) : loopOf φ y b = φ b y := rfl

/-- The homomorphism into a function algebra attached to a map to the character space. -/
noncomputable def homOf (Γ : C(Y, characterSpace ℂ A)) : A →⋆ₐ[ℂ] C(Y, ℂ) where
  toFun b := ⟨fun y => Γ y b, (evalCont b).comp Γ.continuous⟩
  map_one' := by ext y; simp
  map_mul' x z := by ext y; simp
  map_zero' := by ext y; simp
  map_add' x z := by ext y; simp
  commutes' r := by ext y; simp [AlgHomClass.commutes]
  map_star' x := by ext y; simp [map_star]

theorem homOf_apply (Γ : C(Y, characterSpace ℂ A)) (b : A) (y : Y) : homOf Γ b y = Γ y b := rfl

theorem loopOf_homOf (Γ : C(Y, characterSpace ℂ A)) : loopOf (homOf Γ) = Γ := by
  ext y : 1
  exact CharacterSpace.ext fun b => rfl

end Chars

theorem toPath_congr {X : Type*} [TopologicalSpace X] (x : X) {f g : C(Circle, X)} (h : f = g)
    (hf : f 1 = x) (hg : g 1 = x) : toPath x f hf = toPath x g hg := by
  subst h; rfl

theorem part2 (A : Type*) [CStarAlgebra A] (a : characterSpace ℂ A) :
    ∃ encode : BasedHom a (1 : Circle) → AlgebraFundamentalGroup a,
        Function.Surjective encode ∧
        ∀ φ ψ, encode φ = encode ψ ↔ BasedHomotopic φ ψ := by
  have hb : ∀ φ : BasedHom a (1 : Circle), loopOf φ.val 1 = a := fun φ =>
    CharacterSpace.ext fun b => φ.2 b
  refine ⟨fun φ => FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (toPath a (loopOf φ.val) (hb φ))), ?_, ?_⟩
  · intro p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
    obtain ⟨f, hf, rfl⟩ := loop_surj a γ
    refine ⟨⟨homOf f, fun b => by rw [homOf_apply, hf]⟩, ?_⟩
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    rw [toPath_congr a (loopOf_homOf f)]
  · intro φ ψ
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _ ↔ _
    rw [Path.Homotopic.Quotient.eq, loop_homotopic]
    constructor
    · rintro ⟨Γ, h0, h1, hs⟩
      refine ⟨homOf Γ, fun b z => ?_, fun b z => ?_, fun b t => ?_⟩
      · rw [homOf_apply, h0, loopOf_apply]
      · rw [homOf_apply, h1, loopOf_apply]
      · rw [homOf_apply, hs]
    · rintro ⟨H, h0, h1, hs⟩
      refine ⟨loopOf H, fun z => ?_, fun z => ?_, fun s => ?_⟩
      · exact CharacterSpace.ext fun b => by rw [loopOf_apply, loopOf_apply, h0]
      · exact CharacterSpace.ext fun b => by rw [loopOf_apply, loopOf_apply, h1]
      · exact CharacterSpace.ext fun b => by rw [loopOf_apply, hs]

end OMA.P474425

namespace OMA.P474425

open OMA.S_mo_474425

theorem part1 : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X),
      Nonempty (FundamentalGroup X x ≃*
        AlgebraFundamentalGroup (CharacterSpace.homeoEval X ℂ x)) :=
  fun X _ _ _ x => ⟨homeoPi1 (CharacterSpace.homeoEval X ℂ) x⟩

theorem ex_loop (γ : Path (examplePoint : ExampleSpace) examplePoint) :
    γ.Homotopic (Path.refl _) := by
  have hr : Set.range γ ⊆ Set.range (Sum.inl : I → I ⊕ Circle) :=
    (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inl
      ⟨γ 0, ⟨0, rfl⟩, by rw [γ.source]; exact ⟨0, rfl⟩⟩
  let g : C(I ⊕ Circle, I) := ⟨Sum.elim id (fun _ => 0), by fun_prop⟩
  have hg : ∀ t, Sum.inl (g (γ t)) = γ t := by
    intro t
    obtain ⟨a, ha⟩ := hr ⟨t, rfl⟩
    rw [← ha]; rfl
  let γ' : Path (0 : I) 0 :=
    { toContinuousMap := g.comp γ.toContinuousMap
      source' := by
        show Sum.elim id (fun _ => 0) (γ 0) = 0
        rw [γ.source]; rfl
      target' := by
        show Sum.elim id (fun _ => 0) (γ 1) = 0
        rw [γ.target]; rfl }
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h1 : γ'.Homotopic (Path.refl 0) := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h1.map (⟨Sum.inl, continuous_inl⟩ : C(I, I ⊕ Circle))
  have e1 : γ'.map (f := (⟨Sum.inl, continuous_inl⟩ : C(I, I ⊕ Circle))) (by fun_prop) = γ := by
    ext t; exact hg t
  have e2 : (Path.refl (0 : I)).map (f := (⟨Sum.inl, continuous_inl⟩ : C(I, I ⊕ Circle)))
      (by fun_prop) = Path.refl examplePoint := by
    ext t; rfl
  rw [e1, e2] at h2
  exact h2

theorem ex_subsingleton : Subsingleton (FundamentalGroup ExampleSpace examplePoint) := by
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with
  | mk δ =>
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.Homotopic.Quotient.eq]
  exact (ex_loop γ).trans (ex_loop δ).symm

/-- The coordinate function of the circle. -/
noncomputable def zfun : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩

theorem part3 :
    (Subsingleton (AlgebraFundamentalGroup (CharacterSpace.homeoEval ExampleSpace ℂ examplePoint)) ∧
      ∃ φ ψ : BasedHom (CharacterSpace.homeoEval Circle ℂ 1) examplePoint,
        ¬ BasedHomotopic φ ψ) := by
  refine ⟨?_, ?_⟩
  · haveI := ex_subsingleton
    exact (homeoPi1 (CharacterSpace.homeoEval ExampleSpace ℂ) examplePoint).symm.toEquiv.subsingleton
  · let f0 : C(ExampleSpace, Circle) := ContinuousMap.const _ 1
    let f1 : C(ExampleSpace, Circle) := ⟨Sum.elim (fun _ => 1) id, by fun_prop⟩
    refine ⟨⟨ContinuousMap.compStarAlgHom' ℂ ℂ f0, fun b => rfl⟩,
      ⟨ContinuousMap.compStarAlgHom' ℂ ℂ f1, fun b => rfl⟩, ?_⟩
    rintro ⟨H, h0, h1, -⟩
    have hmem : ∀ p, H zfun p ∈ Submonoid.unitSphere ℂ := by
      intro p
      have hs := AlgHom.apply_mem_spectrum
        ((ContinuousMap.evalAlgHom ℂ ℂ p).comp H.toAlgHom) zfun
      rw [ContinuousMap.spectrum_eq_range] at hs
      obtain ⟨z, hz⟩ := hs
      have : H zfun p = zfun z := hz.symm
      rw [this]
      exact z.2
    let h : C(I × Circle, Circle) :=
      ⟨fun q => ⟨H zfun (q.1, Sum.inr q.2), hmem _⟩,
        Continuous.subtype_mk ((H zfun).continuous.comp (by fun_prop)) _⟩
    refine no_contraction h (fun w => ?_) (fun w => ?_)
    · apply Subtype.ext
      show H zfun (0, Sum.inr w) = 1
      rw [h0]; rfl
    · apply Subtype.ext
      show H zfun (1, Sum.inr w) = w
      rw [h1]; rfl

end OMA.P474425

namespace OMA.P474425

open OMA.S_mo_474425

/-- Factor an algebra map to the scalars through a surjection. -/
noncomputable def factor {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (q : A →ₐ[ℂ] B) (hq : Function.Surjective q) (ψ : A →ₐ[ℂ] ℂ)
    (h : ∀ u v, q u = q v → ψ u = ψ v) : B →ₐ[ℂ] ℂ where
  toFun b := ψ (Function.surjInv hq b)
  map_one' := by
    rw [h _ 1 (by rw [Function.surjInv_eq hq, map_one]), map_one]
  map_mul' b c := by
    rw [h _ (Function.surjInv hq b * Function.surjInv hq c)
      (by rw [map_mul, Function.surjInv_eq hq, Function.surjInv_eq hq, Function.surjInv_eq hq]), map_mul]
  map_zero' := by
    rw [h _ 0 (by rw [Function.surjInv_eq hq, map_zero]), map_zero]
  map_add' b c := by
    rw [h _ (Function.surjInv hq b + Function.surjInv hq c)
      (by rw [map_add, Function.surjInv_eq hq, Function.surjInv_eq hq, Function.surjInv_eq hq]), map_add]
  commutes' r := by
    rw [h _ (algebraMap ℂ A r) (by rw [Function.surjInv_eq hq, AlgHom.commutes]), AlgHom.commutes]

theorem factor_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (q : A →ₐ[ℂ] B) (hq : Function.Surjective q) (ψ : A →ₐ[ℂ] ℂ)
    (h : ∀ u v, q u = q v → ψ u = ψ v) (u : A) : factor q hq ψ h (q u) = ψ u :=
  h _ _ (Function.surjInv_eq hq (q u))

section Comm

variable (A : Type*) [CStarAlgebra A]

theorem cci_closed : IsClosed (closedCommutatorIdeal A : Set A) := by
  have : (closedCommutatorIdeal A : Set A) =
      ⋂ J ∈ {J : TwoSidedIdeal A | IsClosed (J : Set A) ∧ ∀ x y : A, x * y - y * x ∈ J},
        (J : Set A) := by
    ext x
    rw [SetLike.mem_coe, closedCommutatorIdeal, TwoSidedIdeal.mem_sInf, Set.mem_iInter₂]
    rfl
  rw [this]
  exact isClosed_biInter fun J hJ => hJ.1

theorem comm_mem (x y : A) : x * y - y * x ∈ closedCommutatorIdeal A := by
  rw [closedCommutatorIdeal, TwoSidedIdeal.mem_sInf]
  exact fun _ hJ => hJ.2 x y

theorem kills (ψ : characterSpace ℂ A) (x : A) (hx : x ∈ closedCommutatorIdeal A) : ψ x = 0 := by
  rw [closedCommutatorIdeal, TwoSidedIdeal.mem_sInf] at hx
  have := hx (TwoSidedIdeal.ker ψ) ⟨?_, ?_⟩
  · exact (TwoSidedIdeal.mem_ker ψ).mp this
  · have : (TwoSidedIdeal.ker ψ : Set A) = ψ ⁻¹' {0} := by
      ext y; rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]; rfl
    rw [this]
    exact isClosed_singleton.preimage (map_continuous ψ)
  · intro u v
    rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]

theorem ab_surj : Function.Surjective (abelianizationMap A) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

theorem ab_eq (u v : A) : abelianizationMap A u = abelianizationMap A v ↔
    u - v ∈ closedCommutatorIdeal A := by
  show Ideal.Quotient.mk _ u = Ideal.Quotient.mk _ v ↔ _
  rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal]

theorem wd (ψ : characterSpace ℂ A) (u v : A)
    (h : abelianizationMap A u = abelianizationMap A v) :
    CharacterSpace.equivAlgHom ψ u = CharacterSpace.equivAlgHom ψ v := by
  rw [ab_eq] at h
  have := kills A ψ _ h
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- Characters of the abelianization are characters of the algebra. -/
noncomputable def abEquiv : AbelianizationCharacter A ≃ characterSpace ℂ A where
  toFun χ := CharacterSpace.equivAlgHom.symm (χ.toAlgHom.comp (abelianizationMap A))
  invFun ψ := ⟨factor (abelianizationMap A) (ab_surj A) (CharacterSpace.equivAlgHom ψ) (wd A ψ)⟩
  left_inv χ := by
    cases χ with
    | mk χ =>
    show (⟨_⟩ : AbelianizationCharacter A) = ⟨χ⟩
    congr 1
    apply AlgHom.ext
    intro z
    obtain ⟨u, rfl⟩ := ab_surj A z
    rw [factor_apply]
    rfl
  right_inv ψ := by
    apply CharacterSpace.ext
    intro x
    show factor (abelianizationMap A) (ab_surj A) (CharacterSpace.equivAlgHom ψ) (wd A ψ)
      (abelianizationMap A x) = ψ x
    exact factor_apply _ _ _ _ x

/-- The homeomorphism between characters of the abelianization and characters. -/
noncomputable def abHomeo : AbelianizationCharacter A ≃ₜ characterSpace ℂ A where
  toEquiv := abEquiv A
  continuous_toFun := contCh fun x =>
    (continuous_apply (abelianizationMap A x)).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro z
    obtain ⟨u, rfl⟩ := ab_surj A z
    have : (fun ψ : characterSpace ℂ A => ((abEquiv A).symm ψ).toAlgHom (abelianizationMap A u)) =
        fun ψ => ψ u := by
      funext ψ
      exact factor_apply _ _ _ (wd A ψ) u
    exact this ▸ evalCont u

theorem part4 :
      IsClosed (closedCommutatorIdeal A : Set A) ∧
      (∀ x y : Abelianization A, x * y = y * x) ∧
      (∃ e : AbelianizationCharacter A ≃ₜ characterSpace ℂ A,
        (∀ χ x, e χ x = χ.toAlgHom (abelianizationMap A x)) ∧
        ∀ a : characterSpace ℂ A, ∃ a₀ : AbelianizationCharacter A,
          e a₀ = a ∧ Nonempty (FundamentalGroup (AbelianizationCharacter A) a₀ ≃*
            AlgebraFundamentalGroup a)) ∧
      (Subsingleton (Abelianization A) → IsEmpty (characterSpace ℂ A)) := by
  refine ⟨cci_closed A, ?_, ⟨abHomeo A, fun χ x => rfl, fun a =>
    ⟨(abHomeo A).symm a, (abHomeo A).apply_symm_apply a,
      homeoPi1' (abHomeo A) _ a ((abHomeo A).apply_symm_apply a)⟩⟩, ?_⟩
  · intro x y
    obtain ⟨u, rfl⟩ := ab_surj A x
    obtain ⟨v, rfl⟩ := ab_surj A y
    rw [← map_mul, ← map_mul, ab_eq]
    exact comm_mem A u v
  · intro hs
    refine ⟨fun ψ => ?_⟩
    have := wd A ψ 1 0 (Subsingleton.elim _ _)
    rw [map_one, map_zero] at this
    exact one_ne_zero this

end Comm

theorem part5 (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] (q : A →⋆ₐ[ℂ] B)
    (hq : Function.Surjective q)
    (hk : RingHom.ker q.toAlgHom.toRingHom = (closedCommutatorIdeal A).asIdeal) :
      ∃ e : characterSpace ℂ B ≃ₜ characterSpace ℂ A,
        (∀ χ x, e χ x = χ (q x)) ∧
        ∀ b : characterSpace ℂ B,
          ∃ E : AlgebraFundamentalGroup b ≃* AlgebraFundamentalGroup (e b),
            ∀ p : AlgebraFundamentalGroup b,
              E p = FundamentalGroup.map (e : C(characterSpace ℂ B, characterSpace ℂ A)) b p := by
  have hq' : Function.Surjective q.toAlgHom := hq
  have w : ∀ ψ : characterSpace ℂ A, ∀ u v, q.toAlgHom u = q.toAlgHom v →
      CharacterSpace.equivAlgHom ψ u = CharacterSpace.equivAlgHom ψ v := by
    intro ψ u v h
    have hm : u - v ∈ RingHom.ker q.toAlgHom.toRingHom := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact h
    rw [hk, TwoSidedIdeal.mem_asIdeal] at hm
    have := kills A ψ _ hm
    rw [map_sub, sub_eq_zero] at this
    exact this
  let eq : characterSpace ℂ B ≃ characterSpace ℂ A :=
    { toFun := fun χ => CharacterSpace.equivAlgHom.symm
        ((CharacterSpace.equivAlgHom χ).comp q.toAlgHom)
      invFun := fun ψ => CharacterSpace.equivAlgHom.symm
        (factor q.toAlgHom hq' (CharacterSpace.equivAlgHom ψ) (w ψ))
      left_inv := fun χ => by
        apply CharacterSpace.ext
        intro b
        obtain ⟨u, rfl⟩ := hq b
        exact factor_apply q.toAlgHom hq' (CharacterSpace.equivAlgHom
          (CharacterSpace.equivAlgHom.symm ((CharacterSpace.equivAlgHom χ).comp q.toAlgHom)))
          (w _) u
      right_inv := fun ψ => by
        apply CharacterSpace.ext
        intro x
        show factor q.toAlgHom hq' _ (w ψ) (q.toAlgHom x) = ψ x
        exact factor_apply q.toAlgHom hq' _ _ x }
  let e : characterSpace ℂ B ≃ₜ characterSpace ℂ A :=
    { toEquiv := eq
      continuous_toFun := contCh fun x => evalCont (q x)
      continuous_invFun := by
        apply contCh
        intro b
        obtain ⟨u, rfl⟩ := hq b
        have : (fun ψ : characterSpace ℂ A => eq.symm ψ (q u)) = fun ψ => ψ u := by
          funext ψ
          show factor q.toAlgHom hq' _ (w ψ) (q.toAlgHom u) = ψ u
          exact factor_apply q.toAlgHom hq' _ _ u
        exact this ▸ evalCont u }
  exact ⟨e, fun χ x => rfl, fun b => ⟨homeoPi1 e b, fun p => homeoPi1_apply e b p⟩⟩

end OMA.P474425

theorem OMA.solution : type_of% @OMA.S_mo_474425.main :=
  ⟨OMA.P474425.part1, OMA.P474425.part2, OMA.P474425.part3, OMA.P474425.part4,
    OMA.P474425.part5⟩
