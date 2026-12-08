import OMAStatements.S_mo_172414
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Disproof of MathOverflow 172414

We refute `OMA.S_mo_172414.main`: for every prime `p` and every field extension `k / 𝔽_p`
containing a transcendental element `t`, the Weil restriction `Res_{k / 𝔽_p} (ℙ¹_k)` is not
representable by a (strict) ind-scheme over `𝔽_p`.

## Proof outline
1. Filtered colimit surjectivity/injectivity on affine schemes (universe-polymorphic via
   `ULift Bool` cocones) and lifting across injective ring homomorphisms via pullback of closed
   immersions (`closed_lift_of_domain_map`).
2. Two-parameter family `[1 - u ⊗ t : 1 - u ⊗ t + v ⊗ 1]` defined whenever `u^N ∈ (v)`
   (`span_one_sub_ut_v_eq_top`, `weilPt`).
3. Choosing a stage `X_i` carrying the generic family over `H = Spec 𝔽_p[u, v, v⁻¹]`, lifting the
   curve `(0, v)` over `𝔽_p[v]`, and picking an affine open `Spec A ⟶ X_i` around the image of
   `[1 : 1]` (`step_basepoint`).
4. Lifting arbitrary local integral domain probes `(O, σ)` with `σ(v) ≠ 0`, `σ(u), σ(v) ∈ m_O`,
   and `σ(u)^N ∈ (σ(v))` into `Spec A` (`step_lift_to_V`).
5. Comparing the blowup probe `O₀ = 𝔽_p[w, v]_{(w, v)}` (`(u, v) = (w v, v)`) against curve probes
   `𝔽_p[X]_{(X)}` (`(X, X^N)`) and valuation subrings `B ⊂ 𝔽_p(u, v)` (`mvPoly_four_ideal_ne_top`,
   `mvPoly_two_regular_at_origin`) to show `ψ : A →+* 𝔽_p(u, v)` lands in `𝔽_p[u, v]_{(u, v)}`.
6. Base-changing to `k[u, v]_{(u - t⁻¹, v)}` (well-defined because `t` is transcendental) and
   extracting an impossible local ratio for `(1 - u t, 1 - u t + v)` (`local_proj_extract_aux`,
   `mvPoly_two_no_extension`).
7. Positive non-vacuity sanity check: `projLine_isIndScheme_self` verifies `IsIndScheme` holds for
   `k = 𝔽_p` (and hence the definition is non-vacuous).
8. Instantiating at `p = 2` and `k = ULift (AlgebraicClosure (FractionRing (Polynomial (ZMod 2))))`
   (`perfectField_algClosure_charP`, `transcendental_fracPoly_X`, `OMA.disproof`).
-/

section ProofBody

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

universe u v w

/-! ### Section 1: Universe-polymorphic filtered colimit and closed-immersion lift lemmas -/

private lemma exists_rep_of_isColimit {I : Type v} [Category.{w} I]
    {G : I ⥤ Type u} {c : Limits.Cocone G} (hc : Limits.IsColimit c) (y : c.pt) :
    ∃ (i : I) (x : G.obj i), c.ι.app i x = y := by
  classical
  let s : Limits.Cocone G :=
    { pt := ULift.{u} Bool
      ι := { app := fun _ => TypeCat.ofHom (fun _ => ULift.up true) } }
  let f₁ : c.pt ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ => ULift.up true)
  let f₂ : c.pt ⟶ ULift.{u} Bool := TypeCat.ofHom (fun z =>
    ULift.up (if ∃ (i : I) (x : G.obj i), c.ι.app i x = z then true else false))
  have hf₁ : ∀ i, c.ι.app i ≫ f₁ = s.ι.app i := fun _ => by ext x; rfl
  have hf₂ : ∀ i, c.ι.app i ≫ f₂ = s.ι.app i := fun i => by
    ext x
    change (if ∃ (j : I) (x' : G.obj j), c.ι.app j x' = c.ι.app i x then true else false) = true
    rw [if_pos ⟨i, x, rfl⟩]
  have heq : f₁ = f₂ := (hc.uniq s f₁ hf₁).trans (hc.uniq s f₂ hf₂).symm
  have hy : (f₁ y).down = (f₂ y).down := congrArg (fun φ => (φ y).down) heq
  change true = (if ∃ (i : I) (x : G.obj i), c.ι.app i x = y then true else false) at hy
  by_contra h
  rw [if_neg h] at hy
  exact Bool.noConfusion hy

private lemma isFiltered_rel_iff {I : Type v} [Category.{w} I] [IsFilteredOrEmpty I]
    {G : I ⥤ Type u} {c : Limits.Cocone G} (hc : Limits.IsColimit c)
    {i₀ : I} (x₁ x₂ : G.obj i₀) (heq : c.ι.app i₀ x₁ = c.ι.app i₀ x₂) :
    ∃ (k : I) (f : i₀ ⟶ k), G.map f x₁ = G.map f x₂ := by
  classical
  let R : ∀ j : I, G.obj j → Prop := fun j z =>
    ∃ (k : I) (f₁ : i₀ ⟶ k) (f₂ : j ⟶ k), G.map f₁ x₁ = G.map f₂ z
  have hR_map : ∀ {j j' : I} (g : j ⟶ j') (z : G.obj j), R j z ↔ R j' (G.map g z) := by
    intro j j' g z
    constructor
    · rintro ⟨k, f₁, f₂, h⟩
      obtain ⟨k', u₁, u₂, _⟩ := IsFilteredOrEmpty.cocone_objs k j'
      obtain ⟨k'', e, hcomm⟩ := IsFilteredOrEmpty.cocone_maps (f₂ ≫ u₁) (g ≫ u₂)
      refine ⟨k'', f₁ ≫ u₁ ≫ e, u₂ ≫ e, ?_⟩
      calc G.map (f₁ ≫ u₁ ≫ e) x₁
          = G.map (u₁ ≫ e) (G.map f₁ x₁) := by simp
        _ = G.map (u₁ ≫ e) (G.map f₂ z) := by rw [h]
        _ = G.map ((f₂ ≫ u₁) ≫ e) z := by simp
        _ = G.map ((g ≫ u₂) ≫ e) z := by rw [hcomm]
        _ = G.map (u₂ ≫ e) (G.map g z) := by simp
    · rintro ⟨k, f₁, f₂, h⟩
      refine ⟨k, f₁, g ≫ f₂, ?_⟩
      simpa using h
  let s : Limits.Cocone G :=
    { pt := ULift.{u} Bool
      ι :=
        { app := fun j => TypeCat.ofHom (fun z => ULift.up (if R j z then true else false))
          naturality := fun j j' g => by
            ext z
            change ULift.up (if R j' (G.map g z) then true else false) =
              ULift.up (if R j z then true else false)
            rw [← hR_map g z] } }
  let d := hc.desc s
  have hd : ∀ j z, d (c.ι.app j z) = s.ι.app j z := fun j z =>
    congrArg (fun φ => φ z) (hc.fac s j)
  have h1 : R i₀ x₁ := ⟨i₀, 𝟙 i₀, 𝟙 i₀, rfl⟩
  have h2 : d (c.ι.app i₀ x₂) = ULift.up true := by
    rw [← heq, hd i₀ x₁]
    change ULift.up (if R i₀ x₁ then true else false) = ULift.up true
    rw [if_pos h1]
  rw [hd i₀ x₂] at h2
  have hR2 : R i₀ x₂ := by
    by_contra h
    have ht := congrArg ULift.down h2
    change (if R i₀ x₂ then true else false) = true at ht
    rw [if_neg h] at ht
    exact Bool.noConfusion ht
  rcases hR2 with ⟨k, f₁, f₂, h⟩
  obtain ⟨m, e, hfe⟩ := IsFilteredOrEmpty.cocone_maps f₁ f₂
  refine ⟨m, f₁ ≫ e, ?_⟩
  calc G.map (f₁ ≫ e) x₁ = G.map e (G.map f₁ x₁) := by simp
    _ = G.map e (G.map f₂ x₂) := by rw [h]
    _ = G.map (f₂ ≫ e) x₂ := by simp
    _ = G.map (f₁ ≫ e) x₂ := by rw [hfe]

private lemma ind_inj_on_affine {S : Scheme.{u}} {I : Type v} [Category.{w} I]
    [IsFilteredOrEmpty I] {X : I ⥤ Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F)
    (hclosed : ∀ {i j : I} (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    (hcolim : ∀ (T : Over S), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over S)ᵒᵖ (Type u)).obj (op T)).mapCocone ⟨F, ι⟩)))
    {T : Over S} (hT : IsAffine T.left) {i : I} {g₁ g₂ : T ⟶ X.obj i}
    (heq : (ι.app i).app (op T) g₁ = (ι.app i).app (op T) g₂) :
    g₁ = g₂ := by
  obtain ⟨hc⟩ := hcolim T hT
  obtain ⟨k, f, hf⟩ := isFiltered_rel_iff hc g₁ g₂ heq
  have : IsClosedImmersion (X.map f).left := hclosed f
  have hleft : g₁.left ≫ (X.map f).left = g₂.left ≫ (X.map f).left :=
    congrArg CommaMorphism.left hf
  exact Over.OverMorphism.ext ((cancel_mono (X.map f).left).mp hleft)

private lemma ind_surj_on_affine {S : Scheme.{u}} {I : Type v} [Category.{w} I]
    {X : I ⥤ Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F)
    (hcolim : ∀ (T : Over S), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over S)ᵒᵖ (Type u)).obj (op T)).mapCocone ⟨F, ι⟩)))
    {T : Over S} (hT : IsAffine T.left) (y : F.obj (op T)) :
    ∃ (i : I) (g : T ⟶ X.obj i), (ι.app i).app (op T) g = y := by
  obtain ⟨hc⟩ := hcolim T hT
  exact exists_rep_of_isColimit hc y

private lemma ind_nat {S : Scheme.{u}} {I : Type v} [Category.{w} I]
    {X : I ⥤ Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F)
    {T₁ T₂ : Over S} (h : T₁ ⟶ T₂) {i : I} (g : T₂ ⟶ X.obj i) :
    F.map h.op ((ι.app i).app (op T₂) g) = (ι.app i).app (op T₁) (h ≫ g) :=
  (congrArg (fun φ => φ g) ((ι.app i).naturality h.op)).symm

private lemma ind_cocone_w {S : Scheme.{u}} {I : Type v} [Category.{w} I]
    {X : I ⥤ Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F)
    {T : Over S} {i j : I} (f : i ⟶ j) (g : T ⟶ X.obj i) :
    (ι.app j).app (op T) (g ≫ X.map f) = (ι.app i).app (op T) g := by
  have h := congrArg (fun φ => φ g) (congrArg (fun η => η.app (op T)) (ι.naturality f))
  simpa using h

private lemma closed_lift_of_domain_map {S : Scheme.{u}} {I : Type v} [Category.{w} I]
    [IsFilteredOrEmpty I] {X : I ⥤ Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F)
    (hclosed : ∀ {i j : I} (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    (hcolim : ∀ (T : Over S), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over S)ᵒᵖ (Type u)).obj (op T)).mapCocone ⟨F, ι⟩)))
    {R L : CommRingCat.{u}} (φ : R ⟶ L) (hφ : Function.Injective φ)
    (sR : Spec R ⟶ S) {i : I} (y : F.obj (op (Over.mk sR)))
    (gL : Over.mk (Spec.map φ ≫ sR) ⟶ X.obj i)
    (hL : (ι.app i).app (op (Over.mk (Spec.map φ ≫ sR))) gL =
      F.map (Over.homMk (Spec.map φ) rfl : Over.mk (Spec.map φ ≫ sR) ⟶ Over.mk sR).op y) :
    ∃ gR : Over.mk sR ⟶ X.obj i,
      (ι.app i).app (op (Over.mk sR)) gR = y ∧
      (Over.homMk (Spec.map φ) rfl : Over.mk (Spec.map φ ≫ sR) ⟶ Over.mk sR) ≫ gR = gL := by
  obtain ⟨j, gj, hgj⟩ := ind_surj_on_affine ι hcolim (inferInstance : IsAffine (Spec R)) y
  obtain ⟨m, fi, fj, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  let gm : Over.mk sR ⟶ X.obj m := gj ≫ X.map fj
  let h : X.obj i ⟶ X.obj m := X.map fi
  have hgm : (ι.app m).app (op (Over.mk sR)) gm = y :=
    (ind_cocone_w ι fj gj).trans hgj
  let step : Over.mk (Spec.map φ ≫ sR) ⟶ Over.mk sR := Over.homMk (Spec.map φ) rfl
  have hagree_m : step ≫ gm = gL ≫ h := by
    apply ind_inj_on_affine ι hclosed hcolim (inferInstance : IsAffine (Spec L))
    rw [← ind_nat ι step gm, hgm, ind_cocone_w ι fi gL, hL]
  have hagree_left : Spec.map φ ≫ gm.left = gL.left ≫ h.left :=
    congrArg CommaMorphism.left hagree_m
  have : IsClosedImmersion h.left := hclosed fi
  let fst : Limits.pullback gm.left h.left ⟶ Spec R := Limits.pullback.fst gm.left h.left
  let snd : Limits.pullback gm.left h.left ⟶ (X.obj i).left := Limits.pullback.snd gm.left h.left
  have : IsClosedImmersion fst := inferInstance
  let q : Spec L ⟶ Limits.pullback gm.left h.left :=
    Limits.pullback.lift (Spec.map φ) gL.left hagree_left
  have hq : q ≫ fst = Spec.map φ := Limits.pullback.lift_fst _ _ _
  have hinj_spec : Function.Injective (Spec.map φ).appTop := by
    intro a b hab
    have hnat := congrArg (fun ψ => ψ a) (Scheme.ΓSpecIso_naturality φ)
    have hnatb := congrArg (fun ψ => ψ b) (Scheme.ΓSpecIso_naturality φ)
    have ha : φ ((Scheme.ΓSpecIso R).hom a) = (Scheme.ΓSpecIso L).hom ((Spec.map φ).appTop a) :=
      hnat.symm
    have hb : φ ((Scheme.ΓSpecIso R).hom b) = (Scheme.ΓSpecIso L).hom ((Spec.map φ).appTop b) :=
      hnatb.symm
    have h2 : (Scheme.ΓSpecIso R).hom a = (Scheme.ΓSpecIso R).hom b :=
      hφ (ha.trans ((congrArg (Scheme.ΓSpecIso L).hom hab).trans hb.symm))
    calc a = (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom a) := by simp
      _ = (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom b) := by rw [h2]
      _ = b := by simp
  have hinj_app : Function.Injective fst.appTop := by
    intro a b hab
    apply hinj_spec
    rw [← hq]
    change q.appTop (fst.appTop a) = q.appTop (fst.appTop b)
    exact congrArg q.appTop hab
  have : IsIso fst := IsClosedImmersion.isIso_of_injective_of_isAffine hinj_app
  let gR_left : Spec R ⟶ (X.obj i).left := inv fst ≫ snd
  have hgR_comp : gR_left ≫ h.left = gm.left := by
    change (inv fst ≫ snd) ≫ h.left = gm.left
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  have hgR_w : gR_left ≫ (X.obj i).hom = sR := by
    calc gR_left ≫ (X.obj i).hom = gR_left ≫ h.left ≫ (X.obj m).hom := by rw [Over.w h]
      _ = (gR_left ≫ h.left) ≫ (X.obj m).hom := (Category.assoc _ _ _).symm
      _ = gm.left ≫ (X.obj m).hom := by rw [hgR_comp]
      _ = sR := Over.w gm
  let gR : Over.mk sR ⟶ X.obj i := Over.homMk gR_left hgR_w
  have hgR_h : gR ≫ h = gm := Over.OverMorphism.ext hgR_comp
  refine ⟨gR, ?_, ?_⟩
  · calc (ι.app i).app (op (Over.mk sR)) gR
        = (ι.app m).app (op (Over.mk sR)) (gR ≫ h) := (ind_cocone_w ι fi gR).symm
      _ = (ι.app m).app (op (Over.mk sR)) gm := by rw [hgR_h]
      _ = y := hgm
  · apply ind_inj_on_affine ι hclosed hcolim (inferInstance : IsAffine (Spec L))
    rw [← ind_nat ι step gR]
    calc F.map step.op ((ι.app i).app (op (Over.mk sR)) gR)
        = F.map step.op y := by rw [(ind_cocone_w ι fi gR).symm, hgR_h, hgm]
      _ = (ι.app i).app (op (Over.mk (Spec.map φ ≫ sR))) gL := hL.symm

/-! ### Section 2: Commutative algebra — valuation subring & regularity at the origin -/

private lemma eval_zero_sub_dvd_X1 {F : Type u} [Field F] (f : MvPolynomial (Fin 2) F) :
    MvPolynomial.X 1 ∣
      f - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb =>
      have h : a + b - Polynomial.aeval (MvPolynomial.X 0)
          (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a + b)) =
          (a - Polynomial.aeval (MvPolynomial.X 0)
            (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] a)) +
          (b - Polynomial.aeval (MvPolynomial.X 0)
            (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] b)) := by
        simp only [map_add]; ring
      rw [h]
      exact dvd_add ha hb
  | mul_X a i ha =>
      fin_cases i
      · change MvPolynomial.X 1 ∣ a * MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 0)
          (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * MvPolynomial.X 0))
        have h : a * MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 0)
            (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * MvPolynomial.X 0)) =
            (a - Polynomial.aeval (MvPolynomial.X 0)
              (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] a)) * MvPolynomial.X 0 := by
          simp only [map_mul, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Polynomial.aeval_X]
          ring
        rw [h]
        exact dvd_mul_of_dvd_left ha _
      · change MvPolynomial.X 1 ∣ a * MvPolynomial.X 1 - Polynomial.aeval (MvPolynomial.X 0)
          (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * MvPolynomial.X 1))
        simp only [map_mul, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
          mul_zero, map_zero, sub_zero]
        exact dvd_mul_left _ _

private lemma eval_aeval_X0_eq {F : Type u} [Field F] (p : Polynomial F) (q : Polynomial F) :
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, q]
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) p) = p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n c =>
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      change MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, q]
        (MvPolynomial.C c * MvPolynomial.X 0 ^ n) = Polynomial.C c * Polynomial.X ^ n
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero]

private lemma eval_origin_aeval_X0 {F : Type u} [Field F] (p : Polynomial F) :
    MvPolynomial.eval ![0, 0]
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) p) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
        MvPolynomial.eval_X, Matrix.cons_val_zero]
      change MvPolynomial.eval ![0, 0] (MvPolynomial.C c) * _ = _
      simp

private lemma eval_origin_eq_eval_zero {F : Type u} [Field F] (f : MvPolynomial (Fin 2) F) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] f).eval 0 =
      MvPolynomial.eval ![0, 0] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | mul_X a i ha =>
      fin_cases i
      · change (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * MvPolynomial.X 0)).eval 0
          = MvPolynomial.eval ![0, 0] (a * MvPolynomial.X 0)
        simp
      · change (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * MvPolynomial.X 1)).eval 0
          = MvPolynomial.eval ![0, 0] (a * MvPolynomial.X 1)
        simp

private lemma exists_coprime_repr_ufd {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (x : FractionRing R) :
    ∃ g h : R, h ≠ 0 ∧ (∀ q : R, Irreducible q → q ∣ h → ¬ q ∣ g) ∧
      x = algebraMap R (FractionRing R) g / algebraMap R (FractionRing R) h := by
  classical
  obtain ⟨g₀, h₀, hh₀, hx₀⟩ := IsFractionRing.div_surjective (A := R) x
  have hh₀' : h₀ ≠ 0 := nonZeroDivisors.ne_zero hh₀
  suffices H : ∀ n : ℕ, ∀ (fs : Multiset R) (g h : R), h ≠ 0 →
      (∀ p ∈ fs, Prime p) → Associated fs.prod h → fs.card ≤ n →
      x = algebraMap R (FractionRing R) g / algebraMap R (FractionRing R) h →
      ∃ g' h' : R, h' ≠ 0 ∧ (∀ q : R, Irreducible q → q ∣ h' → ¬ q ∣ g') ∧
        x = algebraMap R (FractionRing R) g' / algebraMap R (FractionRing R) h' by
    obtain ⟨fs, hfs, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors h₀ hh₀'
    exact H fs.card fs g₀ h₀ hh₀' hfs hassoc le_rfl hx₀.symm
  intro n
  induction n with
  | zero =>
      intro fs g h hh _ hassoc hcard hx
      refine ⟨g, h, hh, fun q hq hqh _ => ?_, hx⟩
      have hempty : fs = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      rw [hempty, Multiset.prod_zero] at hassoc
      exact hq.not_isUnit (isUnit_of_dvd_unit hqh (hassoc.isUnit_iff.mp isUnit_one))
  | succ n ih =>
      intro fs g h hh hfs hassoc hcard hx
      by_cases hred : ∃ q ∈ fs, q ∣ g
      · rcases hred with ⟨q, hq_mem, ⟨g', rg⟩⟩
        have hq_prime : Prime q := hfs q hq_mem
        have hq0 : q ≠ 0 := hq_prime.ne_zero
        have hq_dvd_h : q ∣ h := (Multiset.dvd_prod hq_mem).trans hassoc.dvd
        rcases hq_dvd_h with ⟨h', rh⟩
        have hh'0 : h' ≠ 0 := fun h0 => hh (by rw [rh, h0, mul_zero])
        have hassoc' : Associated (fs.erase q).prod h' := by
          have hcons : q * (fs.erase q).prod = fs.prod := Multiset.prod_erase hq_mem |> fun _ => by
            rw [← Multiset.prod_cons, Multiset.cons_erase hq_mem]
          rcases hassoc with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          apply mul_left_cancel₀ hq0
          calc q * ((fs.erase q).prod * (u : R)) = (q * (fs.erase q).prod) * (u : R) := by ring
            _ = fs.prod * (u : R) := by rw [hcons]
            _ = h := hu
            _ = q * h' := rh
        have hcard' : (fs.erase q).card ≤ n := by
          have := Multiset.card_erase_lt_of_mem hq_mem; omega
        have hx' : x = algebraMap R (FractionRing R) g' / algebraMap R (FractionRing R) h' := by
          rw [hx, rg, rh, map_mul, map_mul]
          have hqK : algebraMap R (FractionRing R) q ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hq0
          exact mul_div_mul_left _ _ hqK
        exact ih (fs.erase q) g' h' hh'0 (fun p hp => hfs p (Multiset.mem_of_mem_erase hp))
          hassoc' hcard' hx'
      · refine ⟨g, h, hh, fun q hq hqh hqg => ?_, hx⟩
        have hqp : Prime q := hq.prime
        have hq_dvd_prod : q ∣ fs.prod := hqh.trans hassoc.symm.dvd
        obtain ⟨p, hp_mem, hqp_dvd⟩ := hqp.exists_mem_multiset_dvd hq_dvd_prod
        have hp_irr : Irreducible p := (hfs p hp_mem).irreducible
        rcases hqp_dvd with ⟨r, hr⟩
        have hru : IsUnit r := (hp_irr.isUnit_or_isUnit hr).resolve_left hq.not_isUnit
        rcases hru with ⟨ru, rfl⟩
        have hp_dvd_g : p ∣ g := by
          rcases hqg with ⟨s, rfl⟩
          exact ⟨(ru⁻¹ : Rˣ) * s, by rw [hr]; simp [mul_assoc]⟩
        exact hred ⟨p, hp_mem, hp_dvd_g⟩

private lemma mvPoly_four_ideal_ne_top {F : Type u} [Field F]
    {g h h₀ q : MvPolynomial (Fin 2) F} {f : Polynomial F} {m : ℕ}
    (h₀_irr : Irreducible h₀) (h₀_dvd : h₀ ∣ h)
    (h₀_ndvd_g : ¬ h₀ ∣ g) (h₀_ndvd_v : ¬ h₀ ∣ MvPolynomial.X 1)
    (h₀_ev : MvPolynomial.eval ![0, 0] h₀ = 0)
    (hf0 : f.eval 0 ≠ 0)
    (hdecomp : h₀ = (MvPolynomial.X 0) ^ m *
      Polynomial.aeval (MvPolynomial.X 0) f + MvPolynomial.X 1 * q) :
    let K := FractionRing (MvPolynomial (Fin 2) F)
    let ι := algebraMap (MvPolynomial (Fin 2) F) K
    let e : Fin 4 → K := ![ι (MvPolynomial.X 0), ι (MvPolynomial.X 1),
      ι (MvPolynomial.X 0) ^ (m + 1) / ι (MvPolynomial.X 1), ι h / ι g]
    let C : Subring K := (Algebra.adjoin F (Set.range e)).toSubring
    Ideal.span (Set.range fun j : Fin 4 =>
      (⟨e j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : C)) ≠ ⊤ := by
  classical
  intro K ι e C htop
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hv0 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hvK : ι (MvPolynomial.X 1) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hv0
  have hg0 : g ≠ 0 := fun hg => h₀_ndvd_g (hg ▸ dvd_zero h₀)
  have hgK : ι g ≠ 0 := (map_ne_zero_iff ι hinj).mpr hg0
  have h1 : (1 : C) ∈ Ideal.span (Set.range fun j : Fin 4 =>
      (⟨e j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : C)) := by
    rw [htop]; trivial
  have hmem_range : ∀ c : C, ∃ p : MvPolynomial (Fin 4) F, MvPolynomial.aeval e p = (c : K) := by
    intro c
    have hc : (c : K) ∈ (MvPolynomial.aeval (R := F) e).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    exact hc
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  rcases h1 with ⟨cs, hcs⟩
  choose ps hps using fun j : Fin 4 => hmem_range (cs j)
  let P : MvPolynomial (Fin 4) F := ∑ j : Fin 4, ps j * MvPolynomial.X j
  let G : MvPolynomial (Fin 4) F := 1 - P
  have hG_eval0 : MvPolynomial.eval 0 G = 1 := by
    simp only [G, P, map_sub, map_one, map_sum, map_mul, MvPolynomial.eval_X, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, sub_zero]
  have hG_aeval : MvPolynomial.aeval e G = 0 := by
    have hcsK : ∑ j : Fin 4, (cs j : K) * e j = 1 := by
      have h := congrArg C.subtype hcs
      simpa [map_sum, map_mul, map_one] using h
    simp only [G, P, map_sub, map_one, map_sum, map_mul, MvPolynomial.aeval_X]
    rw [sub_eq_zero]
    symm
    exact (Finset.sum_congr rfl fun j _ => by rw [hps j]).trans hcsK
  let a₀ : ℕ := G.totalDegree
  let f2 : MvPolynomial (Fin 2) F := Polynomial.aeval (MvPolynomial.X 0) f
  have hdeg : ∀ d ∈ G.support, d 2 ≤ a₀ ∧ d 3 ≤ a₀ := by
    intro d hd
    have hle : ∑ i : Fin 4, d i ≤ a₀ := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hd
    constructor
    · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (2 : Fin 4)))
        hle
    · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (3 : Fin 4)))
        hle
  let term : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 2) F := fun d =>
    MvPolynomial.C (G.coeff d) * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) *
      (MvPolynomial.X 1) ^ (a₀ - d 2) * (f2 * (MvPolynomial.X 0) ^ (m + 1)) ^ (d 2) *
      f2 ^ (a₀ - d 2) * g ^ (a₀ - d 3) * h ^ (d 3)
  have hsum_zero : ∑ d ∈ G.support, term d = 0 := by
    apply hinj
    rw [map_zero, map_sum]
    have hmul : (ι (MvPolynomial.X 1)) ^ a₀ * (ι f2) ^ a₀ * (ι g) ^ a₀ *
        MvPolynomial.aeval e G = 0 := by
      rw [hG_aeval, mul_zero]
    rw [← hmul]
    conv_rhs => rw [G.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd2, hd3⟩ := hdeg d hd
    have hprod : MvPolynomial.aeval e (MvPolynomial.monomial d (G.coeff d)) =
        algebraMap F K (G.coeff d) * (e 0) ^ (d 0) * (e 1) ^ (d 1) *
          (e 2) ^ (d 2) * (e 3) ^ (d 3) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four]
      ring
    rw [hprod]
    have hpow_v : (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (ι (MvPolynomial.X 1)) ^ (d 2) =
        (ι (MvPolynomial.X 1)) ^ a₀ := by
      rw [← pow_add, Nat.sub_add_cancel hd2]
    have hpow_f : (ι f2) ^ (d 2) * (ι f2) ^ (a₀ - d 2) = (ι f2) ^ a₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hd2]
    have hpow_g : (ι g) ^ (a₀ - d 3) * (ι g) ^ (d 3) = (ι g) ^ a₀ := by
      rw [← pow_add, Nat.sub_add_cancel hd3]
    have hC : ι (MvPolynomial.C (G.coeff d)) = algebraMap F K (G.coeff d) := rfl
    have he2 : (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (e 2) ^ (d 2) *
        (ι (MvPolynomial.X 1)) ^ (d 2) =
        (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (ι (MvPolynomial.X 0) ^ (m + 1)) ^ (d 2) := by
      have : e 2 = ι (MvPolynomial.X 0) ^ (m + 1) / ι (MvPolynomial.X 1) := rfl
      rw [this, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hvK)]
    have he3 : (ι g) ^ (a₀ - d 3) * (e 3) ^ (d 3) * (ι g) ^ (d 3) =
        (ι g) ^ (a₀ - d 3) * (ι h) ^ (d 3) := by
      have : e 3 = ι h / ι g := rfl
      rw [this, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hgK)]
    dsimp only [term]
    simp only [map_mul, map_pow, hC]
    have he0 : e 0 = ι (MvPolynomial.X 0) := rfl
    have he1 : e 1 = ι (MvPolynomial.X 1) := rfl
    rw [he0, he1, ← hpow_v, ← hpow_f, ← hpow_g]
    have h2' : (ι (MvPolynomial.X 1)) ^ a₀ * (e 2) ^ (d 2) =
        (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (ι (MvPolynomial.X 0) ^ (m + 1)) ^ (d 2) := by
      rw [← hpow_v]
      calc (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (ι (MvPolynomial.X 1)) ^ (d 2) * (e 2) ^ (d 2)
          = (ι (MvPolynomial.X 1)) ^ (a₀ - d 2) * (e 2) ^ (d 2) * (ι (MvPolynomial.X 1)) ^ (d 2) :=
            by ring
        _ = _ := he2
    have h3' : (ι g) ^ a₀ * (e 3) ^ (d 3) = (ι g) ^ (a₀ - d 3) * (ι h) ^ (d 3) := by
      rw [← hpow_g]
      calc (ι g) ^ (a₀ - d 3) * (ι g) ^ (d 3) * (e 3) ^ (d 3)
          = (ι g) ^ (a₀ - d 3) * (e 3) ^ (d 3) * (ι g) ^ (d 3) := by ring
        _ = _ := he3
    rw [hpow_v, hpow_g]
    calc algebraMap F K (G.coeff d) * ι (MvPolynomial.X 0) ^ d 0 * ι (MvPolynomial.X 1) ^ d 1 *
          ι (MvPolynomial.X 1) ^ (a₀ - d 2) * (ι f2 * ι (MvPolynomial.X 0) ^ (m + 1)) ^ d 2 *
          ι f2 ^ (a₀ - d 2) * ι g ^ (a₀ - d 3) * ι h ^ d 3
        = algebraMap F K (G.coeff d) * ι (MvPolynomial.X 0) ^ d 0 * ι (MvPolynomial.X 1) ^ d 1 *
          (ι f2 ^ d 2 * ι f2 ^ (a₀ - d 2)) *
          (ι (MvPolynomial.X 1) ^ (a₀ - d 2) * (ι (MvPolynomial.X 0) ^ (m + 1)) ^ d 2) *
          (ι g ^ (a₀ - d 3) * ι h ^ d 3) := by rw [mul_pow]; ring
      _ = algebraMap F K (G.coeff d) * ι (MvPolynomial.X 0) ^ d 0 * ι (MvPolynomial.X 1) ^ d 1 *
          (ι f2 ^ d 2 * ι f2 ^ (a₀ - d 2)) *
          (ι (MvPolynomial.X 1) ^ a₀ * e 2 ^ d 2) *
          (ι g ^ a₀ * e 3 ^ d 3) := by rw [← h2', ← h3']
      _ = _ := by ring
  let I0 : Ideal (MvPolynomial (Fin 2) F) := Ideal.span {h₀}
  let mkQ := Ideal.Quotient.mk I0
  have hI0_prime : I0.IsPrime := (Ideal.span_singleton_prime h₀_irr.ne_zero).mpr h₀_irr.prime
  have hmk_h0 : mkQ h₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hmk_h : mkQ h = 0 := by
    rcases h₀_dvd with ⟨r, rfl⟩
    rw [map_mul, hmk_h0, zero_mul]
  have hmk_step : mkQ (f2 * (MvPolynomial.X 0) ^ (m + 1)) =
      mkQ (-(MvPolynomial.X 0 * q) * MvPolynomial.X 1) := by
    rw [← sub_eq_zero, ← map_sub]
    have heq : f2 * (MvPolynomial.X 0) ^ (m + 1) - (-(MvPolynomial.X 0 * q) * MvPolynomial.X 1) =
        MvPolynomial.X 0 * h₀ := by
      rw [hdecomp, pow_succ]; ring
    rw [heq, map_mul, hmk_h0, mul_zero]
  let S : MvPolynomial (Fin 2) F :=
    ∑ d ∈ G.support, if d 3 = 0 then
      MvPolynomial.C (G.coeff d) * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) *
        (-(MvPolynomial.X 0 * q)) ^ (d 2) * f2 ^ (a₀ - d 2)
    else 0
  have hmk_mul : mkQ ((MvPolynomial.X 1) ^ a₀ * g ^ a₀ * S) = 0 := by
    have h0 : mkQ (∑ d ∈ G.support, term d) = 0 := by rw [hsum_zero, map_zero]
    rw [← h0]
    simp only [S, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd2, _⟩ := hdeg d hd
    by_cases hd3 : d 3 = 0
    · rw [if_pos hd3]
      dsimp only [term]
      rw [hd3, Nat.sub_zero, pow_zero, mul_one]
      simp only [map_mul, map_pow, hmk_step]
      have hpv : mkQ (MvPolynomial.X 1) ^ (a₀ - d 2) * mkQ (MvPolynomial.X 1) ^ (d 2) =
          mkQ (MvPolynomial.X 1) ^ a₀ := by
        rw [← pow_add, Nat.sub_add_cancel hd2]
      rw [mul_pow, ← hpv]
      ring
    · rw [if_neg hd3, map_zero, mul_zero]
      dsimp only [term]
      simp only [map_mul, map_pow, hmk_h, zero_pow hd3, mul_zero]
  have hmem_I0 : (MvPolynomial.X 1) ^ a₀ * g ^ a₀ * S ∈ I0 :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmk_mul
  have hv_nmem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ∉ I0 := by
    rw [Ideal.mem_span_singleton]; exact h₀_ndvd_v
  have hg_nmem : g ∉ I0 := by
    rw [Ideal.mem_span_singleton]; exact h₀_ndvd_g
  have hS_mem : S ∈ I0 := by
    have h1 := hI0_prime.mem_or_mem hmem_I0
    rcases h1 with hvg | hS
    · exfalso
      rcases hI0_prime.mem_or_mem hvg with hv_p | hg_p
      · exact hv_nmem (hI0_prime.mem_of_pow_mem a₀ hv_p)
      · exact hg_nmem (hI0_prime.mem_of_pow_mem a₀ hg_p)
    · exact hS
  have hS_ev : MvPolynomial.eval ![0, 0] S = 0 := by
    rw [Ideal.mem_span_singleton] at hS_mem
    rcases hS_mem with ⟨r, hr⟩
    rw [hr, map_mul, h₀_ev, zero_mul]
  have hG_coeff0 : G.coeff 0 = 1 := by
    rw [← hG_eval0]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ G.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro d _ hd0
        rw [MvPolynomial.eval_monomial]
        have ⟨i, hi⟩ : ∃ i : Fin 4, d i ≠ 0 := by
          by_contra hall
          apply hd0; ext j; exact not_not.mp fun h => hall ⟨j, h⟩
        have hfp : d.prod (fun _ k => (0 : F) ^ k) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
        simp only [Pi.zero_apply, hfp, mul_zero]
      · intro h; exact (h h0).elim
    · have hcz : G.coeff 0 = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff] using h0)
      rw [hcz]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
      rw [MvPolynomial.eval_monomial]
      have ⟨i, hi⟩ : ∃ i : Fin 4, d i ≠ 0 := by
        by_contra hall
        apply hd0; ext j; exact not_not.mp fun h => hall ⟨j, h⟩
      have hfp : d.prod (fun _ k => (0 : F) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      simp only [Pi.zero_apply, hfp, mul_zero]
  have hS_ev_eq : MvPolynomial.eval ![0, 0] S = G.coeff 0 * (f.eval 0) ^ a₀ := by
    have hcoeff0 : (0 : Fin 4 →₀ ℕ) ∈ G.support := by
      rw [MvPolynomial.mem_support_iff, hG_coeff0]
      exact one_ne_zero
    simp only [S, map_sum]
    rw [Finset.sum_eq_single 0]
    · simp only [Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte, pow_zero, mul_one, Nat.sub_zero,
        map_mul, map_pow, MvPolynomial.eval_C]
      rw [eval_origin_aeval_X0]
    · intro d _ hd0
      by_cases hd3 : d 3 = 0
      · rw [if_pos hd3]
        have hnz : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
          by_contra hall
          apply hd0
          ext i
          fin_cases i
          · exact not_not.mp fun h => hall (Or.inl h)
          · exact not_not.mp fun h => hall (Or.inr (Or.inl h))
          · exact not_not.mp fun h => hall (Or.inr (Or.inr h))
          · exact hd3
        rcases hnz with h0 | h1 | h2
        · simp [zero_pow h0]
        · simp [zero_pow h1]
        · simp [zero_pow h2]
      · rw [if_neg hd3, map_zero]
    · intro h; exact (h hcoeff0).elim
  rw [hS_ev_eq, hG_coeff0, one_mul] at hS_ev
  exact pow_ne_zero a₀ hf0 hS_ev

private lemma mvPoly_two_regular_at_origin {F : Type u} [Field F]
    {g h : MvPolynomial (Fin 2) F} (hh0 : h ≠ 0)
    (hcop : ∀ q : MvPolynomial (Fin 2) F, Irreducible q → q ∣ h → ¬ q ∣ g)
    (hcurve_v : ∀ N : ℕ, 1 ≤ N →
      (Polynomial.X ^ N : Polynomial F) ∣
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ N] h →
      (Polynomial.X ^ N : Polynomial F) ∣
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ N] g)
    (hval : ∀ (B : ValuationSubring (FractionRing (MvPolynomial (Fin 2) F))),
      algebraMap (MvPolynomial (Fin 2) F) _ (MvPolynomial.X 0) ∈ B.nonunits →
      algebraMap (MvPolynomial (Fin 2) F) _ (MvPolynomial.X 1) ∈ B.nonunits →
      (∃ N : ℕ, ∃ w ∈ B,
        algebraMap (MvPolynomial (Fin 2) F) _ (MvPolynomial.X 0) ^ N =
          w * algebraMap (MvPolynomial (Fin 2) F) _ (MvPolynomial.X 1)) →
      algebraMap (MvPolynomial (Fin 2) F) _ g / algebraMap (MvPolynomial (Fin 2) F) _ h ∈ B) :
    MvPolynomial.eval ![0, 0] h ≠ 0 := by
  classical
  intro hev
  obtain ⟨h₀, h₀_irr, h₀_dvd, h₀_ev⟩ :
      ∃ h₀ : MvPolynomial (Fin 2) F,
        Irreducible h₀ ∧ h₀ ∣ h ∧ MvPolynomial.eval ![0, 0] h₀ = 0 := by
    obtain ⟨fs, hfs_prime, ⟨u₀, hu₀⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors h hh0
    have hprod_ev : MvPolynomial.eval ![0, 0] fs.prod = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![0, 0]) hu₀
      rw [map_mul, hev] at h1
      have hu_ne : MvPolynomial.eval ![0, 0] (u₀ : MvPolynomial (Fin 2) F) ≠ 0 :=
        (u₀.isUnit.map (MvPolynomial.eval ![0, 0])).ne_zero
      exact (mul_eq_zero.mp h1).resolve_right hu_ne
    have hmap : (fs.map (MvPolynomial.eval ![0, 0])).prod = 0 := by
      simpa [map_multiset_prod] using hprod_ev
    obtain ⟨c, hc_mem, hc_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hmap)
    exact ⟨c, (hfs_prime c hc_mem).irreducible,
      (Multiset.dvd_prod hc_mem).trans ⟨u₀, hu₀.symm⟩, hc_eq⟩
  have h₀_ndvd_g : ¬ h₀ ∣ g := hcop h₀ h₀_irr h₀_dvd
  have hg0 : g ≠ 0 := fun hg => h₀_ndvd_g (hg ▸ dvd_zero h₀)
  by_cases hv : MvPolynomial.X 1 ∣ h₀
  · have hv_dvd_h : MvPolynomial.X 1 ∣ h := hv.trans h₀_dvd
    have hv_nu : ¬ IsUnit (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) := by
      intro hu
      have := hu.map (MvPolynomial.eval ![0, 0])
      simp at this
    have hv_ndvd_g : ¬ MvPolynomial.X 1 ∣ g := by
      intro hvg
      rcases hv with ⟨r, hr⟩
      have hru : IsUnit r := (h₀_irr.isUnit_or_isUnit hr).resolve_left hv_nu
      rcases hru with ⟨ru, rfl⟩
      apply h₀_ndvd_g
      rcases hvg with ⟨s, rfl⟩
      exact ⟨↑ru⁻¹ * s, by rw [hr]; simp [mul_assoc, mul_left_comm]⟩
    let g0 : Polynomial F := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] g
    have hg0_ne : g0 ≠ 0 := by
      intro hgz
      have hd := eval_zero_sub_dvd_X1 g
      rw [show MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] g = 0 from hgz,
        map_zero, sub_zero] at hd
      exact hv_ndvd_g hd
    let d := g0.natTrailingDegree
    have hcoeff_ne : g0.coeff d ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg0_ne
    have hdiv_h : (Polynomial.X ^ (d + 1) : Polynomial F) ∣
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d + 1)] h := by
      rcases hv_dvd_h with ⟨q, rfl⟩
      refine ⟨MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d + 1)] q, ?_⟩
      simp [map_mul]
    have hdiv_g := hcurve_v (d + 1) (Nat.succ_pos d) hdiv_h
    have hdiff : (Polynomial.X ^ (d + 1) : Polynomial F) ∣
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d + 1)] g - g0 := by
      obtain ⟨r, hr⟩ := eval_zero_sub_dvd_X1 g
      have hmap := congrArg
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d + 1)]) hr
      rw [map_sub, eval_aeval_X0_eq, map_mul] at hmap
      exact ⟨MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d + 1)] r,
        by simpa only [g0, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one,
          Matrix.cons_val_zero] using hmap⟩
    have hdiv_g0 : (Polynomial.X ^ (d + 1) : Polynomial F) ∣ g0 := by
      have := dvd_sub hdiv_g hdiff
      simpa using this
    rw [Polynomial.X_pow_dvd_iff] at hdiv_g0
    exact hcoeff_ne (hdiv_g0 d (Nat.lt_succ_self d))
  · have h₀_ndvd_v : ¬ h₀ ∣ MvPolynomial.X 1 := by
      intro hdv
      rcases hdv with ⟨r, hr⟩
      have hX1_prime : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) := by
        refine ⟨MvPolynomial.X_ne_zero 1, ?_, fun a b hab => ?_⟩
        · intro hu
          have := hu.map (MvPolynomial.eval ![0, 0])
          simp at this
        · have hev0 : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] (a * b) = 0 := by
            rcases hab with ⟨c, hc⟩
            rw [hc, map_mul]
            simp
          rw [map_mul, mul_eq_zero] at hev0
          rcases hev0 with ha | hb
          · left
            have hd := eval_zero_sub_dvd_X1 a
            rw [ha, map_zero, sub_zero] at hd
            exact hd
          · right
            have hd := eval_zero_sub_dvd_X1 b
            rw [hb, map_zero, sub_zero] at hd
            exact hd
      have hru : IsUnit r :=
        (hX1_prime.irreducible.isUnit_or_isUnit hr).resolve_left h₀_irr.not_isUnit
      rcases hru with ⟨ru, rfl⟩
      exact hv ⟨↑ru⁻¹, by rw [hr]; simp [mul_assoc]⟩
    let h0u : Polynomial F := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] h₀
    have hh0u_ne : h0u ≠ 0 := by
      intro hz
      have hd := eval_zero_sub_dvd_X1 h₀
      rw [show MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] h₀ = 0 from hz,
        map_zero, sub_zero] at hd
      exact hv hd
    let m := h0u.natTrailingDegree
    have hXm_dvd : (Polynomial.X ^ m : Polynomial F) ∣ h0u :=
      Polynomial.X_pow_dvd_iff.mpr fun k hk =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
    rcases hXm_dvd with ⟨f, hf⟩
    have hf0 : f.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      have hc : h0u.coeff m = f.coeff 0 := by
        rw [hf, Polynomial.coeff_X_pow_mul']
        simp
      rw [← hc]
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hh0u_ne
    obtain ⟨q, hq⟩ := eval_zero_sub_dvd_X1 h₀
    have hdecomp : h₀ = (MvPolynomial.X 0) ^ m *
        Polynomial.aeval (MvPolynomial.X 0) f + MvPolynomial.X 1 * q := by
      have hae : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) h0u =
          (MvPolynomial.X 0) ^ m * Polynomial.aeval (MvPolynomial.X 0) f := by
        rw [hf, map_mul, map_pow, Polynomial.aeval_X]
      rw [show MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] h₀ = h0u from rfl,
        hae] at hq
      calc h₀ = h₀ - (MvPolynomial.X 0) ^ m * Polynomial.aeval (MvPolynomial.X 0) f +
            (MvPolynomial.X 0) ^ m * Polynomial.aeval (MvPolynomial.X 0) f := by ring
        _ = MvPolynomial.X 1 * q +
            (MvPolynomial.X 0) ^ m * Polynomial.aeval (MvPolynomial.X 0) f := by rw [hq]
        _ = _ := add_comm _ _
    let K := FractionRing (MvPolynomial (Fin 2) F)
    let ι := algebraMap (MvPolynomial (Fin 2) F) K
    let e : Fin 4 → K := ![ι (MvPolynomial.X 0), ι (MvPolynomial.X 1),
      ι (MvPolynomial.X 0) ^ (m + 1) / ι (MvPolynomial.X 1), ι h / ι g]
    let C : Subring K := (Algebra.adjoin F (Set.range e)).toSubring
    let J : Ideal C := Ideal.span (Set.range fun j : Fin 4 =>
      (⟨e j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : C))
    have hJ : J ≠ ⊤ :=
      mvPoly_four_ideal_ne_top h₀_irr h₀_dvd h₀_ndvd_g h₀_ndvd_v h₀_ev hf0 hdecomp
    obtain ⟨B, hCB, hJB⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ
    have he_nu : ∀ j : Fin 4, e j ∈ B.nonunits := fun j =>
      hJB ⟨⟨e j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    have hvK : ι (MvPolynomial.X 1) ≠ 0 :=
      (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 1)
    have hgh_mem : ι g / ι h ∈ B := by
      apply hval B (he_nu 0) (he_nu 1)
      refine ⟨m + 1, e 2, hCB (Algebra.subset_adjoin ⟨2, rfl⟩), ?_⟩
      change ι (MvPolynomial.X 0) ^ (m + 1) =
        ι (MvPolynomial.X 0) ^ (m + 1) / ι (MvPolynomial.X 1) * ι (MvPolynomial.X 1)
      exact (div_mul_cancel₀ _ hvK).symm
    have hhg_lt : B.valuation (ι h / ι g) < 1 := he_nu 3
    have hgh_le : B.valuation (ι g / ι h) ≤ 1 := B.valuation_le_one ⟨ι g / ι h, hgh_mem⟩
    have hhK : ι h ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hh0
    have hgK : ι g ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hg0
    have hprod1 : (ι g / ι h) * (ι h / ι g) = 1 := by
      rw [div_mul_div_comm, mul_comm (ι g) (ι h), div_self (mul_ne_zero hhK hgK)]
    have hlt : B.valuation (1 : K) < 1 := by
      rw [← hprod1, map_mul]
      calc B.valuation (ι g / ι h) * B.valuation (ι h / ι g)
          ≤ 1 * B.valuation (ι h / ι g) := mul_le_mul_of_nonneg_right hgh_le zero_le
        _ = B.valuation (ι h / ι g) := one_mul _
        _ < 1 := hhg_lt
    rw [map_one] at hlt
    exact lt_irrefl 1 hlt

/-! ### Section 3: Explicit points on `ℙ¹_k`, functoriality, and local extraction -/

private lemma local_spec_mem_of_max_mem {R : Type u} [CommRing R] [IsLocalRing R]
    (U : TopologicalSpace.Opens (Spec (CommRingCat.of R)))
    (hmax : (⟨IsLocalRing.maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) ∈ U)
    (x : Spec (CommRingCat.of R)) : x ∈ U := by
  by_contra hx
  have hclosed : IsClosed ((U.1 : Set (PrimeSpectrum R))ᶜ) := U.isOpen.isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hx' : (I : Set R) ⊆ x.asIdeal := by
    have : x ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI ▸ hx
    exact this
  have hm_le : (I : Set R) ⊆ IsLocalRing.maximalIdeal R :=
    fun r hr => IsLocalRing.le_maximalIdeal x.isPrime.ne_top (hx' hr)
  have hm' : (⟨IsLocalRing.maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) ∈
      PrimeSpectrum.zeroLocus (I : Set R) := hm_le
  rw [← hI] at hm'
  exact hm' hmax

private lemma range_subset_of_local_max {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (g : Spec (CommRingCat.of R) ⟶ Y)
    (hmax : g.base (⟨IsLocalRing.maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) ∈
      Set.range f.base) :
    Set.range g.base ⊆ Set.range f.base := by
  rintro _ ⟨x, rfl⟩
  let U : TopologicalSpace.Opens (Spec (CommRingCat.of R)) := g ⁻¹ᵁ f.opensRange
  exact local_spec_mem_of_max_mem U hmax x

private lemma map_irrelevant_eq_top_of_span {k : Type u} [Field k]
    {A : Type u} [CommRing A] [Algebra k A] {a b : A}
    (hab : Ideal.span ({a, b} : Set A) = ⊤) :
    let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
    Ideal.map (((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).comp
        (MvPolynomial.aeval (R := k) ![a, b]).toRingHom)
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) k)).toIdeal =
      ⊤ := by
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let ev : MvPolynomial (Fin 2) k →+* A := (MvPolynomial.aeval (R := k) ![a, b]).toRingHom
  have hx_mem : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := fun i => by
    change (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne 𝒜 (MvPolynomial.isHomogeneous_X k i) one_ne_zero
  have hev : Ideal.map ev (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤ := by
    rw [eq_top_iff, ← hab, Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · have h0 := Ideal.mem_map_of_mem ev (hx_mem 0)
      simpa [ev] using h0
    · have h1 := Ideal.mem_map_of_mem ev (hx_mem 1)
      simpa [ev] using h1
  change Ideal.map (((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).comp ev)
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤
  rw [← Ideal.map_map, hev, Ideal.map_top]

private noncomputable def projPt {k : Type u} [Field k]
    {A : Type u} [CommRing A] [Algebra k A] (a b : A)
    (hab : Ideal.span ({a, b} : Set A) = ⊤) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶
      Over.mk (OMA.S_mo_172414.projLineToSpec k) :=
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  let ev : MvPolynomial (Fin 2) k →+* A := (MvPolynomial.aeval (R := k) ![a, b]).toRingHom
  let f : MvPolynomial (Fin 2) k →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).comp ev
  let hf := map_irrelevant_eq_top_of_span (k := k) hab
  Over.homMk (Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin 2) k) f hf)
    (by
      change Proj.fromOfGlobalSections _ f hf ≫
        (Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0)))) =
        Spec.map (CommRingCat.ofHom (algebraMap k A))
      rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp,
        ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
      congr 1
      ext c
      change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
          ((MvPolynomial.aeval (R := k) ![a, b]) (MvPolynomial.C c))) = algebraMap k A c
      simp)

private lemma fromOfGlobalSections_comp_SpecMap
    {σ A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (f : A →+* Γ(Spec R, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (f' : A →+* Γ(Spec S, ⊤)) (hf' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f' = ⊤)
    (hcomm : f' = ((Spec.map φ).appTop.hom).comp f) :
    Spec.map φ ≫ Proj.fromOfGlobalSections 𝒜 f hf = Proj.fromOfGlobalSections 𝒜 f' hf' := by
  refine (Proj.openCoverOfMapIrrelevantEqTop 𝒜 f' hf').hom_ext _ _ fun ri => ?_
  rcases ri with ⟨n, r, hn, hr⟩
  change ((Spec S).basicOpen (f' r)).ι ≫ Spec.map φ ≫ Proj.fromOfGlobalSections 𝒜 f hf =
    ((Spec S).basicOpen (f' r)).ι ≫ Proj.fromOfGlobalSections 𝒜 f' hf'
  have hpre : (Spec S).basicOpen (f' r) ≤ (Spec.map φ) ⁻¹ᵁ (Spec R).basicOpen (f r) := by
    rw [Scheme.Hom.preimage_basicOpen, hcomm]; exact le_rfl
  rw [← Category.assoc, ← (Spec.map φ).resLE_comp_ι hpre, Category.assoc]
  have h1 : ((Spec R).basicOpen (f r)).ι ≫ Proj.fromOfGlobalSections 𝒜 f hf =
      Proj.toBasicOpenOfGlobalSections 𝒜 f rfl hn hr ≫ (Proj.basicOpen 𝒜 r).ι := by
    have := Proj.fromOfGlobalSections_resLE 𝒜 f hf hn hr
    rw [← this, Scheme.Hom.resLE_comp_ι]
  have h2 : ((Spec S).basicOpen (f' r)).ι ≫ Proj.fromOfGlobalSections 𝒜 f' hf' =
      Proj.toBasicOpenOfGlobalSections 𝒜 f' rfl hn hr ≫ (Proj.basicOpen 𝒜 r).ι := by
    have := Proj.fromOfGlobalSections_resLE 𝒜 f' hf' hn hr
    rw [← this, Scheme.Hom.resLE_comp_ι]
  rw [h1, h2, ← Category.assoc]
  congr 1
  simp only [Proj.toBasicOpenOfGlobalSections, ← Category.assoc]
  congr 1
  let locMap : Localization.Away (f r) →+* Localization.Away (f' r) :=
    IsLocalization.map (M := .powers (f r)) (T := .powers (f' r))
      (Localization.Away (f' r)) (Spec.map φ).appTop.hom (by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers, hcomm]; simp)
  have hstep : Spec.map (CommRingCat.ofHom locMap) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec R, ⊤) (Localization.Away (f r)))) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec S, ⊤) (Localization.Away (f' r)))) ≫
      Spec.map (Spec.map φ).appTop := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change locMap (algebraMap _ _ x) = algebraMap _ _ ((Spec.map φ).appTop x)
    simp [locMap]
  have hsq : (((Spec.map φ).resLE ((Spec R).basicOpen (f r)) ((Spec S).basicOpen (f' r)) hpre ≫
      ((Spec R).isoOfEq ((Spec R).toSpecΓ_preimage_basicOpen (f r))).inv) ≫
      (Spec R).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f r)) ≫
      (basicOpenIsoSpecAway (f r)).hom =
      ((((Spec S).isoOfEq ((Spec S).toSpecΓ_preimage_basicOpen (f' r))).inv ≫
      (Spec S).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f' r)) ≫
      (basicOpenIsoSpecAway (f' r)).hom) ≫
      Spec.map (CommRingCat.ofHom locMap) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(Spec R, ⊤) (Localization.Away (f r)))))]
    simp only [Category.assoc, hstep]
    let UR : (Spec Γ(Spec R, ⊤)).Opens := PrimeSpectrum.basicOpen (f r)
    let US : (Spec Γ(Spec S, ⊤)).Opens := PrimeSpectrum.basicOpen (f' r)
    have hfacR : (basicOpenIsoSpecAway (f r)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec R, ⊤) (Localization.Away (f r)))) =
        UR.ι := basicOpenIsoSpecAway_hom_SpecMap (f r)
    have hfacS : (basicOpenIsoSpecAway (f' r)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec S, ⊤) (Localization.Away (f' r)))) =
        US.ι := basicOpenIsoSpecAway_hom_SpecMap (f' r)
    rw [hfacR, ← Category.assoc (basicOpenIsoSpecAway (f' r)).hom, hfacS]
    have hmrR : ((Spec R).toSpecΓ ∣_ UR) ≫ UR.ι = ((Spec R).toSpecΓ ⁻¹ᵁ UR).ι ≫ (Spec R).toSpecΓ :=
      morphismRestrict_ι (Spec R).toSpecΓ UR
    have hmrS : ((Spec S).toSpecΓ ∣_ US) ≫ US.ι = ((Spec S).toSpecΓ ⁻¹ᵁ US).ι ≫ (Spec S).toSpecΓ :=
      morphismRestrict_ι (Spec S).toSpecΓ US
    have hmrR' : ((Spec R).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f r)) ≫ UR.ι =
        ((Spec R).toSpecΓ ⁻¹ᵁ UR).ι ≫ (Spec R).toSpecΓ := hmrR
    have hmrS' : ((Spec S).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f' r)) ≫ US.ι =
        ((Spec S).toSpecΓ ⁻¹ᵁ US).ι ≫ (Spec S).toSpecΓ := hmrS
    rw [hmrR', ← Category.assoc ((Spec S).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f' r)),
      hmrS']
    dsimp only [UR, US]
    simp only [Scheme.isoOfEq_inv, Category.assoc, Scheme.homOfLE_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc]
    rw [Scheme.toSpecΓ_naturality (Spec.map φ)]
  rw [hsq, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply RingHom.ext
  intro z
  simp only [RingHom.coe_comp, Function.comp_apply, HomogeneousLocalization.algebraMap_apply]
  change (locMap.comp (IsLocalization.map (M := .powers r) (T := .powers (f r))
    (Localization.Away (f r)) f _)) z.val =
    IsLocalization.map (M := .powers r) (T := .powers (f' r))
      (Localization.Away (f' r)) f' _ z.val
  congr 1
  apply IsLocalization.ringHom_ext (M := .powers r)
  apply RingHom.ext
  intro a
  simp [locMap, hcomm]

private lemma projPt_comp {k : Type u} [Field k]
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (ψ : A →ₐ[k] B) (a b : A)
    (hab : Ideal.span ({a, b} : Set A) = ⊤)
    (hab' : Ideal.span ({ψ a, ψ b} : Set B) = ⊤) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projPt (k := k) a b hab).left =
      (projPt (k := k) (ψ a) (ψ b) hab').left := by
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  apply fromOfGlobalSections_comp_SpecMap
  apply RingHom.ext
  intro p
  change (Scheme.ΓSpecIso (CommRingCat.of B)).inv ((MvPolynomial.aeval (R := k) ![ψ a, ψ b]) p) =
    (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ((MvPolynomial.aeval (R := k) ![a, b]) p))
  have hnat := congrArg (fun θ => θ ((MvPolynomial.aeval (R := k) ![a, b]) p))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom))
  have hev : (MvPolynomial.aeval (R := k) ![ψ a, ψ b]) p =
      ψ ((MvPolynomial.aeval (R := k) ![a, b]) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add x y hx hy => simp [hx, hy]
    | mul_X x i hx =>
        fin_cases i
        · change MvPolynomial.aeval (R := k) ![ψ a, ψ b] (x * MvPolynomial.X 0) =
            ψ (MvPolynomial.aeval (R := k) ![a, b] (x * MvPolynomial.X 0))
          simp [hx]
        · change MvPolynomial.aeval (R := k) ![ψ a, ψ b] (x * MvPolynomial.X 1) =
            ψ (MvPolynomial.aeval (R := k) ![a, b] (x * MvPolynomial.X 1))
          simp [hx]
  rw [hev]
  exact hnat

private lemma fromOfGlobalSections_unit_lift_eq
    {k : Type u} [Field k] (𝒜 : ℕ → Submodule k (MvPolynomial (Fin 2) k)) [GradedRing 𝒜]
    {L : Type u} [CommRing L] [Algebra k L] (a b : L)
    (i j : Fin 2) (hXi : MvPolynomial.X i ∈ 𝒜 1) (hXj : MvPolynomial.X j ∈ 𝒜 1)
    (hi : IsUnit (![a, b] i))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      (((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom).comp
        (MvPolynomial.aeval (R := k) ![a, b]).toRingHom) = ⊤)
    (l : Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))))
    (hl : l ≫ Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos =
      Proj.fromOfGlobalSections 𝒜
        (((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom).comp
          (MvPolynomial.aeval (R := k) ![a, b]).toRingHom) hf) :
    ((Scheme.ΓSpecIso _).inv ≫ l.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom
      (HomogeneousLocalization.Away.mk 𝒜 hXi 1 (MvPolynomial.X j)
        (by rw [one_smul]; exact hXj)) * ![a, b] i = ![a, b] j := by
  let ev : MvPolynomial (Fin 2) k →+* L := (MvPolynomial.aeval (R := k) ![a, b]).toRingHom
  let f : MvPolynomial (Fin 2) k →+* Γ(Spec (CommRingCat.of L), ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom).comp ev
  have hfi_unit : IsUnit (f (MvPolynomial.X i)) := by
    have hevi : ev (MvPolynomial.X i) = ![a, b] i := by simp [ev]
    change IsUnit ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom (ev (MvPolynomial.X i)))
    rw [hevi]
    exact hi.map _
  have hev_pow : ∀ y : Submonoid.powers (MvPolynomial.X i), IsUnit (ev y.1) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    have : ev (MvPolynomial.X i) = ![a, b] i := by simp [ev]
    rw [this]
    exact hi.pow n
  let liftRing : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) →+* L :=
    (IsLocalization.lift (M := .powers (MvPolynomial.X i)) (g := ev) hev_pow).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)))
  let lift0 : Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) :=
    Spec.map (CommRingCat.ofHom liftRing)
  have htop_eq : (Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i)) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec (CommRingCat.of L)) hfi_unit
  have hlift0_eq : lift0 ≫ Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos =
      Proj.fromOfGlobalSections 𝒜 f hf := by
    have hcomp := Proj.fromOfGlobalSections_resLE 𝒜 f hf one_pos hXi
    have hι : ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι ≫
        Proj.fromOfGlobalSections 𝒜 f hf =
        Proj.toBasicOpenOfGlobalSections 𝒜 f rfl one_pos hXi ≫
        (Proj.basicOpen 𝒜 (MvPolynomial.X i)).ι := by
      rw [← hcomp, Scheme.Hom.resLE_comp_ι]
    have h_epi : Epi ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι := by
      let e := (Spec (CommRingCat.of L)).isoOfEq htop_eq ≪≫ Scheme.topIso (Spec (CommRingCat.of L))
      have he : e.hom = ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι := by
        simp [e, Scheme.isoOfEq_hom, Scheme.topIso_hom]
      rw [← he]; infer_instance
    rw [← cancel_epi ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι,
      ← Category.assoc, hι, Proj.toBasicOpenOfGlobalSections, Category.assoc, Category.assoc,
      Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    congr 1
    simp only [Category.assoc]
    let gL : Localization.Away (f (MvPolynomial.X i)) →+* L :=
      IsLocalization.lift (M := .powers (f (MvPolynomial.X i)))
        (g := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom) (by
          rintro ⟨_, n, rfl⟩; exact (hfi_unit.pow n).map _)
    let UL : (Spec Γ(Spec (CommRingCat.of L), ⊤)).Opens :=
      PrimeSpectrum.basicOpen (f (MvPolynomial.X i))
    have hleft_iso : (((Spec (CommRingCat.of L)).isoOfEq
        ((Spec (CommRingCat.of L)).toSpecΓ_preimage_basicOpen (f (MvPolynomial.X i)))).inv ≫
        (Spec (CommRingCat.of L)).toSpecΓ ∣_ UL) ≫
        (basicOpenIsoSpecAway (f (MvPolynomial.X i))).hom =
        ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι ≫
        Spec.map (CommRingCat.ofHom gL) := by
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(Spec (CommRingCat.of L), ⊤) (Localization.Away (f (MvPolynomial.X i))))))]
      have hfac : (basicOpenIsoSpecAway (f (MvPolynomial.X i))).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap Γ(Spec (CommRingCat.of L), ⊤)
              (Localization.Away (f (MvPolynomial.X i))))) = UL.ι :=
        basicOpenIsoSpecAway_hom_SpecMap (f (MvPolynomial.X i))
      have hrl : Spec.map (CommRingCat.ofHom gL) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap Γ(Spec (CommRingCat.of L), ⊤)
              (Localization.Away (f (MvPolynomial.X i))))) =
          (Spec (CommRingCat.of L)).toSpecΓ := by
        rw [← Spec.map_comp, ← SpecMap_ΓSpecIso_hom]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [gL]
      rw [Category.assoc, hfac, Category.assoc, morphismRestrict_ι,
        ← Category.assoc ((Spec (CommRingCat.of L)).isoOfEq _).inv,
        Scheme.isoOfEq_inv, Scheme.homOfLE_ι, Category.assoc, hrl]
    have hleft' : (((Spec (CommRingCat.of L)).isoOfEq
        ((Spec (CommRingCat.of L)).toSpecΓ_preimage_basicOpen (f (MvPolynomial.X i)))).inv ≫
        (Spec (CommRingCat.of L)).toSpecΓ ∣_ PrimeSpectrum.basicOpen (f (MvPolynomial.X i)) ≫
        (basicOpenIsoSpecAway (f (MvPolynomial.X i))).hom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.comp
          (IsLocalization.map (M := .powers (MvPolynomial.X i))
            (T := .powers (f (MvPolynomial.X i)))
            (Localization.Away (f (MvPolynomial.X i))) f (by
              rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]))
          (algebraMap (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))
            (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k))))) =
        ((Spec (CommRingCat.of L)).basicOpen (f (MvPolynomial.X i))).ι ≫ lift0 := by
      rw [← Category.assoc ((Spec (CommRingCat.of L)).isoOfEq _).inv,
        show (((Spec (CommRingCat.of L)).isoOfEq _).inv ≫
          (Spec (CommRingCat.of L)).toSpecΓ ∣_ _) ≫
          (basicOpenIsoSpecAway (f (MvPolynomial.X i))).hom = _ from hleft_iso,
        Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      have hpow_le : Submonoid.powers (MvPolynomial.X i) ≤
          Submonoid.comap f (Submonoid.powers (f (MvPolynomial.X i))) := by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]
      change (gL.comp (IsLocalization.map (M := .powers (MvPolynomial.X i))
        (T := .powers (f (MvPolynomial.X i))) (Localization.Away (f (MvPolynomial.X i))) f
        hpow_le)) z.val =
        IsLocalization.lift (M := .powers (MvPolynomial.X i)) (g := ev) hev_pow z.val
      congr 1
      apply IsLocalization.ringHom_ext (M := .powers (MvPolynomial.X i : MvPolynomial (Fin 2) k))
      apply RingHom.ext; intro p
      simp only [RingHom.coe_comp, Function.comp_apply, IsLocalization.map_eq,
        IsLocalization.lift_eq, gL]
      change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of L)).inv (ev p)) = ev p
      simp
    simpa only [Category.assoc] using hleft'.symm
  have : IsOpenImmersion (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos) :=
    inferInstance
  have hl_eq : l = lift0 :=
    (cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos)).mp (hl.trans hlift0_eq.symm)
  have hρ_eq : ((Scheme.ΓSpecIso _).inv ≫ l.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom = liftRing := by
    rw [hl_eq]
    have h := congrArg CommRingCat.Hom.hom
      (show (Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom liftRing)).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom = CommRingCat.ofHom liftRing by
        rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc])
    exact h
  rw [hρ_eq]
  simp only [liftRing, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', pow_one]
  let Xi : MvPolynomial (Fin 2) k := MvPolynomial.X i
  let Xj : MvPolynomial (Fin 2) k := MvPolynomial.X j
  have h1 := congrArg (IsLocalization.lift (M := Submonoid.powers Xi) hev_pow)
    (IsLocalization.mk'_spec' (Localization (Submonoid.powers Xi))
      Xj ⟨Xi, Submonoid.mem_powers Xi⟩)
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, mul_comm] at h1
  have hXi_ev : ev Xi = ![a, b] i := MvPolynomial.aeval_X ![a, b] i
  have hXj_ev : ev Xj = ![a, b] j := MvPolynomial.aeval_X ![a, b] j
  rw [show (↑(⟨Xi, Submonoid.mem_powers Xi⟩ : Submonoid.powers Xi) : MvPolynomial (Fin 2) k) = Xi
    from rfl, hXi_ev, hXj_ev] at h1
  exact h1

private lemma mvPoly_sub_eval_mem_span {k : Type u} [Field k] (p : MvPolynomial (Fin 2) k) :
    p - MvPolynomial.C (MvPolynomial.eval ![0, 0] p) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add x y hx hy =>
      have h : x + y - MvPolynomial.C (MvPolynomial.eval ![0, 0] (x + y)) =
          (x - MvPolynomial.C (MvPolynomial.eval ![0, 0] x)) +
          (y - MvPolynomial.C (MvPolynomial.eval ![0, 0] y)) := by
        simp only [map_add]; ring
      rw [h]; exact Ideal.add_mem _ hx hy
  | mul_X x i _ =>
      fin_cases i
      · change x * MvPolynomial.X 0 -
          MvPolynomial.C (MvPolynomial.eval ![0, 0] (x * MvPolynomial.X 0)) ∈ _
        simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
      · change x * MvPolynomial.X 1 -
          MvPolynomial.C (MvPolynomial.eval ![0, 0] (x * MvPolynomial.X 1)) ∈ _
        simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))

private lemma local_proj_extract_aux {k : Type u} [Field k]
    {S L : Type u} [CommRing S] [Algebra k S] [IsLocalRing S]
    [CommRing L] [Algebra k L] (ψ : S →ₐ[k] L)
    (φ : Spec (CommRingCat.of S) ⟶ OMA.S_mo_172414.projLine k)
    (a b : L) (hab : Ideal.span ({a, b} : Set L) = ⊤)
    (ha : IsUnit a) (hb : IsUnit b)
    (heq : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ φ = (projPt (k := k) a b hab).left) :
    (∃ c : S, ψ c * a = b) ∨ (∃ c : S, ψ c * b = a) := by
  classical
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let φ' : Spec (CommRingCat.of S) ⟶ Proj 𝒜 := φ
  let m : Spec (CommRingCat.of S) := ⟨IsLocalRing.maximalIdeal S, inferInstance⟩
  have hrel : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (φ'.base m).asHomogeneousIdeal.toIdeal :=
    (φ'.base m).not_irrelevant_le
  have hor : MvPolynomial.X 0 ∉ (φ'.base m).asHomogeneousIdeal.toIdeal ∨
      MvPolynomial.X 1 ∉ (φ'.base m).asHomogeneousIdeal.toIdeal := by
    by_contra hboth
    have h0 : MvPolynomial.X 0 ∈ (φ'.base m).asHomogeneousIdeal.toIdeal :=
      not_not.mp fun h => hboth (Or.inl h)
    have h1 : MvPolynomial.X 1 ∈ (φ'.base m).asHomogeneousIdeal.toIdeal :=
      not_not.mp fun h => hboth (Or.inr h)
    apply hrel
    intro p hp
    have hp_ev : MvPolynomial.eval ![0, 0] p = 0 := by
      have hd0 : DirectSum.decompose 𝒜 p 0 = 0 := Subtype.ext
        ((HomogeneousIdeal.mem_irrelevant_iff 𝒜 p).mp hp)
      have hdecomp : p = ∑ i ∈ (DirectSum.decompose 𝒜 p).support,
          ((DirectSum.decompose 𝒜 p i : 𝒜 i) : MvPolynomial (Fin 2) k) :=
        (DirectSum.sum_support_decompose 𝒜 p).symm
      rw [hdecomp, map_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : n ≠ 0 := fun hz => by
        rw [hz] at hn
        exact (DFinsupp.mem_support_toFun _ _).mp hn hd0
      have hhom : ((DirectSum.decompose 𝒜 p n : 𝒜 n) : MvPolynomial (Fin 2) k).IsHomogeneous n :=
        (DirectSum.decompose 𝒜 p n).2
      let q : MvPolynomial (Fin 2) k := (DirectSum.decompose 𝒜 p n).1
      change MvPolynomial.eval ![0, 0] q = 0
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdeg : d 0 + d 1 = n := by
        have hw : (Finsupp.weight (1 : Fin 2 → ℕ)) d = n :=
          hhom (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
      have hnz : d 0 ≠ 0 ∨ d 1 ≠ 0 := by omega
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      rcases hnz with h0' | h1'
      · simp [zero_pow h0']
      · simp [zero_pow h1']
    have hsub := mvPoly_sub_eval_mem_span p
    rw [hp_ev, map_zero, sub_zero] at hsub
    exact (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)) hsub
  have extract_at : ∀ (i j : Fin 2),
      MvPolynomial.X i ∉ (φ'.base m).asHomogeneousIdeal.toIdeal →
      IsUnit (![a, b] i) → ∃ c : S, ψ c * ![a, b] i = ![a, b] j := by
    intro i j hi_nmem hi_unit
    have hXi : MvPolynomial.X i ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k i
    have hXj : MvPolynomial.X j ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k j
    have : IsOpenImmersion (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos) := inferInstance
    have hmem : φ'.base m ∈ Set.range (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos).base := by
      have hrange := Proj.opensRange_awayι 𝒜 (MvPolynomial.X i) hXi one_pos
      have hm : φ'.base m ∈ Proj.basicOpen 𝒜 (MvPolynomial.X i) := hi_nmem
      rwa [← hrange] at hm
    have hsub : Set.range φ'.base ⊆
        Set.range (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos).base :=
      range_subset_of_local_max (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos) φ' hmem
    let lS := IsOpenImmersion.lift (Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos) φ' hsub
    have hlS : lS ≫ Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos = φ' :=
      IsOpenImmersion.lift_fac _ _ _
    let xji : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
      HomogeneousLocalization.Away.mk 𝒜 hXi 1 (MvPolynomial.X j) (by rw [one_smul]; exact hXj)
    let c : S :=
      ((Scheme.ΓSpecIso _).inv ≫ lS.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom xji
    refine ⟨c, ?_⟩
    have hlL : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ lS) ≫
        Proj.awayι 𝒜 (MvPolynomial.X i) hXi one_pos =
        Proj.fromOfGlobalSections 𝒜
          (((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom).comp
            (MvPolynomial.aeval (R := k) ![a, b]).toRingHom)
          (map_irrelevant_eq_top_of_span (k := k) hab) := by
      rw [Category.assoc, hlS]; exact heq
    have hspec := fromOfGlobalSections_unit_lift_eq 𝒜 a b i j hXi hXj hi_unit
      (map_irrelevant_eq_top_of_span (k := k) hab)
      (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ lS) hlL
    have hψc : ψ c =
        ((Scheme.ΓSpecIso _).inv ≫
          (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ lS).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom xji := by
      have hnat := congrArg (fun θ => θ (lS.appTop ((Scheme.ΓSpecIso _).inv xji)))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ.toRingHom))
      exact hnat.symm
    rw [hψc]; exact hspec
  rcases hor with h0 | h1
  · left; exact extract_at 0 1 h0 ha
  · right; exact extract_at 1 0 h1 hb

/-! ### Section 4: The two-parameter family on `Res_{k / 𝔽_p} (ℙ¹_k)` and main disproof -/

private lemma tmul_pow_eq {F k R : Type u} [CommRing F] [CommRing k] [CommRing R]
    [Algebra F k] [Algebra F R] (u : R) (t : k) :
    ∀ n : ℕ, (u ⊗ₜ[F] t) ^ n = (u ^ n) ⊗ₜ[F] (t ^ n)
  | 0 => by rw [pow_zero, pow_zero, pow_zero, Algebra.TensorProduct.one_def]
  | n + 1 => by
      rw [pow_succ, pow_succ, pow_succ, tmul_pow_eq u t n, Algebra.TensorProduct.tmul_mul_tmul]

private lemma span_one_sub_ut_v_eq_top {F k R : Type u} [CommRing F] [CommRing k] [CommRing R]
    [Algebra F k] [Algebra F R] (t : k) (u v : R) (N : ℕ)
    (huv : u ^ N ∈ Ideal.span ({v} : Set R)) :
    Ideal.span ({(1 : R ⊗[F] k) - u ⊗ₜ t,
      (1 : R ⊗[F] k) - u ⊗ₜ t + v ⊗ₜ 1} : Set (R ⊗[F] k)) = ⊤ := by
  rw [Ideal.mem_span_singleton] at huv
  rcases huv with ⟨w, hw⟩
  set a : R ⊗[F] k := (1 : R ⊗[F] k) - u ⊗ₜ t
  set b : R ⊗[F] k := (1 : R ⊗[F] k) - u ⊗ₜ t + v ⊗ₜ 1
  set s : R ⊗[F] k := ∑ j ∈ Finset.range N, (u ⊗ₜ t) ^ j
  have hgeom : s * a = (1 : R ⊗[F] k) - (u ⊗ₜ t) ^ N := by
    have hg := geom_sum_mul (u ⊗ₜ t : R ⊗[F] k) N
    calc s * a = -(s * ((u ⊗ₜ t) - 1)) := by dsimp only [a]; ring
      _ = -((u ⊗ₜ t) ^ N - 1) := by rw [hg]
      _ = 1 - (u ⊗ₜ t) ^ N := by ring
  have hba : b - a = v ⊗ₜ 1 := by dsimp only [a, b]; ring
  have hcomb : s * a + (w ⊗ₜ (t ^ N)) * (b - a) = 1 := by
    rw [hgeom, tmul_pow_eq, hba, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm w v, ← hw]
    ring
  rw [Ideal.eq_top_iff_one, ← hcomb]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ s (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.sub_mem _
      (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl))))

private lemma specMap_ringHom_ext {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso S).hom) = f := by
  have h : f ≫ (Spec R).toSpecΓ = (Spec S).toSpecΓ ≫ Spec.map f.appTop :=
    Scheme.toSpecΓ_naturality f
  rw [← SpecMap_ΓSpecIso_hom, ← SpecMap_ΓSpecIso_hom] at h
  rw [Spec.map_comp, Spec.map_comp, ← h, Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

private lemma ringHom_of_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
  rw [Scheme.ΓSpecIso_naturality φ, Iso.inv_hom_id_assoc]

private lemma mvPoly_two_no_extension {k : Type u} [Field k] (t : k) (ht0 : t ≠ 0) :
    let P2 := MvPolynomial (Fin 2) k
    let m : Ideal P2 := RingHom.ker (MvPolynomial.eval ![t⁻¹, 0])
    let _ : m.IsPrime := RingHom.ker_isPrime _
    let Sk := Localization.AtPrime m
    let Kk := FractionRing P2
    let ψ : Sk →ₐ[k] Kk :=
      IsLocalization.liftAlgHom (M := m.primeCompl) (f := IsScalarTower.toAlgHom k P2 Kk)
        (fun y => isUnit_iff_ne_zero.mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective P2 Kk)).mpr
            (fun hy => y.2 (by rw [hy]; exact m.zero_mem))))
    let ιK := algebraMap P2 Kk
    let a : Kk := 1 - ιK (MvPolynomial.X 0) * algebraMap k Kk t
    let b : Kk := 1 - ιK (MvPolynomial.X 0) * algebraMap k Kk t + ιK (MvPolynomial.X 1)
    ¬ ((∃ c : Sk, ψ c * a = b) ∨ (∃ c : Sk, ψ c * b = a)) := by
  intro P2 m _ Sk Kk ψ ιK a b h
  have hinj : Function.Injective ιK := IsFractionRing.injective P2 Kk
  let uP : P2 := MvPolynomial.X 0
  let vP : P2 := MvPolynomial.X 1
  let aP : P2 := 1 - uP * MvPolynomial.C t
  let bP : P2 := 1 - uP * MvPolynomial.C t + vP
  have ha_eq : a = ιK aP := by
    simp only [a, aP, uP, map_sub, map_one, map_mul]; rfl
  have hb_eq : b = ιK bP := by
    simp only [b, bP, uP, vP, map_add, map_sub, map_one, map_mul]; rfl
  have hmk : ∀ (r : P2) (s : m.primeCompl),
      ψ (IsLocalization.mk' Sk r s) * ιK (s : P2) = ιK r := by
    intro r s
    have h1 := congrArg ψ (IsLocalization.mk'_spec' Sk r s)
    rw [map_mul] at h1
    have h2 : ψ (algebraMap P2 Sk (s : P2)) = ιK (s : P2) :=
      (by rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _)
    have h3 : ψ (algebraMap P2 Sk r) = ιK r :=
      (by rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _)
    rw [h2, h3] at h1
    rw [mul_comm]; exact h1
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨⟨c0, d0⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl c
    have hd0_ne : MvPolynomial.eval ![t⁻¹, 0] (d0 : P2) ≠ 0 := d0.2
    have hmul : c0 * aP = (d0 : P2) * bP := by
      apply hinj
      rw [map_mul, map_mul, ← ha_eq, ← hb_eq]
      calc ιK c0 * a = (ψ (IsLocalization.mk' Sk c0 d0) * ιK d0) * a := by rw [hmk]
        _ = (ψ (IsLocalization.mk' Sk c0 d0) * a) * ιK d0 := by ring
        _ = b * ιK d0 := by rw [hc]
        _ = ιK d0 * b := mul_comm _ _
    let ev1 : P2 →ₐ[k] Polynomial k :=
      MvPolynomial.aeval (R := k) ![Polynomial.C t⁻¹, Polynomial.X]
    have h1 := congrArg ev1 hmul
    have ha1 : ev1 aP = 0 := by
      dsimp only [ev1, aP, uP, P2]
      rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Matrix.cons_val_zero, ← Polynomial.C_mul,
        inv_mul_cancel₀ ht0, map_one, sub_self]
    have hb1 : ev1 bP = Polynomial.X := by
      have : ev1 bP = ev1 aP + ev1 vP := by dsimp only [bP, aP]; rw [map_add]
      rw [this, ha1, zero_add]
      dsimp only [ev1, vP, P2]
      rw [MvPolynomial.aeval_X]; rfl
    rw [map_mul, ha1, mul_zero, map_mul, hb1] at h1
    have hd1 : ev1 (d0 : P2) = 0 := (mul_eq_zero.mp h1.symm).resolve_right Polynomial.X_ne_zero
    have hd_ev : ∀ q : MvPolynomial (Fin 2) k,
        (ev1 q).eval 0 = MvPolynomial.eval ![t⁻¹, 0] q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r =>
          dsimp only [ev1, P2]
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
            MvPolynomial.eval_C]
      | add x y hx hy => rw [map_add, Polynomial.eval_add, map_add, hx, hy]
      | mul_X x i hx =>
          fin_cases i
          · rw [map_mul, Polynomial.eval_mul, map_mul, hx]
            congr 1; dsimp only [ev1, P2]
            change (MvPolynomial.aeval ![Polynomial.C t⁻¹, Polynomial.X]
              (MvPolynomial.X 0)).eval 0 = _
            rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]; simp
          · rw [map_mul, Polynomial.eval_mul, map_mul]
            dsimp only [ev1, P2]
            change _ * (MvPolynomial.aeval ![Polynomial.C t⁻¹, Polynomial.X]
              (MvPolynomial.X 1)).eval 0 = _ * MvPolynomial.eval ![t⁻¹, 0] (MvPolynomial.X 1)
            rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]; simp
    have hd_ev := hd_ev (d0 : P2)
    rw [hd1, Polynomial.eval_zero] at hd_ev
    exact hd0_ne hd_ev.symm
  · obtain ⟨⟨c0, d0⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl c
    have hd0_ne : MvPolynomial.eval ![t⁻¹, 0] (d0 : P2) ≠ 0 := d0.2
    have hmul : c0 * bP = (d0 : P2) * aP := by
      apply hinj
      rw [map_mul, map_mul, ← ha_eq, ← hb_eq]
      calc ιK c0 * b = (ψ (IsLocalization.mk' Sk c0 d0) * ιK d0) * b := by rw [hmk]
        _ = (ψ (IsLocalization.mk' Sk c0 d0) * b) * ιK d0 := by ring
        _ = a * ιK d0 := by rw [hc]
        _ = ιK d0 * a := mul_comm _ _
    let ev2 : P2 →ₐ[k] Polynomial k :=
      MvPolynomial.aeval (R := k) ![Polynomial.X, Polynomial.C t * Polynomial.X - 1]
    have h2 := congrArg ev2 hmul
    have ha2 : ev2 aP = 1 - Polynomial.X * Polynomial.C t := by
      dsimp only [ev2, aP, uP, P2]
      rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]; rfl
    have hb2 : ev2 bP = 0 := by
      have : ev2 bP = ev2 aP + ev2 vP := by dsimp only [bP, aP]; rw [map_add]
      rw [this, ha2]
      have hv2 : ev2 vP = Polynomial.C t * Polynomial.X - 1 := by
        dsimp only [ev2, vP, P2]; rw [MvPolynomial.aeval_X]; rfl
      rw [hv2]; ring
    have ha2_ne : ev2 aP ≠ 0 := by
      intro hz
      have h0 := congrArg (Polynomial.eval 0) hz
      rw [ha2] at h0
      simp at h0
    rw [map_mul, hb2, mul_zero, map_mul] at h2
    have hd2 : ev2 (d0 : P2) = 0 := (mul_eq_zero.mp h2.symm).resolve_right ha2_ne
    have hd_ev : ∀ q : MvPolynomial (Fin 2) k,
        (ev2 q).eval t⁻¹ = MvPolynomial.eval ![t⁻¹, 0] q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r =>
          dsimp only [ev2, P2]
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
            MvPolynomial.eval_C]
      | add x y hx hy => rw [map_add, Polynomial.eval_add, map_add, hx, hy]
      | mul_X x i hx =>
          fin_cases i
          · rw [map_mul, Polynomial.eval_mul, map_mul, hx]
            congr 1; dsimp only [ev2, P2]
            change (MvPolynomial.aeval ![Polynomial.X, Polynomial.C t * Polynomial.X - 1]
              (MvPolynomial.X 0)).eval t⁻¹ = _
            rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]; simp
          · rw [map_mul, Polynomial.eval_mul, map_mul]
            dsimp only [ev2, P2]
            change _ * (MvPolynomial.aeval ![Polynomial.X, Polynomial.C t * Polynomial.X - 1]
              (MvPolynomial.X 1)).eval t⁻¹ = _ * MvPolynomial.eval ![t⁻¹, 0] (MvPolynomial.X 1)
            rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
            simp [mul_inv_cancel₀ ht0]
    have hd_ev := hd_ev (d0 : P2)
    rw [hd2, Polynomial.eval_zero] at hd_ev
    exact hd0_ne hd_ev.symm

private noncomputable def specOver (Fp R : Type u) [CommRing Fp] [CommRing R] [Algebra Fp R] :
    Over (Spec (CommRingCat.of Fp)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Fp R)))

private noncomputable def overMap {Fp R R' : Type u} [CommRing Fp]
    [CommRing R] [Algebra Fp R] [CommRing R'] [Algebra Fp R']
    (σ : R →ₐ[Fp] R') : specOver Fp R' ⟶ specOver Fp R :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Fp R)) =
      Spec.map (CommRingCat.ofHom (algebraMap Fp R'))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact σ.comp_algebraMap)

private noncomputable def weilFun (Fp k : Type u) [Field Fp] [Field k] [Algebra Fp k] :
    (Over (Spec (CommRingCat.of Fp)))ᵒᵖ ⥤ Type u :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp k)))).op ⋙
    yoneda.obj (Over.mk (OMA.S_mo_172414.projLineToSpec k))

private noncomputable def tensorLiftRingAux {Fp k A S : Type u} [CommRing Fp] [CommRing k]
    [CommRing A] [CommRing S] [Algebra Fp k] [Algebra Fp A] [Algebra Fp S]
    (f : A →ₐ[Fp] S) (g : k →ₐ[Fp] S) : A ⊗[Fp] k →+* S :=
  (Algebra.TensorProduct.lift f g (fun _ _ => mul_comm _ _)).toRingHom

private lemma tensorLiftRingAux_tmul {Fp k A S : Type u} [CommRing Fp] [CommRing k]
    [CommRing A] [CommRing S] [Algebra Fp k] [Algebra Fp A] [Algebra Fp S]
    (f : A →ₐ[Fp] S) (g : k →ₐ[Fp] S) (a : A) (b : k) :
    tensorLiftRingAux f g (a ⊗ₜ b) = f a * g b :=
  Algebra.TensorProduct.lift_tmul f g (fun _ _ => mul_comm _ _) a b

private noncomputable def tensorLiftRing {Fp k A S : Type u} [CommRing Fp] [CommRing k]
    [CommRing A] [CommRing S] [Algebra Fp k] [Algebra Fp A]
    (f : A →+* S) (g : k →+* S)
    (hfg : ∀ c : Fp, f (algebraMap Fp A c) = g (algebraMap Fp k c)) :
    A ⊗[Fp] k →+* S :=
  let instRS : Algebra Fp S := RingHom.toAlgebra (g.comp (algebraMap Fp k))
  let fA : @AlgHom Fp A S _ _ _ _ instRS :=
    { toRingHom := f, commutes' := fun c => hfg c }
  let gA : @AlgHom Fp k S _ _ _ _ instRS :=
    { toRingHom := g, commutes' := fun _ => rfl }
  @tensorLiftRingAux Fp k A S _ _ _ _ _ _ instRS fA gA

private lemma tensorLiftRing_tmul {Fp k A S : Type u} [CommRing Fp] [CommRing k]
    [CommRing A] [CommRing S] [Algebra Fp k] [Algebra Fp A]
    (f : A →+* S) (g : k →+* S)
    (hfg : ∀ c : Fp, f (algebraMap Fp A c) = g (algebraMap Fp k c))
    (a : A) (b : k) :
    tensorLiftRing f g hfg (a ⊗ₜ b) = f a * g b := by
  let instRS : Algebra Fp S := RingHom.toAlgebra (g.comp (algebraMap Fp k))
  let fA : @AlgHom Fp A S _ _ _ _ instRS :=
    { toRingHom := f, commutes' := fun c => hfg c }
  let gA : @AlgHom Fp k S _ _ _ _ instRS :=
    { toRingHom := g, commutes' := fun _ => rfl }
  exact @tensorLiftRingAux_tmul Fp k A S _ _ _ _ _ _ instRS fA gA a b

private noncomputable def weilPt {Fp k R : Type u} [Field Fp] [Field k] [Algebra Fp k]
    [CommRing R] [Algebra Fp R]
    (t : k) (u v : R) (huv : ∃ N : ℕ, u ^ N ∈ Ideal.span ({v} : Set R)) :
    (weilFun Fp k).obj (op (specOver Fp R)) :=
  Over.homMk
    ((pullbackSpecIso Fp R k).hom ≫
      (@projPt k _ (R ⊗[Fp] k) _
        (RingHom.toAlgebra (Algebra.TensorProduct.includeRight
          (R := Fp) (A := R) (B := k)).toRingHom)
        ((1 : R ⊗[Fp] k) - u ⊗ₜ t)
        ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1)
        (span_one_sub_ut_v_eq_top t u v huv.choose huv.choose_spec)).left)
    (by
      have hw := (@projPt k _ (R ⊗[Fp] k) _
        (RingHom.toAlgebra (Algebra.TensorProduct.includeRight
          (R := Fp) (A := R) (B := k)).toRingHom)
        ((1 : R ⊗[Fp] k) - u ⊗ₜ t)
        ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1)
        (span_one_sub_ut_v_eq_top t u v huv.choose huv.choose_spec)).w
      have hw' : (@projPt k _ (R ⊗[Fp] k) _
          (RingHom.toAlgebra (Algebra.TensorProduct.includeRight
            (R := Fp) (A := R) (B := k)).toRingHom)
          ((1 : R ⊗[Fp] k) - u ⊗ₜ t)
          ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1)
          (span_one_sub_ut_v_eq_top t u v huv.choose huv.choose_spec)).left ≫
          OMA.S_mo_172414.projLineToSpec k =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := Fp) (A := R) (B := k)).toRingHom) := hw
      change ((pullbackSpecIso Fp R k).hom ≫ _) ≫ OMA.S_mo_172414.projLineToSpec k =
        Limits.pullback.snd _ _
      rw [Category.assoc, hw']; exact pullbackSpecIso_hom_snd Fp R k)

private lemma weilPt_congr {Fp k R : Type u} [Field Fp] [Field k] [Algebra Fp k]
    [CommRing R] [Algebra Fp R]
    (t : k) {u₁ u₂ v₁ v₂ : R} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : ∃ N : ℕ, u₁ ^ N ∈ Ideal.span ({v₁} : Set R))
    (h₂ : ∃ N : ℕ, u₂ ^ N ∈ Ideal.span ({v₂} : Set R)) :
    weilPt (Fp := Fp) (k := k) t u₁ v₁ h₁ = weilPt (Fp := Fp) (k := k) t u₂ v₂ h₂ := by
  subst hu hv; rfl

private lemma weilPt_nat {Fp k R R' : Type u} [Field Fp] [Field k] [Algebra Fp k]
    [CommRing R] [Algebra Fp R] [CommRing R'] [Algebra Fp R']
    (t : k) (σ : R →ₐ[Fp] R') (u v : R)
    (h : ∃ N : ℕ, u ^ N ∈ Ideal.span ({v} : Set R))
    (h' : ∃ N : ℕ, (σ u) ^ N ∈ Ideal.span ({σ v} : Set R')) :
    (weilFun Fp k).map (overMap σ).op (weilPt t u v h) =
      weilPt t (σ u) (σ v) h' := by
  let instR : Algebra k (R ⊗[Fp] k) :=
    RingHom.toAlgebra (Algebra.TensorProduct.includeRight (R := Fp) (A := R) (B := k)).toRingHom
  let instR' : Algebra k (R' ⊗[Fp] k) :=
    RingHom.toAlgebra (Algebra.TensorProduct.includeRight (R := Fp) (A := R') (B := k)).toRingHom
  let ψ_ring : R ⊗[Fp] k →+* R' ⊗[Fp] k :=
    (Algebra.TensorProduct.map σ (AlgHom.id Fp k)).toRingHom
  let ψ : @AlgHom k (R ⊗[Fp] k) (R' ⊗[Fp] k) _ _ _ instR instR' :=
    { toRingHom := ψ_ring
      commutes' := fun c => by
        change (Algebra.TensorProduct.map σ (AlgHom.id Fp k)) (1 ⊗ₜ c) = 1 ⊗ₜ c
        simp }
  let π := Spec.map (CommRingCat.ofHom (algebraMap Fp k))
  let pbMap : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R'))) π ⟶
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R))) π :=
    ((Over.pullback π).map (overMap σ)).left
  have hpb : pbMap ≫ (pullbackSpecIso Fp R k).hom =
      (pullbackSpecIso Fp R' k).hom ≫ Spec.map (CommRingCat.ofHom ψ_ring) := by
    apply (cancel_mono (pullbackSpecIso Fp R k).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hfst : pbMap ≫ Limits.pullback.fst _ _ =
        Limits.pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
      Limits.pullback.lift_fst _ _ _
    have hsnd : pbMap ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
      Limits.pullback.lift_snd _ _ _
    apply Limits.pullback.hom_ext
    · rw [hfst, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h1 : ψ_ring.comp Algebra.TensorProduct.includeLeftRingHom =
          Algebra.TensorProduct.includeLeftRingHom.comp σ.toRingHom := by
        apply RingHom.ext; intro r; simp [ψ_ring]
      rw [h1, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc,
        pullbackSpecIso_hom_fst]
    · rw [hsnd, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← pullbackSpecIso_hom_snd Fp R' k]
      congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      symm
      change (Algebra.TensorProduct.map σ (AlgHom.id Fp k)) (1 ⊗ₜ c) = 1 ⊗ₜ c
      simp
  apply Over.OverMorphism.ext
  have hgoal :
      pbMap ≫ ((pullbackSpecIso Fp R k).hom ≫
        (@projPt k _ (R ⊗[Fp] k) _ instR
          ((1 : R ⊗[Fp] k) - u ⊗ₜ t) ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1)
          (span_one_sub_ut_v_eq_top t u v h.choose h.choose_spec)).left) =
      (pullbackSpecIso Fp R' k).hom ≫
        (@projPt k _ (R' ⊗[Fp] k) _ instR'
          ((1 : R' ⊗[Fp] k) - (σ u) ⊗ₜ t) ((1 : R' ⊗[Fp] k) - (σ u) ⊗ₜ t + (σ v) ⊗ₜ 1)
          (span_one_sub_ut_v_eq_top t (σ u) (σ v) h'.choose h'.choose_spec)).left := by
    rw [← Category.assoc, hpb, Category.assoc]
    congr 1
    have ha : ψ_ring ((1 : R ⊗[Fp] k) - u ⊗ₜ t) = (1 : R' ⊗[Fp] k) - (σ u) ⊗ₜ t := by
      simp [ψ_ring]
    have hb : ψ_ring ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1) =
        (1 : R' ⊗[Fp] k) - (σ u) ⊗ₜ t + (σ v) ⊗ₜ 1 := by
      simp [ψ_ring]
    have hcomp := @projPt_comp k _ (R ⊗[Fp] k) (R' ⊗[Fp] k) _ instR _ instR' ψ
      ((1 : R ⊗[Fp] k) - u ⊗ₜ t) ((1 : R ⊗[Fp] k) - u ⊗ₜ t + v ⊗ₜ 1)
      (span_one_sub_ut_v_eq_top t u v h.choose h.choose_spec)
      (by rw [show ψ _ = _ from ha, show ψ _ = _ from hb]
          exact span_one_sub_ut_v_eq_top t (σ u) (σ v) h'.choose h'.choose_spec)
    change Spec.map (CommRingCat.ofHom ψ_ring) ≫ _ = _
    rw [hcomp]
    have hpc : ∀ {x₁ x₂ y₁ y₂ : R' ⊗[Fp] k} (_ : x₁ = x₂) (_ : y₁ = y₂) h₁ h₂,
        (@projPt k _ (R' ⊗[Fp] k) _ instR' x₁ y₁ h₁).left =
          (@projPt k _ (R' ⊗[Fp] k) _ instR' x₂ y₂ h₂).left := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    exact hpc ha hb _ _
  exact hgoal

private noncomputable def awayToFrac {F : Type u} [Field F]
    {O : Type u} [CommRing O] [IsDomain O]
    (σ : MvPolynomial (Fin 2) F →+* O) (hv_ne : σ (MvPolynomial.X 1) ≠ 0) :
    Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) →+* FractionRing O :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X 1 : MvPolynomial (Fin 2) F))
    (g := (algebraMap O (FractionRing O)).comp σ) (by
      rintro ⟨_, n, rfl⟩; rw [map_pow]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
        (IsFractionRing.injective O (FractionRing O))).mpr hv_ne)).pow n)

private lemma open_pullback_relation {Fp : Type u} [Field Fp]
    {X_i : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X_i) [IsOpenImmersion j]
    (gH : Spec (CommRingCat.of (Localization.Away
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))) ⟶ X_i)
    (ψ : A.carrier →+* FractionRing (MvPolynomial (Fin 2) Fp))
    (hψ_compat :
      Spec.map (CommRingCat.ofHom ψ) ≫ j =
        Spec.map (CommRingCat.ofHom
          (awayToFrac (RingHom.id (MvPolynomial (Fin 2) Fp)) (MvPolynomial.X_ne_zero 1))) ≫ gH)
    {O : Type u} [CommRing O] [IsDomain O]
    (φO : A.carrier →+* O)
    (σ : MvPolynomial (Fin 2) Fp →+* O)
    (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
    (hO_compat :
      Spec.map (CommRingCat.ofHom ((algebraMap O (FractionRing O)).comp φO)) ≫ j =
        Spec.map (CommRingCat.ofHom (awayToFrac σ hv_ne)) ≫ gH)
    (a : A.carrier) (g h : MvPolynomial (Fin 2) Fp)
    (hψa : ψ a * algebraMap _ _ h = algebraMap _ _ g) :
    σ h * φO a = σ g := by
  let P2 := MvPolynomial (Fin 2) Fp
  let K := FractionRing P2
  let HR := Localization.Away (MvPolynomial.X 1 : P2)
  let KO := FractionRing O
  let ιHK : HR →+* K := awayToFrac (RingHom.id P2) (MvPolynomial.X_ne_zero 1)
  let ιHO : HR →+* KO := awayToFrac σ hv_ne
  let U := Limits.pullback j gH
  let p1 : U ⟶ Spec A := Limits.pullback.fst j gH
  let p2 : U ⟶ Spec (.of HR) := Limits.pullback.snd j gH
  have : IsOpenImmersion p2 := inferInstance
  let qK : Spec (.of K) ⟶ U := Limits.pullback.lift (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom ιHK)) hψ_compat
  let qO : Spec (.of KO) ⟶ U := Limits.pullback.lift
    (Spec.map (CommRingCat.ofHom ((algebraMap O KO).comp φO)))
    (Spec.map (CommRingCat.ofHom ιHO)) hO_compat
  let ptO : Spec (.of KO) := ⟨⊥, Ideal.isPrime_bot⟩
  let yO : Spec (.of HR) := (Spec.map (CommRingCat.ofHom ιHO)).base ptO
  have hyO_mem : yO ∈ (p2.opensRange.1 : Set (PrimeSpectrum HR)) := by
    refine ⟨qO.base ptO, ?_⟩
    change (qO ≫ p2).base ptO = yO
    rw [Limits.pullback.lift_snd]
  obtain ⟨U', ⟨_, ⟨r, rfl⟩, rfl⟩, hyO_r, hr_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hyO_mem p2.opensRange.isOpen
  have hr_ne_KO : ιHO r ≠ 0 := by
    intro hz
    exact hyO_r (by change ιHO r ∈ (⊥ : Ideal KO); rw [hz]; exact Submodule.zero_mem _)
  have hr_ne_H : r ≠ 0 := fun h0 => hr_ne_KO (by rw [h0, map_zero])
  have hHK_inj : Function.Injective ιHK := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨n_x, d_x⟩, hnx_eq⟩ :=
      IsLocalization.mk'_surjective (M := Submonoid.powers (MvPolynomial.X 1 : P2)) (S := HR) x
    subst hnx_eq
    have hspec := congrArg ιHK (IsLocalization.mk'_spec' HR n_x d_x)
    rw [map_mul, hx, mul_zero] at hspec
    have hn0 : ιHK (algebraMap P2 HR n_x) = 0 := hspec.symm
    dsimp only [ιHK, awayToFrac] at hn0
    rw [IsLocalization.lift_eq] at hn0
    have hn_eq : n_x = 0 := IsFractionRing.injective P2 K (hn0.trans (map_zero _).symm)
    dsimp only; rw [hn_eq, IsLocalization.mk'_zero]; exact Submodule.zero_mem _
  have hr_ne_K : ιHK r ≠ 0 := (map_ne_zero_iff ιHK hHK_inj).mpr hr_ne_H
  let HRr := Localization.Away r
  have hsub_range : Set.range (Spec.map (CommRingCat.ofHom (algebraMap HR HRr))).base ⊆
      Set.range p2.base := by
    intro z hz
    have hloc : Set.range (PrimeSpectrum.comap (algebraMap HR HRr)) =
        (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum HR)) :=
      PrimeSpectrum.localization_away_comap_range HRr r
    have hz' : z ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum HR)) := hloc ▸ hz
    exact hr_sub hz'
  let lr : Spec (.of HRr) ⟶ U :=
    IsOpenImmersion.lift p2 (Spec.map (CommRingCat.ofHom (algebraMap HR HRr))) hsub_range
  have hlr : lr ≫ p2 = Spec.map (CommRingCat.ofHom (algebraMap HR HRr)) :=
    IsOpenImmersion.lift_fac _ _ _
  let ρr : A.carrier →+* HRr :=
    ((Scheme.ΓSpecIso A).inv ≫ (lr ≫ p1).appTop ≫ (Scheme.ΓSpecIso (.of HRr)).hom).hom
  have hρr_spec : Spec.map (CommRingCat.ofHom ρr) = lr ≫ p1 := specMap_ringHom_ext (lr ≫ p1)
  let ιrK : HRr →+* K := IsLocalization.lift (M := .powers r) (g := ιHK) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr hr_ne_K).pow n)
  let ιrO : HRr →+* KO := IsLocalization.lift (M := .powers r) (g := ιHO) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr hr_ne_KO).pow n)
  have hιrK_inj : Function.Injective ιrK := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨nx, dx⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
    have hspec := congrArg ιrK (IsLocalization.mk'_spec' HRr nx dx)
    rw [map_mul, hx, mul_zero] at hspec
    have hn0 : ιrK (algebraMap HR HRr nx) = 0 := hspec.symm
    rw [IsLocalization.lift_eq] at hn0
    have hnx : nx = 0 := hHK_inj (hn0.trans (map_zero _).symm)
    dsimp only; rw [hnx, IsLocalization.mk'_zero]; exact Submodule.zero_mem _
  have hK_fac : Spec.map (CommRingCat.ofHom ιrK) ≫ lr = qK := by
    apply (cancel_mono p2).mp
    rw [Category.assoc, hlr, Limits.pullback.lift_snd, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [ιrK]
  have hO_fac : Spec.map (CommRingCat.ofHom ιrO) ≫ lr = qO := by
    apply (cancel_mono p2).mp
    rw [Category.assoc, hlr, Limits.pullback.lift_snd, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [ιrO]
  have hρr_K : ιrK.comp ρr = ψ := by
    have hs : Spec.map (CommRingCat.ofHom (ιrK.comp ρr)) = Spec.map (CommRingCat.ofHom ψ) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hρr_spec, ← Category.assoc, hK_fac,
        Limits.pullback.lift_fst]
    exact congrArg CommRingCat.Hom.hom (by
      have := congrArg (fun m => (Scheme.ΓSpecIso A).inv ≫ m.appTop ≫
        (Scheme.ΓSpecIso (.of K)).hom) hs
      simpa only [ringHom_of_specMap] using this)
  have hρr_O : ιrO.comp ρr = (algebraMap O KO).comp φO := by
    have hs : Spec.map (CommRingCat.ofHom (ιrO.comp ρr)) =
        Spec.map (CommRingCat.ofHom ((algebraMap O KO).comp φO)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hρr_spec, ← Category.assoc, hO_fac,
        Limits.pullback.lift_fst]
    exact congrArg CommRingCat.Hom.hom (by
      have := congrArg (fun m => (Scheme.ΓSpecIso A).inv ≫ m.appTop ≫
        (Scheme.ΓSpecIso (.of KO)).hom) hs
      simpa only [ringHom_of_specMap] using this)
  have hrel_r : algebraMap HR HRr (algebraMap P2 HR h) * ρr a =
      algebraMap HR HRr (algebraMap P2 HR g) := by
    apply hιrK_inj
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq]
    dsimp only [ιHK, awayToFrac]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    have haK : ιrK (ρr a) = ψ a := congrArg (fun θ => θ a) hρr_K
    rw [haK, mul_comm]; exact hψa
  have hrel_KO := congrArg ιrO hrel_r
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hrel_KO
  dsimp only [ιHO, awayToFrac] at hrel_KO
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at hrel_KO
  have haO : ιrO (ρr a) = algebraMap O KO (φO a) := congrArg (fun θ => θ a) hρr_O
  rw [haO] at hrel_KO
  apply IsFractionRing.injective O KO
  simpa only [map_mul, RingHom.comp_apply] using hrel_KO

private lemma blowup_algHom_injective {F : Type u} [Field F] :
    let P2 := MvPolynomial (Fin 2) F
    let K := FractionRing P2
    let uK := algebraMap P2 K (MvPolynomial.X 0)
    let vK := algebraMap P2 K (MvPolynomial.X 1)
    Function.Injective (MvPolynomial.aeval (R := F) (![uK / vK, vK] : Fin 2 → K)) := by
  intro P2 K uK vK
  have hv0 : vK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr (MvPolynomial.X_ne_zero 1)
  let φ : P2 →ₐ[F] K := MvPolynomial.aeval (R := F) (![uK / vK, vK] : Fin 2 → K)
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro f hf
  change φ f = 0 at hf
  let d := f.totalDegree
  let q : P2 := ∑ α ∈ f.support, MvPolynomial.C (f.coeff α) *
    (MvPolynomial.X 0) ^ (α 0) * (MvPolynomial.X 1) ^ (d - α 0 + α 1)
  have hβf : φ f = (algebraMap P2 K q) / vK ^ d := by
    rw [eq_div_iff (pow_ne_zero d hv0)]
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Finset.sum_mul]
    simp only [q, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα0 : α 0 ≤ d := by
      have hle : ∑ i : Fin 2, α i ≤ d := by
        simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hα
      exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (0 : Fin 2))) hle
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, div_pow]
    have hC : algebraMap F K (f.coeff α) = algebraMap P2 K (MvPolynomial.C (f.coeff α)) := rfl
    have hvpow : vK ^ (d - α 0) * vK ^ (α 0) = vK ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hα0]
    change algebraMap F K (f.coeff α) * (uK ^ α 0 / vK ^ α 0 * vK ^ α 1) * vK ^ d =
      algebraMap P2 K (MvPolynomial.C (f.coeff α)) * uK ^ α 0 * vK ^ (d - α 0 + α 1)
    rw [hC, pow_add]
    calc algebraMap P2 K (MvPolynomial.C (f.coeff α)) *
          (uK ^ α 0 / vK ^ α 0 * vK ^ α 1) * vK ^ d
        = algebraMap P2 K (MvPolynomial.C (f.coeff α)) * uK ^ α 0 * vK ^ α 1 *
          (vK ^ d / vK ^ α 0) := by ring
      _ = algebraMap P2 K (MvPolynomial.C (f.coeff α)) * uK ^ α 0 * vK ^ α 1 *
          vK ^ (d - α 0) := by
            rw [← hvpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hv0)]
      _ = _ := by ring
  have hq0 : q = 0 := by
    have hqK : algebraMap P2 K q = 0 :=
      (div_eq_zero_iff.mp (hβf.symm.trans hf)).resolve_right (pow_ne_zero d hv0)
    exact IsFractionRing.injective P2 K (hqK.trans (map_zero _).symm)
  by_contra hf_ne
  obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr
    (MvPolynomial.support_eq_empty.not.mpr hf_ne)
  have hα0 : α 0 ≤ d := by
    have hle : ∑ i : Fin 2, α i ≤ d := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hα
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (0 : Fin 2))) hle
  let target : Fin 2 →₀ ℕ := Finsupp.single 0 (α 0) + Finsupp.single 1 (d - α 0 + α 1)
  have hcq := congrArg (MvPolynomial.coeff target) hq0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcq
  have hterm : ∀ γ ∈ f.support,
      MvPolynomial.coeff target
        (MvPolynomial.C (f.coeff γ) * (MvPolynomial.X 0 : P2) ^ γ 0 *
          (MvPolynomial.X 1 : P2) ^ (d - γ 0 + γ 1)) =
      if γ = α then f.coeff α else 0 := by
    intro γ hγ
    have hmon : (MvPolynomial.C (f.coeff γ) * (MvPolynomial.X 0 : P2) ^ γ 0 *
        (MvPolynomial.X 1 : P2) ^ (d - γ 0 + γ 1)) =
        MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (d - γ 0 + γ 1))
          (f.coeff γ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        mul_assoc, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hga : γ = α
    · subst hga; simp [target]
    · rw [if_neg hga, if_neg]
      intro heq
      apply hga
      have h0 : γ 0 = α 0 := by
        have := congrArg (fun z : Fin 2 →₀ ℕ => z 0) heq
        simpa [target] using this
      have h1 : d - γ 0 + γ 1 = d - α 0 + α 1 := by
        have := congrArg (fun z : Fin 2 →₀ ℕ => z 1) heq
        simpa [target] using this
      ext i; fin_cases i
      · exact h0
      · rw [h0] at h1; exact Nat.add_left_cancel h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hα] at hcq
  exact MvPolynomial.mem_support_iff.mp hα hcq

private lemma step_basepoint {Fp k : Type u} [Field Fp] [Field k] [Algebra Fp k]
    {I : Type v} [Category.{w} I] [IsFilteredOrEmpty I]
    {X : I ⥤ Over (Spec (CommRingCat.of Fp))}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj (weilFun Fp k))
    (hclosed : ∀ {i j : I} (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    (hcolim : ∀ (T : Over (Spec (CommRingCat.of Fp))), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over (Spec (CommRingCat.of Fp)))ᵒᵖ (Type u)).obj (op T)).mapCocone
          ⟨weilFun Fp k, ι⟩)))
    (t : k) :
    let P2 := MvPolynomial (Fin 2) Fp
    let HR := Localization.Away (MvPolynomial.X 1 : P2)
    have hv_unit : IsUnit (algebraMap P2 HR (MvPolynomial.X 1)) :=
      IsLocalization.Away.algebraMap_isUnit _
    let hH : ∃ N : ℕ, (algebraMap P2 HR (MvPolynomial.X 0)) ^ N ∈
        Ideal.span ({algebraMap P2 HR (MvPolynomial.X 1)} : Set HR) :=
      ⟨0, by rw [pow_zero]; exact Ideal.span_singleton_eq_top.mpr hv_unit ▸ Submodule.mem_top⟩
    ∃ (i : I) (gH : specOver Fp HR ⟶ X.obj i) (g0 : specOver Fp Fp ⟶ X.obj i)
      (A : CommRingCat.{u}) (j : Spec A ⟶ (X.obj i).left),
      IsOpenImmersion j ∧
      (ι.app i).app (op (specOver Fp HR)) gH =
        weilPt t (algebraMap P2 HR (MvPolynomial.X 0)) (algebraMap P2 HR (MvPolynomial.X 1)) hH ∧
      (ι.app i).app (op (specOver Fp Fp)) g0 = weilPt t (0 : Fp) 0 ⟨1, by simp⟩ ∧
      g0.left.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Fp) ∈ Set.range j.base := by
  intro P2 HR hv_unit hH
  let uP : P2 := MvPolynomial.X 0
  let vP : P2 := MvPolynomial.X 1
  let γH := weilPt (Fp := Fp) (k := k) t (algebraMap P2 HR uP) (algebraMap P2 HR vP) hH
  obtain ⟨i, gH, hgH⟩ := ind_surj_on_affine ι hcolim (inferInstance : IsAffine (Spec (.of HR))) γH
  let P1 := Polynomial Fp
  let K1 := FractionRing P1
  have hP1_cond : ∃ N : ℕ, (0 : P1) ^ N ∈ Ideal.span ({Polynomial.X} : Set P1) := ⟨1, by simp⟩
  let γ1 := weilPt (Fp := Fp) (k := k) t (0 : P1) Polynomial.X hP1_cond
  let σ_P2_K1 : P2 →ₐ[Fp] K1 :=
    MvPolynomial.aeval (![0, algebraMap P1 K1 Polynomial.X] : Fin 2 → K1)
  have hσ_u : σ_P2_K1 uP = 0 := by
    dsimp only [σ_P2_K1, uP]; rw [MvPolynomial.aeval_X]; rfl
  have hσ_v : σ_P2_K1 vP = algebraMap P1 K1 Polynomial.X := by
    dsimp only [σ_P2_K1, vP]; rw [MvPolynomial.aeval_X]; rfl
  have hv_K1_unit : IsUnit (σ_P2_K1 vP) := by
    rw [hσ_v]
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective P1 K1)).mpr Polynomial.X_ne_zero)
  let σ_H_K1 : HR →ₐ[Fp] K1 :=
    IsLocalization.liftAlgHom (M := Submonoid.powers vP) (f := σ_P2_K1) (by
      rintro ⟨_, n, rfl⟩; rw [map_pow]; exact hv_K1_unit.pow n)
  let σ_P1_K1 : P1 →ₐ[Fp] K1 := IsScalarTower.toAlgHom Fp P1 K1
  have hK1_u : σ_H_K1 (algebraMap P2 HR uP) = 0 := by
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; exact hσ_u
  have hK1_v : σ_H_K1 (algebraMap P2 HR vP) = algebraMap P1 K1 Polynomial.X := by
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; exact hσ_v
  have h1_agree : (ι.app i).app (op (specOver Fp K1)) (overMap σ_H_K1 ≫ gH) =
      (weilFun Fp k).map (overMap σ_P1_K1).op γ1 := by
    rw [← ind_nat ι (overMap σ_H_K1) gH, hgH]
    rw [weilPt_nat t σ_H_K1 _ _ hH ⟨1, by rw [hK1_u]; simp⟩]
    rw [weilPt_nat t σ_P1_K1 0 Polynomial.X hP1_cond ⟨1, by simp⟩]
    exact weilPt_congr t (by rw [hK1_u, map_zero]) hK1_v _ _
  have hw_K1 : Spec.map (CommRingCat.ofHom σ_P1_K1.toRingHom) ≫ (specOver Fp P1).hom =
      (specOver Fp K1).hom := Over.w (overMap σ_P1_K1)
  let eK1 : Over.mk (Spec.map (CommRingCat.ofHom σ_P1_K1.toRingHom) ≫ (specOver Fp P1).hom) ≅
      specOver Fp K1 :=
    Over.isoMk (Iso.refl _) (by
      dsimp only [Iso.refl_hom, Over.mk_left, Over.mk_hom, specOver]
      rw [Category.id_comp]; exact hw_K1.symm)
  obtain ⟨g1, hg1, _⟩ := closed_lift_of_domain_map ι hclosed hcolim
    (CommRingCat.ofHom σ_P1_K1.toRingHom) (IsFractionRing.injective P1 K1)
    (specOver Fp P1).hom γ1 (eK1.hom ≫ overMap σ_H_K1 ≫ gH)
    (by
      rw [← ind_nat ι eK1.hom (overMap σ_H_K1 ≫ gH), h1_agree, ← Functor.map_comp_apply]
      rfl)
  change (ι.app i).app (op (specOver Fp P1)) g1 = γ1 at hg1
  let ev0_P1 : P1 →ₐ[Fp] Fp := Polynomial.aeval 0
  let g0 : specOver Fp Fp ⟶ X.obj i := overMap ev0_P1 ≫ g1
  have hg0 : (ι.app i).app (op (specOver Fp Fp)) g0 = weilPt t (0 : Fp) 0 ⟨1, by simp⟩ := by
    rw [← ind_nat ι (overMap ev0_P1) g1, hg1]
    rw [weilPt_nat t ev0_P1 0 Polynomial.X hP1_cond ⟨1, by simp⟩]
    exact weilPt_congr t (map_zero _) (by dsimp only [ev0_P1]; rw [Polynomial.aeval_X]) _ _
  let x0 : (X.obj i).left := g0.left.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Fp)
  let cov := (X.obj i).left.affineCover
  obtain ⟨idx, y0, hy0⟩ := cov.exists_eq x0
  let Y := cov.X idx
  have : IsAffine Y := inferInstance
  let A : CommRingCat.{u} := Γ(Y, ⊤)
  let j : Spec A ⟶ (X.obj i).left := Y.isoSpec.inv ≫ cov.f idx
  have hj_open : IsOpenImmersion j := inferInstance
  refine ⟨i, gH, g0, A, j, hj_open, hgH, hg0, Y.isoSpec.hom.base y0, ?_⟩
  change (Y.isoSpec.inv ≫ cov.f idx).base (Y.isoSpec.hom.base y0) = x0
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply Y.isoSpec.hom Y.isoSpec.inv,
    Iso.hom_inv_id]
  exact hy0

private lemma step_lift_to_V {Fp k : Type u} [Field Fp] [Field k] [Algebra Fp k]
    {I : Type v} [Category.{w} I] [IsFilteredOrEmpty I]
    {X : I ⥤ Over (Spec (CommRingCat.of Fp))}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj (weilFun Fp k))
    (hclosed : ∀ {i j : I} (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    (hcolim : ∀ (T : Over (Spec (CommRingCat.of Fp))), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over (Spec (CommRingCat.of Fp)))ᵒᵖ (Type u)).obj (op T)).mapCocone
          ⟨weilFun Fp k, ι⟩)))
    (t : k) (i : I)
    (gH : specOver Fp (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp)) ⟶ X.obj i)
    (g0 : specOver Fp Fp ⟶ X.obj i)
    {A : CommRingCat.{u}} (j : Spec A ⟶ (X.obj i).left) [IsOpenImmersion j]
    (hgH : (ι.app i).app (op (specOver Fp _)) gH =
      weilPt t (algebraMap (MvPolynomial (Fin 2) Fp) _ (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) Fp) _ (MvPolynomial.X 1))
        ⟨0, by
          rw [pow_zero, Ideal.span_singleton_eq_top.mpr
            (IsLocalization.Away.algebraMap_isUnit
              (S := Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))
              (MvPolynomial.X 1))]
          trivial⟩)
    (hg0 : (ι.app i).app (op (specOver Fp Fp)) g0 = weilPt t (0 : Fp) 0 ⟨1, by simp⟩)
    (hx0 : g0.left.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Fp) ∈ Set.range j.base)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra Fp O] [IsLocalRing O]
    (σ : MvPolynomial (Fin 2) Fp →ₐ[Fp] O)
    (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
    (hu_m : σ (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal O)
    (hv_m : σ (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal O)
    (hpow : ∃ N : ℕ, (σ (MvPolynomial.X 0)) ^ N ∈ Ideal.span ({σ (MvPolynomial.X 1)} : Set O)) :
    ∃ φO : A.carrier →+* O,
      Spec.map (CommRingCat.ofHom ((algebraMap O (FractionRing O)).comp φO)) ≫ j =
        Spec.map (CommRingCat.ofHom (awayToFrac σ.toRingHom hv_ne)) ≫ gH.left := by
  let P2 := MvPolynomial (Fin 2) Fp
  let uP : P2 := MvPolynomial.X 0
  let vP : P2 := MvPolynomial.X 1
  let HR := Localization.Away vP
  let KO := FractionRing O
  let hH : ∃ N : ℕ, (algebraMap P2 HR uP) ^ N ∈ Ideal.span ({algebraMap P2 HR vP} : Set HR) :=
    ⟨0, by
      rw [pow_zero, Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit vP)]
      trivial⟩
  let σ_O_KO : O →ₐ[Fp] KO := IsScalarTower.toAlgHom Fp O KO
  let σ_H_KO : HR →ₐ[Fp] KO :=
    IsLocalization.liftAlgHom (M := Submonoid.powers vP) (f := σ_O_KO.comp σ) (by
      rintro ⟨_, n, rfl⟩; rw [map_pow]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
        (IsFractionRing.injective O KO)).mpr hv_ne)).pow n)
  have hKO_u : σ_H_KO (algebraMap P2 HR uP) = algebraMap O KO (σ uP) := by
    rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _
  have hKO_v : σ_H_KO (algebraMap P2 HR vP) = algebraMap O KO (σ vP) := by
    rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _
  have hKO_pow : ∃ N : ℕ, (algebraMap O KO (σ uP)) ^ N ∈
      Ideal.span ({algebraMap O KO (σ vP)} : Set KO) := by
    rcases hpow with ⟨N, hN⟩
    rcases Ideal.mem_span_singleton.mp hN with ⟨w, hw⟩
    exact ⟨N, Ideal.mem_span_singleton.mpr ⟨algebraMap O KO w, by
      rw [← map_pow, ← map_mul, hw]⟩⟩
  have hO_agree : (ι.app i).app (op (specOver Fp KO)) (overMap σ_H_KO ≫ gH) =
      (weilFun Fp k).map (overMap σ_O_KO).op (weilPt t (σ uP) (σ vP) hpow) := by
    rw [← ind_nat ι (overMap σ_H_KO) gH, hgH]
    rw [weilPt_nat t σ_H_KO _ _ hH (by rw [hKO_u, hKO_v]; exact hKO_pow)]
    rw [weilPt_nat t σ_O_KO _ _ hpow hKO_pow]
    exact weilPt_congr t hKO_u hKO_v _ _
  have hw_KO : Spec.map (CommRingCat.ofHom σ_O_KO.toRingHom) ≫ (specOver Fp O).hom =
      (specOver Fp KO).hom := Over.w (overMap σ_O_KO)
  let eKO : Over.mk (Spec.map (CommRingCat.ofHom σ_O_KO.toRingHom) ≫ (specOver Fp O).hom) ≅
      specOver Fp KO :=
    Over.isoMk (Iso.refl _) (by
      dsimp only [Iso.refl_hom, Over.mk_left, Over.mk_hom, specOver]
      rw [Category.id_comp]; exact hw_KO.symm)
  obtain ⟨gO_full, hgO_full, hgO_K⟩ := closed_lift_of_domain_map ι hclosed hcolim
    (CommRingCat.ofHom σ_O_KO.toRingHom) (IsFractionRing.injective O KO)
    (specOver Fp O).hom (weilPt t (σ uP) (σ vP) hpow) (eKO.hom ≫ overMap σ_H_KO ≫ gH)
    (by
      rw [← ind_nat ι eKO.hom (overMap σ_H_KO ≫ gH), hO_agree, ← Functor.map_comp_apply]
      rfl)
  change (ι.app i).app (op (specOver Fp O)) gO_full = weilPt t (σ uP) (σ vP) hpow at hgO_full
  let resField := O ⧸ IsLocalRing.maximalIdeal O
  let qmk : O →ₐ[Fp] resField := Ideal.Quotient.mkₐ Fp (IsLocalRing.maximalIdeal O)
  let fRes : Fp →ₐ[Fp] resField := Algebra.ofId Fp resField
  have hq_agree : overMap qmk ≫ gO_full = overMap fRes ≫ g0 := by
    apply ind_inj_on_affine ι hclosed hcolim (inferInstance : IsAffine (Spec (.of resField)))
    rw [← ind_nat ι (overMap qmk) gO_full, hgO_full, ← ind_nat ι (overMap fRes) g0, hg0]
    have hqu : qmk (σ uP) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu_m
    have hqv : qmk (σ vP) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv_m
    rw [weilPt_nat t qmk (σ uP) (σ vP) hpow ⟨1, by rw [hqu]; simp⟩]
    rw [weilPt_nat t fRes 0 0 ⟨1, by simp⟩ ⟨1, by simp⟩]
    exact weilPt_congr t (by rw [hqu, map_zero]) (by rw [hqv, map_zero]) _ _
  let mO : PrimeSpectrum O := ⟨IsLocalRing.maximalIdeal O, inferInstance⟩
  let pt0 : PrimeSpectrum Fp := ⟨⊥, Ideal.isPrime_bot⟩
  let ptRes : PrimeSpectrum resField := ⟨⊥, Ideal.isPrime_bot⟩
  have hq_pt : (Spec.map (CommRingCat.ofHom qmk.toRingHom)).base ptRes = mO := by
    apply PrimeSpectrum.ext; ext r
    change qmk r ∈ (⊥ : Ideal resField) ↔ r ∈ IsLocalRing.maximalIdeal O
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf_pt : (Spec.map (CommRingCat.ofHom fRes.toRingHom)).base ptRes = pt0 := by
    apply PrimeSpectrum.ext; ext r
    change fRes r ∈ (⊥ : Ideal resField) ↔ r ∈ (⊥ : Ideal Fp)
    rw [Ideal.mem_bot, Ideal.mem_bot]
    exact map_eq_zero_iff fRes.toRingHom (RingHom.injective fRes.toRingHom)
  have hmax_mem : gO_full.left.base mO ∈ Set.range j.base := by
    have hm_eq : gO_full.left.base mO = g0.left.base pt0 := by
      have h := congrArg (fun f : specOver Fp resField ⟶ X.obj i => f.left.base ptRes) hq_agree
      change gO_full.left.base ((Spec.map (CommRingCat.ofHom qmk.toRingHom)).base ptRes) =
        g0.left.base ((Spec.map (CommRingCat.ofHom fRes.toRingHom)).base ptRes) at h
      rw [hq_pt, hf_pt] at h
      exact h
    rw [hm_eq]; exact hx0
  have hsub := range_subset_of_local_max j gO_full.left hmax_mem
  let lO : Spec (.of O) ⟶ Spec A := IsOpenImmersion.lift j gO_full.left hsub
  have hlO : lO ≫ j = gO_full.left := IsOpenImmersion.lift_fac _ _ _
  let φO : A.carrier →+* O :=
    ((Scheme.ΓSpecIso A).inv ≫ lO.appTop ≫ (Scheme.ΓSpecIso (.of O)).hom).hom
  have hφO_spec : Spec.map (CommRingCat.ofHom φO) = lO := specMap_ringHom_ext lO
  refine ⟨φO, ?_⟩
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφO_spec, hlO]
  have hleft := congrArg CommaMorphism.left hgO_K
  have hσ_eq : σ_H_KO.toRingHom = awayToFrac σ.toRingHom hv_ne := by
    apply IsLocalization.ringHom_ext (M := .powers vP)
    apply RingHom.ext; intro r
    change σ_H_KO (algebraMap P2 HR r) = awayToFrac σ.toRingHom hv_ne (algebraMap P2 HR r)
    dsimp only [awayToFrac]
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl
  change Spec.map (CommRingCat.ofHom σ_O_KO.toRingHom) ≫ gO_full.left =
    𝟙 _ ≫ Spec.map (CommRingCat.ofHom σ_H_KO.toRingHom) ≫ gH.left at hleft
  rw [Category.id_comp, hσ_eq] at hleft
  exact hleft

private lemma step_blowup_psi {Fp : Type u} [Field Fp]
    {X_i : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X_i)
    (gH : Spec (CommRingCat.of (Localization.Away
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))) ⟶ X_i)
    (hlift : ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra Fp O] [IsLocalRing O]
      (σ : MvPolynomial (Fin 2) Fp →ₐ[Fp] O) (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
      (_ : σ (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal O)
      (_ : σ (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal O)
      (_ : ∃ N : ℕ, (σ (MvPolynomial.X 0)) ^ N ∈ Ideal.span ({σ (MvPolynomial.X 1)} : Set O)),
      ∃ φO : A.carrier →+* O,
        Spec.map (CommRingCat.ofHom ((algebraMap O (FractionRing O)).comp φO)) ≫ j =
          Spec.map (CommRingCat.ofHom (awayToFrac σ.toRingHom hv_ne)) ≫ gH) :
    ∃ ψ : A.carrier →+* FractionRing (MvPolynomial (Fin 2) Fp),
      Spec.map (CommRingCat.ofHom ψ) ≫ j =
        Spec.map (CommRingCat.ofHom
          (awayToFrac (RingHom.id (MvPolynomial (Fin 2) Fp)) (MvPolynomial.X_ne_zero 1))) ≫ gH := by
  let P2 := MvPolynomial (Fin 2) Fp
  let K := FractionRing P2
  let uP : P2 := MvPolynomial.X 0
  let vP : P2 := MvPolynomial.X 1
  let m0 : Ideal P2 := RingHom.ker (MvPolynomial.eval (![0, 0] : Fin 2 → Fp))
  have : m0.IsPrime := RingHom.ker_isPrime _
  let O0 := Localization.AtPrime m0
  let σ0_base : P2 →ₐ[Fp] P2 := MvPolynomial.aeval (![uP * vP, vP] : Fin 2 → P2)
  let σ0 : P2 →ₐ[Fp] O0 := (IsScalarTower.toAlgHom Fp P2 O0).comp σ0_base
  have hσ0_u : σ0 uP = algebraMap P2 O0 (uP * vP) := by
    dsimp only [σ0, σ0_base, uP]; rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
  have hσ0_v : σ0 vP = algebraMap P2 O0 vP := by
    dsimp only [σ0, σ0_base, vP]; rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
  have hO0_vne : σ0 vP ≠ 0 := by
    rw [hσ0_v]
    have hinj0 : Function.Injective (algebraMap P2 O0) :=
      IsLocalization.injective (M := m0.primeCompl) O0 (fun x hx =>
        mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ m0.zero_mem)))
    exact (map_ne_zero_iff _ hinj0).mpr (MvPolynomial.X_ne_zero 1)
  have hO0_um : σ0 uP ∈ IsLocalRing.maximalIdeal O0 := by
    rw [hσ0_u, IsLocalization.AtPrime.to_map_mem_maximal_iff O0 m0]
    change MvPolynomial.eval (![0, 0] : Fin 2 → Fp) (uP * vP) = 0
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]; simp
  have hO0_vm : σ0 vP ∈ IsLocalRing.maximalIdeal O0 := by
    rw [hσ0_v, IsLocalization.AtPrime.to_map_mem_maximal_iff O0 m0]
    change MvPolynomial.eval (![0, 0] : Fin 2 → Fp) vP = 0
    rw [MvPolynomial.eval_X]; rfl
  have hO0_pow : ∃ N : ℕ, (σ0 uP) ^ N ∈ Ideal.span ({σ0 vP} : Set O0) :=
    ⟨1, Ideal.mem_span_singleton.mpr ⟨algebraMap P2 O0 uP, by
      rw [pow_one, hσ0_u, hσ0_v, map_mul, mul_comm]⟩⟩
  obtain ⟨φ0, hφ0_H⟩ := hlift O0 σ0 hO0_vne hO0_um hO0_vm hO0_pow
  let uK := algebraMap P2 K uP
  let vK := algebraMap P2 K vP
  have hvK0 : vK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr (MvPolynomial.X_ne_zero 1)
  let blowInv_base : P2 →ₐ[Fp] K := MvPolynomial.aeval (![uK / vK, vK] : Fin 2 → K)
  have hblow_inj : Function.Injective blowInv_base := blowup_algHom_injective
  let blowInv : O0 →+* K := IsLocalization.lift (M := m0.primeCompl)
    (g := blowInv_base.toRingHom) (fun y => isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hblow_inj).mpr (fun hy => y.2 (by rw [hy]; exact m0.zero_mem))))
  have hblow_σ0 : ∀ x : P2, blowInv (σ0 x) = algebraMap P2 K x := by
    intro x
    change blowInv (algebraMap P2 O0 (σ0_base x)) = algebraMap P2 K x
    rw [IsLocalization.lift_eq]
    induction x using MvPolynomial.induction_on with
    | C c =>
        change blowInv_base (σ0_base (MvPolynomial.C c)) = algebraMap P2 K (MvPolynomial.C c)
        dsimp only [blowInv_base, σ0_base]
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul_X x r hr =>
        rw [map_mul, map_mul, map_mul, hr]
        fin_cases r
        · congr 1
          change blowInv_base (σ0_base (MvPolynomial.X 0)) = uK
          have h1 : σ0_base (MvPolynomial.X 0) = uP * vP := by
            dsimp only [σ0_base]; rw [MvPolynomial.aeval_X]; rfl
          have h2 : blowInv_base uP = uK / vK := by
            dsimp only [blowInv_base, uP]; rw [MvPolynomial.aeval_X]; rfl
          have h3 : blowInv_base vP = vK := by
            dsimp only [blowInv_base, vP]; rw [MvPolynomial.aeval_X]; rfl
          rw [h1, map_mul, h2, h3, div_mul_cancel₀ _ hvK0]
        · congr 1
          change blowInv_base (σ0_base (MvPolynomial.X 1)) = vK
          have h1 : σ0_base (MvPolynomial.X 1) = vP := by
            dsimp only [σ0_base]; rw [MvPolynomial.aeval_X]; rfl
          have h3 : blowInv_base vP = vK := by
            dsimp only [blowInv_base, vP]; rw [MvPolynomial.aeval_X]; rfl
          rw [h1, h3]
  let blowInvK : FractionRing O0 →+* K := IsLocalization.lift (M := nonZeroDivisors O0)
    (g := blowInv) (fun y => isUnit_iff_ne_zero.mpr (by
      obtain ⟨⟨ny, dy⟩, hny⟩ := IsLocalization.mk'_surjective m0.primeCompl (y : O0)
      dsimp only at hny
      intro hz
      have h1 := congrArg blowInv (IsLocalization.mk'_spec' O0 ny dy)
      rw [hny, map_mul, hz, mul_zero] at h1
      have h2 : blowInv_base ny = 0 := by
        have hb : blowInv (algebraMap P2 O0 ny) = blowInv_base ny := IsLocalization.lift_eq _ _
        exact hb.symm.trans h1.symm
      have hny0 : ny = 0 := hblow_inj (h2.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero y.2 (by rw [← hny, hny0, IsLocalization.mk'_zero])))
  refine ⟨blowInv.comp φ0, ?_⟩
  have hcomp_φ : blowInvK.comp ((algebraMap O0 (FractionRing O0)).comp φ0) = blowInv.comp φ0 := by
    apply RingHom.ext; intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    exact IsLocalization.lift_eq (M := nonZeroDivisors O0) (g := blowInv) _ (φ0 a)
  rw [← hcomp_φ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ0_H,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (M := .powers vP)
  apply RingHom.ext; intro x
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply]
  dsimp only [blowInvK, awayToFrac]
  rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq,
    IsLocalization.lift_eq, RingHom.comp_apply, RingHom.id_apply]
  exact hblow_σ0 x

private lemma step_psi_regular_val {Fp : Type u} [Field Fp]
    {X_i : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X_i) [IsOpenImmersion j]
    (gH : Spec (CommRingCat.of (Localization.Away
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))) ⟶ X_i)
    (ψ : A.carrier →+* FractionRing (MvPolynomial (Fin 2) Fp))
    (hψ_compat :
      Spec.map (CommRingCat.ofHom ψ) ≫ j =
        Spec.map (CommRingCat.ofHom
          (awayToFrac (RingHom.id (MvPolynomial (Fin 2) Fp)) (MvPolynomial.X_ne_zero 1))) ≫ gH)
    (a : A.carrier) (g h : MvPolynomial (Fin 2) Fp) (hh0 : h ≠ 0)
    (hψa_mul : ψ a * algebraMap _ _ h = algebraMap _ _ g)
    (B : ValuationSubring (FractionRing (MvPolynomial (Fin 2) Fp)))
    [Algebra Fp B] (halg : ∀ c : Fp, (algebraMap Fp B c : FractionRing (MvPolynomial (Fin 2) Fp)) =
      algebraMap Fp (FractionRing (MvPolynomial (Fin 2) Fp)) c)
    (hu_nu : algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin 2) Fp) ∈ B.nonunits)
    (hv_nu : algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp) ∈ B.nonunits)
    (hpowB : ∃ (N : ℕ) (w : FractionRing (MvPolynomial (Fin 2) Fp)), w ∈ B ∧
      algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin 2) Fp) ^ N =
        w * algebraMap _ _ (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))
    (hliftB : ∀ (σ : MvPolynomial (Fin 2) Fp →ₐ[Fp] B) (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
      (_ : σ (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal B)
      (_ : σ (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal B)
      (_ : ∃ N : ℕ, (σ (MvPolynomial.X 0)) ^ N ∈ Ideal.span ({σ (MvPolynomial.X 1)} : Set B)),
      ∃ φO : A.carrier →+* B,
        Spec.map (CommRingCat.ofHom ((algebraMap B (FractionRing B)).comp φO)) ≫ j =
          Spec.map (CommRingCat.ofHom (awayToFrac σ.toRingHom hv_ne)) ≫ gH) :
    algebraMap (MvPolynomial (Fin 2) Fp) (FractionRing (MvPolynomial (Fin 2) Fp)) g /
      algebraMap (MvPolynomial (Fin 2) Fp) (FractionRing (MvPolynomial (Fin 2) Fp)) h ∈ B := by
  let P2 := MvPolynomial (Fin 2) Fp
  let K := FractionRing P2
  let uK : K := algebraMap P2 K (MvPolynomial.X 0)
  let vK : K := algebraMap P2 K (MvPolynomial.X 1)
  have hvK0 : vK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr (MvPolynomial.X_ne_zero 1)
  have huB : uK ∈ B := B.nonunits_subset hu_nu
  have hvB : vK ∈ B := B.nonunits_subset hv_nu
  let σB : P2 →ₐ[Fp] B := MvPolynomial.aeval (![⟨uK, huB⟩, ⟨vK, hvB⟩] : Fin 2 → B)
  have hσB_u : σB (MvPolynomial.X 0) = ⟨uK, huB⟩ := by
    dsimp only [σB]; rw [MvPolynomial.aeval_X]; rfl
  have hσB_v : σB (MvPolynomial.X 1) = ⟨vK, hvB⟩ := by
    dsimp only [σB]; rw [MvPolynomial.aeval_X]; rfl
  have hσB_val : ∀ x : P2, (σB x : K) = algebraMap P2 K x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C c =>
        dsimp only [σB]; rw [MvPolynomial.aeval_C]
        exact (halg c).trans rfl
    | add x y hx hy =>
        rw [map_add, map_add, Subring.coe_add, hx, hy]
    | mul_X x r hr =>
        rw [map_mul, map_mul, Subring.coe_mul, hr]
        fin_cases r
        · congr 1; exact congrArg Subtype.val hσB_u
        · congr 1; exact congrArg Subtype.val hσB_v
  have hvB_ne : σB (MvPolynomial.X 1) ≠ 0 := fun hz => hvK0 (by
    have := congrArg Subtype.val hz; rwa [hσB_val] at this)
  have huB_m : σB (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal B := by
    change ¬ IsUnit (σB (MvPolynomial.X 0))
    intro hu
    rw [hσB_u] at hu
    have h1 : B.valuation uK = 1 := (B.valuation_eq_one_iff ⟨uK, huB⟩).mp hu
    exact ne_of_lt hu_nu h1
  have hvB_m : σB (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal B := by
    change ¬ IsUnit (σB (MvPolynomial.X 1))
    intro hv
    rw [hσB_v] at hv
    have h1 : B.valuation vK = 1 := (B.valuation_eq_one_iff ⟨vK, hvB⟩).mp hv
    exact ne_of_lt hv_nu h1
  rcases hpowB with ⟨N, w, hwB, hNw⟩
  have hB_pow : ∃ M : ℕ, (σB (MvPolynomial.X 0)) ^ M ∈
      Ideal.span ({σB (MvPolynomial.X 1)} : Set B) :=
    ⟨N, Ideal.mem_span_singleton.mpr ⟨⟨w, hwB⟩, Subtype.ext (by
      change (σB (MvPolynomial.X 0) : K) ^ N = (σB (MvPolynomial.X 1) : K) * w
      rw [hσB_val, hσB_val, mul_comm]; exact hNw)⟩⟩
  obtain ⟨φB, hφB_H⟩ := hliftB σB hvB_ne huB_m hvB_m hB_pow
  have hrel := open_pullback_relation j gH ψ hψ_compat φB σB.toRingHom hvB_ne hφB_H
    a g h hψa_mul
  have hrelK := congrArg Subtype.val hrel
  change (σB h : K) * (φB a : K) = (σB g : K) at hrelK
  rw [hσB_val, hσB_val] at hrelK
  have hhK0 : algebraMap P2 K h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr hh0
  have heq_div : algebraMap P2 K g / algebraMap P2 K h = (φB a : K) := by
    rw [div_eq_iff hhK0, mul_comm]; exact hrelK.symm
  rw [heq_div]; exact (φB a).2

private lemma step_psi_regular {Fp : Type u} [Field Fp]
    (hprime : ∀ c : Fp, ∃ n : ℕ, c = (n : Fp))
    {X_i : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X_i) [IsOpenImmersion j]
    (gH : Spec (CommRingCat.of (Localization.Away
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))) ⟶ X_i)
    (ψ : A.carrier →+* FractionRing (MvPolynomial (Fin 2) Fp))
    (hψ_compat :
      Spec.map (CommRingCat.ofHom ψ) ≫ j =
        Spec.map (CommRingCat.ofHom
          (awayToFrac (RingHom.id (MvPolynomial (Fin 2) Fp)) (MvPolynomial.X_ne_zero 1))) ≫ gH)
    (hlift : ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra Fp O] [IsLocalRing O]
      (σ : MvPolynomial (Fin 2) Fp →ₐ[Fp] O) (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
      (_ : σ (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal O)
      (_ : σ (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal O)
      (_ : ∃ N : ℕ, (σ (MvPolynomial.X 0)) ^ N ∈ Ideal.span ({σ (MvPolynomial.X 1)} : Set O)),
      ∃ φO : A.carrier →+* O,
        Spec.map (CommRingCat.ofHom ((algebraMap O (FractionRing O)).comp φO)) ≫ j =
          Spec.map (CommRingCat.ofHom (awayToFrac σ.toRingHom hv_ne)) ≫ gH)
    (a : A.carrier) :
    ∃ g h : MvPolynomial (Fin 2) Fp,
      MvPolynomial.eval (![0, 0] : Fin 2 → Fp) h ≠ 0 ∧
      ψ a = algebraMap _ _ g / algebraMap _ _ h := by
  let P2 := MvPolynomial (Fin 2) Fp
  let K := FractionRing P2
  let P1 := Polynomial Fp
  obtain ⟨g, h, hh0, hcop, hψ_eq⟩ := exists_coprime_repr_ufd (ψ a)
  have hψa_mul : ψ a * algebraMap P2 K h = algebraMap P2 K g := by
    rw [hψ_eq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr hh0)]
  refine ⟨g, h, ?_, hψ_eq⟩
  apply mvPoly_two_regular_at_origin hh0 hcop
  · intro N hN hdiv_h
    let mX : Ideal P1 := Ideal.span {Polynomial.X}
    have : mX.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    let OX := Localization.AtPrime mX
    let evN : P2 →ₐ[Fp] P1 := MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ N] : Fin 2 → P1)
    let σN : P2 →ₐ[Fp] OX := (IsScalarTower.toAlgHom Fp P1 OX).comp evN
    have hσN_u : σN (MvPolynomial.X 0) = algebraMap P1 OX Polynomial.X := by
      dsimp only [σN, evN]; rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
    have hσN_v : σN (MvPolynomial.X 1) = algebraMap P1 OX (Polynomial.X ^ N) := by
      dsimp only [σN, evN]; rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
    have hOX_inj : Function.Injective (algebraMap P1 OX) :=
      IsLocalization.injective (M := mX.primeCompl) OX (fun x hx =>
        mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ mX.zero_mem)))
    have hvN_ne : σN (MvPolynomial.X 1) ≠ 0 := by
      rw [hσN_v]
      exact (map_ne_zero_iff _ hOX_inj).mpr (pow_ne_zero N Polynomial.X_ne_zero)
    have huN_m : σN (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal OX := by
      rw [hσN_u, IsLocalization.AtPrime.to_map_mem_maximal_iff OX mX]
      exact Ideal.subset_span rfl
    have hvN_m : σN (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal OX := by
      rw [hσN_v, IsLocalization.AtPrime.to_map_mem_maximal_iff OX mX]
      exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by omega))
    have hN_pow : ∃ M : ℕ, (σN (MvPolynomial.X 0)) ^ M ∈
        Ideal.span ({σN (MvPolynomial.X 1)} : Set OX) :=
      ⟨N, Ideal.mem_span_singleton.mpr ⟨1, by rw [hσN_u, hσN_v, mul_one, map_pow]⟩⟩
    obtain ⟨φN, hφN_H⟩ := hlift OX σN hvN_ne huN_m hvN_m hN_pow
    have hrel := open_pullback_relation j gH ψ hψ_compat φN σN.toRingHom hvN_ne hφN_H
      a g h hψa_mul
    obtain ⟨⟨p1, q1⟩, hpq⟩ := IsLocalization.mk'_surjective mX.primeCompl (φN a)
    have hq1_spec := IsLocalization.mk'_spec' OX p1 q1
    dsimp only at hpq
    rw [hpq] at hq1_spec
    have heq_P1 : evN h * p1 = (q1 : P1) * evN g := by
      apply hOX_inj
      rw [map_mul, map_mul]
      calc algebraMap P1 OX (evN h) * algebraMap P1 OX p1
          = σN h * (algebraMap P1 OX q1 * φN a) := by rw [hq1_spec]; rfl
        _ = algebraMap P1 OX q1 * (σN h * φN a) := by ring
        _ = algebraMap P1 OX q1 * σN g := by
          change _ * (σN.toRingHom h * _) = _; rw [hrel]; rfl
        _ = algebraMap P1 OX q1 * algebraMap P1 OX (evN g) := rfl
    have hXN_dvd_mul : (Polynomial.X ^ N : P1) ∣ (q1 : P1) * evN g := by
      have : evN h = MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ N] h := rfl
      rw [← heq_P1]
      exact dvd_mul_of_dvd_left (this ▸ hdiv_h) p1
    have hq1_ndvd : ¬ Polynomial.X ∣ (q1 : P1) := fun hd =>
      q1.2 (Ideal.mem_span_singleton.mpr hd)
    have hcop_X : IsCoprime (Polynomial.X ^ N : P1) (q1 : P1) :=
      IsCoprime.pow_left ((Polynomial.prime_X.irreducible.coprime_iff_not_dvd).mpr hq1_ndvd)
    exact hcop_X.dvd_of_dvd_mul_left hXN_dvd_mul
  · intro B hu_nu hv_nu hpowB
    have hFp_le : ∀ c : Fp, algebraMap Fp K c ∈ B := fun c => by
      rcases hprime c with ⟨n, rfl⟩
      rw [map_natCast]; exact natCast_mem B n
    let instB : Algebra Fp B := RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap Fp K c, hFp_le c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    exact @step_psi_regular_val Fp _ X_i A j _ gH ψ hψ_compat a g h hh0 hψa_mul
      B instB (fun _ => rfl) hu_nu hv_nu hpowB (fun σ hv hu hvm hp => hlift B σ hv hu hvm hp)

private lemma eval_inv_ne_zero_of_transcendental {Fp k : Type u} [Field Fp] [Field k]
    [Algebra Fp k] (t : k) (ht : ∀ q : Polynomial Fp, q ≠ 0 → Polynomial.aeval t q ≠ 0)
    (h : MvPolynomial (Fin 2) Fp) (hh0 : MvPolynomial.eval (![0, 0] : Fin 2 → Fp) h ≠ 0) :
    MvPolynomial.eval (![t⁻¹, 0] : Fin 2 → k) (MvPolynomial.map (algebraMap Fp k) h) ≠ 0 := by
  have ht0 : t ≠ 0 := fun h0 => by
    have := ht Polynomial.X Polynomial.X_ne_zero
    simp [h0] at this
  let h0_u : Polynomial Fp := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] h
  have hh0_ne : h0_u ≠ 0 := by
    intro hz
    have hc := congrArg (Polynomial.eval 0) hz
    rw [Polynomial.eval_zero, eval_origin_eq_eval_zero h] at hc
    exact hh0 hc
  have h1 : ∀ q : MvPolynomial (Fin 2) Fp,
      MvPolynomial.eval (![t⁻¹, 0] : Fin 2 → k) (MvPolynomial.map (algebraMap Fp k) q) =
      Polynomial.aeval t⁻¹ (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
        rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C, Polynomial.aeval_C]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul_X x r hr =>
        rw [map_mul, map_mul, map_mul, map_mul, hr]
        fin_cases r
        · congr 1
          rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X']
          change t⁻¹ = Polynomial.aeval t⁻¹ Polynomial.X
          rw [Polynomial.aeval_X]
        · rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X']
          change _ * 0 = _ * Polynomial.aeval t⁻¹ 0
          rw [map_zero, mul_zero]
  let d := h0_u.natDegree
  let rev : Polynomial Fp :=
    ∑ r ∈ Finset.range (d + 1), Polynomial.monomial (d - r) (h0_u.coeff r)
  have hrev_ne : rev ≠ 0 := by
    intro hr
    have hc0 := congrArg (fun q : Polynomial Fp => q.coeff 0) hr
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
    have hterm : ∀ r ∈ Finset.range (d + 1),
        (Polynomial.monomial (d - r) (h0_u.coeff r)).coeff 0 =
          if r = d then h0_u.coeff d else 0 := by
      intro r hr_mem
      have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      rw [Polynomial.coeff_monomial]
      by_cases hrd : r = d
      · subst hrd; simp
      · rw [if_neg hrd, if_neg (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_self d))] at hc0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hh0_ne) hc0
  have hev_rel : t ^ d * MvPolynomial.eval (![t⁻¹, 0] : Fin 2 → k)
      (MvPolynomial.map (algebraMap Fp k) h) = Polynomial.aeval t rev := by
    rw [h1 h]
    change t ^ d * Polynomial.aeval t⁻¹ h0_u = Polynomial.aeval t rev
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow h0_u]
    simp only [rev, map_sum, Finset.mul_sum, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun r hr_mem => ?_
    have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have htd : t ^ d = t ^ (d - r) * t ^ r := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [inv_pow]
    calc t ^ d * (algebraMap Fp k (h0_u.coeff r) * (t ^ r)⁻¹)
        = algebraMap Fp k (h0_u.coeff r) * (t ^ (d - r) * (t ^ r * (t ^ r)⁻¹)) := by
            rw [htd]; ring
      _ = algebraMap Fp k (h0_u.coeff r) * t ^ (d - r) := by
            rw [mul_inv_cancel₀ (pow_ne_zero r ht0), mul_one]
  intro hzero
  rw [hzero, mul_zero] at hev_rel
  exact ht rev hrev_ne hev_rel.symm

private lemma pullbackSpecIso_inv_nat {Fp k R R' : Type u} [CommRing Fp] [CommRing k]
    [CommRing R] [CommRing R'] [Algebra Fp k] [Algebra Fp R] [Algebra Fp R']
    (σ : R →ₐ[Fp] R') :
    let π := Spec.map (CommRingCat.ofHom (algebraMap Fp k))
    let pbMap : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R'))) π ⟶
        Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R))) π :=
      ((Over.pullback π).map (overMap σ)).left
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map σ (AlgHom.id Fp k)).toRingHom) ≫
        (pullbackSpecIso Fp R k).inv =
      (pullbackSpecIso Fp R' k).inv ≫ pbMap := by
  intro π pbMap
  have hfst : pbMap ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : pbMap ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
    Limits.pullback.lift_snd _ _ _
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, pullbackSpecIso_inv_fst, Category.assoc, hfst,
      ← Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
    change (Algebra.TensorProduct.map σ (AlgHom.id Fp k)) (r ⊗ₜ 1) = (σ r) ⊗ₜ 1
    simp
  · rw [Category.assoc, pullbackSpecIso_inv_snd, Category.assoc, hsnd,
      pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    change (Algebra.TensorProduct.map σ (AlgHom.id Fp k)) (1 ⊗ₜ c) = 1 ⊗ₜ c
    simp

private lemma step_final_contradiction {Fp k : Type u} [Field Fp] [Field k] [Algebra Fp k]
    {I : Type v} [Category.{w} I] [IsFilteredOrEmpty I]
    {X : I ⥤ Over (Spec (CommRingCat.of Fp))}
    (ι : X ⋙ yoneda ⟶ (Functor.const I).obj (weilFun Fp k))
    (t : k) (ht : ∀ q : Polynomial Fp, q ≠ 0 → Polynomial.aeval t q ≠ 0)
    (i : I)
    (gH : specOver Fp (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp)) ⟶ X.obj i)
    {A : CommRingCat.{u}} (j : Spec A ⟶ (X.obj i).left)
    (hgH : (ι.app i).app (op (specOver Fp _)) gH =
      weilPt t (algebraMap (MvPolynomial (Fin 2) Fp) _ (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) Fp) _ (MvPolynomial.X 1))
        ⟨0, by
          rw [pow_zero, Ideal.span_singleton_eq_top.mpr
            (IsLocalization.Away.algebraMap_isUnit
              (S := Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) Fp))
              (MvPolynomial.X 1))]
          trivial⟩)
    (ψ : A.carrier →+* FractionRing (MvPolynomial (Fin 2) Fp))
    (hψ_compat :
      Spec.map (CommRingCat.ofHom ψ) ≫ j =
        Spec.map (CommRingCat.ofHom
          (awayToFrac (RingHom.id (MvPolynomial (Fin 2) Fp)) (MvPolynomial.X_ne_zero 1))) ≫ gH.left)
    (hψ_reg : ∀ a : A.carrier, ∃ g h : MvPolynomial (Fin 2) Fp,
      MvPolynomial.eval (![0, 0] : Fin 2 → Fp) h ≠ 0 ∧
      ψ a = algebraMap _ _ g / algebraMap _ _ h) :
    False := by
  classical
  let S := Spec (CommRingCat.of Fp)
  let P2 := MvPolynomial (Fin 2) Fp
  let K := FractionRing P2
  let uP : P2 := MvPolynomial.X 0
  let vP : P2 := MvPolynomial.X 1
  let HR := Localization.Away vP
  let uK : K := algebraMap P2 K uP
  let vK : K := algebraMap P2 K vP
  have ht0 : t ≠ 0 := fun h0 => by
    have := ht Polynomial.X Polynomial.X_ne_zero
    simp [h0] at this
  have hvK0 : vK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr (MvPolynomial.X_ne_zero 1)
  let R0 : Subalgebra Fp K :=
    { carrier := {x : K | ∃ g h : P2, MvPolynomial.eval (![0, 0] : Fin 2 → Fp) h ≠ 0 ∧
        x = algebraMap P2 K g / algebraMap P2 K h}
      mul_mem' := by
        rintro _ _ ⟨g₁, h₁, hh₁, rfl⟩ ⟨g₂, h₂, hh₂, rfl⟩
        exact ⟨g₁ * g₂, h₁ * h₂, by rw [map_mul]; exact mul_ne_zero hh₁ hh₂, by
          rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨g₁, h₁, hh₁, rfl⟩ ⟨g₂, h₂, hh₂, rfl⟩
        have h1ne : algebraMap P2 K h₁ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr
            (fun h => hh₁ (by rw [h, map_zero]))
        have h2ne : algebraMap P2 K h₂ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective P2 K)).mpr
            (fun h => hh₂ (by rw [h, map_zero]))
        exact ⟨g₁ * h₂ + h₁ * g₂, h₁ * h₂, by rw [map_mul]; exact mul_ne_zero hh₁ hh₂, by
          rw [div_add_div _ _ h1ne h2ne, map_add, map_mul, map_mul, map_mul]⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp; rfl⟩ }
  let ψR : A.carrier →+* R0 :=
    { toFun := fun a => ⟨ψ a, hψ_reg a⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x y)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y => Subtype.ext (map_add ψ x y) }
  have hψR_w : Spec.map (CommRingCat.ofHom ψR) ≫ j ≫ (X.obj i).hom = (specOver Fp R0).hom := by
    have hK_w : Spec.map (CommRingCat.ofHom ψ) ≫ j ≫ (X.obj i).hom = (specOver Fp K).hom := by
      rw [← Category.assoc, hψ_compat]
      have hgHw : (gH.left : Spec (.of HR) ⟶ (X.obj i).left) ≫ (X.obj i).hom =
          (specOver Fp HR).hom := Over.w gH
      have hstep :
          (Spec.map (CommRingCat.ofHom
              (awayToFrac (RingHom.id P2) (MvPolynomial.X_ne_zero 1))) ≫
            (gH.left : Spec (.of HR) ⟶ (X.obj i).left)) ≫ (X.obj i).hom =
          Spec.map (CommRingCat.ofHom
              (awayToFrac (RingHom.id P2) (MvPolynomial.X_ne_zero 1))) ≫ (specOver Fp HR).hom :=
        (Category.assoc _ _ _).trans (congrArg _ hgHw)
      rw [hstep]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      dsimp only [awayToFrac]
      change IsLocalization.lift _ (algebraMap P2 HR (MvPolynomial.C c)) = algebraMap Fp K c
      rw [IsLocalization.lift_eq]; rfl
    have hmono : ∀ f₁ f₂ : Spec (.of R0) ⟶ S,
        Spec.map (CommRingCat.ofHom R0.val.toRingHom) ≫ f₁ =
        Spec.map (CommRingCat.ofHom R0.val.toRingHom) ≫ f₂ → f₁ = f₂ := by
      intro f₁ f₂ heq
      let r₁ : Fp →+* R0 :=
        ((Scheme.ΓSpecIso (.of Fp)).inv ≫ f₁.appTop ≫ (Scheme.ΓSpecIso (.of R0)).hom).hom
      let r₂ : Fp →+* R0 :=
        ((Scheme.ΓSpecIso (.of Fp)).inv ≫ f₂.appTop ≫ (Scheme.ΓSpecIso (.of R0)).hom).hom
      have hf₁ : f₁ = Spec.map (CommRingCat.ofHom r₁) := (specMap_ringHom_ext f₁).symm
      have hf₂ : f₂ = Spec.map (CommRingCat.ofHom r₂) := (specMap_ringHom_ext f₂).symm
      rw [hf₁, hf₂] at heq ⊢
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      apply Subtype.ext
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp] at heq
      have h := congrArg (fun m => ((Scheme.ΓSpecIso (.of Fp)).inv ≫ m.appTop ≫
        (Scheme.ΓSpecIso (.of K)).hom).hom c) heq
      rw [ringHom_of_specMap, ringHom_of_specMap] at h
      exact h
    apply hmono
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom ψ) ≫ j ≫ (X.obj i).hom = _
    rw [hK_w]
    change _ = Spec.map (CommRingCat.ofHom R0.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Fp R0))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  let gR : specOver Fp R0 ⟶ X.obj i := Over.homMk (Spec.map (CommRingCat.ofHom ψR) ≫ j) hψR_w
  let yR : (weilFun Fp k).obj (op (specOver Fp R0)) := (ι.app i).app (op (specOver Fp R0)) gR
  let φR : Spec (.of (R0 ⊗[Fp] k)) ⟶ OMA.S_mo_172414.projLine k :=
    (pullbackSpecIso Fp R0 k).inv ≫ yR.left
  let P2k := MvPolynomial (Fin 2) k
  let mk : Ideal P2k := RingHom.ker (MvPolynomial.eval (![t⁻¹, 0] : Fin 2 → k))
  have : mk.IsPrime := RingHom.ker_isPrime _
  let Sk := Localization.AtPrime mk
  let Kk := FractionRing P2k
  let mapP2 : P2 →+* P2k := MvPolynomial.map (algebraMap Fp k)
  have hmapP2_inj : Function.Injective mapP2 :=
    MvPolynomial.map_injective _ (RingHom.injective (algebraMap Fp k))
  have hh_unit_Sk : ∀ h : P2, MvPolynomial.eval (![0, 0] : Fin 2 → Fp) h ≠ 0 →
      IsUnit (algebraMap P2k Sk (mapP2 h)) := fun h hh0 =>
    IsLocalization.map_units Sk
      (⟨mapP2 h, eval_inv_ne_zero_of_transcendental t ht h hh0⟩ : mk.primeCompl)
  let ιK_Kk : K →+* Kk :=
    IsLocalization.lift (M := nonZeroDivisors P2)
      (g := (algebraMap P2k Kk).comp mapP2)
      (fun y => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective P2k Kk)).mpr
          ((map_ne_zero_iff _ hmapP2_inj).mpr (nonZeroDivisors.ne_zero y.2))))
  let ψSk : Sk →ₐ[k] Kk :=
    IsLocalization.liftAlgHom (M := mk.primeCompl) (f := IsScalarTower.toAlgHom k P2k Kk)
      (fun y => isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective P2k Kk)).mpr
          (fun hy => y.2 (by rw [hy]; exact mk.zero_mem))))
  have hψSk_inj : Function.Injective ψSk := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨nx, dx⟩, rfl⟩ := IsLocalization.mk'_surjective mk.primeCompl x
    have h1 := congrArg ψSk (IsLocalization.mk'_spec' Sk nx dx)
    rw [map_mul, show ψSk (IsLocalization.mk' Sk nx dx) = 0 from hx, mul_zero] at h1
    have h2 : algebraMap P2k Kk nx = 0 := by
      simpa [ψSk, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] using h1.symm
    have hnx : nx = 0 := IsFractionRing.injective P2k Kk (h2.trans (map_zero _).symm)
    dsimp only; rw [hnx, IsLocalization.mk'_zero]; exact Submodule.zero_mem _
  let ιR0_Sk_fun : R0 → Sk := fun x =>
    algebraMap P2k Sk (mapP2 x.2.choose) *
      ↑(hh_unit_Sk x.2.choose_spec.choose x.2.choose_spec.choose_spec.1).unit⁻¹
  have hιR0_compat : ∀ x : R0, ψSk (ιR0_Sk_fun x) = ιK_Kk (x : K) := by
    intro x
    set g := x.2.choose
    set h := x.2.choose_spec.choose
    set hh := x.2.choose_spec.choose_spec.1
    have hx : (x : K) = algebraMap P2 K g / algebraMap P2 K h := x.2.choose_spec.choose_spec.2
    have hh_ne : h ≠ 0 := fun h0 => by
      have h0' : x.2.choose_spec.choose = 0 := h0
      exact hh (by rw [h0', map_zero])
    have hnek : ιK_Kk (algebraMap P2 K h) ≠ 0 := by
      dsimp only [ιK_Kk]; rw [IsLocalization.lift_eq]
      exact (map_ne_zero_iff _ (IsFractionRing.injective P2k Kk)).mpr
        ((map_ne_zero_iff _ hmapP2_inj).mpr hh_ne)
    apply mul_right_cancel₀ hnek
    rw [hx, map_div₀, div_mul_cancel₀ _ hnek]
    have hu : ψSk (algebraMap P2k Sk (mapP2 h)) = ιK_Kk (algebraMap P2 K h) := by
      dsimp only [ψSk, ιK_Kk]
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl
    rw [← hu, ← map_mul]
    change ψSk (algebraMap P2k Sk (mapP2 g) * ↑(hh_unit_Sk h hh).unit⁻¹ *
      algebraMap P2k Sk (mapP2 h)) = _
    rw [mul_assoc, show (↑(hh_unit_Sk h hh).unit⁻¹ : Sk) * algebraMap P2k Sk (mapP2 h) = 1 from
      (hh_unit_Sk h hh).unit.inv_mul, mul_one]
    dsimp only [ψSk, ιK_Kk]
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl
  let ιR0_Sk : R0 →+* Sk :=
    { toFun := ιR0_Sk_fun
      map_one' := hψSk_inj (by rw [hιR0_compat, OneMemClass.coe_one, map_one, map_one])
      map_mul' := fun x y => hψSk_inj (by
        rw [hιR0_compat, map_mul, hιR0_compat, hιR0_compat]; exact map_mul _ _ _)
      map_zero' := hψSk_inj (by rw [hιR0_compat, ZeroMemClass.coe_zero, map_zero, map_zero])
      map_add' := fun x y => hψSk_inj (by
        rw [hιR0_compat, map_add, hιR0_compat, hιR0_compat]; exact map_add _ _ _) }
  have hιK_base : ∀ c : Fp, ιK_Kk (algebraMap Fp K c) = algebraMap k Kk (algebraMap Fp k c) := by
    intro c
    change ιK_Kk (algebraMap P2 K (MvPolynomial.C c)) = _
    dsimp only [ιK_Kk]; rw [IsLocalization.lift_eq, RingHom.comp_apply]
    dsimp only [mapP2]; rw [MvPolynomial.map_C]; rfl
  have hιR0_base : ∀ c : Fp, ιR0_Sk (algebraMap Fp R0 c) = algebraMap k Sk (algebraMap Fp k c) := by
    intro c; apply hψSk_inj
    change ψSk (ιR0_Sk_fun (algebraMap Fp R0 c)) = _
    rw [hιR0_compat, ψSk.commutes]; exact hιK_base c
  let Φ : R0 ⊗[Fp] k →+* Sk := tensorLiftRing ιR0_Sk (algebraMap k Sk) hιR0_base
  let ΦK_ring : K ⊗[Fp] k →+* Kk := tensorLiftRing ιK_Kk (algebraMap k Kk) hιK_base
  let instKk : Algebra k (K ⊗[Fp] k) :=
    RingHom.toAlgebra (Algebra.TensorProduct.includeRight (R := Fp) (A := K) (B := k)).toRingHom
  let ΦK : @AlgHom k (K ⊗[Fp] k) Kk _ _ _ instKk _ :=
    { toRingHom := ΦK_ring
      commutes' := fun c => by
        change tensorLiftRing ιK_Kk (algebraMap k Kk) hιK_base (1 ⊗ₜ c) = _
        rw [tensorLiftRing_tmul, map_one, one_mul] }
  let incl_R0K : R0 ⊗[Fp] k →+* K ⊗[Fp] k :=
    (Algebra.TensorProduct.map R0.val (AlgHom.id Fp k)).toRingHom
  have hsq_ring : ψSk.toRingHom.comp Φ = ΦK_ring.comp incl_R0K := by
    apply RingHom.ext; intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r c =>
        change ψSk (Φ (r ⊗ₜ c)) = ΦK_ring ((r : K) ⊗ₜ c)
        rw [tensorLiftRing_tmul, tensorLiftRing_tmul, map_mul]
        change ψSk (ιR0_Sk_fun r) * ψSk (algebraMap k Sk c) = _
        rw [hιR0_compat, ψSk.commutes]
    | add x y hx hy =>
        rw [RingHom.map_add, RingHom.map_add]
        exact congrArg₂ (· + ·) hx hy
  let φS : Spec (.of Sk) ⟶ OMA.S_mo_172414.projLine k :=
    Spec.map (CommRingCat.ofHom Φ) ≫ φR
  let hH_cond : ∃ N : ℕ, (algebraMap P2 HR uP) ^ N ∈
      Ideal.span ({algebraMap P2 HR vP} : Set HR) :=
    ⟨0, by
      rw [pow_zero, Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit vP)]
      trivial⟩
  let hK_cond : ∃ N : ℕ, uK ^ N ∈ Ideal.span ({vK} : Set K) :=
    ⟨0, by
      rw [pow_zero]
      exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr hvK0) ▸ Submodule.mem_top⟩
  have hK_eq_yR : (weilFun Fp k).map (overMap R0.val).op yR = weilPt t uK vK hK_cond := by
    dsimp only [yR]
    rw [ind_nat ι (overMap R0.val) gR]
    let σ_H_K : HR →ₐ[Fp] K :=
      IsLocalization.liftAlgHom (M := Submonoid.powers vP) (f := IsScalarTower.toAlgHom Fp P2 K)
        (by rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr hvK0).pow n)
    have hgm : overMap R0.val ≫ gR = overMap σ_H_K ≫ gH := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom R0.val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom ψR) ≫ j =
        Spec.map (CommRingCat.ofHom σ_H_K.toRingHom) ≫ gH.left
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact hψ_compat
    rw [hgm, ← ind_nat ι (overMap σ_H_K) gH, hgH]
    rw [weilPt_nat t σ_H_K _ _ hH_cond ⟨0, by
      rw [pow_zero, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr hvK0) ▸ Submodule.mem_top⟩]
    exact weilPt_congr t (by rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _)
      (by rw [IsLocalization.liftAlgHom_apply]; exact IsLocalization.lift_eq _ _) _ _
  let ιKk := algebraMap P2k Kk
  let aK : Kk := 1 - ιKk (MvPolynomial.X 0) * algebraMap k Kk t
  let bK : Kk := 1 - ιKk (MvPolynomial.X 0) * algebraMap k Kk t + ιKk (MvPolynomial.X 1)
  have hCt : algebraMap P2k Kk (MvPolynomial.C t) = algebraMap k Kk t := rfl
  have haK_ne : aK ≠ 0 := fun hz => by
    have h0 : (1 - MvPolynomial.X 0 * MvPolynomial.C t : P2k) = 0 :=
      IsFractionRing.injective P2k Kk (by
        rw [map_sub, map_one, map_mul, hCt, map_zero]; exact hz)
    have he := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → k)) h0; simp at he
  have hbK_ne : bK ≠ 0 := fun hz => by
    have h0 : (1 - MvPolynomial.X 0 * MvPolynomial.C t + MvPolynomial.X 1 : P2k) = 0 :=
      IsFractionRing.injective P2k Kk (by
        rw [map_add, map_sub, map_one, map_mul, hCt, map_zero]; exact hz)
    have he := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → k)) h0; simp at he
  have habK : Ideal.span ({aK, bK} : Set Kk) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Or.inl rfl)) (isUnit_iff_ne_zero.mpr haK_ne)
  have hΦK_a : ΦK_ring ((1 : K ⊗[Fp] k) - uK ⊗ₜ t) = aK := by
    rw [map_sub, map_one, tensorLiftRing_tmul]
    dsimp only [aK, ιKk, ιK_Kk, uK, uP, mapP2]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, MvPolynomial.map_X]
  have hΦK_b : ΦK_ring ((1 : K ⊗[Fp] k) - uK ⊗ₜ t + vK ⊗ₜ 1) = bK := by
    rw [map_add, hΦK_a, tensorLiftRing_tmul, map_one, mul_one]
    dsimp only [bK, aK, ιKk, ιK_Kk, vK, vP, mapP2]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, MvPolynomial.map_X]
  have hφS_eq : Spec.map (CommRingCat.ofHom ψSk.toRingHom) ≫ φS =
      (projPt (k := k) aK bK habK).left := by
    change Spec.map (CommRingCat.ofHom ψSk.toRingHom) ≫
        Spec.map (CommRingCat.ofHom Φ) ≫ (pullbackSpecIso Fp R0 k).inv ≫ yR.left = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hsq_ring,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    let π := Spec.map (CommRingCat.ofHom (algebraMap Fp k))
    let pbMap : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp K))) π ⟶
        Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R0))) π :=
      ((Over.pullback π).map (overMap R0.val)).left
    have hpb : Spec.map (CommRingCat.ofHom incl_R0K) ≫ (pullbackSpecIso Fp R0 k).inv =
        (pullbackSpecIso Fp K k).inv ≫ pbMap :=
      pullbackSpecIso_inv_nat R0.val
    have hyR_K : pbMap ≫ (yR.left : Limits.pullback _ π ⟶ OMA.S_mo_172414.projLine k) =
        (pullbackSpecIso Fp K k).hom ≫
          (@projPt k _ (K ⊗[Fp] k) _ instKk
            ((1 : K ⊗[Fp] k) - uK ⊗ₜ t) ((1 : K ⊗[Fp] k) - uK ⊗ₜ t + vK ⊗ₜ 1)
            (span_one_sub_ut_v_eq_top t uK vK hK_cond.choose hK_cond.choose_spec)).left :=
      congrArg CommaMorphism.left hK_eq_yR
    let yRL : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap Fp R0))) π ⟶
        OMA.S_mo_172414.projLine k := yR.left
    have hmid :
        Spec.map (CommRingCat.ofHom incl_R0K) ≫ ((pullbackSpecIso Fp R0 k).inv ≫ yRL) =
        (@projPt k _ (K ⊗[Fp] k) _ instKk
          ((1 : K ⊗[Fp] k) - uK ⊗ₜ t) ((1 : K ⊗[Fp] k) - uK ⊗ₜ t + vK ⊗ₜ 1)
          (span_one_sub_ut_v_eq_top t uK vK hK_cond.choose hK_cond.choose_spec)).left :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ yRL) hpb).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg ((pullbackSpecIso Fp K k).inv ≫ ·) hyR_K).trans
              (Iso.inv_hom_id_assoc _ _)
    refine (congrArg (Spec.map (CommRingCat.ofHom ΦK_ring) ≫ ·) hmid).trans ?_
    have hcomp := @projPt_comp k _ (K ⊗[Fp] k) Kk _ instKk _ _ ΦK
      ((1 : K ⊗[Fp] k) - uK ⊗ₜ t) ((1 : K ⊗[Fp] k) - uK ⊗ₜ t + vK ⊗ₜ 1)
      (span_one_sub_ut_v_eq_top t uK vK hK_cond.choose hK_cond.choose_spec)
      (by rw [show ΦK _ = _ from hΦK_a, show ΦK _ = _ from hΦK_b]; exact habK)
    change Spec.map (CommRingCat.ofHom ΦK_ring) ≫ _ = _
    rw [hcomp]
    have hpc : ∀ {x₁ x₂ y₁ y₂ : Kk} (_ : x₁ = x₂) (_ : y₁ = y₂) h₁ h₂,
        (projPt (k := k) x₁ y₁ h₁).left = (projPt (k := k) x₂ y₂ h₂).left := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    exact hpc hΦK_a hΦK_b _ _
  exact mvPoly_two_no_extension t ht0 (local_proj_extract_aux ψSk φS aK bK habK
    (isUnit_iff_ne_zero.mpr haK_ne) (isUnit_iff_ne_zero.mpr hbK_ne) hφS_eq)

private lemma not_isIndScheme_of_transcendental (Fp k : Type u) [Field Fp] [Field k]
    [Algebra Fp k] (hprime : ∀ c : Fp, ∃ n : ℕ, c = (n : Fp)) (t : k)
    (ht : ∀ q : Polynomial Fp, q ≠ 0 → Polynomial.aeval t q ≠ 0) :
    ¬ OMA.S_mo_172414.IsIndScheme.{u, v, w} (weilFun Fp k) := by
  rintro ⟨I, _, _, X, ι, hclosed, hcolim⟩
  obtain ⟨i, gH, g0, A, j, hj, hgH, hg0, hx0⟩ := step_basepoint ι hclosed hcolim t
  have hlift : ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra Fp O] [IsLocalRing O]
      (σ : MvPolynomial (Fin 2) Fp →ₐ[Fp] O) (hv_ne : σ (MvPolynomial.X 1) ≠ 0)
      (_ : σ (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal O)
      (_ : σ (MvPolynomial.X 1) ∈ IsLocalRing.maximalIdeal O)
      (_ : ∃ N : ℕ, (σ (MvPolynomial.X 0)) ^ N ∈ Ideal.span ({σ (MvPolynomial.X 1)} : Set O)),
      ∃ φO : A.carrier →+* O,
        Spec.map (CommRingCat.ofHom ((algebraMap O (FractionRing O)).comp φO)) ≫ j =
          Spec.map (CommRingCat.ofHom (awayToFrac σ.toRingHom hv_ne)) ≫ gH.left :=
    fun O _ _ _ _ σ hv hu hvm hp =>
      @step_lift_to_V Fp k _ _ _ I _ _ X ι hclosed hcolim t i gH g0 A j hj hgH hg0 hx0
        O _ _ _ _ σ hv hu hvm hp
  obtain ⟨ψ, hψ_compat⟩ := step_blowup_psi j gH.left hlift
  have hψ_reg := fun a =>
    @step_psi_regular Fp _ hprime _ A j hj gH.left ψ hψ_compat hlift a
  exact step_final_contradiction ι t ht i gH j hgH ψ hψ_compat hψ_reg

/-! ### Section 5: Positive non-vacuity baseline (`k = 𝔽_p`) and final `OMA.disproof` -/

private lemma projLine_isIndScheme_id (F : Type u) [Field F] :
    OMA.S_mo_172414.IsIndScheme.{u, v, w}
      ((Over.pullback (𝟙 (Spec (CommRingCat.of F)))).op ⋙
        yoneda.obj (Over.mk (OMA.S_mo_172414.projLineToSpec F))) := by
  let S := Spec (CommRingCat.of F)
  let P1 : Over S := Over.mk (OMA.S_mo_172414.projLineToSpec F)
  let instCat : Category.{w} PUnit.{v + 1} :=
    { Hom := fun _ _ => PUnit.{w + 1}
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit }
  let eFst : ∀ T : Over S, Limits.pullback T.hom (𝟙 S) ≅ T.left :=
    fun T => asIso (Limits.pullback.fst T.hom (𝟙 S))
  let toRes : ∀ T : Over S, (T ⟶ P1) → ((Over.pullback (𝟙 S)).obj T ⟶ P1) := fun T g =>
    Over.homMk ((eFst T).hom ≫ g.left) (by
      change (Limits.pullback.fst T.hom (𝟙 S) ≫ g.left) ≫ P1.hom =
        Limits.pullback.snd T.hom (𝟙 S)
      rw [Category.assoc, Over.w g, Limits.pullback.condition, Category.comp_id])
  let ofRes : ∀ T : Over S, ((Over.pullback (𝟙 S)).obj T ⟶ P1) → (T ⟶ P1) := fun T y =>
    Over.homMk ((eFst T).inv ≫ y.left) (by
      rw [Category.assoc, Over.w y]
      have hc := Limits.pullback.condition (f := T.hom) (g := 𝟙 S)
      rw [Category.comp_id] at hc
      change (eFst T).inv ≫ Limits.pullback.snd T.hom (𝟙 S) = T.hom
      rw [← hc, ← Category.assoc]
      change ((eFst T).inv ≫ (eFst T).hom) ≫ T.hom = T.hom
      rw [Iso.inv_hom_id, Category.id_comp])
  have hto_of : ∀ (T : Over S) (y : (Over.pullback (𝟙 S)).obj T ⟶ P1),
      toRes T (ofRes T y) = y := fun T y => by
    apply Over.OverMorphism.ext
    change (eFst T).hom ≫ (eFst T).inv ≫ y.left = y.left
    rw [Iso.hom_inv_id_assoc]
  have hof_to : ∀ (T : Over S) (g : T ⟶ P1), ofRes T (toRes T g) = g := fun T g => by
    apply Over.OverMorphism.ext
    change (eFst T).inv ≫ (eFst T).hom ≫ g.left = g.left
    rw [Iso.inv_hom_id_assoc]
  let X : @Functor PUnit.{v + 1} instCat (Over S) _ :=
    (@Functor.const PUnit.{v + 1} instCat (Over S) _).obj P1
  let G : (Over S)ᵒᵖ ⥤ Type u := (Over.pullback (𝟙 S)).op ⋙ yoneda.obj P1
  let ι : X ⋙ yoneda ⟶ (@Functor.const PUnit.{v + 1} instCat _ _).obj G :=
    { app := fun _ =>
        { app := fun T => TypeCat.ofHom (toRes T.unop)
          naturality := fun _ _ f => by
            ext g; apply Over.OverMorphism.ext
            change Limits.pullback.fst _ (𝟙 S) ≫ (f.unop.left ≫ g.left) =
              Limits.pullback.lift (Limits.pullback.fst _ (𝟙 S) ≫ f.unop.left)
                (Limits.pullback.snd _ (𝟙 S)) _ ≫ Limits.pullback.fst _ (𝟙 S) ≫ g.left
            rw [Limits.pullback.lift_fst_assoc, Category.assoc] }
      naturality := fun _ _ _ => by ext _ _; rfl }
  refine ⟨PUnit.{v + 1}, instCat, ?_, X, ι, ?_, fun T _ => ?_⟩
  · exact
      { cocone_objs := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit, trivial⟩
        cocone_maps := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl⟩ }
  · intro _ _ _; change IsClosedImmersion (𝟙 P1.left); infer_instance
  · refine ⟨Limits.IsColimit.mk
      (fun s => TypeCat.ofHom (fun y : (Over.pullback (𝟙 S)).obj T ⟶ P1 =>
        s.ι.app PUnit.unit (ofRes T y)))
      (fun s _ => by
        ext g
        exact congrArg (fun z => s.ι.app PUnit.unit z) (hof_to T g))
      (fun s m hm => by
        ext (y : (Over.pullback (𝟙 S)).obj T ⟶ P1)
        have h := congrArg (fun φ => φ (ofRes T y)) (hm PUnit.unit)
        change m (toRes T (ofRes T y)) = s.ι.app PUnit.unit (ofRes T y) at h
        rw [hto_of T y] at h
        exact h)⟩

private lemma projLine_isIndScheme_self (p : ℕ) [Fact p.Prime] :
    OMA.S_mo_172414.IsIndScheme.{u, v, w}
      (OMA.S_mo_172414.weilRestrictionP1.{u} p (ULift.{u} (ZMod p))) := by
  have hpi : OMA.S_mo_172414.specKToSpecFp.{u} p (ULift.{u} (ZMod p)) =
      𝟙 (Spec (CommRingCat.of (ULift.{u} (ZMod p)))) := by
    dsimp only [OMA.S_mo_172414.specKToSpecFp]
    rw [← Spec.map_id]
    congr 1
  change OMA.S_mo_172414.IsIndScheme.{u, v, w}
    ((Over.pullback (OMA.S_mo_172414.specKToSpecFp.{u} p (ULift.{u} (ZMod p)))).op ⋙
      yoneda.obj (Over.mk (OMA.S_mo_172414.projLineToSpec (ULift.{u} (ZMod p)))))
  rw [hpi]
  exact projLine_isIndScheme_id (ULift.{u} (ZMod p))

private lemma perfectField_algClosure_charP (p : ℕ) [hp : Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] : PerfectField (AlgebraicClosure F) := by
  have : ExpChar (AlgebraicClosure F) p := ExpChar.prime hp.out
  have : PerfectRing (AlgebraicClosure F) p := PerfectRing.ofSurjective _ p fun x => by
    let q : Polynomial (AlgebraicClosure F) := Polynomial.X ^ p - Polynomial.C x
    have hdeg : q.degree ≠ 0 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]
        exact_mod_cast hp.out.ne_zero
      · calc (Polynomial.C x).degree ≤ 0 := Polynomial.degree_C_le
          _ < (p : WithBot ℕ) := by exact_mod_cast hp.out.pos
          _ = (Polynomial.X ^ p : Polynomial (AlgebraicClosure F)).degree :=
            (Polynomial.degree_X_pow p).symm
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
    refine ⟨r, ?_⟩
    rw [frobenius_def]
    have : r ^ p - x = 0 := by simpa [q, Polynomial.IsRoot] using hr
    exact sub_eq_zero.mp this
  exact PerfectRing.toPerfectField (AlgebraicClosure F) p

private lemma transcendental_fracPoly_X (p : ℕ) [Fact p.Prime] :
    let F0 := FractionRing (Polynomial (ZMod p))
    let K0 := AlgebraicClosure F0
    let x0 : F0 := algebraMap (Polynomial (ZMod p)) F0 Polynomial.X
    let t0 : K0 := algebraMap F0 K0 x0
    ∀ q : Polynomial (ZMod p), q ≠ 0 → Polynomial.aeval t0 q ≠ 0 := by
  intro F0 K0 x0 t0 q hq hz
  have h1 : algebraMap F0 K0 (algebraMap (Polynomial (ZMod p)) F0 q) = 0 := by
    have heq : ∀ r : Polynomial (ZMod p),
        Polynomial.aeval t0 r = algebraMap F0 K0 (Polynomial.aeval x0 r) := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow]
          rfl
    have hx : ∀ r : Polynomial (ZMod p),
        Polynomial.aeval x0 r = algebraMap (Polynomial (ZMod p)) F0 r := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n c =>
          rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
    rw [← hx q, ← heq q]; exact hz
  have h2 : algebraMap (Polynomial (ZMod p)) F0 q = 0 :=
    (RingHom.injective (algebraMap F0 K0)) (h1.trans (map_zero _).symm)
  exact hq (IsFractionRing.injective (Polynomial (ZMod p)) F0 (h2.trans (map_zero _).symm))

end ProofBody

/-- Refutation of MathOverflow 172414: for every prime `p` and every field extension `k / 𝔽_p`
containing a transcendental element, `Res_{k / 𝔽_p} (ℙ¹_k)` is not representable by an ind-scheme.
We instantiate at `p = 2` and the algebraically closed (hence perfect) transcendental extension
`k = ULift (AlgebraicClosure (FractionRing (Polynomial (ZMod 2))))`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172414.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F0 := FractionRing (Polynomial (ZMod 2))
  let K0 := AlgebraicClosure F0
  let k := ULift.{_, 0} K0
  have : CharP F0 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F0).injective 2
  have : PerfectField K0 := perfectField_algClosure_charP 2 F0
  have : PerfectField k := PerfectField.of_ringEquiv (ULift.ringEquiv (R := K0)).symm
  let instZ2 : Algebra (ZMod 2) k := RingHom.toAlgebra
    ((ULift.ringEquiv (R := K0)).symm.toRingHom.comp (algebraMap (ZMod 2) K0))
  let instFpK : Algebra (ULift.{_, 0} (ZMod 2)) k := RingHom.toAlgebra
    ((@algebraMap (ZMod 2) k _ _ instZ2).comp (ULift.ringEquiv (R := ZMod 2)).toRingHom)
  let t : k := ULift.up (algebraMap F0 K0 (algebraMap (Polynomial (ZMod 2)) F0 Polynomial.X))
  have hprime : ∀ c : ULift.{_, 0} (ZMod 2), ∃ n : ℕ, c = (n : ULift.{_, 0} (ZMod 2)) := by
    rintro ⟨c⟩; refine ⟨ZMod.val c, ?_⟩
    apply ULift.ext; exact (ZMod.natCast_zmod_val c).symm
  have ht : ∀ q : Polynomial (ULift.{_, 0} (ZMod 2)), q ≠ 0 →
      (@Polynomial.aeval (ULift.{_, 0} (ZMod 2)) k _ _ instFpK t q) ≠ 0 := by
    intro q hq hz
    let q0 : Polynomial (ZMod 2) := q.map (ULift.ringEquiv (R := ZMod 2)).toRingHom
    have hq0 : q0 ≠ 0 := fun h0 => hq (by
      ext n
      have := congrArg (fun r : Polynomial (ZMod 2) => r.coeff n) h0
      simp only [q0, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this)
    apply transcendental_fracPoly_X 2 q0 hq0
    have hdown := congrArg (ULift.ringEquiv (R := K0)) hz
    rw [map_zero] at hdown
    rw [← hdown]
    clear hq hz hdown hq0
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
        change Polynomial.aeval _ ((a + b).map _) =
          ULift.ringEquiv (@Polynomial.aeval _ k _ _ instFpK t (a + b))
        rw [Polynomial.map_add, map_add, map_add, map_add, ha, hb]
    | monomial n c =>
        simp only [q0, Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
  exact @not_isIndScheme_of_transcendental (ULift.{_, 0} (ZMod 2)) k _ _ instFpK hprime t ht
    (@hmain 2 _ k _ instZ2 _)
