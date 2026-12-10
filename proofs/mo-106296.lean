import OMAStatements.S_mo_106296
import Mathlib

-- Problem: mo-106296
-- Upstream: https://mathoverflow.net/questions/106296
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_106296
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory MonObj GrpObj
open scoped MonObj
open OMA.S_mo_106296

universe u

lemma one_left {X : Scheme.{u}} {G : GroupScheme X} {Y : Over X} :
    (1 : Y ⟶ G.X).left = Y.hom ≫ η[G.X].left := rfl

lemma kernel_lift {X : Scheme.{u}} {A B Q : GroupScheme X}
    {i : A ⟶ B} {q : B ⟶ Q} (h : IsQuotient i q)
    {Y : Over X} (p : Y ⟶ B.X) (hp : p ≫ q.hom.hom = 1) :
    ∃ a : Y ⟶ A.X, a ≫ i.hom.hom = p := by
  have e : p.left ≫ schemeHom q = Y.hom ≫ η[Q.X].left := by
    exact congrArg Over.Hom.left hp
  let a := h.2.2.2.lift p.left Y.hom e
  refine ⟨Over.homMk a (h.2.2.2.lift_snd _ _ _), ?_⟩
  apply Over.OverMorphism.ext
  exact h.2.2.2.lift_fst _ _ _

lemma kernel_injective {X : Scheme.{u}} {A B Q : GroupScheme X}
    {i : A ⟶ B} {q : B ⟶ Q} (h : IsQuotient i q)
    {Y : Over X} : Function.Injective (IsMonHom.monoidHom i.hom.hom Y) := by
  intro a b hab
  apply Over.OverMorphism.ext
  apply h.2.2.2.hom_ext
  · exact congrArg Over.Hom.left hab
  · exact a.w.trans b.w.symm

lemma series_no_two {X : Scheme.{u}} {B : GroupScheme X}
    (h : HasAdditiveSeries B) (Y : Over X) (hy : IsUnit (2 : Γ(Y.left, ⊤))) :
    ∀ p : Y ⟶ B.X, p ^ 2 = 1 → p = 1 := by
  induction h with
  | trivial hi =>
    obtain ⟨e⟩ := hi
    intro p _
    apply (cancel_mono e.hom.hom.hom).mp
    exact (isTerminalTensorUnit (C := Over X)).hom_ext _ _
  | step i q ha hq hadd ih =>
    intro p hp
    obtain ⟨e, _⟩ := hadd
    let f := IsMonHom.monoidHom q.hom.hom Y
    have hf : (f p)^2 = 1 := by rw [← map_pow, hp, map_one]
    have he : (e Y (f p))^2 = 1 := by rw [← map_pow, hf, map_one]
    have hz : (e Y (f p)).toAdd + (e Y (f p)).toAdd = 0 := by
      simpa [pow_two] using congrArg Multiplicative.toAdd he
    have hv : (e Y (f p)).toAdd = 0 := by
      apply hy.mul_left_cancel
      simpa [two_mul] using hz
    have hfp : f p = 1 := by
      apply (e Y).injective
      rw [map_one]
      exact hv
    obtain ⟨a, ha'⟩ := kernel_lift hq p hfp
    let g := IsMonHom.monoidHom i.hom.hom Y
    have hg : g a = p := ha'
    have h2 : a^2 = 1 := by
      apply kernel_injective hq
      change g (a^2) = g 1
      rw [map_pow, hg, hp, map_one]
    rw [← hg, ih a h2, map_one]

noncomputable def base_terminal {X Y : Scheme.{u}} (f : Y ⟶ X) :
    IsTerminal ((baseChange f).obj (Grp.trivial (Over X))).X := by
  change IsTerminal ((Over.pullback f).obj (𝟙_ (Over X)))
  exact (isTerminalTensorUnit (C := Over X)).isTerminalObj (Over.pullback f)


abbrev R := ULift.{u} ℂ
instance : CharZero R.{u} :=
  charZero_of_injective_ringHom (f := (ULift.ringEquiv : R.{u} ≃+* ℂ).symm.toRingHom) ULift.up_injective

abbrev M := Multiplicative (ZMod 2)
abbrev A := MonoidAlgebra (R.{u}) M
noncomputable abbrev X := Spec (CommRingCat.of R.{u})
noncomputable abbrev G : GroupScheme X.{u} :=
  Grp.mk ((Spec (CommRingCat.of A.{u})).asOver X)

def m : M := Multiplicative.ofAdd 1

lemma m_ne : m ≠ 1 := by
  decide

lemma m_sq : m * m = 1 := by
  decide

lemma m_cases (x : M) : x = 1 ∨ x = m := by
  change x.toAdd = 0 ∨ x.toAdd = 1
  have hx := ZMod.val_lt x.toAdd
  have he : x.toAdd.val = 0 ∨ x.toAdd.val = 1 := by omega
  rcases he with h | h
  · exact Or.inl ((ZMod.val_eq_zero _).mp h)
  · right
    apply ZMod.val_injective 2
    exact h

noncomputable def sign : M →* R.{u} where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rcases m_cases x with rfl | rfl <;> rcases m_cases y with rfl | rfl <;>
      simp [m_ne, m_sq]

noncomputable def evals : A.{u} →ₐ[R.{u}] (Bool → R.{u}) :=
  AlgHom.pi fun b => MonoidAlgebra.lift _ _ _ (if b then sign else 1)

lemma evals_single_one (r : R.{u}) (b : Bool) :
    evals (MonoidAlgebra.single 1 r) b = r := by
  change MonoidAlgebra.lift _ _ _ _ (MonoidAlgebra.single 1 r) = r
  rw [MonoidAlgebra.lift_single, map_one, smul_eq_mul, _root_.mul_one]

lemma evals_single_m (r : R.{u}) (b : Bool) :
    evals (MonoidAlgebra.single m r) b = if b then -r else r := by
  change MonoidAlgebra.lift _ _ _ _ (MonoidAlgebra.single m r) = _
  cases b <;> simp [MonoidAlgebra.lift_single, sign, m_ne, smul_eq_mul]

lemma two_terms (a : A.{u}) :
    a = MonoidAlgebra.single 1 (a.coeff 1) + MonoidAlgebra.single m (a.coeff m) := by
  classical
  apply MonoidAlgebra.ext
  ext x
  rcases m_cases x with rfl | rfl <;> simp [MonoidAlgebra.coeff_single, m_ne, Ne.symm m_ne]

noncomputable def evalEquiv : A.{u} ≃ₐ[R.{u}] (Bool → R.{u}) := by
  apply AlgEquiv.ofBijective evals
  constructor
  · intro a b h
    have hf := congrFun h false
    have ht := congrFun h true
    conv at hf => lhs; rw [two_terms a]
    conv at hf => rhs; rw [two_terms b]
    conv at ht => lhs; rw [two_terms a]
    conv at ht => rhs; rw [two_terms b]
    simp only [map_add, Pi.add_apply, evals_single_one, evals_single_m, Bool.false_eq_true,
      ↓reduceIte] at hf ht
    have h1 : a.coeff 1 = b.coeff 1 := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
      linear_combination hf + ht
    have hm : a.coeff m = b.coeff m := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
      linear_combination hf - ht
    rw [two_terms a, two_terms b, h1, hm]
  · intro f
    refine ⟨MonoidAlgebra.single 1 ((f false + f true) / 2) +
      MonoidAlgebra.single m ((f false - f true) / 2), ?_⟩
    funext b
    cases b <;> simp only [map_add, Pi.add_apply, evals_single_one, evals_single_m,
      Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring


lemma smoothG : Smooth G.{u}.X.hom := by
  have : Algebra.Smooth R.{u} (Bool → R.{u}) := inferInstance
  have : Algebra.Smooth R.{u} A.{u} := Algebra.Smooth.of_equiv evalEquiv.symm
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap R A).Smooth
  rwa [RingHom.smooth_algebraMap]

noncomputable def pointsEquiv (D : Type u) [CommRing D] [Algebra R.{u} D] :
    (M →* D) ≃* ((Spec (CommRingCat.of D)).asOver X ⟶ G.X) :=
  (MonoidAlgebra.liftMulEquiv R D M).trans Spec.mapMulEquiv

lemma hom_sq {D : Type*} [CommMonoid D] (f : M →* D) : f ^ 2 = 1 := by
  apply MonoidHom.ext
  intro x
  change (f x)^2 = 1
  rw [← map_pow]
  have : x ^ 2 = 1 := by rcases m_cases x with rfl | rfl <;> simp [pow_two, m_sq]
  rw [this, map_one]

lemma id_sq : (𝟙 G.{u}.X : G.X ⟶ G.X)^2 = 1 := by
  obtain ⟨f, hf⟩ := (pointsEquiv A).surjective (𝟙 G.X)
  rw [← hf, ← map_pow, hom_sq, map_one]

lemma id_ne_one : (𝟙 G.{u}.X : G.X ⟶ G.X) ≠ 1 := by
  intro h
  let p := pointsEquiv R.{u} sign
  have hp : p = 1 := by
    calc
      p = p ≫ 𝟙 G.X := by simp
      _ = p ≫ 1 := by rw [h]
      _ = 1 := MonObj.comp_one _
  have hs : (sign : M →* R.{u}) = 1 := (pointsEquiv R).injective (by simpa only [map_one] using hp)
  have he := congrFun (congrArg DFunLike.coe hs) m
  simp [sign, m_ne] at he
  exact (by norm_num : (-1 : R) ≠ 1) he

lemma base_sq {Y : Scheme.{u}} (f : Y ⟶ X.{u}) :
    (𝟙 ((baseChange f).obj G).X : _ ⟶ _) ^ 2 = 1 := by
  let hF : (G.X ⟶ G.X) →* (((baseChange f).obj G).X ⟶ ((baseChange f).obj G).X) :=
    (Over.pullback f).homMonoidHom
  have h := congrArg hF id_sq
  rw [map_pow, map_one] at h
  have hi : hF (𝟙 G.X) = 𝟙 ((baseChange f).obj G).X := (Over.pullback f).map_id _
  rwa [hi] at h

lemma base_points_sq {Y : Scheme.{u}} (f : Y ⟶ X.{u}) {Z : Over Y}
    (p : Z ⟶ ((baseChange f).obj G).X) : p ^ 2 = 1 := by
  have h := congrArg (fun q => p ≫ q) (base_sq f)
  simpa only [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] using h


noncomputable abbrev T (Y : Scheme.{u}) := Grp.trivial (Over Y)

lemma terminal_split {Y : Scheme.{u}} {B : GroupScheme Y} (h : IsTerminal B.X) :
    IsSplitTorus B := by
  refine ⟨0, fun Z => ?_, ?_⟩
  · exact { toFun := fun _ _ => 1
            invFun := fun _ => 1
            left_inv := fun a => h.hom_ext _ _
            right_inv := fun _ => Subsingleton.elim _ _
            map_mul' := fun _ _ => Subsingleton.elim _ _ }
  · intros
    exact Fin.elim0 ‹Fin 0›

lemma trivial_torus (Y : Scheme.{u}) : IsTorus (T Y) := by
  refine ⟨⊤, (Scheme.fpqcTopology).top_mem _, ?_⟩
  intro Z f _
  exact terminal_split (base_terminal f)

lemma terminal_hom_iso {Y : Scheme.{u}} {B C : GroupScheme Y} (k : B ⟶ C)
    (hB : IsTerminal B.X) (hC : IsTerminal C.X) : IsIso k := by
  have h : k.hom.hom = (hB.uniqueUpToIso hC).hom := hC.hom_ext _ _
  have : IsIso k.hom.hom := h ▸ inferInstanceAs (IsIso (hB.uniqueUpToIso hC).hom)
  let e := asIso k.hom.hom
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom k.hom.hom)
  refine ⟨⟨Grp.homMk e.inv, ?_, ?_⟩⟩
  · apply Grp.hom_ext
    exact e.hom_inv_id
  · apply Grp.hom_ext
    exact e.inv_hom_id

noncomputable def unitInclusion : T X.{u} ⟶ G := default

lemma unit_mono : Mono (schemeHom unitInclusion.{u}) := by
  have e : schemeHom unitInclusion.{u} ≫ G.X.hom = 𝟙 X := unitInclusion.hom.hom.w
  have : Mono (schemeHom unitInclusion.{u} ≫ G.X.hom) := e ▸ inferInstanceAs (Mono (𝟙 X))
  exact mono_of_mono (schemeHom unitInclusion) G.X.hom

lemma scalar_two_unit {Y : Scheme.{u}} (f : Y ⟶ X.{u}) : IsUnit (2 : Γ(Y, ⊤)) := by
  let φ : R.{u} →+* Γ(Y, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : R) ≠ 0)).map φ

lemma scalar_two_sq_ne {Y : Scheme.{u}} (f : Y ⟶ X.{u}) [Nontrivial Γ(Y, ⊤)] :
    (2 : Γ(Y, ⊤)) ^ 2 ≠ 1 := by
  let φ : R.{u} →+* Γ(Y, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  intro h
  apply (show (2 : R)^2 ≠ 1 by norm_num)
  apply φ.injective
  simpa only [map_pow, map_ofNat, map_one] using h


lemma mono_points {Y : Scheme.{u}} {B C : GroupScheme Y} (j : B ⟶ C)
    [Mono (schemeHom j)] (Z : Over Y) :
    Function.Injective (IsMonHom.monoidHom j.hom.hom Z) := by
  intro a b h
  apply Over.OverMorphism.ext
  apply (cancel_mono (schemeHom j)).mp
  exact congrArg Over.Hom.left h

lemma split_terminal {Y : Scheme.{u}} (f : Y ⟶ X.{u})
    [Nontrivial Γ(Y, ⊤)] {S : GroupScheme Y} (j : S ⟶ (baseChange f).obj G)
    [Mono (schemeHom j)] (hs : IsSplitTorus S) : Nonempty (IsTerminal S.X) := by
  obtain ⟨r, e, _⟩ := hs
  have hr : r = 0 := by
    by_contra hn
    let l : Fin r := ⟨0, Nat.pos_of_ne_zero hn⟩
    let Z := Over.mk (𝟙 Y)
    let u : Γ(Z.left, ⊤)ˣ := (scalar_two_unit f).unit
    let a : Fin r → Γ(Z.left, ⊤)ˣ := fun _ => u
    let p := (e Z).symm a
    let j' := IsMonHom.monoidHom j.hom.hom Z
    have hp : p^2 = 1 := by
      apply mono_points j Z
      change j' (p^2) = j' 1
      rw [map_pow, map_one]
      exact base_points_sq f (j' p)
    have ha : a^2 = 1 := by
      have hh := congrArg (e Z) hp
      rwa [map_pow, map_one, MulEquiv.apply_symm_apply] at hh
    have hu : u^2 = 1 := congrFun ha l
    apply scalar_two_sq_ne f
    have he := congrArg Units.val hu
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, IsUnit.unit_spec] using he
  subst r
  let inst (Z : Over Y) : Unique (Z ⟶ S.X) :=
    { default := 1
      uniq := fun a => (e Z).injective (Subsingleton.elim _ _) }
  exact ⟨IsTerminal.ofUnique _⟩

lemma maximal : IsMaximalTorus unitInclusion.{u} := by
  refine ⟨unit_mono, trivial_torus _, ?_⟩
  intro x F S j k hs hm _
  let Y := Spec (.of (AlgebraicClosure (X.residueField x)))
  let f : Y ⟶ X := geometricPoint x
  have : Nontrivial Γ(Y, ⊤) :=
    (Scheme.ΓSpecIso (.of (AlgebraicClosure (X.residueField x)))).inv.hom.injective.nontrivial
  obtain ⟨hS⟩ := split_terminal f j hs
  exact terminal_hom_iso k (base_terminal f) hS

end OMA.Aux_mo_106296

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory MonObj GrpObj
open scoped MonObj
open OMA.S_mo_106296 OMA.Aux_mo_106296

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106296.main) := by
  intro H
  have : IsCommMonObj G.X := inferInstance
  have : Smooth G.X.hom := smoothG
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have : QuasiCompact G.X.hom := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    have : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R A))) := isAffineHom_of_isAffine _
    infer_instance
  obtain ⟨U, hU, Q, q, hq, hs⟩ := H X (𝟙 X) G (T X) unitInclusion maximal
  have htop : U = ⊤ := by
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU
    apply top_unique
    intro y _
    rwa [Subsingleton.elim y x]
  have : IsIso U.ι := by
    subst U
    exact inferInstanceAs (IsIso X.topIso.hom)
  have hF : (Over.pullback U.ι).Faithful := inferInstance
  let B := (baseChange U.ι).obj G
  have h2 : (q.hom.hom : B.X ⟶ Q.X)^2 = 1 := by
    have h := MonObj.pow_comp (𝟙 B.X) 2 q.hom.hom
    rw [base_sq U.ι, MonObj.one_comp, Category.id_comp] at h
    exact h.symm
  have hq1 : q.hom.hom = 1 := series_no_two hs B.X
    (scalar_two_unit (B.X.hom ≫ U.ι)) q.hom.hom h2
  obtain ⟨a, ha⟩ := kernel_lift hq (𝟙 B.X) (by simpa only [Category.id_comp] using hq1)
  have ha1 : a = 1 := (base_terminal U.ι).hom_ext _ _
  have hb : (𝟙 B.X : B.X ⟶ B.X) = 1 := by
    rw [ha1, MonObj.one_comp] at ha
    exact ha.symm
  apply id_ne_one
  apply (Over.pullback U.ι).map_injective
  let hm : (G.X ⟶ G.X) →* (B.X ⟶ B.X) := (Over.pullback U.ι).homMonoidHom
  have hi : hm (𝟙 G.X) = 𝟙 B.X := (Over.pullback U.ι).map_id _
  change hm (𝟙 G.X) = hm 1
  rw [hi, map_one]
  exact hb
