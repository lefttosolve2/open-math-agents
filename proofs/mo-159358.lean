import OMAStatements.S_mo_159358
import Mathlib

-- Problem: mo-159358
-- Upstream: https://mathoverflow.net/questions/159358
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_159358
open CategoryTheory OMA.S_mo_159358
open Finsupp
noncomputable section

variable {H : Type} [Group H]

def barF (h : H) (n : ℕ) : Rep.free ℤ H (Fin n → H) ⟶ Rep.free ℤ H (Fin n → H) :=
  Rep.freeLift ℤ H _ fun g => single ((MulAut.conj h) ∘ g) (.single h⁻¹ 1)

lemma barF_single (h : H) (n : ℕ) (g : Fin n → H) (a : H) (r : ℤ) :
    (barF h n).hom (single g (.single a r)) =
      single ((MulAut.conj h) ∘ g) (.single (a * h⁻¹) r) := by
  unfold barF
  change (Representation.freeLift (Representation.free ℤ H (Fin n → H))
    (fun x : Fin n → H => single ((MulAut.conj h) ∘ x) (.single h⁻¹ 1)))
    (single g (.single a r)) = _
  rw [Representation.freeLift_single_single, Representation.free_single_single]
  simp

lemma d_single_general (j : ℕ) (x : Fin (j+1) → H) (a : H) :
    (Rep.barComplex.d ℤ H j).hom (single x (.single a 1)) =
      single (fun i => x i.succ) (.single (a * x 0) 1) +
        ∑ l : Fin (j+1), single (l.contractNth (· * ·) x)
          (.single a ((-1 : ℤ) ^ (l.val + 1))) := by
  have eq := Rep.hom_comm_apply (Rep.barComplex.d ℤ H j) a
    (single x (MonoidAlgebra.single 1 1))
  change (Rep.barComplex.d ℤ H j).hom
    (Representation.free ℤ H (Fin (j+1) → H) a (single x (.single 1 1))) =
      Representation.free ℤ H (Fin j → H) a
        ((Rep.barComplex.d ℤ H j).hom (single x (.single 1 1))) at eq
  rw [Representation.free_single_single, mul_one, Rep.barComplex.d_single,
    map_add, map_sum] at eq
  simpa only [Representation.free_single_single, mul_one] using eq

def barMap (h : H) : Rep.barComplex ℤ H ⟶ Rep.barComplex ℤ H where
  f n := barF h n
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    rw [Rep.barComplex.d_def]
    change barF h (j+1) ≫ Rep.barComplex.d ℤ H j =
      Rep.barComplex.d ℤ H j ≫ barF h j
    apply Rep.free_ext ℤ H
    intro g
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply, barF_single, one_mul, d_single_general,
      Rep.barComplex.d_single, map_add, map_sum, barF_single]
    congr 1
    · simp [MulAut.conj_apply, Function.comp_def, mul_assoc]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [barF_single, one_mul]
      rw [← Fin.comp_contractNth (· * ·) (· * ·) (map_mul (MulAut.conj h))]


lemma triv_single {n : ℕ} (f : Rep.free ℤ H (Fin n → H) ⟶ trivRep H)
    (g : Fin n → H) (a : H) :
    f.hom (single g (.single a 1)) = f.hom (single g (.single 1 1)) := by
  have eq := Rep.hom_comm_apply f a (single g (MonoidAlgebra.single 1 1))
  change f.hom (Representation.free ℤ H (Fin n → H) a (single g (.single 1 1))) =
    (trivRep H).ρ a (f.hom (single g (.single 1 1))) at eq
  simpa only [Representation.free_single_single, mul_one, Representation.trivial_apply] using eq

def barAug (H : Type) [Group H] : Rep.barComplex ℤ H ⟶
    (ChainComplex.single₀ (Rep ℤ H)).obj (trivRep H) :=
  (Rep.barResolution ℤ H).π

lemma barMap_aug (h : H) : barMap h ≫ barAug H = barAug H := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f]
  apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (trivRep H)).hom).mp
  rw [Category.assoc]
  let f : Rep.free ℤ H (Fin 0 → H) ⟶ trivRep H :=
    (barAug H).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (trivRep H)).hom
  change barF h 0 ≫ f = f
  apply Rep.free_ext ℤ H
  intro g
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, barF_single,
    one_mul, triv_single]
  have eq : (MulAut.conj h) ∘ g = g := Subsingleton.elim _ _
  rw [eq]

def barHomotopy (h : H) : Homotopy (barMap h) (𝟙 (Rep.barComplex ℤ H)) := by
  apply ProjectiveResolution.liftHomotopy (P := Rep.barResolution ℤ H)
    (Q := Rep.barResolution ℤ H) (𝟙 (trivRep H))
  · change barMap h ≫ barAug H = barAug H ≫ (ChainComplex.single₀ (Rep ℤ H)).map (𝟙 (trivRep H))
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact barMap_aug h
  · change 𝟙 (Rep.barComplex ℤ H) ≫ barAug H = barAug H ≫ (ChainComplex.single₀ (Rep ℤ H)).map (𝟙 (trivRep H))
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

def yonedaBarMap (h : H) :
    (Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H) ⟶
      (Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H) :=
  (HomologicalComplex.unopFunctor _ _).map
    (((((linearYoneda ℤ (Rep ℤ H)).obj (trivRep H)).rightOp.mapHomologicalComplex _).map
      (barMap h)).op)

lemma yonedaBarMap_homology (h : H) (k : ℕ) :
    HomologicalComplex.homologyMap (yonedaBarMap h) k = 𝟙 _ := by
  have ho := (((linearYoneda ℤ (Rep ℤ H)).obj (trivRep H)).rightOp.mapHomotopy
    (barHomotopy h)).unop
  have eq := ho.homologyMap_eq k
  simp only [CategoryTheory.Functor.map_id, op_id, HomologicalComplex.homologyMap_id] at eq
  exact eq


lemma yonedaBarMap_f (h : H) (i : ℕ) (f : Rep.free ℤ H (Fin i → H) ⟶ trivRep H) :
    (yonedaBarMap h).f i f = barF h i ≫ f := by
  rfl

lemma cochainsIso_f (i : ℕ) (f : (Fin i → H) → ℤ) :
    (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom.f i f =
      Rep.freeLift ℤ H (trivRep H) f := by
  rfl

lemma inner_cochains (h : H) :
    groupCohomology.cochainsMap (MulAut.conj h).toMonoidHom
      (trivResHom (MulAut.conj h).toMonoidHom) ≫
      (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom =
    (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom ≫ yonedaBarMap h := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom.f i
      ((groupCohomology.cochainsMap (MulAut.conj h).toMonoidHom
        (trivResHom (MulAut.conj h).toMonoidHom)).f i f) =
    (yonedaBarMap h).f i ((groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom.f i f)
  rw [cochainsIso_f, cochainsIso_f, yonedaBarMap_f]
  apply Rep.free_ext ℤ H
  intro g
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, barF_single, one_mul,
    triv_single]
  change (Representation.freeLift (Representation.trivial ℤ H ℤ) _
    (single g (.single 1 1))) =
      (Representation.freeLift (Representation.trivial ℤ H ℤ) f
        (single ((MulAut.conj h) ∘ g) (.single h⁻¹ 1)))
  simp only [Representation.freeLift_single_single, one_smul, Representation.trivial_apply]
  rfl

lemma inner (h : H) (k : ℕ) :
    trivCohomMap (MulAut.conj h).toMonoidHom k = 𝟙 _ := by
  let D := (Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H)
  let e : groupCohomology.inhomogeneousCochains (trivRep H) ≅ D :=
    groupCohomology.inhomogeneousCochainsIso (trivRep H)
  let f : groupCohomology.inhomogeneousCochains (trivRep H) ⟶
      groupCohomology.inhomogeneousCochains (trivRep H) := groupCohomology.cochainsMap (MulAut.conj h).toMonoidHom
    (trivResHom (MulAut.conj h).toMonoidHom)
  let b : D ⟶ D := yonedaBarMap h
  have : IsIso (HomologicalComplex.homologyMap e.hom k) :=
    (inferInstance : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) k).map e.hom))
  change HomologicalComplex.homologyMap f k = 𝟙 _
  apply (cancel_mono (HomologicalComplex.homologyMap e.hom k)).mp
  rw [Category.id_comp]
  calc
    HomologicalComplex.homologyMap f k ≫ HomologicalComplex.homologyMap e.hom k =
        HomologicalComplex.homologyMap (f ≫ e.hom) k :=
      (HomologicalComplex.homologyMap_comp f e.hom k).symm
    _ = HomologicalComplex.homologyMap (e.hom ≫ b) k :=
      congrArg (fun m => HomologicalComplex.homologyMap m k) (inner_cochains h)
    _ = HomologicalComplex.homologyMap e.hom k ≫ HomologicalComplex.homologyMap b k :=
      HomologicalComplex.homologyMap_comp e.hom b k
    _ = _ := by
      have he : HomologicalComplex.homologyMap b k = 𝟙 _ := yonedaBarMap_homology h k
      rw [he, Category.comp_id]

lemma cohom_id (H : Type) [Group H] (k : ℕ) :
    trivCohomMap (MonoidHom.id H) k = 𝟙 _ := by
  exact groupCohomology.map_id (B := trivRep H) k

lemma cohom_comp {G K L : Type} [Group G] [Group K] [Group L]
    (f : K →* L) (g : G →* K) (k : ℕ) :
    trivCohomMap (f.comp g) k = trivCohomMap f k ≫ trivCohomMap g k := by
  exact groupCohomology.map_comp f g (trivResHom f) (trivResHom g) k

lemma comp_apply {G K L : Type} [Group G] [Group K] [Group L]
    (f : K →* L) (g : G →* K) (k : ℕ) (a : groupCohomology (trivRep L) k) :
    trivCohomMap (f.comp g) k a = trivCohomMap g k (trivCohomMap f k a) := by
  rw [cohom_comp]
  rfl

lemma inner_apply (h : H) (k : ℕ) (a : groupCohomology (trivRep H) k) :
    trivCohomMap (MulAut.conj h).toMonoidHom k a = a := by
  rw [inner]
  rfl

abbrev Z (G : Type) [Group G] (x : G) := Subgroup.centralizer ({x} : Set G)
abbrev C (G : Type) [Group G] (k : ℕ) (x : G) :=
  groupCohomology (trivRep (Z G x)) k

lemma resInvariant (G : Type) [Group G] (k : ℕ)
    (a : groupCohomology (trivRep G) k) :
    resAll G k a ∈ InvCentralizerCohom G k := by
  intro h x
  change trivCohomMap (conjCentralizerInv G h x) k
    (trivCohomMap (Z G (h⁻¹ * x * h)).subtype k a) =
    trivCohomMap (Z G x).subtype k a
  rw [← comp_apply]
  have e : (Z G (h⁻¹ * x * h)).subtype.comp (conjCentralizerInv G h x) =
    (MulAut.conj h⁻¹).toMonoidHom.comp (Z G x).subtype := by
    ext y
    simp [conjCentralizerInv]
  rw [e, comp_apply, inner_apply]

def phi (G : Type) [Group G] (k : ℕ) :
    groupCohomology (trivRep G) k →+ InvCentralizerCohom G k :=
  (resAll G k).codRestrict _ (resInvariant G k)

def inclOne (G : Type) [Group G] : G →* Z G 1 where
  toFun x := ⟨x, by simp [Subgroup.mem_centralizer_iff]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def piOne (G : Type) [Group G] (k : ℕ) :
    InvCentralizerCohom G k →+ groupCohomology (trivRep G) k where
  toFun a := trivCohomMap (inclOne G) k (a.1 1)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma pi_phi (G : Type) [Group G] (k : ℕ) (a : groupCohomology (trivRep G) k) :
    piOne G k (phi G k a) = a := by
  change trivCohomMap (inclOne G) k (trivCohomMap (Z G 1).subtype k a) = _
  rw [← comp_apply]
  have e : (Z G 1).subtype.comp (inclOne G) = MonoidHom.id G := by ext; rfl
  rw [e, cohom_id]
  rfl

lemma phi_pi_one (G : Type) [Group G] (k : ℕ) (a : InvCentralizerCohom G k) :
    (phi G k (piOne G k a)).1 1 = a.1 1 := by
  change trivCohomMap (Z G 1).subtype k (trivCohomMap (inclOne G) k (a.1 1)) = _
  rw [← comp_apply]
  have e : (inclOne G).comp (Z G 1).subtype = MonoidHom.id (Z G 1) := by ext; rfl
  rw [e, cohom_id]
  rfl

def dropOne (G : Type) [Group G] (k : ℕ) :
    InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k where
  toFun a := ⟨fun x => a.1 x.1, fun h x => a.2 h x.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma conj_eq_one {G : Type} [Group G] (h x : G) :
    h⁻¹ * x * h = 1 ↔ x = 1 := by
  constructor
  · intro eq
    have e := congrArg (fun a => h * a * h⁻¹) eq
    simpa [mul_assoc] using e
  · rintro rfl
    simp

def extOne (G : Type) [Group G] (k : ℕ) :
    InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k := by
  classical
  refine { toFun := fun a => ⟨fun x => if hx : x = 1 then 0 else a.1 ⟨x,hx⟩, ?_⟩
           map_zero' := ?_
           map_add' := ?_ }
  · intro h x
    dsimp only
    by_cases hx : x = 1
    · rw [dif_pos hx, dif_pos ((conj_eq_one h x).2 hx), map_zero]
    · rw [dif_neg hx, dif_neg (fun eq => hx ((conj_eq_one h x).1 eq))]
      exact a.2 h ⟨x,hx⟩
  · apply Subtype.ext
    funext x
    by_cases hx : x = 1 <;> simp [hx]
  · intro a b
    apply Subtype.ext
    funext x
    by_cases hx : x = 1 <;> simp [hx]

lemma extOne_val (G : Type) [Group G] (k : ℕ) (a : InvNonTrivCentralizerCohom G k)
    (x : G) (hx : x ≠ 1) : (extOne G k a).1 x = a.1 ⟨x,hx⟩ := by
  classical
  simp [extOne, hx]

lemma extOne_one (G : Type) [Group G] (k : ℕ) (a : InvNonTrivCentralizerCohom G k) :
    (extOne G k a).1 1 = 0 := by
  classical
  simp [extOne]

def psi (G : Type) [Group G] (k : ℕ) :
    InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k :=
  (dropOne G k).comp (AddMonoidHom.id _ - (phi G k).comp (piOne G k))

lemma psi_ext (G : Type) [Group G] (k : ℕ) (a : InvNonTrivCentralizerCohom G k) :
    psi G k (extOne G k a) = a := by
  have h : piOne G k (extOne G k a) = 0 := by
    change trivCohomMap (inclOne G) k ((extOne G k a).1 1) = 0
    rw [extOne_one, map_zero]
  change dropOne G k (extOne G k a - phi G k (piOne G k (extOne G k a))) = a
  rw [h, map_zero, sub_zero]
  apply Subtype.ext
  funext x
  exact extOne_val G k a x.1 x.2

lemma psi_ker (G : Type) [Group G] (k : ℕ) :
    (psi G k).ker = (phi G k).range := by
  ext a
  constructor
  · intro ha
    have ha' : psi G k a = 0 := ha
    refine ⟨piOne G k a, ?_⟩
    apply Subtype.ext
    funext x
    by_cases hx : x = 1
    · subst x
      exact phi_pi_one G k a
    · have e := congrFun (congrArg Subtype.val ha') ⟨x,hx⟩
      change a.1 x - (phi G k (piOne G k a)).1 x = 0 at e
      exact (sub_eq_zero.mp e).symm
  · rintro ⟨b, rfl⟩
    change dropOne G k (phi G k b - phi G k (piOne G k (phi G k b))) = 0
    rw [pi_phi, sub_self, map_zero]


def ccHom {G : Type} [Group G] (h x y : G) (e : h⁻¹ * x * h = y) : Z G x →* Z G y :=
  e ▸ conjCentralizerInv G h x

lemma ccHom_val {G : Type} [Group G] (h x y : G) (e : h⁻¹ * x * h = y) (a : Z G x) :
    (ccHom h x y e a).1 = h⁻¹ * a.1 * h := by
  subst y
  rfl

lemma ccHom_comp {G : Type} [Group G] {h l x y z : G}
    (e : h⁻¹ * x * h = y) (d : l⁻¹ * y * l = z) :
    (ccHom l y z d).comp (ccHom h x y e) =
      ccHom (h*l) x z (by
        calc (h*l)⁻¹*x*(h*l) = l⁻¹*(h⁻¹*x*h)*l := by group
          _ = z := by rw [e,d]) := by
  ext a
  simp only [MonoidHom.comp_apply, ccHom_val, mul_inv_rev]
  group

lemma ccHom_self {G : Type} [Group G] {h x : G} (e : h⁻¹ * x * h = x) (k : ℕ)
    (a : C G k x) : trivCohomMap (ccHom h x x e) k a = a := by
  have comm : x * h⁻¹ = h⁻¹ * x := by
    calc x * h⁻¹ = (h⁻¹ * x * h) * h⁻¹ := by rw [e]
      _ = h⁻¹ * x := by group
  let h' : Z G x := ⟨h⁻¹, Subgroup.mem_centralizer_iff.mpr (by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact comm)⟩
  have eq : ccHom h x x e = (MulAut.conj h').toMonoidHom := by
    ext b
    simp [ccHom_val, MulAut.conj_apply, h']
  rw [eq, inner_apply]

lemma ccHom_indep {G : Type} [Group G] {h l x y : G}
    (e : h⁻¹ * x * h = y) (d : l⁻¹ * x * l = y) (k : ℕ) (a : C G k y) :
    trivCohomMap (ccHom h x y e) k a = trivCohomMap (ccHom l x y d) k a := by
  have self : (h*l⁻¹)⁻¹ * x * (h*l⁻¹) = x := by
    calc (h*l⁻¹)⁻¹ * x * (h*l⁻¹) = l * (h⁻¹*x*h) * l⁻¹ := by group
      _ = l * y * l⁻¹ := by rw [e]
      _ = x := by rw [← d]; group
  have eq : (ccHom l x y d).comp (ccHom (h*l⁻¹) x x self) =
    ccHom h x y e := by
    ext b
    simp only [MonoidHom.comp_apply, ccHom_val, mul_inv_rev, inv_inv]
    group
  rw [← eq, comp_apply, ccHom_self]

lemma conjClass_eq {G : Type} [Group G] {h x y : G} (e : h⁻¹ * x * h = y) :
    ConjClasses.mk x = ConjClasses.mk y :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by simpa using e⟩)

lemma conjClass_exists {G : Type} [Group G] {x y : G}
    (e : ConjClasses.mk x = ConjClasses.mk y) : ∃ h : G, h⁻¹*x*h = y := by
  obtain ⟨h,hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
  exact ⟨h⁻¹, by simpa using hh⟩

def fill {G : Type} [Group G] (k : ℕ) (rep : ConjClasses G → G)
    (hr : ∀ c, ConjClasses.mk (rep c) = c)
    (b : ∀ c, C G k (rep c)) (x : G) : C G k x :=
  let ex := conjClass_exists ((hr (ConjClasses.mk x)).symm)
  trivCohomMap (ccHom (Classical.choose ex) x (rep (ConjClasses.mk x))
    (Classical.choose_spec ex)) k (b (ConjClasses.mk x))

lemma fill_eq {G : Type} [Group G] (k : ℕ) (rep : ConjClasses G → G)
    (hr : ∀ c, ConjClasses.mk (rep c) = c)
    (b : ∀ c, C G k (rep c)) (x : G) (c : ConjClasses G)
    (hc : ConjClasses.mk x = c) (h : G) (e : h⁻¹*x*h = rep c) :
    fill k rep hr b x = trivCohomMap (ccHom h x (rep c) e) k (b c) := by
  subst c
  unfold fill
  apply ccHom_indep

lemma fill_inv {G : Type} [Group G] (k : ℕ) (rep : ConjClasses G → G)
    (hr : ∀ c, ConjClasses.mk (rep c) = c)
    (b : ∀ c, C G k (rep c)) :
    fill k rep hr b ∈ InvCentralizerCohom G k := by
  intro h x
  let y := h⁻¹ * x * h
  let c := ConjClasses.mk x
  have hc : ConjClasses.mk y = c := (conjClass_eq (h := h) (x := x) rfl).symm
  obtain ⟨l,hl⟩ := conjClass_exists ((hc.trans (hr c).symm))
  have e : (h*l)⁻¹ * x * (h*l) = rep c := by
    calc (h*l)⁻¹ * x * (h*l) = l⁻¹ * y * l := by dsimp [y]; group
      _ = _ := hl
  change trivCohomMap (ccHom h x y rfl) k (fill k rep hr b y) = fill k rep hr b x
  rw [fill_eq k rep hr b y c hc l hl, fill_eq k rep hr b x c rfl (h*l) e, ← comp_apply]
  exact congrArg (fun f : Z G x →* Z G (rep c) => trivCohomMap f k (b c))
    (ccHom_comp rfl hl)

lemma eval_bijective {G : Type} [Group G] (k : ℕ) (rep : ConjClasses G → G)
    (hr : ∀ c, ConjClasses.mk (rep c) = c) :
    Function.Bijective (fun (a : InvCentralizerCohom G k) (c : ConjClasses G) => a.1 (rep c)) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext x
    obtain ⟨h,hh⟩ := conjClass_exists ((hr (ConjClasses.mk x)).symm)
    have ha := a.2 h x
    have hb := b.2 h x
    change trivCohomMap (conjCentralizerInv G h x) k (a.1 (h⁻¹*x*h)) = a.1 x at ha
    change trivCohomMap (conjCentralizerInv G h x) k (b.1 (h⁻¹*x*h)) = b.1 x at hb
    rw [← ha, ← hb]
    have he : a.1 (h⁻¹*x*h) = b.1 (h⁻¹*x*h) := by
      rw [hh]
      exact congrFun hab (ConjClasses.mk x)
    rw [he]
  · intro b
    refine ⟨⟨fill k rep hr b, fill_inv k rep hr b⟩, ?_⟩
    funext c
    change fill k rep hr b (rep c) = b c
    rw [fill_eq k rep hr b (rep c) c (hr c) 1 (by simp), ccHom_self]

lemma eval_nontriv_bijective {G : Type} [Group G] (k : ℕ) (rep : ConjClasses G → G)
    (hr : ∀ c, ConjClasses.mk (rep c) = c) (h1 : rep (ConjClasses.mk 1) = 1) :
    Function.Bijective (fun (a : InvNonTrivCentralizerCohom G k)
      (c : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) =>
      a.1 ⟨rep c.1, fun e => c.2 (by
        have eq := congrArg ConjClasses.mk e
        rwa [hr c.1] at eq)⟩) := by
  classical
  constructor
  · intro a b hab
    have eq : extOne G k a = extOne G k b := by
      apply (eval_bijective k rep hr).1
      funext c
      change (extOne G k a).1 (rep c) = (extOne G k b).1 (rep c)
      by_cases hc : c = ConjClasses.mk 1
      · subst c
        have aux (x : G) (hx : x = 1) :
            (extOne G k a).1 x = (extOne G k b).1 x := by
          subst x
          rw [extOne_one, extOne_one]
        exact aux _ h1
      · have h : rep c ≠ 1 := fun e => hc (by
          have eq := congrArg ConjClasses.mk e
          rwa [hr c] at eq)
        rw [extOne_val G k a _ h, extOne_val G k b _ h]
        exact congrFun hab ⟨c,hc⟩
    have e := congrArg (dropOne G k) eq
    apply Subtype.ext
    funext x
    have ex := congrFun (congrArg Subtype.val e) x
    change (extOne G k a).1 x.1 = (extOne G k b).1 x.1 at ex
    rwa [extOne_val G k a _ x.2, extOne_val G k b _ x.2] at ex
  · intro b
    let B : ∀ c, C G k (rep c) := fun c => if hc : c = ConjClasses.mk 1 then 0 else b ⟨c,hc⟩
    obtain ⟨a,ha⟩ := (eval_bijective k rep hr).2 B
    refine ⟨dropOne G k a, ?_⟩
    funext c
    change a.1 (rep c.1) = b c
    have e := congrFun ha c.1
    exact e.trans (dif_neg c.2)

end
end OMA.Aux_mo_159358

open OMA.Aux_mo_159358 in
theorem OMA.solution : type_of% @OMA.S_mo_159358.main := by
  refine ⟨fun H _ h k => inner h k, ?_, ?_⟩
  · intro G instG instF k
    refine ⟨resInvariant G k, phi G k, piOne G k, psi G k, extOne G k,
      fun _ => rfl, ?_, ?_, ?_, ?_, psi_ker G k⟩
    · apply AddMonoidHom.ext
      intro a
      exact pi_phi G k a
    · rw [AddMonoidHom.ker_eq_bot_iff]
      exact Function.LeftInverse.injective (pi_phi G k)
    · apply AddMonoidHom.ext
      intro a
      exact psi_ext G k a
    · exact Function.RightInverse.surjective (psi_ext G k)
  · intro G instG instF k rep hr h1
    exact ⟨OMA.Aux_mo_159358.eval_bijective k rep hr,
      OMA.Aux_mo_159358.eval_nontriv_bijective k rep hr h1⟩
