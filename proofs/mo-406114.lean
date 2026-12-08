import OMAStatements.S_mo_406114

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_406114

namespace Cex

abbrev L := Localization.Away (2 : ℤ)
abbrev M := Localization.Away (3 : ℤ)
abbrev A := L × Polynomial M

noncomputable def smap {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom g : CommRingCat.of R ⟶ CommRingCat.of S)

lemma smap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) : smap (g.comp f) = smap g ≫ smap f :=
  Spec.map_comp (CommRingCat.ofHom f : CommRingCat.of R ⟶ CommRingCat.of S)
    (CommRingCat.ofHom g : CommRingCat.of S ⟶ CommRingCat.of T)

lemma smap_inj {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : smap f = smap g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

noncomputable def reify {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) : R →+* S :=
  (Spec.preimage f).hom

lemma smap_reify {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) : smap (reify f) = f :=
  Spec.map_preimage f

instance (R : CommRingCat) : Subsingleton (Spec R ⟶ Spec (CommRingCat.of ℤ)) where
  allEq a b := by
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _

noncomputable def xHom : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℤ) :=
  smap (Int.castRingHom A)

noncomputable def X : Over (Spec (CommRingCat.of ℤ)) := Over.mk xHom

instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma unit_cast {p : ℕ} [hp : Fact (Nat.Prime p)] {n : ℕ} (h : ¬ p ∣ n) :
    IsUnit (n : PadicInt p) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h))

noncomputable def loc {n : ℤ} {R : Type} [CommRing R] (h : IsUnit (n : R)) :
    Localization.Away n →+* R :=
  Localization.awayLift (Int.castRingHom R) n h

noncomputable def localPt (p : Nat.Primes) : A →+* PadicInt p.val := by
  by_cases h : p.val = 2
  · have hu : IsUnit (3 : PadicInt p.val) := unit_cast (n := 3) (by rw [h]; decide)
    exact (Polynomial.eval₂RingHom (loc (n := 3) hu) 0).comp (RingHom.snd _ _)
  · have hu : IsUnit (2 : PadicInt p.val) := unit_cast (n := 2)
      (fun d => h ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left p.property.ne_one))
    exact (loc (n := 2) hu).comp (RingHom.fst _ _)

noncomputable def adelicPt : A →+* (profiniteIntegers : Type) :=
  RingHom.pi localPt

lemma xPoint : Nonempty (Over.mk profiniteToInt ⟶ X) := by
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom adelicPt : CommRingCat.of A ⟶ profiniteIntegers)) ?_⟩
  exact Subsingleton.elim (α := Spec profiniteIntegers ⟶ Spec (CommRingCat.of ℤ)) _ _

lemma xQC : QuasiCompact X.hom := by
  change QuasiCompact xHom
  unfold xHom smap
  infer_instance

lemma xLFT : LocallyOfFiniteType X.hom := by
  change LocallyOfFiniteType xHom
  unfold xHom smap
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (A := ℤ) (B := A) (Int.castRingHom A)
  rw [show Int.castRingHom A = algebraMap ℤ A from Subsingleton.elim _ _]
  have hM : Algebra.FiniteType ℤ (Polynomial M) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ M)
      (inferInstance : Algebra.FiniteType M (Polynomial M))
  exact RingHom.finiteType_algebraMap.mpr inferInstance

lemma not_unit_cast (p : ℕ) [Fact (Nat.Prime p)] : ¬ IsUnit (p : PadicInt p) := by
  intro h
  have hu := h.map (PadicInt.toZMod : PadicInt p →+* ZMod p)
  rw [map_natCast, ZMod.natCast_self] at hu
  exact not_isUnit_zero hu

lemma idem_zero {R : Type} [CommRing R] [IsDomain R] {x : R} (h : x * x = x)
    (h' : x ≠ 1) : x = 0 := by
  rcases mul_eq_zero.mp (show x * (x - 1) = 0 by rw [mul_sub, mul_one, h, sub_self]) with h0 | h1
  · exact h0
  · exact (h' (sub_eq_zero.mp h1)).elim

lemma at_two (f : A →+* PadicInt 2) : f (0, 1) = 1 := by
  have h : IsUnit ((2 : L), (1 : Polynomial M)) := by
    apply Prod.isUnit_iff.mpr
    exact ⟨by simpa using (IsLocalization.Away.algebraMap_isUnit (S := L) (2 : ℤ)), isUnit_one⟩
  by_contra hn
  have h11 : f (0,1) * f (0,1) = f (0,1) := by rw [← map_mul]; congr 1; ext <;> simp
  have h0 := idem_zero h11 hn
  have h1 : f ((2 : L), 1) = 2 := by
    have hh := f.map_add ((2 : L), 1) (0,1)
    have hs : ((2 : L), (1 : Polynomial M)) + (0,1) = (2 : A) := by ext <;> norm_num
    rw [hs, map_ofNat, h0, add_zero] at hh
    exact hh.symm
  have hh := h.map f
  rw [h1] at hh
  exact not_unit_cast 2 hh

lemma at_three (f : A →+* PadicInt 3) : f (1, 0) = 1 := by
  have h : IsUnit ((1 : L), (3 : Polynomial M)) := by
    apply Prod.isUnit_iff.mpr
    refine ⟨isUnit_one, ?_⟩
    have h3 : IsUnit (3 : M) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := M) (3 : ℤ))
    simpa only [map_ofNat] using h3.map (Polynomial.C : M →+* Polynomial M)
  by_contra hn
  have h11 : f (1,0) * f (1,0) = f (1,0) := by rw [← map_mul]; congr 1; ext <;> simp
  have h0 := idem_zero h11 hn
  have h1 : f (1, (3 : Polynomial M)) = 3 := by
    have hh := f.map_add (1, (3 : Polynomial M)) (2 * (1,0))
    have hs : (1, (3 : Polynomial M)) + (2 : A) * (1,0) = (3 : A) := by ext <;> norm_num
    rw [hs, map_mul, map_ofNat, map_ofNat, h0, mul_zero, add_zero] at hh
    exact hh.symm
  have hh := h.map f
  rw [h1] at hh
  exact not_unit_cast 3 hh

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

noncomputable def fromLeft (f : R × S →+* T) (h : f (1,0) = 1) : R →+* T where
  toFun x := f (x,0)
  map_one' := h
  map_zero' := f.map_zero
  map_add' x y := by simpa [Prod.mk_add_mk] using f.map_add (x,0) (y,0)
  map_mul' x y := by simpa [Prod.mk_mul_mk] using f.map_mul (x,0) (y,0)

lemma fromLeft_comp (f : R × S →+* T) (h : f (1,0) = 1) :
    (fromLeft f h).comp (RingHom.fst R S) = f := by
  apply RingHom.ext
  rintro ⟨x,y⟩
  change f (x,0) = f (x,y)
  simpa [Prod.mk_mul_mk, h] using f.map_mul (1,0) (x,y)

noncomputable def fromRight (f : R × S →+* T) (h : f (0,1) = 1) : S →+* T where
  toFun x := f (0,x)
  map_one' := h
  map_zero' := f.map_zero
  map_add' x y := by simpa [Prod.mk_add_mk] using f.map_add (0,x) (0,y)
  map_mul' x y := by simpa [Prod.mk_mul_mk] using f.map_mul (0,x) (0,y)

lemma fromRight_comp (f : R × S →+* T) (h : f (0,1) = 1) :
    (fromRight f h).comp (RingHom.snd R S) = f := by
  apply RingHom.ext
  rintro ⟨x,y⟩
  change f (0,y) = f (x,y)
  simpa [Prod.mk_mul_mk, h] using f.map_mul (0,1) (x,y)
end

abbrev K := TensorProduct ℚ (Padic 2) (Padic 3)

instance : Nontrivial K :=
  Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left ℚ _ _
    (RingHom.injective (algebraMap ℚ (Padic 3)))

noncomputable def i2 : PadicInt 2 →+* K :=
  (Algebra.TensorProduct.includeLeft : Padic 2 →ₐ[ℚ] K).toRingHom.comp PadicInt.Coe.ringHom

noncomputable def i3 : PadicInt 3 →+* K :=
  (Algebra.TensorProduct.includeRight : Padic 3 →ₐ[ℚ] K).toRingHom.comp PadicInt.Coe.ringHom

abbrev D := TrivSqZeroExt K K

noncomputable def incl : K →+* D := TrivSqZeroExt.inlHom K K
noncomputable def red : D →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom

@[simp] lemma red_incl : red.comp incl = RingHom.id K := RingHom.ext (fun _ => rfl)

lemma idem_one {x : D} (hx : x * x = x) (h : red x = 1) : x = 1 := by
  apply TrivSqZeroExt.ext
  · exact h
  · have ha := congrArg TrivSqZeroExt.snd hx
    change x.fst = 1 at h
    simp [TrivSqZeroExt.snd_mul, h] at ha ⊢
    exact ha

lemma unique_left (f : A →+* K) (hf : f (1,0) = 1) (u v : A →+* D)
    (hu : red.comp u = f) (hv : red.comp v = f) : u = v := by
  have h (w : A →+* D) (hw : red.comp w = f) : w (1,0) = 1 := by
    apply idem_one
    · rw [← map_mul]; congr 1; ext <;> simp
    · exact (RingHom.congr_fun hw (1,0)).trans hf
  let lu := fromLeft (R := L) (S := Polynomial M) (T := D) u (h u hu)
  let lv := fromLeft (R := L) (S := Polynomial M) (T := D) v (h v hv)
  have eq : lu = lv :=
    IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) (Subsingleton.elim _ _)
  calc
    u = lu.comp (RingHom.fst L (Polynomial M)) := (fromLeft_comp (R := L) (S := Polynomial M) u (h u hu)).symm
    _ = lv.comp (RingHom.fst L (Polynomial M)) := congrArg (fun t => t.comp (RingHom.fst L (Polynomial M))) eq
    _ = v := fromLeft_comp (R := L) (S := Polynomial M) v (h v hv)

lemma many_right (f : A →+* K) (hf : f (0,1) = 1) :
    ∃ g : A →+* D, red.comp g = f ∧ g ≠ incl.comp f := by
  let r := fromRight (R := L) (S := Polynomial M) (T := K) f hf
  let c := incl.comp (r.comp Polynomial.C)
  let z := incl (r Polynomial.X) + TrivSqZeroExt.inr (1 : K)
  let g := Polynomial.eval₂RingHom c z
  refine ⟨g.comp (RingHom.snd L (Polynomial M)), ?_, ?_⟩
  · have eq : red.comp g = r := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [g, c, red, incl]
      · simp [g, z, red, incl]
    rw [← RingHom.comp_assoc, eq]
    exact fromRight_comp (R := L) (S := Polynomial M) f hf
  · intro he
    have hh := RingHom.congr_fun he ((0 : L), Polynomial.X)
    have hhh := congrArg TrivSqZeroExt.snd hh
    change (g Polynomial.X).snd = (incl (f (0, Polynomial.X))).snd at hhh
    simp [g, z, incl] at hhh

section
variable {B Z : Scheme} {f : B ⟶ Z} {X₁ Y₁ : Over Z}

noncomputable def act (e : (Over.pullback f).obj X₁ ⟶ (Over.pullback f).obj Y₁)
    {W : Scheme} (b : W ⟶ B) (x : W ⟶ X₁.left) (hx : x ≫ X₁.hom = b ≫ f) : W ⟶ Y₁.left :=
  pullback.lift x b hx ≫ e.left ≫ pullback.fst Y₁.hom f

lemma act_fac (e : (Over.pullback f).obj X₁ ⟶ (Over.pullback f).obj Y₁)
    {W : Scheme} (b : W ⟶ B) (x : W ⟶ X₁.left) (hx : x ≫ X₁.hom = b ≫ f) :
    act e b x hx ≫ Y₁.hom = b ≫ f := by
  have he : e.left ≫ pullback.snd Y₁.hom f = pullback.snd X₁.hom f := Over.w e
  simp only [act, Category.assoc, pullback.condition, reassoc_of% he, pullback.lift_snd_assoc]

lemma act_natural (e : (Over.pullback f).obj X₁ ⟶ (Over.pullback f).obj Y₁)
    {W V : Scheme} (t : V ⟶ W) (b : W ⟶ B) (x : W ⟶ X₁.left)
    (hx : x ≫ X₁.hom = b ≫ f) :
    act e (t ≫ b) (t ≫ x) (by simp only [Category.assoc, hx]) = t ≫ act e b x hx := by
  have hm : pullback.lift (t ≫ x) (t ≫ b) (by simp only [Category.assoc, hx]) =
      t ≫ pullback.lift x b hx := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  simp only [act, hm, Category.assoc]

lemma act_inv (e : (Over.pullback f).obj X₁ ≅ (Over.pullback f).obj Y₁)
    {W : Scheme} (b : W ⟶ B) (x : W ⟶ X₁.left) (hx : x ≫ X₁.hom = b ≫ f) :
    act e.inv b (act e.hom b x hx) (act_fac e.hom b x hx) = x := by
  have he : e.hom.left ≫ pullback.snd Y₁.hom f = pullback.snd X₁.hom f := Over.w e.hom
  have hm : pullback.lift (act e.hom b x hx) b (act_fac e.hom b x hx) =
      pullback.lift x b hx ≫ e.hom.left := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      rfl
    · rw [pullback.lift_snd, Category.assoc, he, pullback.lift_snd]
  have hi := congrArg (fun a => (Over.forget B).map a) e.hom_inv_id
  change e.hom.left ≫ e.inv.left = 𝟙 _ at hi
  change pullback.lift (act e.hom b x hx) b (act_fac e.hom b x hx) ≫
    e.inv.left ≫ pullback.fst X₁.hom f = x
  rw [hm]
  simp only [Category.assoc, reassoc_of% hi, pullback.lift_fst]

noncomputable def move (e : (Over.pullback f).obj X₁ ≅ (Over.pullback f).obj Y₁)
    {W : Scheme} [Subsingleton (W ⟶ Z)] (b : W ⟶ B) : (W ⟶ X₁.left) ≃ (W ⟶ Y₁.left) where
  toFun x := act e.hom b x (Subsingleton.elim _ _)
  invFun y := act e.inv b y (Subsingleton.elim _ _)
  left_inv x := act_inv e b x _
  right_inv y := act_inv e.symm b y _

lemma move_natural (e : (Over.pullback f).obj X₁ ≅ (Over.pullback f).obj Y₁)
    {W V : Scheme} [Subsingleton (W ⟶ Z)] [Subsingleton (V ⟶ Z)]
    (t : V ⟶ W) (b : W ⟶ B) (x : W ⟶ X₁.left) :
    move e (t ≫ b) (t ≫ x) = t ≫ move e b x := act_natural e.hom t b x _

def UniqueLift {V W T : Scheme} (j : V ⟶ W) (x : V ⟶ T) : Prop :=
  ∀ u v : W ⟶ T, j ≫ u = x → j ≫ v = x → u = v

lemma unique_move (e : (Over.pullback f).obj X₁ ≅ (Over.pullback f).obj Y₁)
    {W V : Scheme} [Subsingleton (W ⟶ Z)] [Subsingleton (V ⟶ Z)]
    (j : V ⟶ W) (b : W ⟶ B) (x : V ⟶ X₁.left) :
    UniqueLift j x ↔ UniqueLift j (move e (j ≫ b) x) := by
  constructor
  · intro h u v hu hv
    obtain ⟨u, rfl⟩ := (move e b).surjective u
    obtain ⟨v, rfl⟩ := (move e b).surjective v
    rw [← move_natural] at hu hv
    rw [h u v ((move e (j ≫ b)).injective hu) ((move e (j ≫ b)).injective hv)]
  · intro h u v hu hv
    apply (move e b).injective
    apply h <;> rw [← move_natural]
    · rw [hu]
    · rw [hv]

end

lemma scheme_unique (r : A →+* K) : UniqueLift (smap red) (smap (R := A) r) ↔
    ∀ u v : A →+* D, red.comp u = r → red.comp v = r → u = v := by
  constructor
  · intro h u v hu hv
    apply smap_inj (R := A) (S := D)
    apply h <;> rw [← smap_comp]
    · rw [hu]
    · rw [hv]
  · intro h u v hu hv
    have he : reify u = reify v := by
      apply h <;> apply smap_inj (R := A) (S := K) <;> rw [smap_comp, smap_reify]
      · exact hu
      · exact hv
    rw [← smap_reify u, ← smap_reify v, he]

lemma dual_section (W : Scheme) (b : Spec (CommRingCat.of K) ⟶ W) :
    smap red ≫ smap incl ≫ b = b := by
  rw [← Category.assoc, ← smap_comp, red_incl]
  change Spec.map (𝟙 (CommRingCat.of K)) ≫ b = b
  simp

lemma unique_local {Y : Over (Spec (CommRingCat.of ℤ))}
    (e : (Over.pullback profiniteToInt).obj X ≅ (Over.pullback profiniteToInt).obj Y)
    {R : Type} [CommRing R] (i : R →+* K)
    (j : Spec (CommRingCat.of R) ⟶ Spec profiniteIntegers)
    (y : Spec (CommRingCat.of K) ⟶ Y.left) (yl : Spec (CommRingCat.of R) ⟶ Y.left)
    (hy : y = smap i ≫ yl) :
    UniqueLift (smap red) (smap i ≫ move e.symm j yl) ↔ UniqueLift (smap red) y := by
  have h := unique_move e.symm (smap red) (smap incl ≫ smap i ≫ j) y
  have hw : move e.symm (smap red ≫ smap incl ≫ smap i ≫ j) y = smap i ≫ move e.symm j yl := by
    rw [dual_section, hy, move_natural]
  rw [hw] at h
  exact h.symm

noncomputable def proj (p : Nat.Primes) : (profiniteIntegers : Type) →+* PadicInt p.val where
  toFun x := x p
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def j2 : Spec (CommRingCat.of (PadicInt 2)) ⟶ Spec profiniteIntegers :=
  Spec.map (CommRingCat.ofHom (proj ⟨2, Nat.prime_two⟩) : profiniteIntegers ⟶ CommRingCat.of (PadicInt 2))

noncomputable def j3 : Spec (CommRingCat.of (PadicInt 3)) ⟶ Spec profiniteIntegers :=
  Spec.map (CommRingCat.ofHom (proj ⟨3, Nat.prime_three⟩) : profiniteIntegers ⟶ CommRingCat.of (PadicInt 3))

lemma impossible {Y : Over (Spec (CommRingCat.of ℤ))}
    (e : (Over.pullback profiniteToInt).obj X ≅ (Over.pullback profiniteToInt).obj Y)
    (s : Spec (CommRingCat.of ℤ) ⟶ Y.left) : False := by
  let y := smap (Int.castRingHom K) ≫ s
  let y2 := j2 ≫ profiniteToInt ≫ s
  let y3 := j3 ≫ profiniteToInt ≫ s
  have hy2 : y = smap i2 ≫ y2 := by
    change smap (Int.castRingHom K) ≫ s = smap i2 ≫ j2 ≫ profiniteToInt ≫ s
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply Subsingleton.elim
  have hy3 : y = smap i3 ≫ y3 := by
    change smap (Int.castRingHom K) ≫ s = smap i3 ≫ j3 ≫ profiniteToInt ≫ s
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply Subsingleton.elim
  have k2 := unique_local e i2 j2 y y2 hy2
  have k3 := unique_local e i3 j3 y y3 hy3
  let r2 : A →+* PadicInt 2 := reify (move e.symm j2 y2)
  let r3 : A →+* PadicInt 3 := reify (move e.symm j3 y3)
  have hr2 : smap r2 = move e.symm j2 y2 := smap_reify _
  have hr3 : smap r3 = move e.symm j3 y3 := smap_reify _
  rw [← hr2] at k2
  rw [← hr3] at k3
  change UniqueLift (smap red) (smap i2 ≫ smap (R := A) r2) ↔ _ at k2
  change UniqueLift (smap red) (smap i3 ≫ smap (R := A) r3) ↔ _ at k3
  rw [← smap_comp (R := A) i2 r2, scheme_unique] at k2
  rw [← smap_comp (R := A) i3 r3, scheme_unique] at k3
  have h2 : (i2.comp r2) (0,1) = 1 := by rw [RingHom.comp_apply, at_two r2, map_one]
  have h3 : (i3.comp r3) (1,0) = 1 := by rw [RingHom.comp_apply, at_three r3, map_one]
  obtain ⟨g, hg, hne⟩ := many_right (i2.comp r2) h2
  have hY := k3.mp (unique_left (i3.comp r3) h3)
  have heq := k2.mpr hY g (incl.comp (i2.comp r2)) hg
    (by rw [← RingHom.comp_assoc, red_incl, RingHom.id_comp])
  exact hne heq

end Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406114.main) := by
  intro h
  obtain ⟨Y, _, _, ⟨e⟩, ⟨s⟩⟩ := h Cex.X Cex.xQC Cex.xLFT Cex.xPoint
  exact Cex.impossible e s.left