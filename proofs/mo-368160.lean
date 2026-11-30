import OMAStatements.S_mo_368160

-- Problem: Units in group rings
-- Upstream: formal-conjectures statements/mo-368160.lean:0 (declaration OMA.S_mo_368160.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_368160

namespace Mo368160Disproof

/-! ### Part 1: `HasRetraction` for `normalizedUnits F H` -/

private lemma hasRetraction_normalizedUnits (F : Type) [Field F] (H : Type) [Group H] :
    HasRetraction F (normalizedUnits F H) := by
  let G := normalizedUnits F H
  let ι : G →* MonoidAlgebra F H :=
    (Units.coeHom (MonoidAlgebra F H)).comp (normalizedUnits F H).subtype
  let φ : MonoidAlgebra F G →ₐ[F] MonoidAlgebra F H :=
    MonoidAlgebra.lift F (MonoidAlgebra F H) G ι
  have haug : (augmentation F H).comp φ = augmentation F G := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      change augmentation F H (φ (MonoidAlgebra.of F G g)) =
        augmentation F G (MonoidAlgebra.of F G g)
      rw [MonoidAlgebra.lift_of]
      have hg : augmentation F H (g.1 : MonoidAlgebra F H) = 1 :=
        congrArg Units.val g.2
      have h1 : augmentation F G (MonoidAlgebra.of F G g) = 1 :=
        MonoidAlgebra.lift_of (1 : G →* F) g
      exact hg.trans h1.symm
    · ext
  let f : normalizedUnits F G →* G :=
    ((Units.map φ.toMonoidHom).comp (normalizedUnits F G).subtype).codRestrict
      (normalizedUnits F H) fun u => by
        show Units.map (augmentation F H).toMonoidHom (Units.map φ.toMonoidHom u.1) = 1
        rw [← MonoidHom.comp_apply, ← Units.map_comp]
        have hcomp : (augmentation F H).toMonoidHom.comp φ.toMonoidHom =
            (augmentation F G).toMonoidHom :=
          MonoidHom.ext fun x => congrArg (fun ψ : MonoidAlgebra F G →ₐ[F] F => ψ x) haug
        rw [hcomp]
        exact u.2
  refine ⟨f, fun g => ?_⟩
  apply Subtype.ext
  apply Units.ext
  change φ (MonoidAlgebra.of F G g) = (g.1 : MonoidAlgebra F H)
  exact MonoidAlgebra.lift_of ι g

/-! ### Part 2: Injectivity of `basisUnits` and finiteness of `normalizedUnits` -/

private lemma basisUnits_injective (F : Type) [Field F] (H : Type) [Group H] :
    Function.Injective (basisUnits F H) := by
  intro g₁ g₂ h
  have h1 : MonoidAlgebra.of F H g₁ = MonoidAlgebra.of F H g₂ := by
    exact congrArg (fun u : normalizedUnits F H => (u.1 : MonoidAlgebra F H)) h
  have h2 := congrArg (fun x : MonoidAlgebra F H => x.coeff g₁) h1
  classical
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_true] at h2
  by_contra hne
  have hne' : g₂ ≠ g₁ := fun heq => hne heq.symm
  rw [if_neg hne'] at h2
  exact one_ne_zero h2

private lemma finite_monoidAlgebra_zmod2 (H : Type) [Finite H] :
    Finite (MonoidAlgebra (ZMod 2) H) := by
  have : Finite (H →₀ ZMod 2) := Finite.of_equiv (H → ZMod 2) Finsupp.equivFunOnFinite.symm
  exact Finite.of_equiv (H →₀ ZMod 2) MonoidAlgebra.coeffEquiv.symm

private lemma finite_normalizedUnits_zmod2 (H : Type) [Group H] [Finite H] :
    Finite (normalizedUnits (ZMod 2) H) := by
  have : Finite (MonoidAlgebra (ZMod 2) H) := finite_monoidAlgebra_zmod2 H
  have : Finite (MonoidAlgebra (ZMod 2) H)ˣ :=
    Finite.of_injective Units.val (fun _ _ => Units.ext)
  infer_instance

/-! ### Part 3: `IsPGroup 2 (normalizedUnits (ZMod 2) (DihedralGroup 8))` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert a b h
  decide

private lemma monoidAlgebra_add_self {H : Type} [Group H] (x : MonoidAlgebra (ZMod 2) H) :
    x + x = 0 := by
  rw [← MonoidAlgebra.coeff_inj]
  ext g
  simp [zmod2_add_self]

private lemma sum_eq_zero_of_involution {H : Type} [Group H] [Fintype H]
    (z : H) (hz2 : z * z = 1) (hz1 : z ≠ 1)
    (f : H → ZMod 2) (hf : ∀ a, f (a * z) = f a) :
    ∑ a : H, f a = 0 := by
  classical
  let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let S : Finset H := Finset.univ.filter fun a => e a < e (a * z)
  let T : Finset H := S.image (· * z)
  have hne : ∀ a : H, a * z ≠ a := by
    intro a h
    have : a * z = a * 1 := by simpa using h
    exact hz1 (mul_left_cancel this)
  have hinj : Function.Injective (fun a : H => a * z) := fun a b h => mul_right_cancel h
  have hinv : ∀ a : H, a * z * z = a := fun a => by rw [mul_assoc, hz2, mul_one]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a haS haT
    rcases Finset.mem_image.mp haT with ⟨b, hbS, rfl⟩
    have h1 : e b < e (b * z) := (Finset.mem_filter.mp hbS).2
    have h2 : e (b * z) < e (b * z * z) := (Finset.mem_filter.mp haS).2
    rw [hinv] at h2
    exact lt_asymm h1 h2
  have hunion : S ∪ T = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases lt_trichotomy (e a) (e (a * z)) with hlt | heq | hgt
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
    · exact False.elim (hne a (e.injective heq).symm)
    · right
      refine Finset.mem_image.mpr ⟨a * z, ?_, hinv a⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hinv a] using hgt
  calc
    ∑ a : H, f a = ∑ a ∈ S ∪ T, f a := by rw [hunion]
    _ = ∑ a ∈ S, f a + ∑ a ∈ T, f a := Finset.sum_union hdisj
    _ = ∑ a ∈ S, f a + ∑ a ∈ S, f (a * z) := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    _ = ∑ a ∈ S, (f a + f (a * z)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ a ∈ S, (f a + f a) := by simp_rw [hf]
    _ = ∑ _a ∈ S, (0 : ZMod 2) := by simp_rw [zmod2_add_self]
    _ = 0 := by simp

private lemma coeff_mapDomainRingHom_eq_sum {H Q : Type} [Group H] [Group Q] [Fintype H]
    [DecidableEq Q] (φ : H →* Q) (x : MonoidAlgebra (ZMod 2) H) (q : Q) :
    (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ x).coeff q =
      ∑ h : H, if φ h = q then x.coeff h else 0 := by
  change (Finsupp.mapDomain φ x.coeff) q = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finsupp.single_apply]
  · intro h
    simp

private lemma sq_eq_zero_of_mapDomain_eq_zero {H Q : Type} [Group H] [Group Q] [Fintype H]
    [DecidableEq H] [DecidableEq Q]
    (φ : H →* Q) (z : H)
    (hz2 : z * z = 1) (hz1 : z ≠ 1) (hz_comm : ∀ h : H, h * z = z * h)
    (hker : ∀ h₁ h₂ : H, φ h₁ = φ h₂ ↔ h₁ = h₂ ∨ h₁ = h₂ * z)
    (x : MonoidAlgebra (ZMod 2) H)
    (hx : MonoidAlgebra.mapDomainRingHom (ZMod 2) φ x = 0) :
    x ^ 2 = 0 := by
  have hinv : ∀ h : H, x.coeff (h * z) = x.coeff h := by
    intro h
    have h0 : (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ x).coeff (φ h) = 0 := by
      rw [hx]; rfl
    rw [coeff_mapDomainRingHom_eq_sum] at h0
    have hfilt : (Finset.univ.filter fun h' : H => φ h' = φ h) = {h, h * z} := by
      ext h'
      simp [hker]
    have hsum : (∑ h' : H, if φ h' = φ h then x.coeff h' else 0) =
        x.coeff h + x.coeff (h * z) := by
      rw [← Finset.sum_filter, hfilt]
      have hne : h ≠ h * z := by
        intro heq
        have : h * 1 = h * z := by simpa using heq
        exact hz1 (mul_left_cancel this).symm
      rw [Finset.sum_pair hne]
    rw [hsum] at h0
    exact zmod2_eq_of_add_eq_zero h0
  rw [sq, ← MonoidAlgebra.coeff_inj]
  ext g
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  · apply sum_eq_zero_of_involution z hz2 hz1 (fun a => x.coeff a * x.coeff (a⁻¹ * g))
    intro a
    have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
    have h1 : x.coeff (a * z) = x.coeff a := hinv a
    have h2 : (a * z)⁻¹ * g = (a⁻¹ * g) * z := by
      rw [mul_inv_rev, hzinv, mul_assoc, ← hz_comm (a⁻¹ * g)]
    rw [h1, h2, hinv]
  · intro a
    simp

private lemma pow_two_mul_eq_zero_of_mapDomain {H Q : Type} [Group H] [Group Q] [Fintype H]
    [DecidableEq H] [DecidableEq Q]
    (φ : H →* Q) (z : H)
    (hz2 : z * z = 1) (hz1 : z ≠ 1) (hz_comm : ∀ h : H, h * z = z * h)
    (hker : ∀ h₁ h₂ : H, φ h₁ = φ h₂ ↔ h₁ = h₂ ∨ h₁ = h₂ * z)
    (x : MonoidAlgebra (ZMod 2) H) (n : ℕ)
    (hx : (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ x) ^ n = 0) :
    x ^ (2 * n) = 0 := by
  have h1 : MonoidAlgebra.mapDomainRingHom (ZMod 2) φ (x ^ n) = 0 := by
    rw [map_pow, hx]
  have h2 := sq_eq_zero_of_mapDomain_eq_zero φ z hz2 hz1 hz_comm hker (x ^ n) h1
  rwa [← pow_mul, mul_comm] at h2

private lemma augmentation_mapDomainRingHom {H Q : Type} [Group H] [Group Q]
    (φ : H →* Q) (x : MonoidAlgebra (ZMod 2) H) :
    augmentation (ZMod 2) Q (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ x) =
      augmentation (ZMod 2) H x := by
  change ((augmentation (ZMod 2) Q).comp
    (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) φ)) x = augmentation (ZMod 2) H x
  congr 1
  apply MonoidAlgebra.algHom_ext
  · intro h
    change augmentation (ZMod 2) Q
      (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) φ (MonoidAlgebra.of (ZMod 2) H h)) =
      augmentation (ZMod 2) H (MonoidAlgebra.of (ZMod 2) H h)
    have hmap : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) φ
        (MonoidAlgebra.of (ZMod 2) H h) = MonoidAlgebra.of (ZMod 2) Q (φ h) := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single]
    rw [hmap]
    change MonoidAlgebra.lift (ZMod 2) (ZMod 2) Q (1 : Q →* ZMod 2)
        (MonoidAlgebra.of (ZMod 2) Q (φ h)) =
      MonoidAlgebra.lift (ZMod 2) (ZMod 2) H (1 : H →* ZMod 2)
        (MonoidAlgebra.of (ZMod 2) H h)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    rfl
  · ext

private lemma eq_zero_of_augmentation_unit (y : MonoidAlgebra (ZMod 2) Unit)
    (hy : augmentation (ZMod 2) Unit y = 0) : y = 0 := by
  have hy_eq : y = MonoidAlgebra.single () (y.coeff ()) := by
    rw [← MonoidAlgebra.coeff_inj]
    refine Finsupp.ext fun u => ?_
    rcases u with ⟨⟩
    simp
  have haug : augmentation (ZMod 2) Unit (MonoidAlgebra.single () (y.coeff ())) = y.coeff () := by
    have hsmul : MonoidAlgebra.single () (y.coeff ()) =
        y.coeff () • MonoidAlgebra.of (ZMod 2) Unit () := by
      rw [← MonoidAlgebra.coeff_inj]
      refine Finsupp.ext fun u => ?_
      rcases u with ⟨⟩
      simp [MonoidAlgebra.of_apply]
    rw [hsmul, map_smul]
    change y.coeff () • MonoidAlgebra.lift (ZMod 2) (ZMod 2) Unit (1 : Unit →* ZMod 2)
        (MonoidAlgebra.of (ZMod 2) Unit ()) = y.coeff ()
    rw [MonoidAlgebra.lift_of]
    simp
  rw [hy_eq] at hy
  rw [haug] at hy
  rw [hy_eq, hy, MonoidAlgebra.single_zero]

private def d8ToD4Fun : DihedralGroup 8 → DihedralGroup 4
  | .r i => .r (ZMod.cast i)
  | .sr i => .sr (ZMod.cast i)

private def d8ToD4 : DihedralGroup 8 →* DihedralGroup 4 where
  toFun := d8ToD4Fun
  map_one' := by decide
  map_mul' := by decide

private def d4ToD2Fun : DihedralGroup 4 → DihedralGroup 2
  | .r i => .r (ZMod.cast i)
  | .sr i => .sr (ZMod.cast i)

private def d4ToD2 : DihedralGroup 4 →* DihedralGroup 2 where
  toFun := d4ToD2Fun
  map_one' := by decide
  map_mul' := by decide

private def d2ToD1Fun : DihedralGroup 2 → DihedralGroup 1
  | .r i => .r (ZMod.cast i)
  | .sr i => .sr (ZMod.cast i)

private def d2ToD1 : DihedralGroup 2 →* DihedralGroup 1 where
  toFun := d2ToD1Fun
  map_one' := by decide
  map_mul' := by decide

private def d1ToUnit : DihedralGroup 1 →* Unit := 1

private lemma aug_pow_16_eq_zero (x : MonoidAlgebra (ZMod 2) (DihedralGroup 8))
    (hx : augmentation (ZMod 2) (DihedralGroup 8) x = 0) : x ^ 16 = 0 := by
  let x4 := MonoidAlgebra.mapDomainRingHom (ZMod 2) d8ToD4 x
  let x2 := MonoidAlgebra.mapDomainRingHom (ZMod 2) d4ToD2 x4
  let x1 := MonoidAlgebra.mapDomainRingHom (ZMod 2) d2ToD1 x2
  let x0 := MonoidAlgebra.mapDomainRingHom (ZMod 2) d1ToUnit x1
  have haug0 : augmentation (ZMod 2) Unit x0 = 0 := by
    rw [augmentation_mapDomainRingHom, augmentation_mapDomainRingHom,
      augmentation_mapDomainRingHom, augmentation_mapDomainRingHom, hx]
  have hx0 : x0 ^ 1 = 0 := by
    rw [pow_one]
    exact eq_zero_of_augmentation_unit x0 haug0
  have hx1 : x1 ^ 2 = 0 :=
    pow_two_mul_eq_zero_of_mapDomain d1ToUnit (.sr 0)
      (by decide) (by decide) (by decide) (by decide) x1 1 hx0
  have hx2 : x2 ^ 4 = 0 :=
    pow_two_mul_eq_zero_of_mapDomain d2ToD1 (.r 1)
      (by decide) (by decide) (by decide) (by decide) x2 2 hx1
  have hx4 : x4 ^ 8 = 0 :=
    pow_two_mul_eq_zero_of_mapDomain d4ToD2 (.r 2)
      (by decide) (by decide) (by decide) (by decide) x4 4 hx2
  exact pow_two_mul_eq_zero_of_mapDomain d8ToD4 (.r 4)
    (by decide) (by decide) (by decide) (by decide) x 8 hx4

private lemma one_add_sq_zmod2 {H : Type} [Group H] (y : MonoidAlgebra (ZMod 2) H) :
    (1 + y) ^ 2 = 1 + y ^ 2 := by
  calc
    (1 + y) ^ 2 = (1 + y) * (1 + y) := sq (1 + y)
    _ = 1 + (y + y) + y * y := by
      simp [add_mul, mul_add, add_assoc]
    _ = 1 + 0 + y * y := by rw [monoidAlgebra_add_self]
    _ = 1 + y ^ 2 := by rw [add_zero, sq]

private lemma isPGroup_normalizedUnits_d8 :
    IsPGroup 2 (normalizedUnits (ZMod 2) (DihedralGroup 8)) := by
  intro u
  refine ⟨4, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change (u.1 : MonoidAlgebra (ZMod 2) (DihedralGroup 8)) ^ 16 = 1
  let a : MonoidAlgebra (ZMod 2) (DihedralGroup 8) := (u.1 : MonoidAlgebra (ZMod 2) (DihedralGroup 8))
  let y : MonoidAlgebra (ZMod 2) (DihedralGroup 8) := a + 1
  have ha : a = 1 + y := by
    show a = 1 + (a + 1)
    rw [add_comm a 1, ← add_assoc, monoidAlgebra_add_self, zero_add]
  have hy_aug : augmentation (ZMod 2) (DihedralGroup 8) y = 0 := by
    have hu : augmentation (ZMod 2) (DihedralGroup 8) a = 1 := congrArg Units.val u.2
    simp only [y, map_add, map_one, hu]
    decide
  have hy16 : y ^ 16 = 0 := aug_pow_16_eq_zero y hy_aug
  have h16 : (1 + y) ^ 16 = 1 + y ^ 16 := by
    calc
      (1 + y) ^ 16 = (((((1 + y) ^ 2) ^ 2) ^ 2) ^ 2) := by
        simp only [← pow_mul]
      _ = ((((1 + y ^ 2) ^ 2) ^ 2) ^ 2) := by rw [one_add_sq_zmod2]
      _ = (((1 + (y ^ 2) ^ 2) ^ 2) ^ 2) := by rw [one_add_sq_zmod2]
      _ = ((1 + ((y ^ 2) ^ 2) ^ 2) ^ 2) := by rw [one_add_sq_zmod2]
      _ = 1 + (((y ^ 2) ^ 2) ^ 2) ^ 2 := by rw [one_add_sq_zmod2]
      _ = 1 + y ^ 16 := by simp only [← pow_mul]
  change a ^ 16 = 1
  rw [ha, h16, hy16, add_zero]

/-! ### Part 4: `¬ HasRetraction (ZMod 2) (DihedralGroup 8)` via computable bridge -/

private abbrev D8 := DihedralGroup 8
private abbrev D8Vec := D8 → ZMod 2

private def d8Elems : List D8 :=
  [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7,
   .sr 0, .sr 1, .sr 2, .sr 3, .sr 4, .sr 5, .sr 6, .sr 7]

private lemma d8Elems_nodup : d8Elems.Nodup := by decide

private lemma d8Elems_complete : ∀ g : D8, g ∈ d8Elems := by decide

private lemma sum_d8_eq_list (f : D8 → ZMod 2) :
    (∑ g : D8, f g) = (d8Elems.map f).sum := by
  have huniv : (Finset.univ : Finset D8) = d8Elems.toFinset := by
    ext g
    simp [d8Elems_complete g]
  rw [huniv, List.sum_toFinset _ d8Elems_nodup]

private def d8Mul (x y : D8Vec) : D8Vec :=
  fun g => (d8Elems.map fun h => x h * y (h⁻¹ * g)).sum

private def d8Add (x y : D8Vec) : D8Vec :=
  fun g => x g + y g

private def d8Of (h : D8) : D8Vec :=
  fun g => if h = g then 1 else 0

private def d8One : D8Vec := d8Of 1

private def toD8Vec (x : MonoidAlgebra (ZMod 2) D8) : D8Vec :=
  fun g => x.coeff g

private lemma toD8Vec_injective : Function.Injective toD8Vec := by
  intro x y h
  rw [← MonoidAlgebra.coeff_inj]
  ext g
  exact congrFun h g

private lemma toD8Vec_add (x y : MonoidAlgebra (ZMod 2) D8) :
    toD8Vec (x + y) = d8Add (toD8Vec x) (toD8Vec y) := rfl

private lemma toD8Vec_of (h : D8) :
    toD8Vec (MonoidAlgebra.of (ZMod 2) D8 h) = d8Of h := by
  ext g
  simp [toD8Vec, d8Of, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma toD8Vec_one :
    toD8Vec (1 : MonoidAlgebra (ZMod 2) D8) = d8One := by
  have h1 : (1 : MonoidAlgebra (ZMod 2) D8) = MonoidAlgebra.of (ZMod 2) D8 1 :=
    (map_one (MonoidAlgebra.of (ZMod 2) D8)).symm
  rw [h1, toD8Vec_of]
  rfl

private lemma toD8Vec_mul (x y : MonoidAlgebra (ZMod 2) D8) :
    toD8Vec (x * y) = d8Mul (toD8Vec x) (toD8Vec y) := by
  ext g
  simp only [toD8Vec, d8Mul]
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  · exact sum_d8_eq_list fun h => x.coeff h * y.coeff (h⁻¹ * g)
  · intro h
    simp

private def d8a : D8 := .r 1
private def d8b : D8 := .sr 0

private def d8U : D8Vec := d8Add (d8Add d8One (d8Of d8a)) (d8Of d8b)
private def d8U2 : D8Vec := fun g =>
  if g = .r 2 ∨ g = .sr 1 ∨ g = .sr 7 then 1 else 0
private def d8U4 : D8Vec := fun g =>
  if g = .r 2 ∨ g = .r 4 ∨ g = .r 6 ∨
     g = .sr 1 ∨ g = .sr 3 ∨ g = .sr 5 ∨ g = .sr 7 then 1 else 0
private def d8UA : D8Vec := fun g =>
  if g = .r 1 ∨ g = .r 2 ∨ g = .sr 1 then 1 else 0
private def d8UAU : D8Vec := fun g =>
  if g = .r 1 ∨ g = .r 3 ∨ g = .r 7 ∨
     g = .sr 1 ∨ g = .sr 2 ∨ g = .sr 6 ∨ g = .sr 7 then 1 else 0

private lemma d8_u_sq : d8Mul d8U d8U = d8U2 := funext (by decide)
private lemma d8_u2_sq : d8Mul d8U2 d8U2 = d8U4 := funext (by decide)
private lemma d8_u4_sq : d8Mul d8U4 d8U4 = d8One := funext (by decide)
private lemma d8_ua : d8Mul d8U (d8Of d8a) = d8UA := funext (by decide)
private lemma d8_uau : d8Mul d8UA d8U = d8UAU := funext (by decide)

private lemma d8_rel1_vec :
    d8Mul (d8Of (d8a * d8a * d8b)) d8U2 = d8Mul d8U2 (d8Of (d8b * d8a * d8a)) :=
  funext (by decide)

private lemma d8_rel2_vec :
    d8Mul (d8Of (d8a * d8b)) d8UAU = d8Mul d8UAU (d8Of (d8b * d8a)) :=
  funext (by decide)

private lemma no_d8_solution :
    ¬ ∃ x : D8,
      d8a * d8a * d8b * x * x = x * x * d8b * d8a * d8a ∧
      d8a * d8b * x * d8a * x = x * d8a * x * d8b * d8a := by
  decide

private lemma not_hasRetraction_d8 : ¬ HasRetraction (ZMod 2) D8 := by
  rintro ⟨f, hf⟩
  let u : MonoidAlgebra (ZMod 2) D8 :=
    1 + MonoidAlgebra.of (ZMod 2) D8 d8a + MonoidAlgebra.of (ZMod 2) D8 d8b
  have hu_vec : toD8Vec u = d8U := by
    simp only [u, d8U, toD8Vec_add, toD8Vec_one, toD8Vec_of]
  have hu2_vec : toD8Vec (u * u) = d8U2 := by
    rw [toD8Vec_mul, hu_vec, d8_u_sq]
  have hu4_vec : toD8Vec ((u * u) * (u * u)) = d8U4 := by
    rw [toD8Vec_mul, hu2_vec, d8_u2_sq]
  have hu8 : u ^ 8 = 1 := by
    apply toD8Vec_injective
    have hpow : u ^ 8 = ((u * u) * (u * u)) * ((u * u) * (u * u)) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hpow, toD8Vec_mul, hu4_vec, d8_u4_sq, toD8Vec_one]
  let uUnit : (MonoidAlgebra (ZMod 2) D8)ˣ :=
    { val := u
      inv := u ^ 7
      val_inv := by
        calc u * u ^ 7 = u ^ 8 := by rw [← pow_succ']
        _ = 1 := hu8
      inv_val := by
        calc u ^ 7 * u = u ^ 8 := by rw [← pow_succ]
        _ = 1 := hu8 }
  have hu_aug : augmentation (ZMod 2) D8 u = 1 := by
    simp only [u, map_add, map_one]
    have ha : augmentation (ZMod 2) D8 (MonoidAlgebra.of (ZMod 2) D8 d8a) = 1 :=
      MonoidAlgebra.lift_of (1 : D8 →* ZMod 2) d8a
    have hb : augmentation (ZMod 2) D8 (MonoidAlgebra.of (ZMod 2) D8 d8b) = 1 :=
      MonoidAlgebra.lift_of (1 : D8 →* ZMod 2) d8b
    rw [ha, hb]
    decide
  let uNorm : normalizedUnits (ZMod 2) D8 :=
    ⟨uUnit, by
      apply Units.ext
      exact hu_aug⟩
  let aNorm : normalizedUnits (ZMod 2) D8 := basisUnits (ZMod 2) D8 d8a
  let bNorm : normalizedUnits (ZMod 2) D8 := basisUnits (ZMod 2) D8 d8b
  have hrel1_alg :
      MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8a *
          MonoidAlgebra.of (ZMod 2) D8 d8b * u * u =
      u * u * MonoidAlgebra.of (ZMod 2) D8 d8b *
          MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8a := by
    apply toD8Vec_injective
    have hlhs :
        MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8a *
            MonoidAlgebra.of (ZMod 2) D8 d8b * u * u =
        MonoidAlgebra.of (ZMod 2) D8 (d8a * d8a * d8b) * (u * u) := by
      simp only [map_mul, mul_assoc]
    have hrhs :
        u * u * MonoidAlgebra.of (ZMod 2) D8 d8b *
            MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8a =
        (u * u) * MonoidAlgebra.of (ZMod 2) D8 (d8b * d8a * d8a) := by
      simp only [map_mul, mul_assoc]
    rw [hlhs, hrhs, toD8Vec_mul, toD8Vec_of, hu2_vec, toD8Vec_mul, hu2_vec, toD8Vec_of]
    exact d8_rel1_vec
  have hrel2_alg :
      MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8b *
          u * MonoidAlgebra.of (ZMod 2) D8 d8a * u =
      u * MonoidAlgebra.of (ZMod 2) D8 d8a * u *
          MonoidAlgebra.of (ZMod 2) D8 d8b * MonoidAlgebra.of (ZMod 2) D8 d8a := by
    apply toD8Vec_injective
    have huau_vec : toD8Vec (u * MonoidAlgebra.of (ZMod 2) D8 d8a * u) = d8UAU := by
      rw [toD8Vec_mul, toD8Vec_mul, hu_vec, toD8Vec_of, d8_ua, d8_uau]
    have hlhs :
        MonoidAlgebra.of (ZMod 2) D8 d8a * MonoidAlgebra.of (ZMod 2) D8 d8b *
            u * MonoidAlgebra.of (ZMod 2) D8 d8a * u =
        MonoidAlgebra.of (ZMod 2) D8 (d8a * d8b) * (u * MonoidAlgebra.of (ZMod 2) D8 d8a * u) := by
      simp only [map_mul, mul_assoc]
    have hrhs :
        u * MonoidAlgebra.of (ZMod 2) D8 d8a * u *
            MonoidAlgebra.of (ZMod 2) D8 d8b * MonoidAlgebra.of (ZMod 2) D8 d8a =
        (u * MonoidAlgebra.of (ZMod 2) D8 d8a * u) * MonoidAlgebra.of (ZMod 2) D8 (d8b * d8a) := by
      simp only [map_mul, mul_assoc]
    rw [hlhs, hrhs, toD8Vec_mul, toD8Vec_of, huau_vec, toD8Vec_mul, huau_vec, toD8Vec_of]
    exact d8_rel2_vec
  have hrel1 : aNorm * aNorm * bNorm * uNorm * uNorm = uNorm * uNorm * bNorm * aNorm * aNorm := by
    apply Subtype.ext
    apply Units.ext
    exact hrel1_alg
  have hrel2 : aNorm * bNorm * uNorm * aNorm * uNorm = uNorm * aNorm * uNorm * bNorm * aNorm := by
    apply Subtype.ext
    apply Units.ext
    exact hrel2_alg
  have h1 := congrArg f hrel1
  have h2 := congrArg f hrel2
  simp only [map_mul, aNorm, bNorm, hf] at h1 h2
  exact no_d8_solution ⟨f uNorm, h1, h2⟩

end Mo368160Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368160.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (normalizedUnits (ZMod 2) (DihedralGroup 8)) :=
    Mo368160Disproof.finite_normalizedUnits_zmod2 (DihedralGroup 8)
  have hcard : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hret : HasRetraction (ZMod 2) (DihedralGroup 8) :=
    hmain 2 (ZMod 2) hcard
      (normalizedUnits (ZMod 2) (DihedralGroup 8))
      Mo368160Disproof.isPGroup_normalizedUnits_d8
      (Mo368160Disproof.hasRetraction_normalizedUnits (ZMod 2) (DihedralGroup 8))
      (DihedralGroup 8)
      (basisUnits (ZMod 2) (DihedralGroup 8))
      (Mo368160Disproof.basisUnits_injective (ZMod 2) (DihedralGroup 8))
  exact Mo368160Disproof.not_hasRetraction_d8 hret
