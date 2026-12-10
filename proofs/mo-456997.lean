import OMAStatements.S_mo_456997
namespace OMA.S_mo_456997

open Finsupp

private theorem q0 {I M : Type} [AddCommGroup M]
    {f g : (I →₀ ℤ) →ₗ[ℤ] M} (h : ∀ i, f (single i 1) = g (single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i n
  have hn : single i n = n • (single i (1 : ℤ)) := by simp
  rw [hn, f.map_smul, g.map_smul, h]

private theorem q1 {I M : Type} [AddCommGroup M]
    (f : I → M) (i : I) : Finsupp.lift M ℤ I f (single i 1) = f i := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (zero_smul ℤ (f i))]
  exact one_smul ℤ (f i)

private theorem q2 {Q : Type} [Group Q] (g h : Q) :
    d (single (g, h) 1) = single h 1 - single (g * h) 1 + single g 1 := by
  change groupHomology.d₂₁ (trivialZ Q) _ = _
  exact groupHomology.d₂₁_single (A := trivialZ Q) (g, h) (1 : ℤ)

private theorem q3 {Q : Type} [Group Q] (g h j : Q) :
    groupHomology.d₃₂ (trivialZ Q) (single (g, h, j) 1) =
      single (h, j) 1 - single (g * h, j) 1 + single (g, h * j) 1 - single (g, h) 1 := by
  exact groupHomology.d₃₂_single (A := trivialZ Q) (g, h, j) (1 : ℤ)

private theorem q4 {Q : Type} [Group Q] (g h j : Q) :
    pairClass (g * h) j + pairClass g h = pairClass h j + pairClass g (h * j) := by
  have hzero : barClass Q (groupHomology.d₃₂ (trivialZ Q) (single (g, h, j) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  rw [q3, map_sub, map_add, map_sub] at hzero
  dsimp only [pairClass]
  apply sub_eq_zero.mp
  convert neg_eq_zero.mpr hzero using 1; abel

private theorem q5 {Q : Type} [Group Q] (g : Q) :
    pairClass (1 : Q) g = pairClass 1 1 := by
  have h := q4 (1 : Q) 1 g
  simpa only [one_mul, add_left_cancel_iff] using h.symm

private theorem q6 {Q : Type} [Group Q] (g : Q) :
    pairClass g (1 : Q) = pairClass 1 1 := by
  have h := q4 g (1 : Q) 1
  simpa only [mul_one, add_right_cancel_iff] using h

private noncomputable def dbar {Q : Type} [Group Q] : Bar Q →ₗ[ℤ] C1 Q :=
  (B (Q := Q)).liftQ d (groupHomology.boundaries₂_le_cycles₂ (trivialZ Q))

private theorem q7 {Q : Type} [Group Q] (z : C2 Q) :
    dbar (barClass Q z) = d z := rfl

private theorem q8 {Q : Type} [Group Q] (g h : Q) :
    dbar (pairClass g h - pairClass (1 : Q) 1) =
      (single g 1 - single 1 1) + (single h 1 - single 1 1) -
        (single (g * h) 1 - single 1 1) := by
  simp only [map_sub, pairClass, q7, q2, one_mul]
  abel

private noncomputable def q9 {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M)
    (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    Bar Q →ₗ[ℤ] M :=
  (B (Q := Q)).liftQ (Finsupp.lift M ℤ _ c) (by
    have hz : (Finsupp.lift M ℤ _ c).comp (groupHomology.d₃₂ (trivialZ Q)).hom = 0 := by
      apply q0
      rintro ⟨g, h, j⟩
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      change Finsupp.lift M ℤ _ c (groupHomology.d₃₂ (trivialZ Q) _) = 0
      rw [q3, map_sub, map_add, map_sub]
      simp only [q1]
      have h := hc g h j
      rw [← sub_eq_zero] at h
      convert neg_eq_zero.mpr h using 1; abel
    rintro _ ⟨z, rfl⟩
    exact LinearMap.congr_fun hz z)

private theorem qa {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M) (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j))
    (z : C2 Q) : q9 c hc (barClass Q z) = Finsupp.lift M ℤ _ c z := rfl

private theorem qb {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M) (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j))
    (g h : Q) : q9 c hc (pairClass g h) = c (g, h) := by
  rw [pairClass, qa, q1]

private theorem qc {Q M : Type} [Group Q] [AddCommGroup M]
    {f g : Bar Q →ₗ[ℤ] M} (h : ∀ x y, f (pairClass x y) = g (pairClass x y)) : f = g := by
  apply LinearMap.ext
  intro b
  obtain ⟨z, rfl⟩ := (B (Q := Q)).mkQ_surjective b
  have he : f.comp (barClass Q) = g.comp (barClass Q) := by
    apply q0
    rintro ⟨x, y⟩
    exact h x y
  exact LinearMap.congr_fun he z

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

private noncomputable def qd {Q : Type} [Group Q] (g h : Q) : Bar Q :=
  pairClass g h - pairClass (1 : Q) 1

private theorem qe {Q : Type} [Group Q] (g : Q) :
    qd 1 g = 0 := by
  simp [qd, q5]

private theorem qf {Q : Type} [Group Q] (g : Q) :
    qd g 1 = 0 := by
  simp [qd, q6]

private theorem qg {Q : Type} [Group Q] (g h j : Q) :
    qd (g * h) j + qd g h =
      qd h j + qd g (h * j) := by
  unfold qd
  have hc := q4 g h j
  rw [← sub_eq_zero] at hc ⊢
  convert hc using 1; abel

private structure BarGroup (Q : Type) [Group Q] where
  value : Bar Q
  base : Q

private theorem qh {Q : Type} [Group Q] {a b : BarGroup Q}
    (hv : a.value = b.value) (hb : a.base = b.base) : a = b := by
  cases a
  cases b
  cases hv
  cases hb
  rfl

private noncomputable instance {Q : Type} [Group Q] : Group (BarGroup Q) := by
  letI : One (BarGroup Q) := ⟨⟨0, 1⟩⟩
  letI : Mul (BarGroup Q) := ⟨fun a b =>
    ⟨a.value + b.value + qd a.base b.base, a.base * b.base⟩⟩
  letI : Inv (BarGroup Q) := ⟨fun a =>
    ⟨-a.value - qd a.base⁻¹ a.base, a.base⁻¹⟩⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply qh
    · change a.value + b.value + qd a.base b.base + c.value +
        qd (a.base * b.base) c.base =
        a.value + (b.value + c.value + qd b.base c.base) +
          qd a.base (b.base * c.base)
      have h := qg a.base b.base c.base
      rw [← sub_eq_zero] at h ⊢
      convert h using 1; abel
    · exact mul_assoc _ _ _
  · intro a
    apply qh
    · change (0 : Bar Q) + a.value + qd 1 a.base = a.value
      simp [qe]
    · exact one_mul _
  · intro a
    apply qh
    · change -a.value - qd a.base⁻¹ a.base + a.value +
        qd a.base⁻¹ a.base = 0
      abel
    · exact inv_mul_cancel _

private theorem qi {Q : Type} [Group Q] (a b : BarGroup Q) :
    (a * b).value = a.value + b.value + qd a.base b.base := rfl

private theorem qj {Q : Type} [Group Q] (a b : BarGroup Q) :
    (a * b).base = a.base * b.base := rfl

private noncomputable def qk {Q : Type} [Group Q] : BarGroup Q →* Q where
  toFun := BarGroup.base
  map_one' := rfl
  map_mul' := qj

private theorem ql {Q : Type} [Group Q] (a b : BarGroup Q) (ha : a.base = 1) :
    Commute a b := by
  change a * b = b * a
  have hab : (a * b).value = (b * a).value := by
    rw [qi, qi, ha, qe, qf]
    abel
  have hbase : (a * b).base = (b * a).base := by
    simp [qj, ha]
  exact qh hab hbase

private noncomputable def qm {Q : Type} [Group Q] :
    BarGroup Q →* Multiplicative (C1 Q) where
  toFun a := Multiplicative.ofAdd (dbar a.value + (single a.base 1 - single 1 1))
  map_one' := by
    change Multiplicative.ofAdd (dbar (0 : Bar Q) + (single (1 : Q) 1 - single 1 1)) = 1
    simp
  map_mul' a b := by
    apply Multiplicative.ofAdd.injective
    change dbar (a * b).value + (single (a * b).base 1 - single 1 1) =
      dbar a.value + (single a.base 1 - single 1 1) +
        (dbar b.value + (single b.base 1 - single 1 1))
    rw [qi, qj, map_add, map_add, qd, q8]
    abel

section Presentation

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

private noncomputable def qn : F X →* BarGroup (G X R) :=
  FreeGroup.lift (fun x => ⟨0, QuotientGroup.mk' R (FreeGroup.of x)⟩)

private theorem qo (w : F X) :
    (qn R w).base = QuotientGroup.mk' R w := by
  change (qk.comp (qn R)) w = _
  calc
    (qk.comp (qn R)) w =
        FreeGroup.lift (fun x => QuotientGroup.mk' R (FreeGroup.of x)) w :=
      FreeGroup.lift_unique _ (fun x => by
        change (qn R (FreeGroup.of x)).base = _
        rw [qn, FreeGroup.lift_apply_of])
    _ = _ := (FreeGroup.lift_unique (QuotientGroup.mk' R) (fun _ => rfl)).symm

private noncomputable def qp : E X R →* BarGroup (G X R) :=
  QuotientGroup.lift _ (qn R) (by
    apply Subgroup.commutator_le.mpr
    intro r hr w _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact ql _ _ (by
      rw [qo]
      exact (QuotientGroup.eq_one_iff r).mpr hr))

private theorem qq (e : E X R) :
    (qp R e).base = step R e := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆ e
  exact qo R w

private noncomputable def qr : letI := kernelAddCommGroup R
    KA R →ₗ[ℤ] Bar (G X R) :=
  letI := kernelAddCommGroup R
  AddMonoidHom.toIntLinearMap {
    toFun := fun t => (qp R (t.toMul : E X R)).value
    map_zero' := by
      change (qp R 1).value = 0
      rw [map_one]
      rfl
    map_add' := by
      intro a b
      change (qp R ((a.toMul : E X R) * b.toMul)).value =
        (qp R (a.toMul : E X R)).value +
          (qp R (b.toMul : E X R)).value
      rw [map_mul, qi, qq, qq]
      rw [show step R a.toMul = 1 from a.toMul.property, qe, add_zero]
  }

private theorem qs (hR : R ≤ commutator (F X)) (t : KA R) :
    dbar (qr R t) = 0 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆
    (t.toMul : E X R)
  have hr : w ∈ R := (QuotientGroup.eq_one_iff w).mp (by
    change step R (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w) = 1
    rw [hw]
    exact t.toMul.property)
  have hwbase : (qn R w).base = 1 := by
    rw [qo]
    exact (QuotientGroup.eq_one_iff w).mpr hr
  have hz := Abelianization.commutator_subset_ker
    (qm.comp (qn R)) (hR hr)
  change Multiplicative.ofAdd
    (dbar (qn R w).value + (single (qn R w).base 1 - single 1 1)) = 1 at hz
  rw [hwbase, sub_self, add_zero] at hz
  apply Multiplicative.ofAdd.injective
  change Multiplicative.ofAdd (dbar (qp R (t.toMul : E X R)).value) = 1
  rw [← hw]
  exact hz

end Presentation

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

section Comparison

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

local instance : AddCommGroup (KA R) := kernelAddCommGroup R

private theorem qt : sectionF R 1 = 1 := by
  classical
  simp [sectionF]

private theorem qu : sectionE R 1 = 1 := by
  change QuotientGroup.mk' _ (sectionF R 1) = 1
  rw [qt, map_one]

private theorem qv (g : G X R) : step R (sectionE R g) = g :=
  (sectionE R).rightInverse_rightHom g

private theorem qw (g h : G X R) :
    ((sectionFactor R g h).toMul : E X R) * sectionE R (g * h) =
      sectionE R g * sectionE R h := by
  change (_ * (sectionE R (g * h))⁻¹) * sectionE R (g * h) = _
  rw [inv_mul_cancel_right]

private theorem qx (g : G X R) : sectionFactor R 1 g = 0 := by
  apply Subtype.ext
  change sectionE R 1 * sectionE R g * (sectionE R (1 * g))⁻¹ = 1
  rw [qu, one_mul, one_mul, mul_inv_cancel]

private theorem qy (g h j : G X R) :
    sectionFactor R (g * h) j + sectionFactor R g h =
      sectionFactor R h j + sectionFactor R g (h * j) := by
  apply Subtype.ext
  let i (a : KA R) : E X R := a.toMul
  change i (sectionFactor R (g * h) j) * i (sectionFactor R g h) =
    i (sectionFactor R h j) * i (sectionFactor R g (h * j))
  apply mul_right_cancel (b := sectionE R (g * (h * j)))
  rw [← mul_assoc g h j]
  calc
    (i (sectionFactor R (g * h) j) * i (sectionFactor R g h)) *
        sectionE R (g * h * j) =
        i (sectionFactor R g h) *
          (i (sectionFactor R (g * h) j) * sectionE R (g * h * j)) := by
      rw [(kernelCommute R (sectionFactor R (g * h) j).toMul _).eq, mul_assoc]
    _ = (sectionE R g * sectionE R h) * sectionE R j := by
      rw [show i (sectionFactor R (g * h) j) * sectionE R (g * h * j) =
        sectionE R (g * h) * sectionE R j from qw R (g * h) j,
        ← mul_assoc, show i (sectionFactor R g h) * sectionE R (g * h) =
          sectionE R g * sectionE R h from qw R g h]
    _ = sectionE R g * (sectionE R h * sectionE R j) := mul_assoc _ _ _
    _ = (i (sectionFactor R h j) * i (sectionFactor R g (h * j))) *
        sectionE R (g * h * j) := by
      rw [mul_assoc g h j, mul_assoc,
        show i (sectionFactor R g (h * j)) * sectionE R (g * (h * j)) =
          sectionE R g * sectionE R (h * j) from qw R g (h * j),
        ← qw R h j, ← mul_assoc (sectionE R g),
        ← mul_assoc (i (sectionFactor R h j))]
      rw [(kernelCommute R (sectionFactor R h j).toMul (sectionE R g)).eq]

private noncomputable def qz : Bar (G X R) →ₗ[ℤ] KA R :=
  q9 (fun p => sectionFactor R p.1 p.2) (qy R)

private theorem qA (g h : G X R) :
    qz R (pairClass g h) = sectionFactor R g h :=
  qb _ _ _ _

private theorem qB (g h : G X R) :
    qz R (qd g h) = sectionFactor R g h := by
  rw [qd, map_sub, qA, qA, qx, sub_zero]

private noncomputable def qC : BarGroup (G X R) →* E X R where
  toFun a := (qz R a.value).toMul * sectionE R a.base
  map_one' := by
    change (qz R 0).toMul.val * sectionE R 1 = 1
    rw [map_zero, qu]
    rfl
  map_mul' a b := by
    rw [qi, qj, (qz R).map_add,
      (qz R).map_add, qB]
    let s := sectionE R
    let i (t : KA R) : E X R := t.toMul
    let p := i (qz R a.value)
    let q := i (qz R b.value)
    change ((p * q) * i (sectionFactor R a.base b.base)) * s (a.base * b.base) =
      (p * s a.base) * (q * s b.base)
    calc
      _ = (p * q) * (s a.base * s b.base) := by
        rw [mul_assoc, show i (sectionFactor R a.base b.base) * s (a.base * b.base) =
          s a.base * s b.base from qw R a.base b.base]
      _ = p * (q * s a.base) * s b.base := by simp only [mul_assoc]
      _ = _ := by
        rw [(kernelCommute R (qz R b.value).toMul (s a.base)).eq]
        simp only [mul_assoc, q, i]

private theorem qD (b : BarGroup (G X R)) :
    step R (qC R b) = b.base := by
  change step R ((qz R b.value).toMul.val * sectionE R b.base) = _
  rw [map_mul, qv, show step R (qz R b.value).toMul = 1 from
    (qz R b.value).toMul.property, one_mul]

private noncomputable def qE : F X →* K R where
  toFun w := ⟨qC R (qn R w) *
      (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w)⁻¹, by
    change step R (_ * _⁻¹) = 1
    rw [map_mul, map_inv, qD, qo]
    change QuotientGroup.mk' R w * (QuotientGroup.mk' R w)⁻¹ = 1
    simp⟩
  map_one' := by
    apply Subtype.ext
    change qC R (qn R 1) *
      (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ 1)⁻¹ = 1
    simp
  map_mul' x y := by
    apply Subtype.ext
    let p := QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆
    let f := (qC R).comp (qn R)
    change f (x * y) * (p (x * y))⁻¹ = (f x * (p x)⁻¹) * (f y * (p y)⁻¹)
    have h := kernelCommute R
      ⟨f y * (p y)⁻¹, by
        change step R (_ * _⁻¹) = 1
        rw [map_mul, map_inv]
        have he : step R (f y) = step R (p y) := by
          change step R (qC R (qn R y)) = QuotientGroup.mk' R y
          rw [qD, qo]
        rw [he, mul_inv_cancel]⟩ (p x)⁻¹
    change (f y * (p y)⁻¹) * (p x)⁻¹ = (p x)⁻¹ * (f y * (p y)⁻¹) at h
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (f y), h, ← mul_assoc]

private theorem qF (hR : R ≤ commutator (F X)) (t : KA R) :
    qz R (qr R t) = t := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆
    (t.toMul : E X R)
  have hr : w ∈ R := (QuotientGroup.eq_one_iff w).mp (by
    change step R (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w) = 1
    rw [hw]
    exact t.toMul.property)
  letI := kernelCommGroup R
  have hz := Abelianization.commutator_subset_ker (qE R) (hR hr)
  change qE R w = 1 at hz
  have hz' := congrArg Subtype.val hz
  change qC R (qn R w) *
    (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w)⁻¹ = 1 at hz'
  have hf := mul_inv_eq_one.mp hz'
  have ht : (qp R (t.toMul : E X R)).base = 1 :=
    (qq R _).trans t.toMul.property
  apply Subtype.ext
  change (qz R (qp R (t.toMul : E X R)).value).toMul.val = _
  calc
    _ = qC R (qp R (t.toMul : E X R)) := by
      change _ = _ * sectionE R (qp R (t.toMul : E X R)).base
      rw [ht, qu, mul_one]
    _ = _ := by
      rw [← hw]
      exact hf.trans hw

private noncomputable def qG (g : G X R) : Bar (G X R) :=
  (qp R (sectionE R g)).value

private theorem qH (g h : G X R) :
    qr R (qz R (pairClass g h)) =
      pairClass g h - pairClass 1 1 +
        (qG R g + qG R h - qG R (g * h)) := by
  rw [qA]
  have he := congrArg BarGroup.value (congrArg (qp R) (qw R g h))
  simp only [map_mul, qi, qq, qv,
    show step R (sectionFactor R g h).toMul = 1 from (sectionFactor R g h).toMul.property,
    qe, add_zero] at he
  change qr R (sectionFactor R g h) + qG R (g * h) =
     qG R g + qG R h + qd g h at he
  rw [qd] at he
  have hh := congrArg (fun y => y - qG R (g * h)) he
  convert hh using 1 <;> first | rfl | abel

private noncomputable def qI : C1 (G X R) →ₗ[ℤ] Bar (G X R) :=
  Finsupp.lift _ ℤ _ (fun g => qG R g - pairClass 1 1)

private theorem qJ :
    (qr R).comp (qz R) =
      LinearMap.id + (qI R).comp dbar := by
  apply qc
  intro g h
  change qr R (qz R (pairClass g h)) =
    pairClass g h + qI R (dbar (pairClass g h))
  rw [qH, pairClass, q7, q2, map_add, map_sub]
  simp only [qI, q1]
  abel

private theorem qK (z : cycles (G X R)) :
    qr R (qz R (barClass _ z.val)) = barClass _ z.val := by
  have hz : d z.val = 0 := z.property
  have h := LinearMap.congr_fun (qJ R) (barClass _ z.val)
  change _ = barClass _ z.val + qI R (dbar (barClass _ z.val)) at h
  rwa [q7, hz, map_zero, add_zero] at h

end Comparison

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

private theorem qL {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f)
    {a b : U} (hab : p a = p b) : f a = f b := by
  have hz : a - b ∈ LinearMap.ker p := by
    change p (a - b) = 0
    rw [p.map_sub, hab, sub_self]
  have h : f (a - b) = 0 := hf hz
  rw [f.map_sub, sub_eq_zero] at h
  exact h

private noncomputable def qM {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (hp : Function.Surjective p)
    (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f) : V →ₗ[ℤ] W := by
  let s := Function.surjInv hp
  have hs (x : V) : p (s x) = x := Function.rightInverse_surjInv hp x
  refine { toFun := fun x => f (s x), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    rw [← f.map_add]
    apply qL p f hf
    rw [p.map_add, hs, hs, hs]
  · intro a x
    rw [← f.map_smulₛₗ]
    apply qL p f hf
    rw [p.map_smulₛₗ, hs, hs, RingHom.id_apply]

private theorem qN {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (hp : Function.Surjective p)
    (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f) (u : U) :
    qM p hp f hf (p u) = f u := by
  change f (Function.surjInv hp (p u)) = f u
  exact qL p f hf (Function.rightInverse_surjInv hp (p u))

private theorem qO {Q : Type} [Group Q] :
    Function.Surjective (homologyClass (Q := Q)) := by
  intro x
  induction x using groupHomology.H2_induction_on
  exact ⟨_, rfl⟩

private noncomputable def qP {Q : Type} [Group Q] : H Q →ₗ[ℤ] Bar Q :=
  qM homologyClass qO
    ((barClass Q).comp (cycles Q).subtype)
    (by
      intro z hz
      exact (Submodule.Quotient.mk_eq_zero _).mpr (groupHomology.H2π_eq_zero_iff z |>.mp hz))

private theorem qQ {Q : Type} [Group Q] (z : cycles Q) :
    qP (homologyClass z) = barClass Q z.val :=
  qN _ _ _ _ z

private theorem qR {Q : Type} [Group Q] :
    Function.Injective (qP (Q := Q)) := by
  apply (LinearMap.ker_eq_bot.mp _)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨z, rfl⟩ := qO x
  change qP (homologyClass z) = 0 at hx
  rw [qQ] at hx
  exact (groupHomology.H2π_eq_zero_iff z).mpr ((Submodule.Quotient.mk_eq_zero _).mp hx)

section Cohomology

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

local instance : AddCommGroup (KA R) := kernelAddCommGroup R

private theorem qS (c : G X R × G X R → KA R) :
    c ∈ groupCohomology.cocycles₂ (coeff R) ↔
      ∀ g h j : G X R, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j) :=
  groupCohomology.mem_cocycles₂_iff (A := coeff R) c

private noncomputable def qT : groupCohomology.cocycles₂ (coeff R) :=
  ⟨fun p => sectionFactor R p.1 p.2, (qS R _).mpr (qy R)⟩

private noncomputable def qU : H (G X R) →ₗ[ℤ] KA R :=
  (qz R).comp qP

private theorem qV (z : cycles (G X R)) :
    qU R (homologyClass z) = qz R (barClass _ z.val) := by
  rw [qU, LinearMap.comp_apply, qQ]

private theorem qW (hR : R ≤ commutator (F X)) (t : KA R) :
    ∃ z : cycles (G X R), barClass _ z.val = qr R t := by
  obtain ⟨z, hz⟩ := (B (Q := G X R)).mkQ_surjective (qr R t)
  refine ⟨⟨z, ?_⟩, hz⟩
  change d z = 0
  rw [← q7, hz]
  exact qs R hR t

private theorem qX (hR : R ≤ commutator (F X)) :
    Function.Bijective (qU R) := by
  constructor
  · intro x y h
    obtain ⟨zx, rfl⟩ := qO x
    obtain ⟨zy, rfl⟩ := qO y
    rw [qV, qV] at h
    apply qR
    rw [qQ zx, qQ zy]
    have hh := congrArg (qr R) h
    rwa [qK R zx, qK R zy] at hh
  · intro t
    obtain ⟨z, hz⟩ := qW R hR t
    refine ⟨homologyClass z, ?_⟩
    rw [qV, hz, qF R hR]

private noncomputable def qY :
    groupCohomology.cocycles₂ (coeff R) →ₗ[ℤ] (Bar (G X R) →ₗ[ℤ] KA R) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun c => q9 c.val ((qS R _).mp c.property)
    map_zero' := by
      apply qc
      intros
      rw [qb]
      rfl
    map_add' := by
      intro a b
      apply qc
      intro g h
      change q9 (a + b).val _ (pairClass g h) =
        q9 a.val _ (pairClass g h) + q9 b.val _ (pairClass g h)
      rw [qb, qb, qb]
      rfl
  }

private theorem qZ (c : groupCohomology.cocycles₂ (coeff R)) (g h : G X R) :
    qY R c (pairClass g h) = c.val (g, h) :=
  qb c.val ((qS R _).mp c.property) g h

private theorem z0 (c : groupCohomology.cocycles₂ (coeff R)) (z : C2 (G X R)) :
    qY R c (barClass _ z) = Finsupp.lift (KA R) ℤ _ c.val z := rfl

private noncomputable def z1 :
    groupCohomology.cocycles₂ (coeff R) →ₗ[ℤ] (H (G X R) →ₗ[ℤ] KA R) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun c => (qY R c).comp qP
    map_zero' := by simp
    map_add' := by
      intro a b
      simp [LinearMap.add_comp]
  }

private theorem z2
    (c : groupCohomology.cocycles₂ (coeff R))
    (b : G X R → KA R) (hb : (groupCohomology.d₁₂ (coeff R)) b = c.val) :
    qY R c = (Finsupp.lift (KA R) ℤ _ b).comp dbar := by
  apply qc
  intro g h
  rw [qZ, pairClass, LinearMap.comp_apply, q7, q2, map_add, map_sub]
  simp only [q1]
  exact (congrFun hb (g, h)).symm

private theorem z3 :
    Function.Surjective (groupCohomology.H2π (coeff R)).hom := by
  intro x
  induction x using groupCohomology.H2_induction_on
  exact ⟨_, rfl⟩

private noncomputable def z4 :
    groupCohomology.H2 (coeff R) →ₗ[ℤ] (H (G X R) →ₗ[ℤ] KA R) :=
  qM (groupCohomology.H2π (coeff R)).hom (z3 R)
    (z1 R) (by
      intro c hc
      obtain ⟨b, hb⟩ := (groupCohomology.H2π_eq_zero_iff c).mp hc
      change z1 R c = 0
      apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := qO x
      change qY R c (qP (homologyClass z)) = 0
      rw [qQ, z2 R c b hb, LinearMap.comp_apply, q7,
        show d z.val = 0 from z.property, map_zero])

private theorem z5 (c : groupCohomology.cocycles₂ (coeff R)) :
    z4 R (groupCohomology.H2π (coeff R) c) = z1 R c :=
  qN _ _ _ _ c

private theorem z6 (c : groupCohomology.cocycles₂ (coeff R)) (z : cycles (G X R)) :
    z4 R (groupCohomology.H2π (coeff R) c) (homologyClass z) =
      Finsupp.lift (KA R) ℤ _ c.val z.val := by
  rw [z5]
  change qY R c (qP (homologyClass z)) = _
  rw [qQ, z0]

private theorem z7 (hR : R ≤ commutator (F X))
    (c : groupCohomology.cocycles₂ (coeff R)) (hc : z1 R c = 0) :
    groupCohomology.H2π (coeff R) c = 0 := by
  have hkill (t : KA R) : qY R c (qr R t) = 0 := by
    obtain ⟨z, hz⟩ := qW R hR t
    rw [← hz, ← qQ]
    exact LinearMap.congr_fun hc (homologyClass z)
  let f := qY R c
  let b (g : G X R) := -f (qG R g - pairClass 1 1)
  apply (groupCohomology.H2π_eq_zero_iff c).mpr
  refine ⟨b, ?_⟩
  funext p
  rcases p with ⟨g, h⟩
  change b h - b (g * h) + b g = c.val (g, h)
  have he := LinearMap.congr_fun (qJ R) (pairClass g h)
  change qr R (qz R (pairClass g h)) =
      pairClass g h + qI R (dbar (pairClass g h)) at he
  have hz := congrArg f he
  rw [hkill, map_add] at hz
  rw [show c.val (g, h) = f (pairClass g h) from (qZ R c g h).symm]
  rw [pairClass, q7, q2, map_add, map_sub] at hz
  simp only [qI, q1] at hz
  rw [map_add, map_sub] at hz
  dsimp only [b]
  have hh := (eq_neg_of_add_eq_zero_left hz.symm)
  convert hh.symm using 1 <;> first | rfl | abel

private theorem z8 (hR : R ≤ commutator (F X)) :
    Function.Bijective (z4 R) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨c, rfl⟩ := z3 R x
    change z4 R (groupCohomology.H2π (coeff R) c) = 0 at hx
    rw [z5] at hx
    exact z7 R hR c hx
  · intro l
    let h := LinearEquiv.ofBijective (qU R) (qX R hR)
    let f := l.comp (h.symm.toLinearMap.comp (qz R))
    let c : groupCohomology.cocycles₂ (coeff R) :=
      ⟨fun p => f (pairClass p.1 p.2), (qS R _).mpr (fun g j t => by
        simpa only [map_add] using congrArg f (q4 g j t))⟩
    refine ⟨groupCohomology.H2π (coeff R) c, ?_⟩
    rw [z5]
    have hf : qY R c = f := by
      apply qc
      exact fun g j => qZ R c g j
    apply LinearMap.ext
    intro x
    change qY R c (qP x) = l x
    rw [hf]
    change l (h.symm (qU R x)) = l x
    exact congrArg l (h.symm_apply_apply x)

private noncomputable def lifts : LiftCoordinates R where
  value := fun w => (qn R w).value
  onGenerators x := by rw [qn, FreeGroup.lift_apply_of]
  onProduct x y := by
    rw [map_mul, qi, qo, qo]
    rfl

private theorem z9 (hR : R ≤ commutator (F X)) (r : R) :
    ∃ z : cycles (G X R),
      barClass _ z.val = (lifts R).value r ∧
      qU R (homologyClass z) = relatorClass R r := by
  obtain ⟨z, hz⟩ := qW R hR (relatorClass R r)
  refine ⟨z, hz, ?_⟩
  rw [qV, hz, qF R hR]

private theorem za :
    z4 R (groupCohomology.H2π (coeff R) (qT R)) = qU R := by
  rw [z5]
  rfl

end Cohomology

end OMA.S_mo_456997

open OMA.S_mo_456997 in
theorem OMA.solution : type_of% @OMA.S_mo_456997.main := by
  intro n k hn hk
  dsimp only
  let R := relators n k
  letI := kernelAddCommGroup R
  have hR : R ≤ commutator (F (Fin n)) := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ hk
  let h := LinearEquiv.ofBijective (qU R) (qX R hR)
  let u := LinearEquiv.ofBijective (z4 R) (z8 R hR)
  refine ⟨lifts R, qT R, h, u, ?_, ?_, ?_, ?_⟩
  · intro g j
    rfl
  · exact z9 R hR
  · exact z6 R
  · apply LinearMap.ext
    intro t
    change z4 R (groupCohomology.H2π (coeff R) (qT R)) (h.symm t) = t
    rw [za]
    exact h.apply_symm_apply t
