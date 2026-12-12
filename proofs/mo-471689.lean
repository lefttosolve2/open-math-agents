import OMAStatements.S_mo_471689
import Mathlib

-- Problem: mo-471689
-- Upstream: https://mathoverflow.net/questions/471689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_471689

open OMA.S_mo_471689 NumberField FractionalIdeal IntermediateField
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem generator_ne {m : ℕ} {a : K} {I : (FI K)ˣ}
    (h : spanSingleton (𝓞 K)⁰ a = I.val ^ m) : a ≠ 0 := by
  intro ha
  have hn := (I ^ m).ne_zero
  apply hn
  change I.val ^ m = 0
  simpa [ha] using h.symm

theorem represented_ne {m : ℕ} (hm : m ≠ 0) {x : L} {I : (FI K)ˣ}
    (h : Represents m x I) : x ≠ 0 := by
  obtain ⟨a, ha, hI⟩ := h
  intro hzero
  exact ((_root_.map_ne_zero (algebraMap K L)).mpr (generator_ne hI))
    (ha.symm.trans (by simp [hzero, zero_pow hm]))

theorem ideal_pow_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective
    (fun I : (FI K)ˣ => I ^ m) := by
  intro I J h
  obtain ⟨a, A, ha, hA⟩ := exists_eq_spanSingleton_mul (I.val ⊔ J.val)
  have hd : spanSingleton (𝓞 K)⁰ (a : K) ≠ 0 :=
    spanSingleton_ne_zero_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  have hle : spanSingleton (𝓞 K)⁰ (a : K) * (I.val ⊔ J.val) ≤ 1 := by
    rw [hA, ← mul_assoc, spanSingleton_mul_spanSingleton, mul_inv_cancel₀ (RingOfIntegers.coe_ne_zero_iff.mpr ha),
      spanSingleton_one, one_mul]
    exact coeIdeal_le_one
  obtain ⟨B, hB⟩ := le_one_iff_exists_coeIdeal.mp
    ((mul_le_mul_right le_sup_left _).trans hle :
      spanSingleton (𝓞 K)⁰ (a : K) * I.val ≤ 1)
  obtain ⟨C, hC⟩ := le_one_iff_exists_coeIdeal.mp
    ((mul_le_mul_right le_sup_right _).trans hle :
      spanSingleton (𝓞 K)⁰ (a : K) * J.val ≤ 1)
  have hBC : B ^ m = C ^ m := by
    apply coeIdeal_injective (K := K)
    change ((B ^ m : Ideal (𝓞 K)) : FI K) = ((C ^ m : Ideal (𝓞 K)) : FI K)
    have hv : (I ^ m).val = (J ^ m).val := congrArg Units.val h
    change I.val ^ m = J.val ^ m at hv
    rw [coeIdeal_pow, coeIdeal_pow, hB, hC, mul_pow, mul_pow, hv]
  apply Units.ext
  exact mul_left_cancel₀ hd (hB.symm.trans (congrArg (fun D : Ideal (𝓞 K) =>
    (D : FI K)) (pow_left_injective hm hBC) |>.trans hC))

omit [NumberField K] in
theorem integral_unit {a : K} (ha : a ≠ 0) (h : IsIntegral ℤ a)
    (hi : IsIntegral ℤ a⁻¹) : ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  refine ⟨⟨⟨a, h⟩, ⟨a⁻¹, hi⟩, ?_, ?_⟩, rfl⟩
  · apply RingOfIntegers.coe_injective
    exact mul_inv_cancel₀ ha
  · apply RingOfIntegers.coe_injective
    exact inv_mul_cancel₀ ha

theorem span_one_iff (a : K) :
    spanSingleton (𝓞 K)⁰ a = 1 ↔ ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  constructor
  · intro h
    have ha : a ≠ 0 := by
      intro hz
      simp [hz] at h
    have ha₁ : a ∈ (1 : FI K) := h ▸ mem_spanSingleton_self (𝓞 K)⁰ a
    have hi : spanSingleton (𝓞 K)⁰ a⁻¹ = 1 := by
      rw [← spanSingleton_inv, h, inv_one]
    have hi₁ : a⁻¹ ∈ (1 : FI K) := hi ▸ mem_spanSingleton_self (𝓞 K)⁰ a⁻¹
    obtain ⟨b, hb⟩ := (mem_one_iff _).mp ha₁
    obtain ⟨c, hc⟩ := (mem_one_iff _).mp hi₁
    exact integral_unit ha (hb ▸ b.isIntegral_coe) (hc ▸ c.isIntegral_coe)
  · rintro ⟨e, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr e.isUnit, coeIdeal_top]

theorem span_eq_iff_unitRoot {m : ℕ} {z : L} {a : K}
    (hz : z ^ m = algebraMap K L a) :
    spanSingleton (𝓞 K)⁰ a = 1 ↔ UnitRoot K m z := by
  rw [span_one_iff]
  exact ⟨fun ⟨e, he⟩ => ⟨e, he ▸ hz⟩, fun ⟨e, he⟩ =>
    ⟨e, (algebraMap K L).injective (he.symm.trans hz)⟩⟩

theorem fibers {m : ℕ} (hm : m ≠ 0) {x y : L} {I J : (FI K)ˣ}
    (hx : Represents m x I) (hy : Represents m y J) :
    (I = J ↔ UnitRoot K m (x / y)) ∧
    (ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x / y / algebraMap K L c)) := by
  obtain ⟨a, ha, hI⟩ := hx
  obtain ⟨b, hb, hJ⟩ := hy
  have hxy : (x / y) ^ m = algebraMap K L (a / b) := by
    rw [div_pow, ha, hb, map_div₀]
  have hspan : spanSingleton (𝓞 K)⁰ (a / b) = (I / J : (FI K)ˣ).val ^ m := by
    rw [← spanSingleton_div_spanSingleton, hI, hJ, Units.val_div_eq_div_val, div_pow]
  constructor
  · rw [← span_eq_iff_unitRoot hxy, hspan]
    change I = J ↔ ((I / J) ^ m).val = (1 : (FI K)ˣ).val
    rw [Units.val_inj]
    simpa only [one_pow, div_eq_one] using
      ((ideal_pow_injective (K := K) hm).eq_iff (a := I / J) (b := 1)).symm
  · have hc : ∀ c : K, (x / y / algebraMap K L c) ^ m =
        algebraMap K L (a / b / c ^ m) := by
      intro c
      rw [div_pow, hxy, ← map_pow, ← map_div₀]
    have hprincipal : ClassGroup.mk K I = ClassGroup.mk K J ↔
        I / J ∈ (toPrincipalIdeal (𝓞 K) K).range := by
      rw [← div_eq_one, ← map_div, ← (ClassGroup.equiv K).injective.eq_iff,
        ClassGroup.equiv_mk, map_one]
      rw [canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl]
      exact QuotientGroup.eq_one_iff (I / J)
    rw [hprincipal]
    constructor
    · rintro ⟨c, hcI⟩
      refine ⟨c.val, c.ne_zero, (span_eq_iff_unitRoot (hc c.val)).mp ?_⟩
      rw [← spanSingleton_div_spanSingleton, hspan, ← spanSingleton_pow,
        ← coe_toPrincipalIdeal, hcI, div_self (pow_ne_zero _ (I / J).ne_zero)]
    · rintro ⟨c, hc0, hu⟩
      have hh := (span_eq_iff_unitRoot (hc c)).mpr hu
      rw [← spanSingleton_div_spanSingleton, hspan, ← spanSingleton_pow] at hh
      change (I / J).val ^ m / spanSingleton (𝓞 K)⁰ (Units.mk0 c hc0).val ^ m = 1 at hh
      rw [← coe_toPrincipalIdeal] at hh
      refine ⟨Units.mk0 c hc0, ideal_pow_injective hm (Units.ext ?_)⟩
      have hden := pow_ne_zero m (toPrincipalIdeal (𝓞 K) K (Units.mk0 c hc0)).ne_zero
      change ((toPrincipalIdeal (𝓞 K) K (Units.mk0 c hc0)).val ^ m) = (I / J).val ^ m
      simpa only [one_mul] using ((div_eq_iff hden).mp hh).symm

theorem root_exists [IsAlgClosed L] {m : ℕ} (hm : 0 < m) (I : (FI K)ˣ)
    (a : K) (ha : spanSingleton (𝓞 K)⁰ a = I.val ^ m) :
    ∃ x : L, x ^ m = algebraMap K L a ∧ Represents m x I := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hm
  exact ⟨x, hx, a, hx, ha⟩

theorem index_root [IsAlgClosed L] {p m : ℕ} (hm : 0 < m) (I : Index K p m) :
    ∃ x : L, Represents m x I.val := by
  obtain ⟨a, ha⟩ := I.property.2.2
  obtain ⟨x, _, hx⟩ := root_exists (L := L) hm I.val a ha
  exact ⟨x, hx⟩

theorem ideal_unique {m : ℕ} (hm : m ≠ 0) {x : L} {I J : (FI K)ˣ}
    (hI : Represents m x I) (hJ : Represents m x J) : I = J := by
  apply ((fibers hm hI hJ).1).mpr
  rw [div_self (represented_ne hm hI)]
  exact ⟨1, by simp⟩

theorem domain [IsAlgClosed L] {p m : ℕ} (hm : 0 < m) : Domain K L p m := by
  classical
  constructor
  · intro x
    constructor
    · rintro ⟨I, a, ha, hI⟩
      exact ⟨a, I.val, generator_ne hI, I.property.1, I.property.2.1, hI, ha⟩
    · rintro ⟨a, I, _, hI, hInv, ha, hx⟩
      exact ⟨⟨I, hI, hInv, a, ha⟩, a, hx, ha⟩
  · let q : ↥(radicals K L p m) → Index K p m := fun x => x.property.choose
    have hq : ∀ x, Represents m x.val (q x).val := fun x => x.property.choose_spec
    refine ⟨q, ?_, hq, ?_, ?_⟩
    · intro I
      obtain ⟨x, hx⟩ := index_root (L := L) hm I
      let z : ↥(radicals K L p m) := ⟨x, I, hx⟩
      exact ⟨z, Subtype.ext (ideal_unique hm.ne' (hq z) hx)⟩
    · intro x y
      exact Subtype.ext_iff.trans (fibers hm.ne' (hq x) (hq y)).1
    · intro x y
      exact Subtype.ext_iff.trans (fibers hm.ne' (hq x) (hq y)).2

end OMA.Aux_mo_471689

namespace OMA.Aux_mo_471689

open OMA.S_mo_471689 NumberField FractionalIdeal IntermediateField
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

omit [NumberField K] in
theorem away_mul {p : ℕ} {I J : FI K} (hI : Away p I) (hJ : Away p J) :
    Away p (I * J) := by
  obtain ⟨a, ha, haI⟩ := hI
  obtain ⟨b, hb, hbJ⟩ := hJ
  exact ⟨a * b, ha.mul_left hb, by simpa only [Nat.cast_mul] using mul_mem_mul haI hbJ⟩

noncomputable def index_mul {p m : ℕ} (I J : Index K p m) : Index K p m := by
  refine ⟨I.val * J.val, away_mul I.property.1 J.property.1, ?_, ?_⟩
  · rw [Units.val_mul, mul_inv]
    exact away_mul I.property.2.1 J.property.2.1
  · obtain ⟨a, ha⟩ := I.property.2.2
    obtain ⟨b, hb⟩ := J.property.2.2
    exact ⟨a * b, by rw [← spanSingleton_mul_spanSingleton, ha, hb, Units.val_mul, mul_pow]⟩

theorem represents_mul {m : ℕ} {I J : (FI K)ˣ} {x y : L}
    (hx : Represents m x I) (hy : Represents m y J) :
    Represents m (x * y) (I * J) := by
  obtain ⟨a, ha, hI⟩ := hx
  obtain ⟨b, hb, hJ⟩ := hy
  exact ⟨a * b, by rw [mul_pow, ha, hb, map_mul],
    by rw [Units.val_mul, mul_pow, ← hI, ← hJ, spanSingleton_mul_spanSingleton]⟩

section Extension

variable {T : Type} [Field T] [NumberField T] [Algebra K T] [Algebra T L]
  [IsScalarTower K T L]

theorem away_extend {p : ℕ} {I : FI K} (h : Away p I) :
    Away p (extendedHom T (𝓞 T) I) := by
  obtain ⟨d, hd, hdI⟩ := h
  refine ⟨d, hd, ?_⟩
  change (d : T) ∈ (extendedHom T (𝓞 T) I : Submodule (𝓞 T) T)
  rw [coe_extendedHom_eq_span, ← map_natCast (algebraMap K T)]
  exact Submodule.subset_span ⟨d, hdI, rfl⟩

theorem extend_span (a : K) :
    extendedHom T (𝓞 T) (spanSingleton (𝓞 K)⁰ a) =
      spanSingleton (𝓞 T)⁰ (algebraMap K T a) := by
  rw [extendedHom_spanSingleton]
  congr 1
  have he : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 T)) =
      algebraMap K T := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro z
    rw [IsFractionRing.map, IsLocalization.map_eq]
    exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 T) T z).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 K) K T z)
  rw [he]

theorem extend_generator {p m : ℕ} {I : (FI K)ˣ} {a : K}
    (ha : spanSingleton (𝓞 K)⁰ a = I.val ^ m) :
    spanSingleton (𝓞 T)⁰ (algebraMap K T a ^ p) =
      (extendedHom T (𝓞 T) I.val) ^ (m * p) := by
  rw [← spanSingleton_pow, ← extend_span, ha, map_pow, pow_mul]

noncomputable def extend_index {p m : ℕ} (I : Index K p m) : Index T p (m * p) := by
  let j := Units.map (extendedHom T (𝓞 T)).toMonoidHom I.val
  refine ⟨j, away_extend I.property.1, ?_, ?_⟩
  · rw [← Units.val_inv_eq_inv_val]
    dsimp only [j]
    rw [← map_inv]
    exact away_extend (by simpa only [Units.val_inv_eq_inv_val] using I.property.2.1)
  · obtain ⟨a, ha⟩ := I.property.2.2
    exact ⟨algebraMap K T a ^ p, extend_generator ha⟩

theorem extend_represents {p m : ℕ} {I : Index K p m} {x : L}
    (hx : Represents m x I.val) : Represents (m * p) x (extend_index (T := T) I).val := by
  obtain ⟨a, ha, hI⟩ := hx
  refine ⟨algebraMap K T a ^ p, ?_, extend_generator hI⟩
  rw [pow_mul, ha, map_pow, IsScalarTower.algebraMap_apply K T L]

end Extension

variable {F : Type} [Field F] [Algebra F L]

theorem fixes_base {E : IntermediateField F L} (h : AutF E) {x : L}
    (hx : x ∈ E) (hr : ∃ b : F, algebraMap F L b = x) :
    (h ⟨x, hx⟩ : L) = x := by
  obtain ⟨b, hb⟩ := hr
  have he : (⟨x, hx⟩ : E) = algebraMap F E b := Subtype.ext hb.symm
  rw [he, AlgEquiv.commutes]
  exact hb

theorem layer_normal [Normal F L] {p m : ℕ}
    (base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a) :
    Normal F ↥(layer K F L p m) := by
  apply normal_iff_forall_map_le.mpr
  intro σ
  apply map_le_iff_le_comap.mpr
  apply adjoin_le_iff.mpr
  intro x hx
  change σ x ∈ layer K F L p m
  apply subset_adjoin
  obtain ⟨I, a, ha, hI⟩ := hx
  obtain ⟨b, hb⟩ := base a
  exact ⟨I, a, by rw [← map_pow, ha, ← hb, σ.commutes], hI⟩

noncomputable def restrict_hom {D U : IntermediateField F L} (i : D ≤ U)
    [Normal F D] : AutF U →* AutF D := by
  letI : Algebra D U := (inclusion i).toRingHom.toAlgebra
  letI : IsScalarTower F D U := IsScalarTower.of_algebraMap_eq fun b =>
    ((inclusion i).commutes b).symm
  exact AlgEquiv.restrictNormalHom D

theorem restrict_commutes {D U : IntermediateField F L} (i : D ≤ U)
    [Normal F D] (g : AutF U) (x : D) :
    inclusion i (restrict_hom i g x) = g (inclusion i x) := by
  let : Algebra D U := (inclusion i).toRingHom.toAlgebra
  let : IsScalarTower F D U := IsScalarTower.of_algebraMap_eq fun b =>
    ((inclusion i).commutes b).symm
  exact g.restrictNormal_commutes D x

theorem restrict_surjective {D U : IntermediateField F L} (i : D ≤ U)
    [Normal F D] [Normal F U] : Function.Surjective (restrict_hom i) := by
  let : Algebra D U := (inclusion i).toRingHom.toAlgebra
  let : IsScalarTower F D U := IsScalarTower.of_algebraMap_eq fun b =>
    ((inclusion i).commutes b).symm
  exact AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := ↥D) (↥U)

end OMA.Aux_mo_471689

namespace OMA.Aux_mo_471689

open OMA.S_mo_471689 NumberField FractionalIdeal IntermediateField
open scoped nonZeroDivisors

variable {K L F : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [Field F] [Algebra F L]

theorem quotient_in_base {m : ℕ} (hm : m ≠ 0)
    (base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
    (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)
    {I J : (FI K)ˣ} {x y : L} (hx : Represents m x I) (hy : Represents m y J)
    (hc : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ b : F, algebraMap F L b = x / y := by
  obtain ⟨c, hc0, hu⟩ := (fibers hm hx hy).2.mp hc
  obtain ⟨b, hb⟩ := units _ hu
  obtain ⟨d, hd⟩ := base c
  exact ⟨b * d, by rw [map_mul, hb, hd,
    div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).mpr hc0)]⟩

theorem ratio_equal {D : IntermediateField F L} (h : AutF D) (x y : D)
    (hx : (x : L) ≠ 0) (hy : (y : L) ≠ 0)
    (hxy : ∃ b : F, algebraMap F L b = (x : L) / (y : L)) :
    (h x : L) / (x : L) = (h y : L) / (y : L) := by
  have he := fixes_base h (D.div_mem x.property y.property) hxy
  change (h (x / y) : L) = (x : L) / (y : L) at he
  rw [map_div₀] at he
  change (h x : L) / (h y : L) = (x : L) / (y : L) at he
  have hy' : (h y : L) ≠ 0 := by
    exact (_root_.map_ne_zero D.val).mpr
      ((_root_.map_ne_zero h).mpr (fun hn => hy (congrArg Subtype.val hn)))
  exact (div_eq_div_iff hx hy).mpr ((div_eq_div_iff hy' hy).mp he |>.trans (mul_comm _ _))

theorem ratio_pow {D : IntermediateField F L} (h : AutF D) (x : D) {m : ℕ}
    (hx : (x : L) ≠ 0) (hp : ∃ b : F, algebraMap F L b = (x : L) ^ m) :
    ((h x : L) / (x : L)) ^ m = 1 := by
  have hm : (x : L) ^ m ∈ D := (x ^ m).property
  have he := fixes_base h hm hp
  change (h (x ^ m) : L) = (x : L) ^ m at he
  rw [map_pow] at he
  change (h x : L) ^ m = (x : L) ^ m at he
  rw [div_pow, he, div_self (pow_ne_zero _ hx)]

theorem ratio_mul_aut {D : IntermediateField F L} (g h : AutF D) (x : D)
    (hx : (x : L) ≠ 0) (hr : ∃ b : F, algebraMap F L b = (h x : L) / (x : L)) :
    ((g * h) x : L) / (x : L) =
      ((g x : L) / (x : L)) * ((h x : L) / (x : L)) := by
  obtain ⟨b, hb⟩ := hr
  have he : h x = algebraMap F D b * x := by
    apply Subtype.ext
    change (h x : L) = algebraMap F L b * (x : L)
    rw [hb, div_mul_cancel₀ _ hx]
  calc
    ((g * h) x : L) / (x : L) = (algebraMap F L b * (g x : L)) / (x : L) := by
      rw [AlgEquiv.mul_apply, he, map_mul, AlgEquiv.commutes]
      rfl
    _ = ((g x : L) / (x : L)) * ((h x : L) / (x : L)) := by
      rw [mul_div_assoc, hb, mul_comm]

theorem ratio_mul_root {D : IntermediateField F L} (h : AutF D) (x y : D) :
    (h (x * y) : L) / ((x : L) * (y : L)) =
      ((h x : L) / (x : L)) * ((h y : L) / (y : L)) := by
  rw [map_mul]
  change ((h x : L) * (h y : L)) / ((x : L) * (y : L)) = _
  exact mul_div_mul_comm _ _ _ _

theorem pairings [IsAlgClosed L] [Normal F L] {p m : ℕ} (hm : 0 < m)
    (base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
    (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)
    (U : IntermediateField F L) [Normal F U] (i : layer K F L p m ≤ U) :
    Pairs K p m U := by
  classical
  let D := layer K F L p m
  let : Normal F D := layer_normal base
  let r : AutF U →* AutF D := restrict_hom i
  let index (C : Classes K p m) : Index K p m := C.property.choose
  have hindex (C : Classes K p m) : cls (index C) = C :=
    Subtype.ext C.property.choose_spec
  let root (C : Classes K p m) : L := (index_root (L := L) hm (index C)).choose
  have hroot (C : Classes K p m) : Represents m (root C) (index C).val :=
    (index_root (L := L) hm (index C)).choose_spec
  have memD {I : Index K p m} {x : L} (hx : Represents m x I.val) : x ∈ D :=
    subset_adjoin F _ ⟨I, hx⟩
  let X (C : Classes K p m) : D := ⟨root C, memD (hroot C)⟩
  have hpow {I : Index K p m} {x : L} (hx : Represents m x I.val) :
      ∃ b : F, algebraMap F L b = x ^ m := by
    obtain ⟨a, ha, _⟩ := hx
    rw [ha]
    exact base a
  let Q (h : AutF D) (C : Classes K p m) : Mu L m :=
    ⟨(h (X C) : L) / root C,
      ratio_pow h (X C) (represented_ne hm.ne' (hroot C)) (hpow (hroot C))⟩
  have eval (h : AutF D) (I : Index K p m) (x : L) (hx : Represents m x I.val) :
      (Q h (cls I)).val = (h ⟨x, memD hx⟩ : L) / x := by
    apply ratio_equal h (X (cls I)) ⟨x, memD hx⟩
      (represented_ne hm.ne' (hroot (cls I))) (represented_ne hm.ne' hx)
    apply quotient_in_base hm.ne' base units (hroot (cls I)) hx
    exact congrArg Subtype.val (hindex (cls I))
  refine ⟨i, r, restrict_surjective i, restrict_commutes i,
    fun g I => Q (r g) (cls I), Q, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro I x hx
    refine ⟨memD hx, ?_, fun h => eval h I x hx⟩
    intro g
    rw [eval (r g) I x hx]
    have he := congrArg Subtype.val (restrict_commutes i g (⟨x, memD hx⟩ : D))
    exact congrArg (fun z : L => z / x) he
  · intro g h C
    have hu : UnitRoot K m ((h (X C) : L) / (X C : L)) :=
      ⟨1, (Q h C).property.trans (by simp)⟩
    exact ratio_mul_aut g h (X C) (represented_ne hm.ne' (hroot C)) (units _ hu)
  · intro I J
    let H := index_mul I J
    refine ⟨H, rfl, ?_, ?_⟩
    · change ClassGroup.mk K (I.val * J.val) = ClassGroup.mk K I.val * ClassGroup.mk K J.val
      exact map_mul (ClassGroup.mk K) _ _
    · intro h
      obtain ⟨x, hx⟩ := index_root (L := L) hm I
      obtain ⟨y, hy⟩ := index_root (L := L) hm J
      have hxy : Represents m (x * y) H.val := represents_mul hx hy
      rw [eval h H (x * y) hxy, eval h I x hx, eval h J y hy]
      exact ratio_mul_root h (⟨x, memD hx⟩ : D) (⟨y, memD hy⟩ : D)

end OMA.Aux_mo_471689

open OMA.S_mo_471689 OMA.Aux_mo_471689 NumberField FractionalIdeal IntermediateField
open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_471689.main := by
  intro K L _ _ _ _ F T _ _ _ _ _ _ _ _ _ _ _ p n hp units
  dsimp only
  have hm : 0 < p ^ n := pow_pos hp.pos _
  have hn : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have baseT (t : T) : ∃ b : F, algebraMap F L b = algebraMap T L t :=
    ⟨algebraMap T F t, (IsScalarTower.algebraMap_apply T F L t).symm⟩
  have baseK (a : K) : ∃ b : F, algebraMap F L b = algebraMap K L a := by
    rw [IsScalarTower.algebraMap_apply K T L]
    exact baseT _
  have extend (I : Index K p (p ^ n)) :
      ∃ J : Index T p (p ^ (n + 1)), J.val.val = extendedHom T (𝓞 T) I.val.val ∧
        ∀ x : L, Represents (p ^ n) x I.val → Represents (p ^ (n + 1)) x J.val := by
    rw [pow_succ]
    exact ⟨extend_index I, rfl, fun _ hx => extend_represents hx⟩
  have hsub : radicals K L p (p ^ n) ⊆ radicals T L p (p ^ (n + 1)) := by
    rintro x ⟨I, hx⟩
    obtain ⟨J, _, hJ⟩ := extend I
    exact ⟨J, hJ x hx⟩
  refine ⟨?_, fun _ _ _ _ hx hy => fibers hm.ne' hx hy, root_exists hm,
    domain hm, domain hn, ?_, ?_, hsub, ?_⟩
  · intro u a hu hui huinv h
    have ha : a ≠ 0 := by
      intro hz
      exact pow_ne_zero (p ^ n) hu (h.trans (by rw [hz, map_zero]))
    apply integral_unit ha
    · exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp (h ▸ hui.pow _)
    · apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      rw [map_inv₀, ← h, ← inv_pow]
      exact huinv.pow _
  · intro C
    obtain ⟨I, hI⟩ := C.property
    obtain ⟨x, hx⟩ := index_root (L := L) hm I
    exact ⟨I, x, Subtype.ext hI, hx⟩
  · intro I
    refine ⟨?_, extend I⟩
    change ClassGroup.mk K I.val ^ (p ^ n) = 1
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    obtain ⟨a, ha⟩ := I.property.2.2
    exact ⟨⟨a, by rw [← coe_spanSingleton (𝓞 K)⁰ a]; exact congrArg FractionalIdeal.coeToSubmodule ha.symm⟩⟩
  · let : Normal F ↥(layer T F L p (p ^ (n + 1))) := layer_normal baseT
    exact pairings hm baseK units _ (adjoin.mono F _ _ hsub)
