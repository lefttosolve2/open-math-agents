import OMAStatements.S_mo_238809
import Mathlib

namespace MO238809

noncomputable section

open Filter Set Topology TopologicalSpace
open scoped Cardinal Polynomial Uniformity

/-! ### Part 1: Ordered abelian group `Γ = ℕ →₀ ℤ` with max-index order -/

structure Gamma where
  val : ℕ →₀ ℤ

namespace Gamma

lemma ext {a b : Gamma} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

lemma ext_iff {a b : Gamma} : a = b ↔ a.val = b.val :=
  ⟨congrArg Gamma.val, Gamma.ext⟩

instance : Zero Gamma := ⟨⟨0⟩⟩
instance : Add Gamma := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg Gamma := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub Gamma := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul ℕ Gamma := ⟨fun n a => ⟨n • a.val⟩⟩
instance : SMul ℤ Gamma := ⟨fun n a => ⟨n • a.val⟩⟩

@[simp] lemma zero_val : (0 : Gamma).val = 0 := rfl
@[simp] lemma add_val (a b : Gamma) : (a + b).val = a.val + b.val := rfl
@[simp] lemma neg_val (a : Gamma) : (-a).val = -a.val := rfl
@[simp] lemma sub_val (a b : Gamma) : (a - b).val = a.val - b.val := rfl
@[simp] lemma nsmul_val (n : ℕ) (a : Gamma) : (n • a).val = n • a.val := rfl
@[simp] lemma zsmul_val (n : ℤ) (a : Gamma) : (n • a).val = n • a.val := rfl

instance : AddCommGroup Gamma where
  add_assoc a b c := Gamma.ext (by ext k; simp [add_assoc])
  zero_add a := Gamma.ext (by ext k; simp)
  add_zero a := Gamma.ext (by ext k; simp)
  nsmul := (· • ·)
  nsmul_zero a := Gamma.ext (by ext k; simp)
  nsmul_succ n a := Gamma.ext (by ext k; simp [add_nsmul, add_comm])
  zsmul := (· • ·)
  zsmul_zero' a := Gamma.ext (by ext k; simp)
  zsmul_succ' n a := Gamma.ext (by ext k; simp [add_zsmul, add_comm])
  zsmul_neg' n a := Gamma.ext (by ext k; simp [neg_add_rev, add_comm, add_mul])
  neg_add_cancel a := Gamma.ext (by ext k; simp)
  add_comm a b := Gamma.ext (by ext k; simp [add_comm])
  sub_eq_add_neg a b := Gamma.ext (by ext k; simp [sub_eq_add_neg])

def ltRel (a b : Gamma) : Prop :=
  ∃ m : ℕ, (∀ k, m < k → a.val k = b.val k) ∧ a.val m < b.val m

lemma ltRel_irrefl (a : Gamma) : ¬ ltRel a a := by
  rintro ⟨m, _, hm⟩
  exact lt_irrefl _ hm

lemma ltRel_trans {a b c : Gamma} (hab : ltRel a b) (hbc : ltRel b c) : ltRel a c := by
  rcases hab with ⟨m₁, h₁, hm₁⟩
  rcases hbc with ⟨m₂, h₂, hm₂⟩
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · refine ⟨m₂, fun k hk => ?_, ?_⟩
    · rw [h₁ k (hlt.trans hk), h₂ k hk]
    · rw [h₁ m₂ hlt]; exact hm₂
  · refine ⟨m₁, fun k hk => (h₁ k hk).trans (h₂ k hk), hm₁.trans hm₂⟩
  · refine ⟨m₁, fun k hk => ?_, ?_⟩
    · rw [h₁ k hk, h₂ k (hgt.trans hk)]
    · rw [← h₂ m₁ hgt]; exact hm₁

lemma ltRel_asymm {a b : Gamma} (h : ltRel a b) : ¬ ltRel b a :=
  fun h' => ltRel_irrefl a (ltRel_trans h h')

lemma ltRel_trichotomy (a b : Gamma) : a = b ∨ ltRel a b ∨ ltRel b a := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    let S : Finset ℕ := (a.val.support ∪ b.val.support).filter (fun k => a.val k ≠ b.val k)
    have hS : S.Nonempty := by
      have : ∃ k, a.val k ≠ b.val k := by
        by_contra h
        push Not at h
        exact hab (Gamma.ext (Finsupp.ext h))
      rcases this with ⟨k, hk⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨?_, hk⟩⟩
      by_cases ha : a.val k = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa [← ha, ne_comm]))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_ne : a.val m ≠ b.val m := (Finset.mem_filter.mp hm_mem).2
    have hgt : ∀ k, m < k → a.val k = b.val k := by
      intro k hk
      by_contra hne
      have hkS : k ∈ S := by
        refine Finset.mem_filter.mpr ⟨?_, hne⟩
        by_cases ha : a.val k = 0
        · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa [← ha, ne_comm]))
        · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha)
      exact (Finset.le_max' S k hkS).not_gt hk
    rcases lt_or_gt_of_ne hm_ne with hlt | hlt
    · exact Or.inl ⟨m, hgt, hlt⟩
    · exact Or.inr ⟨m, fun k hk => (hgt k hk).symm, hlt⟩

instance : LinearOrder Gamma where
  le a b := a = b ∨ ltRel a b
  lt := ltRel
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (ltRel_trans hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact ltRel_irrefl _ h
      · exact ltRel_asymm h h'
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd hba (ltRel_asymm hab)
  le_total a b := by
    rcases ltRel_trichotomy a b with rfl | h | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _

instance : IsOrderedAddMonoid Gamma where
  add_le_add_left a b hab c := by
    rcases hab with rfl | ⟨m, hgt, hm⟩
    · exact le_rfl
    · right
      refine ⟨m, fun k hk => ?_, ?_⟩
      · simp [hgt k hk]
      · simp [hm]

instance : IsOrderedCancelAddMonoid Gamma := inferInstance

def e (k : ℕ) : Gamma := ⟨Finsupp.single k 1⟩

lemma e_pos (k : ℕ) : (0 : Gamma) < e k := by
  refine ⟨k, fun j hj => ?_, ?_⟩
  · simp [e, (ne_of_gt hj).symm]
  · simp [e]

lemma nsmul_e_lt_e_succ (k n : ℕ) : n • e k < e (k + 1) := by
  refine ⟨k + 1, fun j hj => ?_, ?_⟩
  · have h1 : k ≠ j := by omega
    have h2 : k + 1 ≠ j := by omega
    simp [e, h1, h2]
  · simp [e]

lemma exists_neg_e_lt (γ : Gamma) : ∃ k : ℕ, -e k < γ := by
  let k := γ.val.support.sup id + 1
  refine ⟨k, k, fun j hj => ?_, ?_⟩
  · have hjk : k ≠ j := by omega
    have hj_not : j ∉ γ.val.support := fun h => by
      have : j ≤ γ.val.support.sup id := Finset.le_sup (f := id) h
      omega
    simp [e, hjk, Finsupp.notMem_support_iff.mp hj_not]
  · have hk_not : k ∉ γ.val.support := fun h => by
      have : k ≤ γ.val.support.sup id := Finset.le_sup (f := id) h
      omega
    simp [e, Finsupp.notMem_support_iff.mp hk_not]

end Gamma

/-! ### Part 2: Countable valued field `F0 ⊆ HahnSeries Gamma ℚ` and its algebraic closure `K0` -/

abbrev H := HahnSeries Gamma ℚ

def tH (k : ℕ) : H := HahnSeries.single (Gamma.e k) 1

lemma tH_ne_zero (k : ℕ) : tH k ≠ 0 := by
  simp [tH]

lemma tH_order (k : ℕ) : (tH k).order = Gamma.e k := by
  simp [tH, HahnSeries.order_single (one_ne_zero : (1 : ℚ) ≠ 0)]

def evalH : MvPolynomial ℕ ℚ →+* H :=
  MvPolynomial.eval₂Hom (HahnSeries.C : ℚ →+* H) tH

def F0 : Subfield H where
  carrier := {x : H | ∃ p q : MvPolynomial ℕ ℚ, evalH q ≠ 0 ∧ x = evalH p / evalH q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hq₁ hq₂
    · rw [map_add, map_mul, map_mul, map_mul]
      field_simp [hq₁, hq₂]
  neg_mem' := by
    rintro x ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, ← neg_div]⟩
  mul_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    simp only [map_mul]
    ring
  inv_mem' := by
    rintro x ⟨p, q, hq, rfl⟩
    by_cases hp : evalH p = 0
    · exact ⟨0, 1, by simp, by simp [hp]⟩
    · exact ⟨q, p, hp, by rw [inv_div]⟩

lemma tH_mem_F0 (k : ℕ) : tH k ∈ F0 :=
  ⟨MvPolynomial.X k, 1, by simp, by simp [evalH]⟩

def tF0 (k : ℕ) : F0 := ⟨tH k, tH_mem_F0 k⟩

instance : CharZero H := by
  refine ⟨fun a b h => ?_⟩
  have h0 : ((a : H)).coeff 0 = ((b : H)).coeff 0 := congrArg (fun x : H => x.coeff 0) h
  have hcast : ∀ n : ℕ, ((n : H)).coeff 0 = (n : ℚ) := by
    intro n
    have : (n : H) = HahnSeries.C (n : ℚ) := by simp
    rw [this, HahnSeries.C_apply]
    simp
  rw [hcast, hcast] at h0
  exact Nat.cast_injective h0

instance : CharZero F0 := by
  refine ⟨fun a b h => ?_⟩
  exact Nat.cast_injective (R := H) (congrArg Subtype.val h)

instance : Countable (MvPolynomial ℕ ℚ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (MvPolynomial.cardinalMk_le_max (σ := ℕ) (R := ℚ)).trans (by simp)

instance : Countable F0 := by
  let f : MvPolynomial ℕ ℚ × MvPolynomial ℕ ℚ → H := fun pq => evalH pq.1 / evalH pq.2
  have hsub : (F0 : Set H) ⊆ Set.range f := by
    rintro x ⟨p, q, _, rfl⟩
    exact ⟨(p, q), rfl⟩
  exact ((Set.countable_range f).mono hsub).to_subtype

lemma order_inv_eq_neg {x : H} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h1 : (x * x⁻¹).order = x.order + x⁻¹.order :=
    HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

def V_F0 : ValuationSubring F0 :=
  ValuationSubring.ofSubring
    { carrier := {x : F0 | x.1 = 0 ∨ (0 : Gamma) ≤ x.1.order}
      one_mem' := Or.inr (by simp [HahnSeries.order_one])
      zero_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · left; simp [hx]
        · left; simp [hx]
        · left; simp [hy]
        · by_cases hx0 : x.1 = 0
          · left; simp [hx0]
          · by_cases hy0 : y.1 = 0
            · left; simp [hy0]
            · right
              change (0 : Gamma) ≤ (x.1 * y.1).order
              rw [HahnSeries.order_mul hx0 hy0]
              exact add_nonneg hx hy
      add_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · left; simp [hx, hy]
        · right; simpa [hx] using hy
        · right; simpa [hy] using hx
        · by_cases hxy : (x + y).1 = 0
          · exact Or.inl hxy
          · right
            exact (le_min hx hy).trans (HahnSeries.min_order_le_order_add hxy)
      neg_mem' := by
        rintro x (hx | hx)
        · left; simp [hx]
        · right; change (0 : Gamma) ≤ (-x.1).order; rwa [HahnSeries.order_neg] }
    (fun x => by
      by_cases hx0 : x.1 = 0
      · exact Or.inl (Or.inl hx0)
      · rcases le_total (0 : Gamma) x.1.order with h | h
        · exact Or.inl (Or.inr h)
        · right; right
          change (0 : Gamma) ≤ (x.1⁻¹).order
          rw [order_inv_eq_neg hx0]
          exact neg_nonneg.mpr h)

lemma mem_V_F0_iff (x : F0) : x ∈ V_F0 ↔ x.1 = 0 ∨ (0 : Gamma) ≤ x.1.order :=
  ValuationSubring.mem_ofSubring _ _ x

abbrev K0 := AlgebraicClosure F0

instance : Countable K0 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max F0 K0
  have h2 : #F0 ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  exact h1.trans (max_le h2 le_rfl)

lemma exists_V0 :
    ∃ V : ValuationSubring K0, V_F0.toLocalSubring.map (algebraMap F0 K0) ≤ V.toLocalSubring :=
  (V_F0.toLocalSubring.map (algebraMap F0 K0)).exists_le_valuationSubring

def V0 : ValuationSubring K0 := exists_V0.choose

lemma V0_dominates : V_F0.toLocalSubring.map (algebraMap F0 K0) ≤ V0.toLocalSubring :=
  exists_V0.choose_spec

abbrev G0 := V0.ValueGroup

def v0 : Valuation K0 G0 := V0.valuation

lemma v0_algebraMap_le_one_iff (x : F0) : v0 (algebraMap F0 K0 x) ≤ 1 ↔ x ∈ V_F0 := by
  rw [show v0 (algebraMap F0 K0 x) ≤ 1 ↔ algebraMap F0 K0 x ∈ V0 from
    ValuationSubring.valuation_le_one_iff V0 _]
  constructor
  · intro hxV0
    by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx V_F0.zero_mem
    have hxinv : x⁻¹ ∈ V_F0 := (V_F0.2 x).resolve_left hx
    have hmap_mem : algebraMap F0 K0 x⁻¹ ∈ (V_F0.toLocalSubring.map (algebraMap F0 K0)).toSubring :=
      ⟨x⁻¹, hxinv, rfl⟩
    have hunit_V0 : IsUnit (⟨algebraMap F0 K0 x⁻¹, V0_dominates.1 hmap_mem⟩ : V0.toSubring) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F0 K0 x, hxV0⟩, Subtype.ext ?_⟩
      change algebraMap F0 K0 x⁻¹ * algebraMap F0 K0 x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hunit_map : IsUnit (⟨algebraMap F0 K0 x⁻¹, hmap_mem⟩ :
        (V_F0.toLocalSubring.map (algebraMap F0 K0)).toSubring) :=
      V0_dominates.2.1 _ hunit_V0
    obtain ⟨⟨y, hy_mem⟩, hy_eq⟩ := isUnit_iff_exists_inv.mp hunit_map
    rcases hy_mem with ⟨z, hz_V, rfl⟩
    have hmul : algebraMap F0 K0 (x⁻¹ * z) = algebraMap F0 K0 1 := by
      simpa [Subtype.ext_iff, map_mul] using hy_eq
    have hxz : x⁻¹ * z = 1 := (algebraMap F0 K0).injective hmul
    have hz_eq : z = x := by
      calc z = x * (x⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hxz, mul_one]
    exact hx (hz_eq ▸ hz_V)
  · intro hx
    exact V0_dominates.1 ⟨x, hx, rfl⟩

lemma v0_algebraMap_lt_one_iff (x : F0) :
    v0 (algebraMap F0 K0 x) < 1 ↔ x.1 = 0 ∨ (0 : Gamma) < x.1.order := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [v0]
  · have hx1 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hne : algebraMap F0 K0 x ≠ 0 := by simpa using hx0
    have hlt_iff : v0 (algebraMap F0 K0 x) < 1 ↔ ¬ (v0 (algebraMap F0 K0 x⁻¹) ≤ 1) := by
      rw [map_inv₀, map_inv₀, not_le]
      constructor
      · intro h
        exact (one_lt_inv₀ (v0.pos_iff.mpr hne)).mpr h
      · intro h
        have h' := inv_lt_one_of_one_lt₀ h
        simpa using h'
    rw [hlt_iff, v0_algebraMap_le_one_iff, mem_V_F0_iff]
    have hxinv1 : (x⁻¹).1 ≠ 0 := inv_ne_zero hx1
    simp only [hx1, false_or, hxinv1, not_le]
    change (x.1⁻¹).order < 0 ↔ 0 < x.1.order
    rw [order_inv_eq_neg hx1, neg_lt_zero]

lemma v0_algebraMap_lt_iff {x y : F0} (hx : x ≠ 0) (hy : y ≠ 0) :
    v0 (algebraMap F0 K0 x) < v0 (algebraMap F0 K0 y) ↔ y.1.order < x.1.order := by
  have hy' : v0 (algebraMap F0 K0 y) ≠ 0 := v0.ne_zero_iff.mpr (by simpa using hy)
  have hy_pos : 0 < v0 (algebraMap F0 K0 y) := zero_lt_iff.mpr hy'
  have hdiv : v0 (algebraMap F0 K0 (x * y⁻¹)) = v0 (algebraMap F0 K0 x) / v0 (algebraMap F0 K0 y) := by
    rw [map_mul, map_inv₀, map_mul, map_inv₀, div_eq_mul_inv]
  rw [← div_lt_one₀ hy_pos, ← hdiv, v0_algebraMap_lt_one_iff]
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hy1 : y.1 ≠ 0 := fun h => hy (Subtype.ext h)
  have hxy1 : (x * y⁻¹).1 ≠ 0 := mul_ne_zero hx1 (inv_ne_zero hy1)
  simp only [hxy1, false_or]
  change (0 : Gamma) < (x.1 * y.1⁻¹).order ↔ y.1.order < x.1.order
  rw [HahnSeries.order_mul hx1 (inv_ne_zero hy1), order_inv_eq_neg hy1, ← sub_eq_add_neg, sub_pos]

def tK0 (k : ℕ) : K0 := algebraMap F0 K0 (tF0 k)

def γ (k : ℕ) : G0 := v0 (tK0 k)

lemma tF0_ne_zero (k : ℕ) : tF0 k ≠ 0 := fun h =>
  tH_ne_zero k (congrArg Subtype.val h)

lemma tK0_ne_zero (k : ℕ) : tK0 k ≠ 0 := by
  simpa [tK0] using tF0_ne_zero k

lemma γ_pos (k : ℕ) : 0 < γ k :=
  v0.pos_iff.mpr (tK0_ne_zero k)

lemma γ_ne_zero (k : ℕ) : γ k ≠ 0 :=
  (γ_pos k).ne'

lemma γ_lt_one (k : ℕ) : γ k < 1 := by
  rw [γ, tK0, v0_algebraMap_lt_one_iff]
  right
  change (0 : Gamma) < (tH k).order
  rw [tH_order]
  exact Gamma.e_pos k

lemma tH_pow_order (k n : ℕ) : ((tH k) ^ n).order = n • Gamma.e k := by
  induction n with
  | zero => simp [HahnSeries.order_one]
  | succ m ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m (tH_ne_zero k)) (tH_ne_zero k),
      ih, tH_order, add_nsmul, one_nsmul]

lemma γ_succ_lt_pow (k n : ℕ) : γ (k + 1) < (γ k) ^ n := by
  have hpow : (γ k) ^ n = v0 (algebraMap F0 K0 (tF0 k ^ n)) := by
    simp [γ, tK0]
  rw [hpow, γ, tK0, v0_algebraMap_lt_iff (tF0_ne_zero (k + 1)) (pow_ne_zero n (tF0_ne_zero k))]
  change ((tH k) ^ n).order < (tH (k + 1)).order
  rw [tH_order, tH_pow_order]
  exact Gamma.nsmul_e_lt_e_succ k n

lemma γ_strictAnti : StrictAnti γ :=
  strictAnti_nat_of_succ_lt fun k => by simpa using γ_succ_lt_pow k 1

lemma γ_antitone : Antitone γ := γ_strictAnti.antitone

lemma exists_v0_lt_inv_γ_of_F0 (a : F0) : ∃ k : ℕ, v0 (algebraMap F0 K0 a) < (γ k)⁻¹ := by
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    rw [ha, map_zero, map_zero]
    exact inv_pos.mpr (γ_pos 0)
  · obtain ⟨k, hk⟩ := Gamma.exists_neg_e_lt a.1.order
    refine ⟨k, ?_⟩
    have hinv : (γ k)⁻¹ = v0 (algebraMap F0 K0 (tF0 k)⁻¹) := by
      simp [γ, tK0]
    rw [hinv, v0_algebraMap_lt_iff ha (inv_ne_zero (tF0_ne_zero k))]
    change ((tH k)⁻¹).order < a.1.order
    rwa [order_inv_eq_neg (tH_ne_zero k), tH_order]

lemma val_sum_lt {ι R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (s : Finset ι) (f : ι → R) {b : Γ₀} (hb : 0 < b)
    (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v.map_add _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma root_val_lt_of_coeff_lt {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (P : L[X]) (hP : P.Monic) (B : Γ₀) (hB : 1 < B)
    (hcoeff : ∀ i < P.natDegree, v (P.coeff i) < B) {r : L} (hr : P.eval r = 0) :
    v r < B := by
  by_contra hge
  push Not at hge
  have h1 : (1 : Γ₀) < v r := hB.trans_le hge
  have h0 : 0 < v r := zero_lt_one.trans h1
  have hsum_eq : r ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i = 0 := by
    have := Polynomial.eval_eq_sum_range (p := P) r
    rw [Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_comm] at this
    rw [← this, hr]
  have hterm : ∀ i ∈ Finset.range P.natDegree, v (P.coeff i * r ^ i) < v (r ^ P.natDegree) := by
    intro i hi
    have hid : i < P.natDegree := Finset.mem_range.mp hi
    rw [map_mul, map_pow, map_pow]
    calc v (P.coeff i) * v r ^ i
        < B * v r ^ i := by
          have := pow_pos h0 i
          have := hcoeff i hid
          gcongr
      _ ≤ v r * v r ^ i := by gcongr
      _ = v r ^ (i + 1) := by rw [pow_succ']
      _ ≤ v r ^ P.natDegree := pow_le_pow_right₀ h1.le hid
  have hlt : v (∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i) < v (r ^ P.natDegree) :=
    val_sum_lt v _ _ (by rw [map_pow]; exact pow_pos h0 _) hterm
  have heq : v (r ^ P.natDegree) = v (∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i) := by
    have : r ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i) :=
      eq_neg_of_add_eq_zero_left hsum_eq
    rw [this, Valuation.map_neg]
  exact hlt.ne heq.symm

lemma exists_v0_lt_inv_γ (y : K0) : ∃ k : ℕ, v0 y < (γ k)⁻¹ := by
  let P : F0[X] := minpoly F0 y
  have hP_int : IsIntegral F0 y := Algebra.IsIntegral.isIntegral y
  have hP_monic : P.Monic := minpoly.monic hP_int
  have hP_eval : (P.map (algebraMap F0 K0)).eval y = 0 := by
    have h := minpoly.aeval F0 y
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
  choose f hf using fun i : Fin P.natDegree => exists_v0_lt_inv_γ_of_F0 (P.coeff i.1)
  let k : ℕ := Finset.univ.sup f
  refine ⟨k, root_val_lt_of_coeff_lt v0 (P.map (algebraMap F0 K0))
    (hP_monic.map _) (γ k)⁻¹ ((one_lt_inv₀ (γ_pos k)).mpr (γ_lt_one k)) ?_ hP_eval⟩
  intro i hi
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F0 K0).injective] at hi
  rw [Polynomial.coeff_map]
  have hle : f ⟨i, hi⟩ ≤ k := Finset.le_sup (Finset.mem_univ (⟨i, hi⟩ : Fin P.natDegree))
  exact (hf ⟨i, hi⟩).trans_le (inv_anti₀ (γ_pos k) (γ_antitone hle))

lemma exists_γ_lt_v0 {x : K0} (hx : x ≠ 0) : ∃ k : ℕ, γ k < v0 x := by
  obtain ⟨k, hk⟩ := exists_v0_lt_inv_γ x⁻¹
  refine ⟨k, ?_⟩
  rw [map_inv₀] at hk
  have hx0 : 0 < v0 x := v0.pos_iff.mpr hx
  have := (inv_lt_inv₀ (inv_pos.mpr (γ_pos k)) (inv_pos.mpr hx0)).mpr hk
  simpa using this

/-! ### Part 3: Completion `K` of `K0` as a Polish algebraically closed valued field -/

instance instValuedK0 : Valued K0 G0 := Valued.mk' v0

abbrev K := UniformSpace.Completion K0

@[simp]
lemma valK_coe (x : K0) : Valued.v (x : K) = v0 x :=
  Valued.valuedCompletion_apply x

lemma exists_γ_lt_valK {x : K} (hx : x ≠ 0) : ∃ k : ℕ, γ k < Valued.v x := by
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v x
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact hx ((Valued.v.zero_iff).mp hr)
  obtain ⟨k, hk⟩ := exists_γ_lt_v0 hr0
  exact ⟨k, hr ▸ hk⟩

lemma exists_valK_lt_inv_γ (x : K) : ∃ k : ℕ, Valued.v x < (γ k)⁻¹ := by
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v x
  obtain ⟨k, hk⟩ := exists_v0_lt_inv_γ r
  exact ⟨k, hr ▸ hk⟩

lemma hasBasis_nhds_zero_K :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ => True) (fun k => {x : K | Valued.v x < γ k}) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    have hδ_ne : MonoidWithZeroHom.ValueGroup₀.embedding (f := .ofClass (Valued.v : Valuation K G0)) δ.1 ≠ 0 := by
      simp
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation K G0)) δ.1
    have hx_val : Valued.v x = MonoidWithZeroHom.ValueGroup₀.embedding δ.1 := by
      rw [← hx, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]; rfl
    have hx0 : x ≠ 0 := by
      intro h; rw [h, map_zero] at hx_val; exact hδ_ne hx_val.symm
    obtain ⟨k, hk⟩ := exists_γ_lt_valK hx0
    refine ⟨k, trivial, fun y hy => hδ ?_⟩
    change (Valued.v : Valuation K G0).restrict y < δ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact hy.trans (hk.trans_eq hx_val)
  · rintro ⟨k, -, hk⟩
    have htk : (Valued.v : Valuation K G0).restrict (tK0 k : K) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (UniformSpace.Completion.coe_injective K0).ne (tK0_ne_zero k)
    refine ⟨Units.mk0 _ htk, fun y hy => hk ?_⟩
    change Valued.v y < γ k
    have hy' : (Valued.v : Valuation K G0).restrict y < (Valued.v : Valuation K G0).restrict (tK0 k : K) := hy
    rw [Valuation.restrict_lt_iff, valK_coe] at hy'
    exact hy'

lemma hasBasis_uniformity_K :
    (𝓤 K).HasBasis (fun _ : ℕ => True) (fun k => {p : K × K | Valued.v (p.2 - p.1) < γ k}) := by
  rw [uniformity_eq_comap_nhds_zero]
  exact hasBasis_nhds_zero_K.comap _

instance instIsCountablyGeneratedUniformityK : (𝓤 K).IsCountablyGenerated :=
  hasBasis_uniformity_K.isCountablyGenerated

instance instSeparableSpaceK : SeparableSpace K :=
  ⟨⟨Set.range ((↑) : K0 → K), Set.countable_range _, UniformSpace.Completion.denseRange_coe⟩⟩

instance instIsCompletelyMetrizableSpaceK : IsCompletelyMetrizableSpace K :=
  IsCompletelyMetrizableSpace.of_completeSpace_metrizable

instance instPolishSpaceK : PolishSpace K := inferInstance

/-! ### Part 4: `K` is algebraically closed -/

lemma γ_step_mul_bound {M₀ d k : ℕ} (hk : M₀ ≤ k) :
    γ (k + 1) * ((γ M₀)⁻¹) ^ d < γ k := by
  have h1 : γ (k + 1) < (γ k) ^ (d + 1) := γ_succ_lt_pow k (d + 1)
  have h2 : (γ k) ^ (d + 1) ≤ γ k * (γ M₀) ^ d := by
    rw [pow_succ']
    have hle : γ k ≤ γ M₀ := γ_antitone hk
    gcongr
  have hlt : γ (k + 1) < γ k * (γ M₀) ^ d := h1.trans_le h2
  have hpos : 0 < (γ M₀) ^ d := pow_pos (γ_pos M₀) d
  calc γ (k + 1) * ((γ M₀)⁻¹) ^ d
      = γ (k + 1) * ((γ M₀) ^ d)⁻¹ := by rw [inv_pow]
    _ < (γ k * (γ M₀) ^ d) * ((γ M₀) ^ d)⁻¹ := by
        have : 0 < ((γ M₀) ^ d)⁻¹ := inv_pos.mpr hpos
        gcongr
    _ = γ k := mul_inv_cancel_right₀ hpos.ne' (γ k)

lemma degree_finsetSum_lt {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).degree < (d : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma pow_card_le_multiset_prod {α Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (s : Multiset α) (f : α → Γ₀) (c : Γ₀) (hc : ∀ a ∈ s, c ≤ f a) :
    c ^ s.card ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha : c ≤ f a := hc a (Multiset.mem_cons_self a s)
    have hs : c ^ s.card ≤ (s.map f).prod := ih fun b hb => hc b (Multiset.mem_cons_of_mem hb)
    gcongr

lemma isAlgClosed_K : IsAlgClosed K := by
  classical
  refine IsAlgClosed.of_exists_root K fun P hP_monic hP_irred => ?_
  set d := P.natDegree
  have hd : 0 < d := hP_irred.natDegree_pos
  -- Step 1: Uniform bound `M₀` on coefficients of `P`
  choose fM hfM using fun i : Fin d => exists_valK_lt_inv_γ (P.coeff i.1)
  let M₀ : ℕ := Finset.univ.sup fM
  have hP_coeff : ∀ i < d, Valued.v (P.coeff i) < (γ M₀)⁻¹ := by
    intro i hi
    have hle : fM ⟨i, hi⟩ ≤ M₀ := Finset.le_sup (Finset.mem_univ (⟨i, hi⟩ : Fin d))
    exact (hfM ⟨i, hi⟩).trans_le (inv_anti₀ (γ_pos M₀) (γ_antitone hle))
  -- Step 2: Approximate `P` by monic polynomials `Q n ∈ K0[X]` of degree `d`
  have happrox : ∀ n : ℕ, ∀ i : Fin d,
      ∃ q : K0, Valued.v ((q : K) - P.coeff i.1) < γ (M₀ + n + 3) := by
    intro n i
    have hnhds : {y : K | Valued.v (y - P.coeff i.1) < γ (M₀ + n + 3)} ∈ 𝓝 (P.coeff i.1) := by
      have h0 : {z : K | Valued.v z < γ (M₀ + n + 3)} ∈ 𝓝 (0 : K) :=
        hasBasis_nhds_zero_K.mem_of_mem trivial
      rw [← nhds_translation_add_neg (P.coeff i.1)]
      have hmem : (fun x : K => x + -P.coeff i.1) ⁻¹' {z : K | Valued.v z < γ (M₀ + n + 3)} ∈
          Filter.comap (fun x : K => x + -P.coeff i.1) (𝓝 0) := Filter.preimage_mem_comap h0
      simpa [Set.preimage, sub_eq_add_neg] using hmem
    obtain ⟨q, hq⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds hnhds
    exact ⟨q, hq⟩
  choose q hq using happrox
  let Q : ℕ → K0[X] := fun n =>
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (q n i) * Polynomial.X ^ i.1
  have hQ_coeff : ∀ n (i : ℕ) (hi : i < d), (Q n).coeff i = q n ⟨i, hi⟩ := by
    intro n i hi
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hi.ne, zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      have : i ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_deg : ∀ n, (Q n).natDegree = d := by
    intro n
    have hlt : (∑ i : Fin d, Polynomial.C (q n i) * Polynomial.X ^ i.1).degree <
        (Polynomial.X ^ d : K0[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_finsetSum_lt Finset.univ _ d fun i _ =>
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    have := Polynomial.natDegree_add_eq_left_of_degree_lt hlt
    simpa [Q] using this
  have hQ_monic : ∀ n, (Q n).Monic := by
    intro n
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg n]
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), (if d = i.1 then q n i else 0) = 0 := by
      intro i _
      exact if_neg (ne_of_gt i.2)
    simp [Finset.sum_eq_zero hzero]
  -- Step 3: Uniform bound on all roots of `Q n`
  have hroot_bound : ∀ n (r : K0), (Q n).eval r = 0 → Valued.v (r : K) < (γ M₀)⁻¹ := by
    intro n r hr
    have hrK : ((Q n).map (UniformSpace.Completion.coeRingHom : K0 →+* K)).eval (r : K) = 0 := by
      have h := Polynomial.hom_eval₂ (Q n) (RingHom.id K0)
        (UniformSpace.Completion.coeRingHom : K0 →+* K) r
      rw [RingHom.comp_id] at h
      rw [Polynomial.eval_map]
      change (Q n).eval₂ UniformSpace.Completion.coeRingHom
        (UniformSpace.Completion.coeRingHom r) = 0
      rw [← h]
      change UniformSpace.Completion.coeRingHom ((Q n).eval r) = 0
      rw [hr, map_zero]
    have hB : (1 : G0) < (γ M₀)⁻¹ := (one_lt_inv₀ (γ_pos M₀)).mpr (γ_lt_one M₀)
    refine root_val_lt_of_coeff_lt Valued.v _ ((hQ_monic n).map _) (γ M₀)⁻¹ hB ?_ hrK
    intro i hi
    rw [Polynomial.natDegree_map_eq_of_injective (UniformSpace.Completion.coeRingHom : K0 →+* K).injective,
      hQ_deg n] at hi
    rw [Polynomial.coeff_map, hQ_coeff n i hi]
    have h1 : Valued.v (P.coeff i) < (γ M₀)⁻¹ := hP_coeff i hi
    have h2 : Valued.v ((q n ⟨i, hi⟩ : K) - P.coeff i) < (γ M₀)⁻¹ :=
      (hq n ⟨i, hi⟩).trans ((γ_lt_one _).trans hB)
    have : (q n ⟨i, hi⟩ : K) = ((q n ⟨i, hi⟩ : K) - P.coeff i) + P.coeff i := by ring
    change Valued.v (q n ⟨i, hi⟩ : K) < (γ M₀)⁻¹
    rw [this]
    exact (Valued.v.map_add _ _).trans_lt (max_lt h2 h1)
  -- Step 4: For any root `r` of `Q n`, find a root `r'` of `Q (n + 1)` with `v(r - r') < γ (M₀ + n + 1)`
  have hstep : ∀ n (r : K0), (Q n).eval r = 0 →
      ∃ r' : K0, (Q (n + 1)).eval r' = 0 ∧ Valued.v ((r : K) - (r' : K)) < γ (M₀ + n + 1) := by
    intro n r hr
    have hr_bound : Valued.v (r : K) < (γ M₀)⁻¹ := hroot_bound n r hr
    have hB_ge1 : (1 : G0) ≤ (γ M₀)⁻¹ := ((one_lt_inv₀ (γ_pos M₀)).mpr (γ_lt_one M₀)).le
    have hQdiff : (Q (n + 1)).eval r = ∑ i : Fin d, (q (n + 1) i - q n i) * r ^ i.1 := by
      have : (Q (n + 1)).eval r = (Q (n + 1)).eval r - (Q n).eval r := by rw [hr, sub_zero]
      rw [this]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hval_eval : Valued.v (((Q (n + 1)).eval r : K0) : K) < γ (M₀ + n + 2) := by
      rw [hQdiff]
      have hcast_sum : (((∑ i : Fin d, (q (n + 1) i - q n i) * r ^ i.1) : K0) : K) =
          ∑ i : Fin d, ((q (n + 1) i : K) - (q n i : K)) * (r : K) ^ i.1 := by
        change UniformSpace.Completion.coeRingHom (∑ i : Fin d, (q (n + 1) i - q n i) * r ^ i.1) = _
        simp only [map_sum, map_mul, map_sub, map_pow]
        rfl
      rw [hcast_sum]
      refine val_sum_lt Valued.v Finset.univ _ (γ_pos _) fun i _ => ?_
      rw [map_mul, map_pow]
      have hdiff : Valued.v ((q (n + 1) i : K) - (q n i : K)) < γ (M₀ + n + 3) := by
        have : (q (n + 1) i : K) - (q n i : K) =
            ((q (n + 1) i : K) - P.coeff i.1) - ((q n i : K) - P.coeff i.1) := by ring
        rw [this]
        exact (Valued.v.map_sub _ _).trans_lt (max_lt
          ((hq (n + 1) i).trans (γ_strictAnti (by omega))) (hq n i))
      have hpow : Valued.v (r : K) ^ i.1 ≤ ((γ M₀)⁻¹) ^ d :=
        (pow_le_pow_left' hr_bound.le i.1).trans (pow_le_pow_right₀ hB_ge1 i.2.le)
      calc Valued.v ((q (n + 1) i : K) - (q n i : K)) * Valued.v (r : K) ^ i.1
          ≤ Valued.v ((q (n + 1) i : K) - (q n i : K)) * ((γ M₀)⁻¹) ^ d := by gcongr
        _ < γ (M₀ + n + 3) * ((γ M₀)⁻¹) ^ d := by
            have hpos : 0 < ((γ M₀)⁻¹) ^ d := pow_pos (inv_pos.mpr (γ_pos M₀)) d
            gcongr
        _ < γ (M₀ + n + 2) := γ_step_mul_bound (by omega)
    have hsplit : (Q (n + 1)).Splits := IsAlgClosed.splits (Q (n + 1))
    have hprod := hsplit.eq_prod_roots_of_monic (hQ_monic (n + 1))
    have hcard : (Q (n + 1)).roots.card = d := by
      rw [hsplit.natDegree_eq_card_roots.symm, hQ_deg (n + 1)]
    have hne : (Q (n + 1)).roots ≠ 0 := by
      rw [← Multiset.card_pos, hcard]; exact hd
    let S : Finset K0 := (Q (n + 1)).roots.toFinset
    have hSne : S.Nonempty := by
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
    obtain ⟨r', hr'S, hr'_min⟩ := Finset.exists_min_image S (fun α => Valued.v ((r : K) - (α : K))) hSne
    have hr'_root : (Q (n + 1)).eval r' = 0 :=
      (Polynomial.mem_roots (hQ_monic (n + 1)).ne_zero).mp (Multiset.mem_toFinset.mp hr'S)
    refine ⟨r', hr'_root, ?_⟩
    have heval_prod : (Q (n + 1)).eval r = ((Q (n + 1)).roots.map (fun α => r - α)).prod := by
      conv_lhs => rw [hprod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ => ?_
      simp
    have hpow_le : Valued.v ((r : K) - (r' : K)) ^ d ≤ Valued.v (((Q (n + 1)).eval r : K0) : K) := by
      rw [heval_prod]
      have hcast : ((((Q (n + 1)).roots.map (fun α : K0 => r - α)).prod : K0) : K) =
          ((Q (n + 1)).roots.map (fun α : K0 => (r : K) - (α : K))).prod := by
        change UniformSpace.Completion.coeRingHom (((Q (n + 1)).roots.map (fun α : K0 => r - α)).prod) = _
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun α _ => ?_
        change UniformSpace.Completion.coeRingHom (r - α) = (r : K) - (α : K)
        rw [map_sub]
        rfl
      rw [hcast, map_multiset_prod, Multiset.map_map, ← hcard]
      exact pow_card_le_multiset_prod (Q (n + 1)).roots (fun α : K0 => Valued.v ((r : K) - (α : K)))
        (Valued.v ((r : K) - (r' : K))) fun α hα => hr'_min α (Multiset.mem_toFinset.mpr hα)
    have hpow_lt : Valued.v ((r : K) - (r' : K)) ^ d < (γ (M₀ + n + 1)) ^ d :=
      hpow_le.trans_lt (hval_eval.trans (γ_succ_lt_pow (M₀ + n + 1) d))
    by_contra hnot
    push Not at hnot
    exact hpow_lt.not_ge (pow_le_pow_left' hnot d)
  -- Step 5: Build Cauchy sequence `r_n ∈ K0` by recursion
  have hr0_ex : ∃ r₀ : K0, (Q 0).eval r₀ = 0 := by
    have hdeg0 : (Q 0).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (hQ_monic 0).ne_zero, hQ_deg 0]
      simp [hd.ne']
    exact IsAlgClosed.exists_root (Q 0) hdeg0
  let rPair : ∀ n : ℕ, {r : K0 // (Q n).eval r = 0} :=
    Nat.rec ⟨hr0_ex.choose, hr0_ex.choose_spec⟩ fun n prev =>
      ⟨(hstep n prev.1 prev.2).choose, (hstep n prev.1 prev.2).choose_spec.1⟩
  let rseq : ℕ → K0 := fun n => (rPair n).1
  have hrseq_root : ∀ n, (Q n).eval (rseq n) = 0 := fun n => (rPair n).2
  have hrseq_step : ∀ n, Valued.v ((rseq n : K) - (rseq (n + 1) : K)) < γ (M₀ + n + 1) :=
    fun n => (hstep n (rPair n).1 (rPair n).2).choose_spec.2
  have hrseq_diff : ∀ n m, n ≤ m → Valued.v ((rseq m : K) - (rseq n : K)) < γ (M₀ + n + 1) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simpa using γ_pos (M₀ + n + 1)
    | succ m hnm ih =>
      have hdecomp : (rseq (m + 1) : K) - (rseq n : K) =
          ((rseq (m + 1) : K) - (rseq m : K)) + ((rseq m : K) - (rseq n : K)) := by ring
      rw [hdecomp]
      have h1 : Valued.v ((rseq (m + 1) : K) - (rseq m : K)) < γ (M₀ + n + 1) := by
        rw [Valuation.map_sub_swap]
        exact (hrseq_step m).trans_le (γ_antitone (by omega))
      exact (Valued.v.map_add _ _).trans_lt (max_lt h1 ih)
  have hcauchy : CauchySeq (fun n => (rseq n : K)) := by
    rw [hasBasis_uniformity_K.cauchySeq_iff]
    intro k _
    refine ⟨k, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rcases le_total n m with hnm | hmn
    · rw [Valuation.map_sub_swap]
      exact (hrseq_diff n m hnm).trans_le (γ_antitone (by omega))
    · exact (hrseq_diff m n hmn).trans_le (γ_antitone (by omega))
  obtain ⟨r, hr_lim⟩ := CompleteSpace.complete hcauchy
  -- Step 6: Show `P.eval r = 0`
  refine ⟨r, ?_⟩
  have hP_tendsto_eval : Tendsto (fun n => P.eval (rseq n : K)) atTop (𝓝 (P.eval r)) :=
    (P.continuous.tendsto r).comp hr_lim
  have hP_tendsto_zero : Tendsto (fun n => P.eval (rseq n : K)) atTop (𝓝 0) := by
    rw [hasBasis_nhds_zero_K.tendsto_right_iff]
    intro k _
    rw [Filter.eventually_atTop]
    refine ⟨k, fun n hn => ?_⟩
    have hP_eq : P.eval (rseq n : K) =
        ∑ i : Fin d, (P.coeff i.1 - (q n i : K)) * (rseq n : K) ^ i.1 := by
      have hQ0 : ((Q n).map (UniformSpace.Completion.coeRingHom : K0 →+* K)).eval (rseq n : K) = 0 := by
        have h := Polynomial.hom_eval₂ (Q n) (RingHom.id K0)
          (UniformSpace.Completion.coeRingHom : K0 →+* K) (rseq n)
        rw [RingHom.comp_id] at h
        rw [Polynomial.eval_map]
        change (Q n).eval₂ UniformSpace.Completion.coeRingHom
          (UniformSpace.Completion.coeRingHom (rseq n)) = 0
        rw [← h]
        change UniformSpace.Completion.coeRingHom ((Q n).eval (rseq n)) = 0
        rw [hrseq_root n, map_zero]
      have hPsum : P.eval (rseq n : K) =
          (rseq n : K) ^ d + ∑ i : Fin d, P.coeff i.1 * (rseq n : K) ^ i.1 := by
        have := Polynomial.eval_eq_sum_range (p := P) (rseq n : K)
        rw [Finset.sum_range_succ, hP_monic.coeff_natDegree, one_mul, add_comm,
          ← Fin.sum_univ_eq_sum_range] at this
        exact this
      have hQsum : ((Q n).map (UniformSpace.Completion.coeRingHom : K0 →+* K)).eval (rseq n : K) =
          (rseq n : K) ^ d + ∑ i : Fin d, (q n i : K) * (rseq n : K) ^ i.1 := by
        simp [Q, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
        rfl
      calc P.eval (rseq n : K)
          = P.eval (rseq n : K) -
              ((Q n).map (UniformSpace.Completion.coeRingHom : K0 →+* K)).eval (rseq n : K) := by
                rw [hQ0, sub_zero]
        _ = ∑ i : Fin d, (P.coeff i.1 - (q n i : K)) * (rseq n : K) ^ i.1 := by
              rw [hPsum, hQsum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
    rw [hP_eq]
    have hB_ge1 : (1 : G0) ≤ (γ M₀)⁻¹ := ((one_lt_inv₀ (γ_pos M₀)).mpr (γ_lt_one M₀)).le
    have hr_bound : Valued.v (rseq n : K) < (γ M₀)⁻¹ := hroot_bound n (rseq n) (hrseq_root n)
    refine (val_sum_lt Valued.v Finset.univ _ (γ_pos (M₀ + n + 2)) fun i _ => ?_).trans_le
      (γ_antitone (by omega))
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hpow : Valued.v (rseq n : K) ^ i.1 ≤ ((γ M₀)⁻¹) ^ d :=
      (pow_le_pow_left' hr_bound.le i.1).trans (pow_le_pow_right₀ hB_ge1 i.2.le)
    calc Valued.v ((q n i : K) - P.coeff i.1) * Valued.v (rseq n : K) ^ i.1
        ≤ Valued.v ((q n i : K) - P.coeff i.1) * ((γ M₀)⁻¹) ^ d := by gcongr
      _ < γ (M₀ + n + 3) * ((γ M₀)⁻¹) ^ d := by
          have hpos : 0 < ((γ M₀)⁻¹) ^ d := pow_pos (inv_pos.mpr (γ_pos M₀)) d
          have := hq n i
          gcongr
      _ < γ (M₀ + n + 2) := γ_step_mul_bound (by omega)
  exact tendsto_nhds_unique hP_tendsto_eval hP_tendsto_zero

/-! ### Part 5: Cardinality `#K = 𝔠` and field isomorphism `ℂ ≃+* K` -/

lemma card_K_le_continuum : #K ≤ 𝔠 := by
  obtain ⟨f, -, hf⟩ := PolishSpace.exists_nat_nat_continuous_surjective K
  calc #K ≤ #(ℕ → ℕ) := Cardinal.mk_le_of_surjective hf
    _ = 𝔠 := by simp [Cardinal.aleph0_power_aleph0]

lemma continuum_le_card_K : 𝔠 ≤ #K := by
  let partSum : (ℕ → Bool) → ℕ → K :=
    fun f N => ∑ k ∈ Finset.range N, if f k then (tK0 k : K) else 0
  have hcauchy : ∀ f : ℕ → Bool, CauchySeq (partSum f) := by
    intro f
    rw [hasBasis_uniformity_K.cauchySeq_iff]
    intro k _
    refine ⟨k + 1, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    wlog hnm : n ≤ m generalizing m n
    · rw [Valuation.map_sub_swap]
      exact this n hn m hm (le_of_not_ge hnm)
    rw [Valuation.map_sub_swap]
    have hsub : partSum f m - partSum f n =
        ∑ j ∈ Finset.Ico n m, if f j then (tK0 j : K) else 0 := by
      dsimp only [partSum]
      rw [← Finset.sum_range_add_sum_Ico _ hnm, add_sub_cancel_left]
    rw [hsub]
    refine val_sum_lt Valued.v _ _ (γ_pos k) fun j hj => ?_
    have hj_ge : k + 1 ≤ j := hn.trans (Finset.mem_Ico.mp hj).1
    split_ifs
    · rw [valK_coe]
      exact (γ_antitone hj_ge).trans_lt (γ_strictAnti (Nat.lt_succ_self k))
    · simp [γ_pos k]
  let Φ : (ℕ → Bool) → K := fun f => (CompleteSpace.complete (hcauchy f)).choose
  have hΦ : ∀ f, Tendsto (partSum f) atTop (𝓝 (Φ f)) :=
    fun f => (CompleteSpace.complete (hcauchy f)).choose_spec
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    by_contra hne
    have hex : ∃ k, f k ≠ g k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let k := Nat.find hex
    have hk : f k ≠ g k := Nat.find_spec hex
    have hk_min : ∀ j < k, f j = g j := fun j hj => not_not.mp (Nat.find_min hex hj)
    have hdiff_tendsto : Tendsto (fun N => partSum f N - partSum g N) atTop (𝓝 0) := by
      simpa [hfg] using (hΦ f).sub (hΦ g)
    have hev : ∀ᶠ N in atTop, Valued.v (partSum f N - partSum g N) < γ k :=
      (hasBasis_nhds_zero_K.tendsto_right_iff.mp hdiff_tendsto) k trivial
    obtain ⟨N, hN⟩ := (hev.and (Filter.eventually_gt_atTop k)).exists
    have hNk : k < N := hN.2
    have hdecomp : partSum f N - partSum g N =
        ((if f k then (tK0 k : K) else 0) - (if g k then (tK0 k : K) else 0)) +
        ∑ j ∈ Finset.Ico (k + 1) N,
          ((if f j then (tK0 j : K) else 0) - (if g j then (tK0 j : K) else 0)) := by
      dsimp only [partSum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hNk)]
      have hhead : ∑ j ∈ Finset.range (k + 1),
            ((if f j then (tK0 j : K) else 0) - (if g j then (tK0 j : K) else 0)) =
          (if f k then (tK0 k : K) else 0) - (if g k then (tK0 k : K) else 0) := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ j ∈ Finset.range k,
            ((if f j then (tK0 j : K) else 0) - (if g j then (tK0 j : K) else 0)) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hk_min j (Finset.mem_range.mp hj), sub_self]
        rw [hzero, zero_add]
      rw [hhead]
    have hlead : Valued.v ((if f k then (tK0 k : K) else 0) - (if g k then (tK0 k : K) else 0)) = γ k := by
      cases hfk : f k <;> cases hgk : g k
      · exact absurd (hfk.trans hgk.symm) hk
      · simp [γ]; rfl
      · simp [γ]; rfl
      · exact absurd (hfk.trans hgk.symm) hk
    have htail : Valued.v (∑ j ∈ Finset.Ico (k + 1) N,
        ((if f j then (tK0 j : K) else 0) - (if g j then (tK0 j : K) else 0))) < γ k := by
      refine val_sum_lt Valued.v _ _ (γ_pos k) fun j hj => ?_
      have hj_ge : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hlt_j : γ j < γ k := (γ_antitone hj_ge).trans_lt (γ_strictAnti (Nat.lt_succ_self k))
      refine (Valued.v.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · split_ifs
        · rw [valK_coe]; exact hlt_j
        · simp [γ_pos k]
      · split_ifs
        · rw [valK_coe]; exact hlt_j
        · simp [γ_pos k]
    have hval_eq : Valued.v (partSum f N - partSum g N) = γ k := by
      rw [hdecomp, Valuation.map_add_eq_of_lt_left Valued.v (htail.trans_eq hlead.symm), hlead]
    exact hN.1.ne hval_eq
  calc 𝔠 = #(ℕ → Bool) := by
        simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_ofNat,
          Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
    _ ≤ #K := Cardinal.mk_le_of_injective hΦ_inj

lemma card_K_eq_continuum : #K = 𝔠 :=
  le_antisymm card_K_le_continuum continuum_le_card_K

lemma exists_ringEquiv_complex_K : Nonempty (ℂ ≃+* K) := by
  have : IsAlgClosed K := isAlgClosed_K
  have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap F0 K0).injective
  have : CharZero K :=
    charZero_of_injective_algebraMap (UniformSpace.Completion.coeRingHom : K0 →+* K).injective
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hCK : Nonempty (ℂ ≃ K) := by
    rw [← Cardinal.eq, Cardinal.mk_complex, card_K_eq_continuum]
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero hC hCK

/-! ### Part 6: Disproof of `OMA.S_mo_238809.main` -/

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_238809.main) := by
  intro hmain
  obtain ⟨e⟩ := exists_ringEquiv_complex_K
  let t : TopologicalSpace ℂ := TopologicalSpace.induced e inferInstance
  have he_ind : @Topology.IsInducing ℂ K t _ e := ⟨rfl⟩
  have he_cont : @Continuous ℂ K t _ e := he_ind.continuous
  have hadd : @ContinuousAdd ℂ t _ := by
    let : TopologicalSpace ℂ := t
    refine ⟨?_⟩
    rw [he_ind.continuous_iff]
    change Continuous (fun p : ℂ × ℂ => e (p.1 + p.2))
    simp_rw [map_add]
    exact (he_cont.comp continuous_fst).add (he_cont.comp continuous_snd)
  have hmul : @ContinuousMul ℂ t _ := by
    let : TopologicalSpace ℂ := t
    refine ⟨?_⟩
    rw [he_ind.continuous_iff]
    change Continuous (fun p : ℂ × ℂ => e (p.1 * p.2))
    simp_rw [map_mul]
    exact (he_cont.comp continuous_fst).mul (he_cont.comp continuous_snd)
  have hpol : @PolishSpace ℂ t := e.toEquiv.polishSpace_induced
  obtain ⟨v, hv⟩ := hmain t hadd hmul hpol
  have hnot_lt_one : ∀ y : ℂ, y ≠ 0 → ¬ v y < 1 := by
    intro y hy hlt
    have hey : e y ≠ 0 := by simpa using hy
    obtain ⟨k, hk⟩ := exists_γ_lt_valK hey
    have hball_open : IsOpen {w : K | Valued.v w < γ (k + 1)} := by
      convert Valued.isOpen_ball K ((Valued.v : Valuation K G0).restrict (tK0 (k + 1) : K)) using 1
      ext w
      change Valued.v w < γ (k + 1) ↔
        (Valued.v : Valuation K G0).restrict w < (Valued.v : Valuation K G0).restrict (tK0 (k + 1) : K)
      rw [Valuation.restrict_lt_iff, valK_coe]
      rfl
    let U : Set ℂ := e ⁻¹' {w : K | Valued.v w < γ (k + 1)}
    have hU_open : @IsOpen ℂ t U := hball_open.preimage he_cont
    have h0U : (0 : ℂ) ∈ U := by
      simp [U, γ_pos (k + 1)]
    obtain ⟨r, hr_pos, hr⟩ := (hv U).mp hU_open 0 h0U
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr_pos hlt
    have hyn_mem : y ^ n ∈ U := by
      apply hr
      simpa [sub_zero, map_pow] using hn
    have h1 : Valued.v (e y) ^ n < γ (k + 1) := by
      simpa [U, map_pow] using hyn_mem
    have h2 : γ (k + 1) < Valued.v (e y) ^ n :=
      (γ_succ_lt_pow k n).trans_le (pow_le_pow_left' hk.le n)
    exact lt_asymm h1 h2
  have hv_eq_one : ∀ x : ℂ, x ≠ 0 → v x = 1 := by
    intro x hx
    rcases lt_trichotomy (v x) 1 with h | h | h
    · exact absurd h (hnot_lt_one x hx)
    · exact h
    · exfalso
      have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
      have hlt : v x⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
      exact hnot_lt_one x⁻¹ hxinv hlt
  have hzero_open : @IsOpen ℂ t ({0} : Set ℂ) := by
    rw [hv {0}]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    rw [sub_zero] at hy
    rw [Set.mem_singleton_iff]
    by_contra hy0
    rw [hv_eq_one y hy0] at hy
    exact lt_irrefl _ hy
  have h0_nhds_K : ({0} : Set K) ∈ 𝓝 (0 : K) := by
    let hhomeo : @Homeomorph ℂ K t _ :=
      let : TopologicalSpace ℂ := t
      e.toEquiv.toHomeomorphOfIsInducing he_ind
    have hopenK : IsOpen (e '' ({0} : Set ℂ)) := hhomeo.isOpenMap {0} hzero_open
    have himg : e '' ({0} : Set ℂ) = ({0} : Set K) := by
      ext w
      simp
    rw [himg] at hopenK
    exact hopenK.mem_nhds (Set.mem_singleton 0)
  obtain ⟨k, -, hk⟩ := hasBasis_nhds_zero_K.mem_iff.mp h0_nhds_K
  have hmem : (tK0 (k + 1) : K) ∈ ({0} : Set K) := by
    apply hk
    change Valued.v (tK0 (k + 1) : K) < γ k
    rw [valK_coe]
    exact γ_strictAnti (Nat.lt_succ_self k)
  rw [Set.mem_singleton_iff] at hmem
  exact tK0_ne_zero (k + 1) (UniformSpace.Completion.coe_injective K0 (by simpa using hmem))

end

end MO238809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238809.main) :=
  MO238809.disproof_aux
