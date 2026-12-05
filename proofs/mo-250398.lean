import OMAStatements.S_mo_250398
import Mathlib



open Polynomial

namespace OMA.P_mo_250398

noncomputable section

/-- `P = ℚ[x][y]`: inner variable `x = C X`, outer variable `y = X`. -/
abbrev P := Polynomial (Polynomial ℚ)

/-- evaluation at `(x,y) = (0,0)`. -/
def ev00 : P →+* ℚ :=
  (Polynomial.evalRingHom (0 : ℚ)).comp (Polynomial.evalRingHom (0 : Polynomial ℚ))

lemma ev00_surjective : Function.Surjective ev00 := fun q => ⟨C (C q), by simp [ev00]⟩

def m0 : Ideal P := RingHom.ker ev00

instance m0_isMaximal : m0.IsMaximal := RingHom.ker_isMaximal_of_surjective _ ev00_surjective

abbrev R := Localization.AtPrime m0

instance R_isDomain : IsDomain R :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors m0)

theorem A_not_countable : ¬ Countable (PowerSeries ℚ) := by
  intro h
  have hinj : Function.Injective
      (fun s : Set ℕ => PowerSeries.mk (s.indicator (fun _ => (1:ℚ)))) := by
    intro s t hst
    ext n
    have := congrArg (PowerSeries.coeff n) hst
    simp only [PowerSeries.coeff_mk] at this
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all [Set.indicator]
  have h1 := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_nat] at h1
  have h2 := Cardinal.mk_le_aleph0 (α := PowerSeries ℚ)
  exact absurd (h1.trans h2) (not_le.mpr (Cardinal.cantor _))

theorem A_countable_poly : Countable (Polynomial ℚ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Polynomial.cardinalMk_le_max).trans (by simp)

theorem A_algebraMap_eq (p : Polynomial ℚ) :
    algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) := by
  rw [PowerSeries.algebraMap_apply']
  simp

theorem A_torsionFree : Module.IsTorsionFree (Polynomial ℚ) (PowerSeries ℚ) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  intro p q h
  rw [A_algebraMap_eq, A_algebraMap_eq] at h
  exact_mod_cast h

theorem exists_e : ∃ e : PowerSeries ℚ, PowerSeries.constantCoeff e = 0 ∧
    Transcendental (Polynomial ℚ) e := by
  have := A_countable_poly
  have := A_torsionFree
  have hc := Algebraic.countable (Polynomial ℚ) (PowerSeries ℚ)
  obtain ⟨e1, he1⟩ : ∃ e1 : PowerSeries ℚ, Transcendental (Polynomial ℚ) e1 := by
    by_contra hne
    apply A_not_countable
    rw [← Set.countable_univ_iff]
    convert hc
    ext x
    simp only [Set.mem_univ, true_iff]
    by_contra hx
    exact hne ⟨x, hx⟩
  refine ⟨e1 - PowerSeries.C (PowerSeries.constantCoeff e1), by simp, ?_⟩
  intro halg
  apply he1
  have h2 : IsAlgebraic (Polynomial ℚ)
      (algebraMap (Polynomial ℚ) (PowerSeries ℚ) (Polynomial.C (PowerSeries.constantCoeff e1))) :=
    isAlgebraic_algebraMap _
  have h3 := halg.add h2
  rw [A_algebraMap_eq, Polynomial.coe_C, sub_add_cancel] at h3
  exact h3

/-- a transcendental power series with zero constant term. -/
def e : PowerSeries ℚ := Classical.choose exists_e

lemma e_const : PowerSeries.constantCoeff e = 0 := (Classical.choose_spec exists_e).1
lemma e_transc : Transcendental (Polynomial ℚ) e := (Classical.choose_spec exists_e).2

/-- `g0 : x ↦ t, y ↦ e`. -/
def g0 : P →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) e

lemma g0_injective : Function.Injective g0 := by
  have h := transcendental_iff_injective.mp e_transc
  have : (g0 : P → PowerSeries ℚ) = Polynomial.aeval e := by
    funext p
    simp [g0, Polynomial.aeval_def]
  rw [this]
  exact h

lemma constantCoeff_g0 (p : P) : PowerSeries.constantCoeff (g0 p) = ev00 p := by
  have : (PowerSeries.constantCoeff).comp g0 = ev00 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [g0, ev00, A_algebraMap_eq, Polynomial.coeff_zero_eq_eval_zero]
    · simp [g0, ev00, e_const]
  exact RingHom.congr_fun this p

lemma g0_units (s : m0.primeCompl) : IsUnit (g0 s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_g0]
  have : (s : P) ∉ m0 := s.2
  simp only [m0, RingHom.mem_ker] at this
  exact isUnit_iff_ne_zero.mpr this

def g : R →+* PowerSeries ℚ := IsLocalization.lift (M := m0.primeCompl) g0_units

lemma g_injective : Function.Injective g := by
  rw [g, IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors m0)).eq_iff,
    g0_injective.eq_iff]

lemma g_algebraMap (p : P) : g (algebraMap P R p) = g0 p := IsLocalization.lift_eq _ _

lemma constantCoeff_g_of_mem (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    PowerSeries.constantCoeff (g r) = 0 := by
  have hsurj : Function.Surjective ((PowerSeries.constantCoeff).comp g) := by
    intro q
    refine ⟨algebraMap P R (C (C q)), ?_⟩
    rw [RingHom.comp_apply, g_algebraMap, constantCoeff_g0]
    simp [ev00]
  have hmax : (RingHom.ker ((PowerSeries.constantCoeff).comp g)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  rw [← IsLocalRing.eq_maximalIdeal hmax, RingHom.mem_ker, RingHom.comp_apply] at hr
  exact hr

abbrev F := FractionRing P

abbrev L := LaurentSeries ℚ

def coeL : PowerSeries ℚ →+* L := HahnSeries.ofPowerSeries ℤ ℚ

lemma coeL_injective : Function.Injective coeL := HahnSeries.ofPowerSeries_injective

lemma coeLg_units (s : nonZeroDivisors R) : IsUnit (coeL.comp g s) := by
  rw [isUnit_iff_ne_zero, RingHom.comp_apply, Ne, ← map_zero coeL,
    coeL_injective.eq_iff, ← map_zero g, g_injective.eq_iff]
  exact nonZeroDivisors.coe_ne_zero s

def ι : F →+* L := IsLocalization.lift (M := nonZeroDivisors R) coeLg_units

lemma ι_algebraMap (r : R) : ι (algebraMap R F r) = coeL (g r) :=
  IsLocalization.lift_eq coeLg_units r

lemma ι_injective : Function.Injective ι := ι.injective

lemma C1_order_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy))

lemma C1_order_inv {x : L} (hx : x ≠ 0) : x⁻¹.order = - x.order := by
  have h := C1_order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

lemma C1_cond_iff (x : L) : (x = 0 ∨ 0 ≤ x.order) ↔ 0 ≤ x.order := by
  constructor
  · rintro (h | h)
    · rw [h, HahnSeries.order_zero]
    · exact h
  · exact Or.inr

lemma C1_order_mul_nonneg {x y : L} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    0 ≤ (x * y).order := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, HahnSeries.order_zero]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, HahnSeries.order_zero]
  rw [C1_order_mul h0 h1]
  omega

lemma C1_order_add_nonneg {x y : L} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    0 ≤ (x + y).order := by
  by_cases h : x + y = 0
  · rw [h, HahnSeries.order_zero]
  exact le_trans (le_min hx hy) (HahnSeries.min_order_le_order_add h)

def A : ValuationSubring F where
  carrier := {f | ι f = 0 ∨ 0 ≤ (ι f).order}
  mul_mem' := by
    intro a b ha hb
    change ι a = 0 ∨ 0 ≤ (ι a).order at ha
    change ι b = 0 ∨ 0 ≤ (ι b).order at hb
    change ι (a * b) = 0 ∨ 0 ≤ (ι (a * b)).order
    rw [C1_cond_iff] at ha hb ⊢
    rw [map_mul]
    exact C1_order_mul_nonneg ha hb
  one_mem' := by
    change ι 1 = 0 ∨ 0 ≤ (ι 1).order
    rw [C1_cond_iff, map_one, HahnSeries.order_one]
  add_mem' := by
    intro a b ha hb
    change ι a = 0 ∨ 0 ≤ (ι a).order at ha
    change ι b = 0 ∨ 0 ≤ (ι b).order at hb
    change ι (a + b) = 0 ∨ 0 ≤ (ι (a + b)).order
    rw [C1_cond_iff] at ha hb ⊢
    rw [map_add]
    exact C1_order_add_nonneg ha hb
  zero_mem' := by
    change ι 0 = 0 ∨ 0 ≤ (ι 0).order
    exact Or.inl (map_zero ι)
  neg_mem' := by
    intro a ha
    change ι a = 0 ∨ 0 ≤ (ι a).order at ha
    change ι (-a) = 0 ∨ 0 ≤ (ι (-a)).order
    rw [C1_cond_iff] at ha ⊢
    rw [map_neg, HahnSeries.order_neg]
    exact ha
  mem_or_inv_mem' := by
    intro f
    change (ι f = 0 ∨ 0 ≤ (ι f).order) ∨ (ι f⁻¹ = 0 ∨ 0 ≤ (ι f⁻¹).order)
    rw [C1_cond_iff, C1_cond_iff]
    by_cases h0 : ι f = 0
    · left
      rw [h0, HahnSeries.order_zero]
    rcases le_or_gt 0 (ι f).order with h | h
    · left
      exact h
    · right
      rw [map_inv₀, C1_order_inv h0]
      omega

lemma mem_A_iff (f : F) : f ∈ A ↔ (ι f = 0 ∨ 0 ≤ (ι f).order) := Iff.rfl

lemma C1_order_coeL_nonneg (q : PowerSeries ℚ) : 0 ≤ (coeL q).order := by
  by_cases h : coeL q = 0
  · rw [h, HahnSeries.order_zero]
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  have h1 : (coeL q).coeff (coeL q).order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr h
  apply h1
  have h2 := PowerSeries.coeff_coe q (coeL q).order
  rw [if_pos hlt] at h2
  exact h2

lemma mem_A_of_ι_eq_coeL (f : F) (q : PowerSeries ℚ) (h : ι f = coeL q) : f ∈ A := by
  rw [mem_A_iff, C1_cond_iff, h]
  exact C1_order_coeL_nonneg q

lemma algebraMap_mem_A (r : R) : algebraMap R F r ∈ A :=
  mem_A_of_ι_eq_coeL _ (g r) (ι_algebraMap r)

def toA : R →+* A := (algebraMap R F).codRestrict A algebraMap_mem_A

instance algRA : Algebra R A := toA.toAlgebra

instance : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- the uniformizer `x`. -/
def xA : A := algebraMap R A (algebraMap P R (C X))

lemma ι_xA : ι (xA : F) = HahnSeries.single 1 1 := by
  change ι (algebraMap R F (algebraMap P R (C X))) = _
  rw [ι_algebraMap, g_algebraMap]
  simp [g0, coeL, PowerSeries.algebraMap_apply', HahnSeries.ofPowerSeries_X]

lemma C1_mem (a : A) : 0 ≤ (ι (a : F)).order := (C1_cond_iff _).mp ((mem_A_iff _).mp a.2)

lemma C1_ne_zero {a : A} (ha : a ≠ 0) : ι (a : F) ≠ 0 := by
  intro h
  apply ha
  apply Subtype.ext
  have h2 : (a : F) = 0 := ι_injective (h.trans (map_zero ι).symm)
  simpa using h2

lemma C1_isUnit {u : A} (hu : ι (u : F) ≠ 0) (h0 : (ι (u : F)).order = 0) : IsUnit u := by
  have hu' : (u : F) ≠ 0 := fun h => hu (by rw [h, map_zero])
  have hmem : (u : F)⁻¹ ∈ A := by
    rw [mem_A_iff, C1_cond_iff, map_inv₀, C1_order_inv hu, h0]
    simp
  exact IsUnit.of_mul_eq_one (⟨_, hmem⟩ : A) (Subtype.ext (by simp [hu']))

lemma C1_order_of_isUnit {u : A} (hu : IsUnit u) :
    ι (u : F) ≠ 0 ∧ (ι (u : F)).order = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : ι (u : F) * ι (v : F) = 1 := by
    rw [← map_mul, ← map_one ι]
    congr 1
    simpa using congrArg Subtype.val hv
  have hu0 : ι (u : F) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hv0 : ι (v : F) ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := C1_order_mul hu0 hv0
  rw [h1, HahnSeries.order_one] at h2
  have h3 := C1_mem u
  have h4 := C1_mem v
  exact ⟨hu0, by omega⟩

lemma C1_xA_ne : ι (xA : F) ≠ 0 := by
  rw [ι_xA]
  exact HahnSeries.single_ne_zero one_ne_zero

lemma C1_xA_order : (ι (xA : F)).order = 1 := by
  rw [ι_xA]
  exact HahnSeries.order_single one_ne_zero

lemma C1_irreducible : Irreducible xA := by
  constructor
  · intro h
    have h1 := (C1_order_of_isUnit h).2
    rw [C1_xA_order] at h1
    exact one_ne_zero h1
  · intro b c hbc
    have h1 : ι (xA : F) = ι (b : F) * ι (c : F) := by
      rw [hbc, MulMemClass.coe_mul, map_mul]
    have hb0 : ι (b : F) ≠ 0 := by
      intro h
      apply C1_xA_ne
      rw [h1, h, zero_mul]
    have hc0 : ι (c : F) ≠ 0 := by
      intro h
      apply C1_xA_ne
      rw [h1, h, mul_zero]
    have h2 := C1_order_mul hb0 hc0
    rw [← h1, C1_xA_order] at h2
    have h3 := C1_mem b
    have h4 := C1_mem c
    rcases (by omega : (ι (b : F)).order = 0 ∨ (ι (c : F)).order = 0) with h | h
    · left
      exact C1_isUnit hb0 h
    · right
      exact C1_isUnit hc0 h

lemma C1_factor {a : A} (ha : a ≠ 0) : ∃ n : ℕ, Associated (xA ^ n) a := by
  have ha0 := C1_ne_zero ha
  have hnn := C1_mem a
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (ι (a : F)).order := ⟨_, Int.toNat_of_nonneg hnn⟩
  have hx0 : (xA : F) ≠ 0 := fun h => C1_xA_ne (by rw [h, map_zero])
  have hxn0 : ι (xA : F) ^ n ≠ 0 := pow_ne_zero _ C1_xA_ne
  have hxn : (ι (xA : F) ^ n).order = n := by
    rw [ι_xA, HahnSeries.single_pow, one_pow, HahnSeries.order_single one_ne_zero]
    simp
  have hord : (ι ((a : F) / (xA : F) ^ n)).order = 0 := by
    rw [map_div₀, map_pow, div_eq_mul_inv, C1_order_mul ha0 (inv_ne_zero hxn0),
      C1_order_inv hxn0, hxn]
    omega
  have hmem : (a : F) / (xA : F) ^ n ∈ A := by
    rw [mem_A_iff, C1_cond_iff, hord]
  refine ⟨n, ?_⟩
  have hu : IsUnit (⟨_, hmem⟩ : A) := by
    apply C1_isUnit
    · change ι ((a : F) / (xA : F) ^ n) ≠ 0
      rw [map_div₀, map_pow]
      exact div_ne_zero ha0 hxn0
    · exact hord
  refine ⟨hu.unit, ?_⟩
  apply Subtype.ext
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  change (xA : F) ^ n * ((a : F) / (xA : F) ^ n) = a
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hx0)]

instance A_dvr : IsDiscreteValuationRing A :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨xA, C1_irreducible, fun ha => C1_factor ha⟩

lemma C2_xA_ne_zero : (xA : F) ≠ 0 := by
  intro h
  have h1 := ι_xA
  rw [h, map_zero] at h1
  exact HahnSeries.single_ne_zero one_ne_zero h1.symm

lemma C2_xA_mem : xA ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u⁻¹ : Aˣ) : A) * xA = 1 := by rw [← hu]; simp
  have h2 : HahnSeries.single (1 : ℤ) (1 : ℚ) * ι (((u⁻¹ : Aˣ) : A) : F) = 1 := by
    rw [← ι_xA, ← map_mul, mul_comm]
    have h3 := congrArg (fun a : A => (a : F)) h1
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h3
    rw [h3, map_one]
  have hmem : (((u⁻¹ : Aˣ) : A) : F) ∈ A := Subtype.prop _
  rw [mem_A_iff] at hmem
  rcases hmem with h0 | hord
  · rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  · have h4 := HahnSeries.order_single_mul_of_isRegular (g := (1 : ℤ)) (r := (1 : ℚ))
      (isRegular_one) (x := ι (((u⁻¹ : Aˣ) : A) : F)) (by
        intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2)
    rw [h2, HahnSeries.order_one] at h4
    omega

-- AGENT C (uses ι_xA)
lemma mem_maxA_pow (n : ℕ) (a : A) (q : PowerSeries ℚ)
    (h : ι (a : F) = coeL (PowerSeries.X ^ n * q)) :
    a ∈ (IsLocalRing.maximalIdeal A) ^ n := by
  have hs : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ n ≠ 0 :=
    pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
  have hw : ι ((a : F) / (xA : F) ^ n) = coeL q := by
    rw [map_div₀, map_pow, ι_xA, h, map_mul, map_pow, coeL, HahnSeries.ofPowerSeries_X,
      mul_div_cancel_left₀ _ hs]
  let w : A := ⟨(a : F) / (xA : F) ^ n, mem_A_of_ι_eq_coeL _ q hw⟩
  have ha : a = xA ^ n * w := by
    apply Subtype.ext
    simp only [w, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ C2_xA_ne_zero)]
  rw [ha]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow C2_xA_mem n)

-- AGENT C (uses constantCoeff_g_of_mem)
instance : IsLocalHom (algebraMap R A) := by
  constructor
  intro r hr
  by_contra hnu
  have hm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hnu
  have hc := constantCoeff_g_of_mem r hm
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hc
  have hmem : algebraMap R A r ∈ IsLocalRing.maximalIdeal A ^ 1 :=
    mem_maxA_pow 1 _ q (by rw [pow_one, ← hq]; exact ι_algebraMap r)
  rw [pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact hmem hr

lemma B_comap_eq : m0.comap (algebraMap (Polynomial ℚ) P) =
    RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) := by
  ext q
  simp [m0, ev00, Ideal.mem_comap, RingHom.mem_ker]

lemma B_comap_isMaximal : (m0.comap (algebraMap (Polynomial ℚ) P)).IsMaximal := by
  rw [B_comap_eq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨C q, by simp⟩)

lemma B_height_m0 : m0.height = 2 := by
  have := B_comap_isMaximal
  have : m0.LiesOver (m0.comap (algebraMap (Polynomial ℚ) P)) := ⟨rfl⟩
  rw [Polynomial.height_eq_height_add_one (m0.comap (algebraMap (Polynomial ℚ) P)) m0,
    IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField ℚ)]
  rfl

lemma dimR : ringKrullDim R = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m0 R, B_height_m0]
  rfl

-- the kernel element `y - e(x)`

def zP (n : ℕ) : P := X - C (PowerSeries.trunc n e)

def zR (n : ℕ) : R := algebraMap P R (zP n)

lemma E_xR_mem : algebraMap P R (C X) ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R m0]
  simp [m0, ev00]

lemma zR_succ (n : ℕ) : zR n - zR (n + 1) ∈ IsLocalRing.maximalIdeal R ^ n := by
  have h : zR n - zR (n + 1) = algebraMap P R (C (C (PowerSeries.coeff n e))) *
      (algebraMap P R (C X)) ^ n := by
    rw [zR, zR, ← map_sub (algebraMap P R), ← map_pow (algebraMap P R),
      ← map_mul (algebraMap P R)]
    congr 1
    rw [zP, zP, PowerSeries.trunc_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_add, map_mul, map_pow]
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow E_xR_mem n)

def E_ψ0 : P →+* DualNumber ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ (DualNumber ℚ)) 0)
    DualNumber.eps

lemma E_fst_ψ0 (p : P) : (E_ψ0 p).fst = ev00 p := by
  have : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp E_ψ0 = ev00 := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) ?_
    · simp [E_ψ0, ev00]
    · simp [E_ψ0, ev00]
  exact congrArg (fun f => f p) this

lemma E_ψ0_units (s : m0.primeCompl) : IsUnit (E_ψ0 s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, E_fst_ψ0]
  have : (s : P) ∉ m0 := s.2
  simp only [m0, RingHom.mem_ker] at this
  exact isUnit_iff_ne_zero.mpr this

def E_ψ : R →+* DualNumber ℚ := IsLocalization.lift (M := m0.primeCompl) E_ψ0_units

lemma E_ψ_algebraMap (p : P) : E_ψ (algebraMap P R p) = E_ψ0 p := IsLocalization.lift_eq _ _

lemma E_fst_ψ_of_mem (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) : (E_ψ r).fst = 0 := by
  let f : R →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp E_ψ
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨p, hp⟩ := ev00_surjective q
    refine ⟨algebraMap P R p, ?_⟩
    simp only [f, RingHom.comp_apply, E_ψ_algebraMap]
    rw [← hp, ← E_fst_ψ0]
    rfl
  have hmax : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hsurj
  have heq := IsLocalRing.eq_maximalIdeal hmax
  rw [← heq, RingHom.mem_ker] at hr
  exact hr

lemma zR_two_not_mem : zR 2 ∉ IsLocalRing.maximalIdeal R ^ 2 := by
  have hle : IsLocalRing.maximalIdeal R ^ 2 ≤ RingHom.ker E_ψ := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, map_mul]
    have h1 := E_fst_ψ_of_mem a ha
    have h2 := E_fst_ψ_of_mem b hb
    ext <;> simp [h1, h2]
  intro hz
  have h0 := hle hz
  rw [RingHom.mem_ker, zR, E_ψ_algebraMap] at h0
  have h1 := congrArg TrivSqZeroExt.snd h0
  simp [zP, E_ψ0, TrivSqZeroExt.algebraMap_eq_inl] at h1

-- AGENT C
lemma g_zR (n : ℕ) : g (zR n) = e - (PowerSeries.trunc n e : PowerSeries ℚ) := by
  simp [zR, zP, g_algebraMap, g0, PowerSeries.algebraMap_apply']

-- AGENT C
lemma zR_mem (n : ℕ) : algebraMap R A (zR n) ∈ IsLocalRing.maximalIdeal A ^ n := by
  have hd : PowerSeries.X ^ n ∣ e - (PowerSeries.trunc n e : PowerSeries ℚ) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [PowerSeries.coeff_trunc, hm]
  obtain ⟨q, hq⟩ := hd
  exact mem_maxA_pow n _ q (by rw [← hq, ← g_zR]; exact ι_algebraMap (zR n))

-- adic part (generic)
section adic
variable (R' A' : Type) [CommRing R'] [CommRing A'] [IsLocalRing R'] [IsLocalRing A']
  [Algebra R' A'] [IsLocalHom (algebraMap R' A')]

lemma hle : IsLocalRing.maximalIdeal R' ≤
    (IsLocalRing.maximalIdeal A').comap (algebraMap R' A') := fun r hr => by
  rw [Ideal.mem_comap]
  exact map_nonunit (algebraMap R' A') r hr

lemma pow_le_comap_pow (n : ℕ) : IsLocalRing.maximalIdeal R' ^ n ≤
    (IsLocalRing.maximalIdeal A' ^ n).comap (algebraMap R' A') :=
  (Ideal.pow_right_mono (hle R' A') n).trans (Ideal.le_comap_pow _ n)

def fam (n : ℕ) : AdicCompletion (IsLocalRing.maximalIdeal R') R' →+*
    A' ⧸ IsLocalRing.maximalIdeal A' ^ n :=
  (Ideal.quotientMap (IsLocalRing.maximalIdeal A' ^ n) (algebraMap R' A')
    (pow_le_comap_pow R' A' n)).comp (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R') n).toRingHom

lemma fam_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal A') hle).comp (fam R' A' n) =
      fam R' A' m := by
  ext x
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  apply pow_le_comap_pow R' A' m
  have h1 := (f.property hle).symm
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  exact h1

def Φg : AdicCompletion (IsLocalRing.maximalIdeal R') R' →+*
    AdicCompletion (IsLocalRing.maximalIdeal A') A' :=
  AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal A') (fam R' A') (fam_compat R' A')

lemma Φg_spec (n : ℕ) (x : AdicCompletion (IsLocalRing.maximalIdeal R') R') (r : R')
    (h : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R') n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal A') n (Φg R' A' x) =
      Ideal.Quotient.mk _ (algebraMap R' A' r) := by
  rw [Φg, AdicCompletion.evalₐ_liftRingHom, fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, h, Ideal.quotientMap_mk]

lemma Φg_not_injective (zs : ℕ → R')
    (hz : ∀ n, zs n - zs (n + 1) ∈ IsLocalRing.maximalIdeal R' ^ n)
    (hA : ∀ n, algebraMap R' A' (zs n) ∈ IsLocalRing.maximalIdeal A' ^ n)
    (h2 : zs 2 ∉ IsLocalRing.maximalIdeal R' ^ 2) :
    ¬ Function.Injective (Φg R' A') := by
  intro hinj
  have hz' : ∀ n, zs n ≡ zs (n + 1)
      [SMOD ((IsLocalRing.maximalIdeal R') ^ n • ⊤ : Submodule R' R')] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact hz n
  let z := AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ zs hz')
  have hev : ∀ n, AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R') n z =
      Ideal.Quotient.mk _ (zs n) := fun n => by
    simp [z, AdicCompletion.evalₐ_mk]
  have hΦ : Φg R' A' z = 0 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [Φg_spec R' A' n z (zs n) (hev n), map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hA n
  have hz0 : z = 0 := hinj (by rw [hΦ, map_zero])
  have := hev 2
  rw [hz0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at this
  exact h2 this

end adic

end

end OMA.P_mo_250398

open OMA.P_mo_250398 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250398.main) := by
  intro h
  exact Φg_not_injective R A zR zR_succ zR_mem zR_two_not_mem
    (h R A F dimR (Φg R A) (Φg_spec R A))
