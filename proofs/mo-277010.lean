import OMAStatements.S_mo_277010
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution

namespace MO277010

open OMA.S_mo_277010
open scoped BigOperators Polynomial

/-! ### Section 1: Algebraic power series `A^h`, slices, division, roots, and 1-variable IFT -/

abbrev P2 := MvPowerSeries (Fin 2) ℂ
abbrev Poly2 := MvPolynomial (Fin 2) ℂ
abbrev K2 := FractionRing P2
noncomputable abbrev Ah := henselization

noncomputable abbrev xP : P2 := MvPowerSeries.X 0
noncomputable abbrev yP : P2 := MvPowerSeries.X 1
noncomputable abbrev cP (z : ℂ) : P2 := MvPowerSeries.C z
noncomputable abbrev cf (a b : ℕ) (f : P2) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) f
noncomputable abbrev idx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b
noncomputable abbrev cc (f : P2) : ℂ := MvPowerSeries.constantCoeff f
noncomputable abbrev pd (i : Fin 2) (f : P2) : P2 := MvPowerSeries.pderiv ℂ i f

lemma idx_apply_zero (a b : ℕ) : idx a b 0 = a := by
  simp [idx]

lemma idx_apply_one (a b : ℕ) : idx a b 1 = b := by
  simp [idx]

lemma eq_idx (d : Fin 2 →₀ ℕ) : d = idx (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp [idx]

lemma idx_zero_zero : idx 0 0 = 0 := by
  ext i; fin_cases i <;> simp [idx]

lemma idx_add (a₁ b₁ a₂ b₂ : ℕ) : idx (a₁ + a₂) (b₁ + b₂) = idx a₁ b₁ + idx a₂ b₂ := by
  ext i; fin_cases i <;> simp [idx, add_comm, add_left_comm, add_assoc]

lemma idx_inj {a₁ b₁ a₂ b₂ : ℕ} (h : idx a₁ b₁ = idx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

lemma P2_ext {f g : P2} (h : ∀ a b, cf a b f = cf a b g) : f = g := by
  ext d
  rw [eq_idx d]
  exact h (d 0) (d 1)

lemma cf_zero_zero (f : P2) : cf 0 0 f = cc f := by
  change MvPowerSeries.coeff (idx 0 0) f = MvPowerSeries.constantCoeff f
  rw [idx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff]

lemma cf_add (a b : ℕ) (f g : P2) : cf a b (f + g) = cf a b f + cf a b g :=
  map_add _ f g

lemma cf_sub (a b : ℕ) (f g : P2) : cf a b (f - g) = cf a b f - cf a b g :=
  map_sub _ f g

lemma cf_neg (a b : ℕ) (f : P2) : cf a b (-f) = -cf a b f :=
  map_neg _ f

lemma cf_smul (a b : ℕ) (z : ℂ) (f : P2) : cf a b (z • f) = z * cf a b f := by
  simp [cf]

lemma cf_cP_mul (a b : ℕ) (z : ℂ) (f : P2) : cf a b (cP z * f) = z * cf a b f := by
  simp [cf, cP]

lemma cf_zero (a b : ℕ) : cf a b (0 : P2) = 0 :=
  map_zero _

lemma cf_cP (a b : ℕ) (z : ℂ) : cf a b (cP z) = if a = 0 ∧ b = 0 then z else 0 := by
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.C z) = _
  rw [MvPowerSeries.coeff_C]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; simp [idx_zero_zero]
  · have hne : idx a b ≠ 0 := fun he => h (idx_inj (he.trans idx_zero_zero.symm))
    simp [h, hne]

lemma cf_one (a b : ℕ) : cf a b (1 : P2) = if a = 0 ∧ b = 0 then 1 else 0 := by
  simpa using cf_cP a b 1

lemma cf_xP (a b : ℕ) : cf a b xP = if a = 1 ∧ b = 0 then 1 else 0 := by
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 0) = _
  rw [MvPowerSeries.coeff_X]
  have hiff : idx a b = Finsupp.single 0 1 ↔ a = 1 ∧ b = 0 := by
    constructor
    · intro h
      exact idx_inj (by simpa [idx] using h)
    · rintro ⟨rfl, rfl⟩; simp [idx]
  by_cases h : a = 1 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; simp [idx]
  · simp [h, hiff.not.mpr h]

lemma cf_yP (a b : ℕ) : cf a b yP = if a = 0 ∧ b = 1 then 1 else 0 := by
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 1) = _
  rw [MvPowerSeries.coeff_X]
  have hiff : idx a b = Finsupp.single 1 1 ↔ a = 0 ∧ b = 1 := by
    constructor
    · intro h
      exact idx_inj (by simpa [idx] using h)
    · rintro ⟨rfl, rfl⟩; simp [idx]
  by_cases h : a = 0 ∧ b = 1
  · rcases h with ⟨rfl, rfl⟩; simp [idx]
  · simp [h, hiff.not.mpr h]

lemma cf_xP_pow_mul (k a b : ℕ) (f : P2) :
    cf a b (xP ^ k * f) = if k ≤ a then cf (a - k) b f else 0 := by
  by_cases h : k ≤ a
  · have heq : idx a b = idx (a - k) b + Finsupp.single 0 k := by
      ext i; fin_cases i <;> simp [idx]; omega
    simp only [h, ↓reduceIte, cf]
    change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 0 ^ k * f) = _
    rw [heq, MvPowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single 0 k, idx (a - k) b)]
    · simp [MvPowerSeries.coeff_X_pow, idx]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = Finsupp.single 0 k
      · exfalso; apply hne; refine Prod.ext h1 ?_; rw [h1, add_comm] at hp; exact add_right_cancel hp
      · simp [MvPowerSeries.coeff_X_pow, h1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_comm _ _)) hnot
  · simp only [h, ↓reduceIte]
    change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 0 ^ k * f) = 0
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) hp
    have hne : p.1 ≠ Finsupp.single 0 k := by
      intro he; rw [he] at h0; simp at h0; omega
    rw [MvPowerSeries.coeff_X_pow, if_neg hne, zero_mul]

lemma cf_yP_pow_mul (k a b : ℕ) (f : P2) :
    cf a b (yP ^ k * f) = if k ≤ b then cf a (b - k) f else 0 := by
  by_cases h : k ≤ b
  · have heq : idx a b = idx a (b - k) + Finsupp.single 1 k := by
      ext i; fin_cases i <;> simp [idx]; omega
    simp only [h, ↓reduceIte, cf]
    change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 1 ^ k * f) = _
    rw [heq, MvPowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single 1 k, idx a (b - k))]
    · simp [MvPowerSeries.coeff_X_pow, idx]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = Finsupp.single 1 k
      · exfalso; apply hne; refine Prod.ext h1 ?_; rw [h1, add_comm] at hp; exact add_right_cancel hp
      · simp [MvPowerSeries.coeff_X_pow, h1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_comm _ _)) hnot
  · simp only [h, ↓reduceIte]
    change MvPowerSeries.coeff (idx a b) (MvPowerSeries.X 1 ^ k * f) = 0
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have h1 : p.1 1 + p.2 1 = b := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) hp
    have hne : p.1 ≠ Finsupp.single 1 k := by
      intro he; rw [he] at h1; simp at h1; omega
    rw [MvPowerSeries.coeff_X_pow, if_neg hne, zero_mul]

lemma cf_monomial (a b i j : ℕ) :
    cf a b (xP ^ i * yP ^ j) = if a = i ∧ b = j then 1 else 0 := by
  rw [cf_xP_pow_mul]
  by_cases hi : i ≤ a
  · rw [if_pos hi]
    have h1 := cf_yP_pow_mul j (a - i) b 1
    rw [mul_one, cf_one] at h1
    rw [h1]
    by_cases hj : j ≤ b
    · rw [if_pos hj]; by_cases hab : a = i ∧ b = j
      · rw [if_pos ⟨by omega, by omega⟩, if_pos hab]
      · rw [if_neg (by omega), if_neg hab]
    · rw [if_neg hj, if_neg (by omega)]
  · have hni : ¬(a = i ∧ b = j) := by omega
    simp [hi, hni]

lemma cf_mul (a b : ℕ) (f g : P2) :
    cf a b (f * g) =
      ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
        cf p.1 q.1 f * cf p.2 q.2 g := by
  change MvPowerSeries.coeff (idx a b) (f * g) = _
  rw [MvPowerSeries.coeff_mul, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun r _ => (idx r.1.1 r.2.1, idx r.1.2 r.2.2))
    (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_) (fun p hp => ?_) (fun _ _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hr ⊢
    rw [← idx_add, hr.1, hr.2]
  · have h1 := idx_inj (congrArg Prod.fst h)
    have h2 := idx_inj (congrArg Prod.snd h)
    rcases r₁ with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    rcases r₂ with ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
    simp_all
  · rw [Finset.mem_antidiagonal] at hp
    refine ⟨⟨(p.1 0, p.2 0), (p.1 1, p.2 1)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) hp,
             by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) hp⟩
    · exact Prod.ext (eq_idx p.1).symm (eq_idx p.2).symm

lemma cf_pd_zero (a b : ℕ) (f : P2) : cf a b (pd 0 f) = (a + 1 : ℂ) * cf (a + 1) b f := by
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.pderiv ℂ 0 f) = _
  rw [MvPowerSeries.coeff_pderiv]
  have heq : idx a b + Finsupp.single 0 1 = idx (a + 1) b := by
    ext i; fin_cases i <;> simp [idx, add_comm]
  rw [heq]; simp only [idx_apply_zero, cf]; ring

lemma cf_pd_one (a b : ℕ) (f : P2) : cf a b (pd 1 f) = (b + 1 : ℂ) * cf a (b + 1) f := by
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.pderiv ℂ 1 f) = _
  rw [MvPowerSeries.coeff_pderiv]
  have heq : idx a b + Finsupp.single 1 1 = idx a (b + 1) := by
    ext i; fin_cases i <;> simp [idx, add_comm]
  rw [heq]; simp only [idx_apply_one, cf]; ring

lemma isUnit_iff_cc_ne_zero (f : P2) : IsUnit f ↔ cc f ≠ 0 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

lemma mem_maxIdeal_P2_iff (f : P2) :
    f ∈ IsLocalRing.maximalIdeal P2 ↔ cc f = 0 := by
  change f ∈ nonunits P2 ↔ cc f = 0
  rw [mem_nonunits_iff, isUnit_iff_cc_ne_zero, not_not]

lemma coe_poly_injective : Function.Injective (fun p : Poly2 => (p : P2)) :=
  fun p q h => MvPolynomial.ext _ _ fun d => by
    simpa [MvPolynomial.coeff_coe] using congrArg (MvPowerSeries.coeff d) h

lemma coe_poly_ne_zero {p : Poly2} (hp : p ≠ 0) : (p : P2) ≠ 0 := fun h =>
  hp (coe_poly_injective (by simpa using h))

lemma cc_coe_poly (p : Poly2) : cc (p : P2) = MvPolynomial.eval 0 p := by
  change MvPowerSeries.constantCoeff (p : P2) = _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe, MvPolynomial.eval_eq']
  simp only [Pi.zero_apply, zero_pow_eq]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    have ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hall; push Not at hall; exact hd (Finsupp.ext hall)
    have hprod : ∏ j : Fin 2, (if d j = 0 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hprod, mul_zero]
  · intro h0; rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]

/-! #### Exact membership characterizations of `zariskiLocalRing` and `henselization` -/

lemma mem_zariski_iff (f : P2) :
    f ∈ zariskiLocalRing ↔
      ∃ p q : Poly2, MvPolynomial.eval 0 q ≠ 0 ∧ (q : P2) * f = p := by
  let S : Subalgebra ℂ P2 :=
    { carrier := { f | ∃ p q : Poly2, MvPolynomial.eval 0 q ≠ 0 ∧ (q : P2) * f = p }
      mul_mem' := by
        rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        push_cast
        calc ((q₁ : P2) * q₂) * (a * b) = ((q₁ : P2) * a) * ((q₂ : P2) * b) := by ring
          _ = (p₁ : P2) * p₂ := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
        refine ⟨q₂ * p₁ + q₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        push_cast
        calc ((q₁ : P2) * q₂) * (a + b)
            = (q₂ : P2) * ((q₁ : P2) * a) + (q₁ : P2) * ((q₂ : P2) * b) := by ring
          _ = (q₂ : P2) * p₁ + (q₁ : P2) * p₂ := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun z =>
        ⟨(MvPolynomial.C z : Poly2), 1, by simp, by
          simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]⟩ }
  have hEq : zariskiLocalRing = S :=
    le_antisymm (Algebra.adjoin_le fun _ h => h) (fun _ h => Algebra.subset_adjoin h)
  exact Iff.of_eq (congrArg (f ∈ ·) hEq)

noncomputable def polyToP2AlgHom : Poly2 →ₐ[ℂ] P2 where
  toRingHom := MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ)
  commutes' z := by
    change ((MvPolynomial.C z : Poly2) : P2) = algebraMap ℂ P2 z
    simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]

noncomputable def polyToK2 : Poly2 →+* K2 :=
  (algebraMap P2 K2).comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ))

lemma polyToK2_injective : Function.Injective polyToK2 :=
  (IsFractionRing.injective P2 K2).comp coe_poly_injective

/-- The subfield `ℂ(x, y)` inside `Frac(ℂ[[x, y]])`. -/
noncomputable def ratFuncSubfield : Subfield K2 where
  carrier := { r | ∃ p q : Poly2, q ≠ 0 ∧ polyToK2 q * r = polyToK2 p }
  mul_mem' := by
    rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_mul, map_mul]
    calc (polyToK2 q₁ * polyToK2 q₂) * (a * b)
        = (polyToK2 q₁ * a) * (polyToK2 q₂ * b) := by ring
      _ = polyToK2 p₁ * polyToK2 p₂ := by rw [h₁, h₂]
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
    refine ⟨q₂ * p₁ + q₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    simp only [map_mul, map_add]
    calc (polyToK2 q₁ * polyToK2 q₂) * (a + b)
        = polyToK2 q₂ * (polyToK2 q₁ * a) + polyToK2 q₁ * (polyToK2 q₂ * b) := by ring
      _ = polyToK2 q₂ * polyToK2 p₁ + polyToK2 q₁ * polyToK2 p₂ := by rw [h₁, h₂]
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro a ⟨p, q, hq, h⟩
    exact ⟨-p, q, hq, by rw [map_neg, mul_neg, h]⟩
  inv_mem' := by
    rintro a ⟨p, q, hq, h⟩
    by_cases hp : p = 0
    · have hq0 : polyToK2 q ≠ 0 := fun e => hq (polyToK2_injective (by simpa using e))
      have ha : a = 0 := (mul_eq_zero.mp (by simpa [hp] using h)).resolve_left hq0
      exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    · have ha : a ≠ 0 := by
        intro ha0; apply hp; apply polyToK2_injective
        simpa [ha0] using h.symm
      refine ⟨q, p, hp, ?_⟩
      rw [← h, mul_assoc, mul_inv_cancel₀ ha, mul_one]

lemma polyToK2_mem_ratFunc (p : Poly2) : polyToK2 p ∈ ratFuncSubfield :=
  ⟨p, 1, one_ne_zero, by simp⟩

lemma zariski_mem_ratFunc (a : zariskiLocalRing) :
    algebraMap P2 K2 a.1 ∈ ratFuncSubfield := by
  obtain ⟨p, q, hq, heq⟩ := (mem_zariski_iff a.1).mp a.2
  have hqne : q ≠ 0 := fun h => hq (by simp [h])
  refine ⟨p, q, hqne, ?_⟩
  change algebraMap P2 K2 (q : P2) * algebraMap P2 K2 a.1 = algebraMap P2 K2 (p : P2)
  rw [← map_mul, heq]

lemma poly_exists_coeff_ne_zero {R : Type*} [Semiring R] {P : Polynomial R} (hP : P ≠ 0) :
    ∃ n, P.coeff n ≠ 0 := by
  by_contra hall; push Not at hall; exact hP (Polynomial.ext fun n => by simp [hall n])

lemma isAlgebraic_zariski_iff_poly (f : P2) :
    IsAlgebraic zariskiLocalRing f ↔
      ∃ P : Polynomial Poly2, P ≠ 0 ∧
        Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f P = 0 := by
  constructor
  · rintro ⟨P, hPne, hPeval⟩
    classical
    have hcoeff : ∀ n, ∃ p q : Poly2, MvPolynomial.eval 0 q ≠ 0 ∧
        (q : P2) * (P.coeff n).1 = p :=
      fun n => (mem_zariski_iff (P.coeff n).1).mp (P.coeff n).2
    choose pFn qFn hqFn heqFn using hcoeff
    let Q : Poly2 := ∏ n ∈ P.support, qFn n
    have hQ0 : MvPolynomial.eval 0 Q ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun n _ => hqFn n
    have hQne : Q ≠ 0 := fun h => hQ0 (by simp [h])
    let rFn : ℕ → Poly2 := fun n =>
      if hn : n ∈ P.support then pFn n * ∏ m ∈ P.support.erase n, qFn m else 0
    have hrFn : ∀ n, (rFn n : P2) = (Q : P2) * (P.coeff n).1 := by
      intro n
      by_cases hn : n ∈ P.support
      · simp only [rFn, hn, ↓reduceDIte, Q]
        rw [← Finset.mul_prod_erase P.support qFn hn]
        change ((pFn n * ∏ m ∈ P.support.erase n, qFn m : Poly2) : P2) =
          ((qFn n * ∏ m ∈ P.support.erase n, qFn m : Poly2) : P2) * (P.coeff n).1
        simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_prod]
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        calc (pFn n : P2) * ∏ m ∈ P.support.erase n, (qFn m : P2)
            = ((qFn n : P2) * (P.coeff n).1) * ∏ m ∈ P.support.erase n, (qFn m : P2) := by
                rw [heqFn n]
          _ = ((qFn n : P2) * ∏ m ∈ P.support.erase n, (qFn m : P2)) * (P.coeff n).1 := by ring
      · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [rFn, h0]
    let R : Polynomial Poly2 := ∑ n ∈ P.support, Polynomial.monomial n (rFn n)
    refine ⟨R, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hPne
      intro hR0
      have hc0 : R.coeff n₀ = 0 := by simp [hR0]
      have hc1 : R.coeff n₀ = rFn n₀ := by
        simp [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn₀]
      have hmul : (Q : P2) * (P.coeff n₀).1 = 0 := by
        rw [← hrFn n₀, ← hc1, hc0, MvPolynomial.coe_zero]
      rcases mul_eq_zero.mp hmul with hQ | hPn
      · exact coe_poly_ne_zero hQne hQ
      · exact (Polynomial.mem_support_iff.mp hn₀) (Subtype.ext hPn)
    · simp only [R, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      have hsum : ∑ n ∈ P.support, (MvPolynomial.coeToMvPowerSeries.ringHom (rFn n)) * f ^ n =
          (Q : P2) * Polynomial.aeval f P := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        have heq1 : ∑ n ∈ P.support, (rFn n : P2) * f ^ n =
            ∑ n ∈ P.support, (Q : P2) * ((P.coeff n).1 * f ^ n) :=
          Finset.sum_congr rfl fun n _ => by rw [hrFn n, mul_assoc]
        change ∑ n ∈ P.support, (rFn n : P2) * f ^ n = _
        rw [heq1]
        refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn))) ?_
        intro n _ hn
        have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [h0]
      rw [hsum, hPeval, mul_zero]
  · rintro ⟨P, hPne, hPeval⟩
    let R : Polynomial zariskiLocalRing := P.map
      { toFun := polyToZariski
        map_one' := Subtype.ext (by simp [polyToZariski])
        map_mul' := fun a b => Subtype.ext (by simp [polyToZariski])
        map_zero' := Subtype.ext (by simp [polyToZariski])
        map_add' := fun a b => Subtype.ext (by simp [polyToZariski]) }
    refine ⟨R, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := poly_exists_coeff_ne_zero hPne
      intro hR0
      have hc : (R.coeff n₀).1 = 0 := by simp [hR0]
      simp only [R, Polynomial.coeff_map] at hc
      exact hn₀ (coe_poly_injective (by simpa [polyToZariski] using hc))
    · rw [Polynomial.aeval_def]; dsimp only [R]; rw [Polynomial.eval₂_map]
      exact hPeval

lemma isAlgebraic_zariski_iff_ratFunc (f : P2) :
    IsAlgebraic zariskiLocalRing f ↔ IsAlgebraic ratFuncSubfield (algebraMap P2 K2 f) := by
  rw [isAlgebraic_zariski_iff_poly]
  constructor
  · rintro ⟨P, hPne, hPeval⟩
    let phi : Poly2 →+* ratFuncSubfield :=
      { toFun := fun p => ⟨polyToK2 p, polyToK2_mem_ratFunc p⟩
        map_one' := Subtype.ext (map_one polyToK2)
        map_mul' := fun a b => Subtype.ext (map_mul polyToK2 a b)
        map_zero' := Subtype.ext (map_zero polyToK2)
        map_add' := fun a b => Subtype.ext (map_add polyToK2 a b) }
    refine ⟨P.map phi, ?_, ?_⟩
    · intro h0
      obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
      have hc : (P.map phi).coeff n = 0 := by simp [h0]
      rw [Polynomial.coeff_map] at hc
      exact hn (polyToK2_injective (by simpa [phi] using congrArg Subtype.val hc))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ratFuncSubfield K2).comp phi = polyToK2 := rfl
      rw [hcomp]
      have := congrArg (algebraMap P2 K2) hPeval
      rw [Polynomial.hom_eval₂, map_zero] at this
      exact this
  · rintro ⟨P, hPne, hPeval⟩
    classical
    have hcoeff : ∀ n, ∃ p q : Poly2, q ≠ 0 ∧ polyToK2 q * (P.coeff n).1 = polyToK2 p :=
      fun n => (P.coeff n).2
    choose pFn qFn hqFn heqFn using hcoeff
    let Q : Poly2 := ∏ n ∈ P.support, qFn n
    have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hqFn n
    let rFn : ℕ → Poly2 := fun n =>
      if n ∈ P.support then pFn n * ∏ m ∈ P.support.erase n, qFn m else 0
    have hrFn : ∀ n, polyToK2 (rFn n) = polyToK2 Q * (P.coeff n).1 := by
      intro n
      by_cases hn : n ∈ P.support
      · dsimp only [rFn, Q]; split_ifs
        rw [← Finset.mul_prod_erase P.support qFn hn, map_mul, map_mul, map_prod]
        calc polyToK2 (pFn n) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m)
            = (polyToK2 (qFn n) * (P.coeff n).1) *
                ∏ m ∈ P.support.erase n, polyToK2 (qFn m) := by rw [heqFn n]
          _ = (polyToK2 (qFn n) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m)) *
                (P.coeff n).1 := by ring
      · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [rFn, h0]
    let R : Polynomial Poly2 := ∑ n ∈ P.support, Polynomial.monomial n (rFn n)
    refine ⟨R, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hPne
      intro hR0
      have hc : rFn n₀ = 0 := by
        have := congrArg (fun S : Polynomial Poly2 => S.coeff n₀) hR0
        simpa [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn₀] using this
      have hmul : polyToK2 Q * (P.coeff n₀).1 = 0 := by rw [← hrFn n₀, hc, map_zero]
      rcases mul_eq_zero.mp hmul with hQ | hPn
      · exact hQne (polyToK2_injective (by simpa using hQ))
      · exact (Polynomial.mem_support_iff.mp hn₀) (Subtype.ext hPn)
    · apply IsFractionRing.injective P2 K2
      rw [map_zero, Polynomial.hom_eval₂]
      change Polynomial.eval₂ polyToK2 (algebraMap P2 K2 f) R = 0
      simp only [R, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      have hsum : ∑ n ∈ P.support, polyToK2 (rFn n) * (algebraMap P2 K2 f) ^ n =
          polyToK2 Q * Polynomial.aeval (algebraMap P2 K2 f) P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hrFn n, mul_assoc]; rfl
      rw [hsum, hPeval, mul_zero]

/-- The algebraic closure of `ℂ(x, y)` inside `Frac(ℂ[[x, y]])`. -/
noncomputable abbrev algField : IntermediateField ratFuncSubfield K2 :=
  algebraicClosure ratFuncSubfield K2

lemma mem_algField_iff (r : K2) : r ∈ algField ↔ IsAlgebraic ratFuncSubfield r :=
  mem_algebraicClosure_iff

lemma mem_Ah_iff_algField (f : P2) : f ∈ Ah ↔ algebraMap P2 K2 f ∈ algField := by
  let S : Subalgebra ℂ P2 :=
    { carrier := { f | algebraMap P2 K2 f ∈ algField }
      mul_mem' := fun {a b} ha hb => by change algebraMap P2 K2 (a * b) ∈ algField; rw [map_mul]; exact algField.mul_mem ha hb
      one_mem' := by change algebraMap P2 K2 1 ∈ algField; rw [map_one]; exact algField.one_mem
      add_mem' := fun {a b} ha hb => by change algebraMap P2 K2 (a + b) ∈ algField; rw [map_add]; exact algField.add_mem ha hb
      zero_mem' := by change algebraMap P2 K2 0 ∈ algField; rw [map_zero]; exact algField.zero_mem
      algebraMap_mem' := fun z => by
        have hz : algebraMap P2 K2 (algebraMap ℂ P2 z) = polyToK2 (MvPolynomial.C z) := by
          change algebraMap P2 K2 (algebraMap ℂ P2 z) = algebraMap P2 K2 ((MvPolynomial.C z : Poly2) : P2)
          congr 1
          simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
        change algebraMap P2 K2 (algebraMap ℂ P2 z) ∈ algField; rw [hz]
        exact algField.algebraMap_mem ⟨polyToK2 (MvPolynomial.C z), polyToK2_mem_ratFunc _⟩ }
  have hEq : Ah = S := by
    refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · intro f hf
      exact (mem_algField_iff _).mpr ((isAlgebraic_zariski_iff_ratFunc f).mp hf)
    · intro f hf
      exact Algebra.subset_adjoin
        ((isAlgebraic_zariski_iff_ratFunc f).mpr ((mem_algField_iff _).mp hf))
  exact Iff.of_eq (congrArg (f ∈ ·) hEq)

lemma mem_Ah_iff_poly (f : P2) :
    f ∈ Ah ↔
      ∃ P : Polynomial Poly2, P ≠ 0 ∧
        Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f P = 0 := by
  rw [mem_Ah_iff_algField, mem_algField_iff, ← isAlgebraic_zariski_iff_ratFunc,
    isAlgebraic_zariski_iff_poly]

lemma coe_poly_mem_Ah (p : Poly2) : (p : P2) ∈ Ah :=
  (polyToHenselization p).2

lemma xP_mem_Ah : xP ∈ Ah := by
  simpa using coe_poly_mem_Ah (MvPolynomial.X 0)

lemma yP_mem_Ah : yP ∈ Ah := by
  simpa using coe_poly_mem_Ah (MvPolynomial.X 1)

lemma cP_mem_Ah (z : ℂ) : cP z ∈ Ah := by
  have : cP z = algebraMap ℂ P2 z := rfl
  rw [this]; exact Ah.algebraMap_mem z

lemma mem_algField_of_isAlgebraic {r : K2} (hr : IsAlgebraic algField r) : r ∈ algField := by
  have : Algebra.IsIntegral ratFuncSubfield algField :=
    Algebra.isIntegral_def.mpr fun x =>
      isIntegral_algebraMap_iff Subtype.val_injective |>.mp (mem_algebraicClosure_iff.mp x.2).isIntegral
  rw [mem_algField_iff, isAlgebraic_iff_isIntegral]
  exact isIntegral_trans _ hr.isIntegral

lemma mem_Ah_of_poly_algField {f : P2} {P : Polynomial algField} (hP : P ≠ 0)
    (heval : Polynomial.aeval (algebraMap P2 K2 f) P = 0) : f ∈ Ah :=
  (mem_Ah_iff_algField f).mpr (mem_algField_of_isAlgebraic ⟨P, hP, heval⟩)

lemma mem_Ah_of_mul {f g h : P2} (hf : f ∈ Ah) (hg : g ∈ Ah) (hg0 : g ≠ 0)
    (heq : g * h = f) : h ∈ Ah := by
  rw [mem_Ah_iff_algField] at hf hg ⊢
  have hgK : algebraMap P2 K2 g ≠ 0 := fun e =>
    hg0 (IsFractionRing.injective P2 K2 (by simpa using e))
  have hhK : algebraMap P2 K2 h = (algebraMap P2 K2 g)⁻¹ * algebraMap P2 K2 f := by
    rw [eq_inv_mul_iff_mul_eq₀ hgK, ← map_mul, heq]
  rw [hhK]
  exact algField.mul_mem (algField.inv_mem hg) hf

lemma inv_mem_Ah {u : P2} (hu : u ∈ Ah) (hcc : cc u ≠ 0) :
    ∃ v : P2, v ∈ Ah ∧ cc v = (cc u)⁻¹ ∧ u * v = 1 := by
  obtain ⟨uU, rfl⟩ := (isUnit_iff_cc_ne_zero u).mpr hcc
  refine ⟨↑uU⁻¹, mem_Ah_of_mul Ah.one_mem hu (by intro h; exact hcc (by simp [h])) uU.mul_inv,
    ?_, uU.mul_inv⟩
  have h1 : cc ↑uU * cc ↑uU⁻¹ = 1 := by rw [← map_mul, uU.mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right h1

lemma isUnit_Ah_iff (u : Ah) : IsUnit u ↔ cc u.1 ≠ 0 := by
  constructor
  · rintro ⟨uU, rfl⟩
    exact (isUnit_iff_cc_ne_zero uU.1.1).mp
      ⟨⟨uU.1.1, uU.inv.1, congrArg Subtype.val uU.val_inv, congrArg Subtype.val uU.inv_val⟩, rfl⟩
  · intro hcc
    obtain ⟨v, hv, _, huv⟩ := inv_mem_Ah u.2 hcc
    exact ⟨⟨u, ⟨v, hv⟩, Subtype.ext huv, Subtype.ext (show v * u.1 = 1 by rw [mul_comm, huv])⟩, rfl⟩

/-! #### `m`-th roots of units in `A^h` -/

lemma exists_root_one_P2 {u : P2} (hcc : cc u = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : P2, cc v = 1 ∧ v ^ m = u := by
  -- Construct `v` by homogeneous-degree recursion: `v = ∑_{n} v_n`, `v_0 = 1`.
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let step : ∀ n : ℕ, (∀ k < n, P2) → P2 := fun n prev =>
    if n = 0 then 1
    else
      let s : P2 := ∑ k : Fin n, prev k.1 k.2
      let r : P2 := u - s ^ m
      (m : ℂ)⁻¹ • show P2 from fun d => if d 0 + d 1 = n then MvPowerSeries.coeff d r else 0
  let vSeq : ℕ → P2 := fun n => Nat.strongRecOn n step
  have hvSeq_eq : ∀ n, vSeq n = step n (fun k _ => vSeq k) := fun n => by
    exact WellFounded.fix_eq Nat.lt_wfRel.wf step n
  have hvSeq_supp : ∀ n d, d 0 + d 1 ≠ n → MvPowerSeries.coeff d (vSeq n) = 0 := by
    intro n d hd
    rw [hvSeq_eq n]; dsimp only [step]
    split_ifs with hn
    · subst hn
      rw [MvPowerSeries.coeff_one, if_neg]
      intro h0; exact hd (by simp [h0])
    · change (m : ℂ)⁻¹ * (if d 0 + d 1 = n then _ else 0) = 0; simp [hd]
  let v : P2 := show P2 from fun d => MvPowerSeries.coeff d (vSeq (d 0 + d 1))
  have hv_trunc : ∀ N d, d 0 + d 1 < N →
      MvPowerSeries.coeff d v = MvPowerSeries.coeff d (∑ k ∈ Finset.range N, vSeq k) := by
    intro N d hd
    simp only [v, map_sum]
    rw [Finset.sum_eq_single (d 0 + d 1)]
    · rfl
    · intro k _ hk; exact hvSeq_supp k d hk.symm
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  have hpow_agree : ∀ {f g : P2} {N : ℕ},
      (∀ d, d 0 + d 1 ≤ N → MvPowerSeries.coeff d f = MvPowerSeries.coeff d g) →
      ∀ r d, d 0 + d 1 ≤ N → MvPowerSeries.coeff d (f ^ r) = MvPowerSeries.coeff d (g ^ r) := by
    intro f g N hfg r
    induction r with
    | zero => intro d _; simp
    | succ r ih =>
      intro d hd
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = d 0 := by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) hp
      have h1 : p.1 1 + p.2 1 = d 1 := by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 1) hp
      rw [ih p.1 (by omega), hfg p.2 (by omega)]
  have hpow_step : ∀ (s w : P2) (n : ℕ), n ≥ 1 → cc s = 1 →
      (∀ d, d 0 + d 1 ≠ n → MvPowerSeries.coeff d w = 0) →
      ∀ (r : ℕ) d, d 0 + d 1 = n →
        MvPowerSeries.coeff d ((s + w) ^ r) =
          MvPowerSeries.coeff d (s ^ r) + (r : ℂ) * MvPowerSeries.coeff d w := by
    intro s w n hn hs hw r
    induction r with
    | zero => intro d _; simp
    | succ r ih =>
      intro d hd
      have hsw_lt : ∀ e, e 0 + e 1 < n →
          MvPowerSeries.coeff e (s + w) = MvPowerSeries.coeff e s := by
        intro e he; simp [hw e (by omega)]
      have hpow_lt : ∀ e, e 0 + e 1 < n →
          MvPowerSeries.coeff e ((s + w) ^ r) = MvPowerSeries.coeff e (s ^ r) := by
        intro e he
        exact hpow_agree (fun e' he' => hsw_lt e' (by omega)) r e le_rfl
      have hpow_zero : MvPowerSeries.coeff 0 (s ^ r) = 1 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_pow]; change cc s ^ r = 1; rw [hs, one_pow]
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      have hsplit : ∀ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 ((s + w) ^ r) * MvPowerSeries.coeff p.2 (s + w) =
            MvPowerSeries.coeff p.1 (s ^ r) * MvPowerSeries.coeff p.2 s +
              (if p.1 = d then (r : ℂ) * MvPowerSeries.coeff d w else 0) +
              (if p.2 = d then MvPowerSeries.coeff d w else 0) := by
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have h0 : p.1 0 + p.2 0 = d 0 := by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) hp
        have h1 : p.1 1 + p.2 1 = d 1 := by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 1) hp
        by_cases hp1 : p.1 = d
        · have hp2 : p.2 = 0 := by
            ext i; have := congrArg (fun e : Fin 2 →₀ ℕ => e i) hp; rw [hp1] at this; simp at this; omega
          have hnd : p.2 ≠ d := by rw [hp2]; intro he; rw [← he] at hd; simp at hd; omega
          have h0d : (0 : Fin 2 →₀ ℕ) ≠ d := by rw [← hp2]; exact hnd
          rw [hp1, hp2, if_pos rfl, if_neg h0d, ih d hd, hsw_lt 0 (by simp; omega),
            MvPowerSeries.coeff_zero_eq_constantCoeff]
          change (_ + _) * cc s = _ * cc s + _ + 0; rw [hs]; ring
        · by_cases hp2 : p.2 = d
          · have hp10 : p.1 = 0 := by
              ext i; have := congrArg (fun e : Fin 2 →₀ ℕ => e i) hp; rw [hp2] at this; simp at this; omega
            rw [hp10, hp2, if_neg (by rw [← hp10]; exact hp1), if_pos rfl,
              hpow_lt 0 (by simp; omega), hpow_zero, map_add]
            ring
          · have hlt1 : p.1 0 + p.1 1 < n := by
              by_contra hge
              have heq2 : p.2 0 = 0 ∧ p.2 1 = 0 := by omega
              exact hp1 (by
                ext i; fin_cases i
                · change p.1 0 = d 0; omega
                · change p.1 1 = d 1; omega)
            have hlt2 : p.2 0 + p.2 1 < n := by
              by_contra hge
              exact hp2 (by
                ext i; fin_cases i
                · change p.2 0 = d 0; omega
                · change p.2 1 = d 1; omega)
            rw [if_neg hp1, if_neg hp2, hpow_lt p.1 hlt1, hsw_lt p.2 hlt2]
            ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ p ∈ Finset.antidiagonal d,
          (if p.1 = d then (r : ℂ) * MvPowerSeries.coeff d w else 0) =
            (r : ℂ) * MvPowerSeries.coeff d w := by
        rw [Finset.sum_eq_single (d, 0)]
        · simp
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          split_ifs with h1
          · exfalso; apply hne
            refine Prod.ext h1 ?_
            ext i; have := congrArg (fun e : Fin 2 →₀ ℕ => e i) hp; rw [h1] at this; simp at this; exact this
          · rfl
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (add_zero d)) hmem
      have hs2 : ∑ p ∈ Finset.antidiagonal d,
          (if p.2 = d then MvPowerSeries.coeff d w else 0) = MvPowerSeries.coeff d w := by
        rw [Finset.sum_eq_single (0, d)]
        · simp
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          split_ifs with h2
          · exfalso; apply hne
            refine Prod.ext ?_ h2
            ext i; have := congrArg (fun e : Fin 2 →₀ ℕ => e i) hp; rw [h2] at this; simp at this; exact this
          · rfl
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hmem
      rw [hs1, hs2]; push_cast; ring
  have hcc_sum : ∀ n ≥ 1, cc (∑ k ∈ Finset.range n, vSeq k) = 1 := by
    intro n hn
    change (MvPowerSeries.coeff 0) (∑ k ∈ Finset.range n, vSeq k) = 1
    rw [map_sum, Finset.sum_eq_single 0]
    · rw [hvSeq_eq 0]; simp [step]
    · intro k _ hk; exact hvSeq_supp k 0 (by simp; omega)
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hmain : ∀ n d, d 0 + d 1 = n →
      MvPowerSeries.coeff d ((∑ k ∈ Finset.range (n + 1), vSeq k) ^ m) =
        MvPowerSeries.coeff d u := by
    intro n d hd
    cases n with
    | zero =>
      have hd0 : d = 0 := by
        ext i; fin_cases i
        · change d 0 = 0; omega
        · change d 1 = 0; omega
      subst hd0
      rw [Finset.range_one, Finset.sum_singleton, hvSeq_eq 0]
      simp only [step, ↓reduceIte, one_pow, MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact hcc.symm
    | succ n =>
      rw [Finset.sum_range_succ,
        hpow_step _ _ (n + 1) (by omega) (hcc_sum (n + 1) (by omega)) (hvSeq_supp (n + 1)) m d hd]
      have hvn : MvPowerSeries.coeff d (vSeq (n + 1)) =
          (m : ℂ)⁻¹ * (MvPowerSeries.coeff d u -
            MvPowerSeries.coeff d ((∑ k ∈ Finset.range (n + 1), vSeq k) ^ m)) := by
        rw [hvSeq_eq (n + 1)]
        simp only [step, Nat.succ_ne_zero, ↓reduceIte, Fin.sum_univ_eq_sum_range, map_sub]
        change (m : ℂ)⁻¹ * (if d 0 + d 1 = n + 1 then _ else 0) = _
        rw [if_pos hd]
      rw [hvn, ← mul_assoc, mul_inv_cancel₀ hmC, one_mul, add_sub_cancel]
  refine ⟨v, ?_, ?_⟩
  · change MvPowerSeries.coeff 0 v = 1
    rw [hv_trunc 1 0 (by simp),
      Finset.range_one, Finset.sum_singleton, hvSeq_eq 0]
    simp [step]
  · ext d
    let n := d 0 + d 1
    rw [hpow_agree (fun e he => hv_trunc (n + 1) e (by omega)) m d le_rfl]
    exact hmain n d rfl

lemma exists_root_one_Ah {u : P2} (hu : u ∈ Ah) (hcc : cc u = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : P2, v ∈ Ah ∧ cc v = 1 ∧ v ^ m = u := by
  obtain ⟨v, hvcc, hvm⟩ := exists_root_one_P2 hcc hm
  refine ⟨v, ?_, hvcc, hvm⟩
  have huA : algebraMap P2 K2 u ∈ algField := (mem_Ah_iff_algField u).mp hu
  let P : Polynomial algField := Polynomial.X ^ m - Polynomial.C ⟨algebraMap P2 K2 u, huA⟩
  have hPne : P ≠ 0 := by
    intro h0
    have hc : P.coeff m = 0 := by simp [h0]
    have hm0 : m ≠ 0 := by omega
    simp [P, Polynomial.coeff_C, hm0] at hc
  refine mem_Ah_of_poly_algField hPne ?_
  simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change (algebraMap P2 K2 v) ^ m - algebraMap P2 K2 u = 0
  rw [← map_pow, hvm, sub_self]

lemma exists_root_Ah {u : P2} (hu : u ∈ Ah) (hcc : cc u ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : P2, v ∈ Ah ∧ cc v ≠ 0 ∧ v ^ m = u := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (cc u) (show 0 < m by omega)
  have hζ0 : ζ ≠ 0 := by intro h; apply hcc; rw [← hζ, h, zero_pow (by omega)]
  have hu' : cP (cc u)⁻¹ * u ∈ Ah := Ah.mul_mem (cP_mem_Ah _) hu
  have hcc' : cc (cP (cc u)⁻¹ * u) = 1 := by simp [cP, inv_mul_cancel₀ hcc]
  obtain ⟨w, hw, hwcc, hwm⟩ := exists_root_one_Ah hu' hcc' hm
  refine ⟨cP ζ * w, Ah.mul_mem (cP_mem_Ah ζ) hw, by simp [cP, hwcc, hζ0], ?_⟩
  rw [mul_pow, hwm, ← map_pow, hζ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcc, map_one, one_mul]

/-! #### Formal partial derivatives preserve `A^h` -/

lemma pderiv_mem_Ah (i : Fin 2) {f : P2} (hf : f ∈ Ah) : pd i f ∈ Ah := by
  have hfK : IsAlgebraic ratFuncSubfield (algebraMap P2 K2 f) :=
    (mem_algField_iff _).mp ((mem_Ah_iff_algField f).mp hf)
  have hfInt : IsIntegral ratFuncSubfield (algebraMap P2 K2 f) := hfK.isIntegral
  let P : Polynomial ratFuncSubfield := minpoly ratFuncSubfield (algebraMap P2 K2 f)
  have hPirr : Irreducible P := minpoly.irreducible hfInt
  have hPpos : 0 < P.natDegree := minpoly.natDegree_pos hfInt
  have hPeval : Polynomial.aeval (algebraMap P2 K2 f) P = 0 :=
    minpoly.aeval ratFuncSubfield (algebraMap P2 K2 f)
  have : CharZero ratFuncSubfield := by
    refine ⟨fun a b hab => ?_⟩
    have hK : (a : K2) = (b : K2) := by simpa using congrArg Subtype.val hab
    have hP2 : (a : P2) = (b : P2) := IsFractionRing.injective P2 K2 (by simpa using hK)
    have hC : (a : ℂ) = (b : ℂ) := by simpa using congrArg cc hP2
    exact Nat.cast_injective hC
  have hPder_ne : P.derivative ≠ 0 :=
    by
    intro h0
    have hc := congrArg (fun S => S.coeff (P.natDegree - 1)) h0
    simp only [Polynomial.coeff_zero, Polynomial.coeff_derivative,
      show P.natDegree - 1 + 1 = P.natDegree by omega] at hc
    rcases mul_eq_zero.mp hc with hlc | hdeg0
    · exact Polynomial.leadingCoeff_ne_zero.mpr hPirr.ne_zero hlc
    · have : (P.natDegree - 1 : ℕ) + 1 = 0 := by exact_mod_cast hdeg0
      omega
  have hPder_eval_ne : Polynomial.aeval (algebraMap P2 K2 f) P.derivative ≠ 0 := by
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd ratFuncSubfield _ h0
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hPder_ne)
      (Polynomial.natDegree_derivative_lt (ne_of_gt hPpos))
  -- Clear denominators of `P` to `Poly2[X]`.
  classical
  have hcoeff : ∀ n, ∃ p q : Poly2, q ≠ 0 ∧ polyToK2 q * (P.coeff n).1 = polyToK2 p :=
    fun n => (P.coeff n).2
  choose pFn qFn hqFn heqFn using hcoeff
  let Q : Poly2 := ∏ n ∈ P.support, qFn n
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hqFn n
  have hQK : polyToK2 Q ≠ 0 := fun e => hQne (polyToK2_injective (by simpa using e))
  let rFn : ℕ → Poly2 := fun n =>
    if n ∈ P.support then pFn n * ∏ m ∈ P.support.erase n, qFn m else 0
  have hrFn : ∀ n, polyToK2 (rFn n) = polyToK2 Q * (P.coeff n).1 := by
    intro n
    by_cases hn : n ∈ P.support
    · dsimp only [rFn, Q]; split_ifs
      rw [← Finset.mul_prod_erase P.support qFn hn, map_mul, map_mul, map_prod]
      calc polyToK2 (pFn n) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m)
          = (polyToK2 (qFn n) * (P.coeff n).1) *
              ∏ m ∈ P.support.erase n, polyToK2 (qFn m) := by rw [heqFn n]
        _ = (polyToK2 (qFn n) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m)) *
              (P.coeff n).1 := by ring
    · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [rFn, h0]
  have hsumP2 : ∑ n ∈ P.support, (rFn n : P2) * f ^ n = 0 := by
    apply IsFractionRing.injective P2 K2
    rw [map_zero, map_sum]
    have : ∑ n ∈ P.support, algebraMap P2 K2 ((rFn n : P2) * f ^ n) =
        polyToK2 Q * Polynomial.aeval (algebraMap P2 K2 f) P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_pow]
      change polyToK2 (rFn n) * (algebraMap P2 K2 f) ^ n = _
      rw [hrFn n, mul_assoc]; rfl
    rw [this, hPeval, mul_zero]
  -- Apply `MvPowerSeries.pderiv ℂ i` to `∑ (rFn n : P2) * f ^ n = 0`.
  have hdiff : (∑ n ∈ P.support, (MvPolynomial.pderiv i (rFn n) : P2) * f ^ n) +
      (∑ n ∈ P.support, (rFn n : P2) * ((n : ℂ) • f ^ (n - 1))) * pd i f = 0 := by
    have h0 := congrArg (MvPowerSeries.pderiv ℂ i) hsumP2
    rw [map_zero, map_sum] at h0
    have hterm : ∀ n ∈ P.support,
        MvPowerSeries.pderiv ℂ i ((rFn n : P2) * f ^ n) =
          (MvPolynomial.pderiv i (rFn n) : P2) * f ^ n +
            (rFn n : P2) * ((n : ℂ) • f ^ (n - 1)) * pd i f := by
      intro n _
      rw [Derivation.leibniz, MvPowerSeries.pderiv_coe, MvPowerSeries.pderiv_pow]
      simp only [smul_eq_mul]
      change (rFn n : P2) * ((n : P2) * f ^ (n - 1) * pd i f) +
        f ^ n * (MvPolynomial.pderiv i (rFn n) : P2) = _
      have hns : (n : ℂ) • f ^ (n - 1) = (n : P2) * f ^ (n - 1) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hns]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul] at h0
    simpa [smul_eq_mul] using h0
  let A : P2 := ∑ n ∈ P.support, (MvPolynomial.pderiv i (rFn n) : P2) * f ^ n
  let B : P2 := ∑ n ∈ P.support, (rFn n : P2) * ((n : ℂ) • f ^ (n - 1))
  have hA : A ∈ Ah :=
    Ah.sum_mem fun n _ => Ah.mul_mem (coe_poly_mem_Ah _) (Ah.pow_mem hf n)
  have hB : B ∈ Ah :=
    Ah.sum_mem fun n _ => Ah.mul_mem (coe_poly_mem_Ah _) (Ah.smul_mem (Ah.pow_mem hf _) _)
  have hBne : B ≠ 0 := by
    intro hB0
    have hBK : algebraMap P2 K2 B =
        polyToK2 Q * Polynomial.aeval (algebraMap P2 K2 f) P.derivative := by
      simp only [B, map_sum, map_mul, Algebra.smul_def, map_pow]
      have hder : Polynomial.aeval (algebraMap P2 K2 f) P.derivative =
          ∑ n ∈ P.support, (P.coeff n).1 * (n : K2) * (algebraMap P2 K2 f) ^ (n - 1) := by
        rw [Polynomial.aeval_eq_sum_range' (n := P.natDegree) (by have := Polynomial.natDegree_derivative_lt (ne_of_gt hPpos); omega)]
        have h1 : ∑ n ∈ P.support,
            (P.coeff n).1 * (n : K2) * (algebraMap P2 K2 f) ^ (n - 1) =
            ∑ n ∈ Finset.range (P.natDegree + 1),
              (P.coeff n).1 * (n : K2) * (algebraMap P2 K2 f) ^ (n - 1) := by
          refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn))) fun n _ hn => ?_
          have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
          simp [h0]
        rw [h1]; symm; rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero]; symm
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.coeff_derivative, Algebra.smul_def, Nat.add_sub_cancel]; push_cast; rfl
      rw [hder, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hnC : algebraMap P2 K2 (algebraMap ℂ P2 (n : ℂ)) = (n : K2) := by
        rw [map_natCast, map_natCast]
      rw [hnC]; change polyToK2 (rFn n) * ((n : K2) * (algebraMap P2 K2 f) ^ (n - 1)) = _
      rw [hrFn n]; ring
    rw [hB0, map_zero] at hBK
    exact mul_ne_zero hQK hPder_eval_ne hBK.symm
  exact mem_Ah_of_mul (Ah.neg_mem hA) hB hBne (eq_neg_of_add_eq_zero_right hdiff)

/-! #### Substitution helpers, slices, division by `x`/`y`, Taylor expansion, and `𝔪^k` -/

lemma hasSubst_of_cc_zero {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) :
    MvPowerSeries.HasSubst ψ :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero hψ

noncomputable abbrev subP (ψ : Fin 2 → P2) (f : P2) : P2 :=
  MvPowerSeries.subst ψ f

lemma subP_eq_algHom {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2) :
    subP ψ f = MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hψ) f :=
  congrFun (MvPowerSeries.coe_substAlgHom (hasSubst_of_cc_zero hψ)).symm f

lemma subP_X {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (i : Fin 2) :
    subP ψ (MvPowerSeries.X i) = ψ i :=
  MvPowerSeries.subst_X (hasSubst_of_cc_zero hψ) i

lemma subP_coe {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (p : Poly2) :
    subP ψ (p : P2) = MvPolynomial.aeval ψ p :=
  by have := hasSubst_of_cc_zero hψ; exact MvPowerSeries.subst_coe p

lemma subP_add {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f g : P2) :
    subP ψ (f + g) = subP ψ f + subP ψ g := by
  simp only [subP_eq_algHom hψ, map_add]

lemma subP_sub {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f g : P2) :
    subP ψ (f - g) = subP ψ f - subP ψ g := by
  simp only [subP_eq_algHom hψ, map_sub]

lemma subP_neg {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2) :
    subP ψ (-f) = -subP ψ f := by
  simp only [subP_eq_algHom hψ, map_neg]

lemma subP_mul {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f g : P2) :
    subP ψ (f * g) = subP ψ f * subP ψ g := by
  simp only [subP_eq_algHom hψ, map_mul]

lemma subP_pow {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2) (n : ℕ) :
    subP ψ (f ^ n) = (subP ψ f) ^ n := by
  simp only [subP_eq_algHom hψ, map_pow]

lemma subP_cP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (z : ℂ) :
    subP ψ (cP z) = cP z := by
  rw [subP_eq_algHom hψ]; exact (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hψ)).commutes z

lemma subP_smul {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (z : ℂ) (f : P2) :
    subP ψ (z • f) = z • subP ψ f := by
  simp only [subP_eq_algHom hψ, map_smul]

lemma subP_comp {ψ χ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (hχ : ∀ i, cc (χ i) = 0) (f : P2) :
    subP χ (subP ψ f) = subP (fun i => subP χ (ψ i)) f := by
  exact MvPowerSeries.subst_comp_subst_apply (hasSubst_of_cc_zero hψ) (hasSubst_of_cc_zero hχ) f

lemma cc_subP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2) :
    cc (subP ψ f) = cc f := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.subst ψ f) = MvPowerSeries.constantCoeff f
  rw [MvPowerSeries.constantCoeff_subst (hasSubst_of_cc_zero hψ)]
  rw [finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by by_contra h; push Not at h; exact hd (Finsupp.ext h)
    have h0 : MvPowerSeries.constantCoeff (d.prod fun j e => ψ j ^ e) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow]; change cc (ψ i) ^ d i = 0; rw [hψ i, zero_pow hi])
    rw [h0, smul_zero]

lemma subP_self (f : P2) : subP MvPowerSeries.X f = f :=
  congrFun MvPowerSeries.subst_self f

lemma cc_pair {a b : P2} (ha : cc a = 0) (hb : cc b = 0) : ∀ i : Fin 2, cc (![a, b] i) = 0 := by
  intro i; fin_cases i <;> assumption

lemma cc_xP : cc xP = 0 := by simp [xP]
lemma cc_yP : cc yP = 0 := by simp [yP]
lemma cc_zero : cc 0 = 0 := map_zero _
lemma cc_one : cc 1 = 1 := map_one _
lemma cc_add (f g : P2) : cc (f + g) = cc f + cc g := map_add _ f g
lemma cc_mul (f g : P2) : cc (f * g) = cc f * cc g := map_mul _ f g
lemma cc_pow (f : P2) (n : ℕ) : cc (f ^ n) = cc f ^ n := map_pow _ f n

/-- Truncation of `f : P2` to monomials of total degree `< N`, as a polynomial in `ℂ[x, y]`. -/
lemma aeval_monomial_idx {A : Type*} [CommSemiring A] [Algebra ℂ A]
    (ψ : Fin 2 → A) (a b : ℕ) (z : ℂ) :
    MvPolynomial.aeval ψ (MvPolynomial.monomial (idx a b) z) = z • (ψ 0 ^ a * ψ 1 ^ b) := by
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, idx_apply_zero, idx_apply_one]

noncomputable def jetPoly (N : ℕ) (f : P2) : Poly2 :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a),
    MvPolynomial.monomial (idx a b) (cf a b f)

lemma cf_jetPoly (N a b : ℕ) (f : P2) :
    cf a b (jetPoly N f : P2) = if a + b < N then cf a b f else 0 := by
  simp only [jetPoly, MvPolynomial.coeff_coe, cf]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : a + b < N
  · rw [if_pos h, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        rw [if_neg]; intro he; exact hb' (idx_inj he).2
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [if_neg]; intro he; exact ha' (idx_inj he).1
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' hb' => ?_
    rw [Finset.mem_range] at ha' hb'
    rw [if_neg]; intro he
    obtain ⟨rfl, rfl⟩ := idx_inj he; omega

lemma cf_sub_jetPoly {N a b : ℕ} (f : P2) (h : a + b < N) :
    cf a b (f - (jetPoly N f : P2)) = 0 := by
  rw [cf_sub, cf_jetPoly, if_pos h, sub_self]

lemma cf_mul_eq_zero_of_ord {f g : P2} {m n : ℕ}
    (hf : ∀ a b, a + b < m → cf a b f = 0)
    (hg : ∀ a b, a + b < n → cf a b g = 0)
    {a b : ℕ} (hab : a + b < m + n) : cf a b (f * g) = 0 := by
  rw [cf_mul]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hp hq
  by_cases h1 : p.1 + q.1 < m
  · rw [hf p.1 q.1 h1, zero_mul]
  · rw [hg p.2 q.2 (by omega), mul_zero]

lemma cf_pow_eq_zero_of_ord {f : P2} {m k : ℕ}
    (hf : ∀ a b, a + b < m → cf a b f = 0)
    {a b : ℕ} (hab : a + b < k * m) : cf a b (f ^ k) = 0 := by
  induction k generalizing a b with
  | zero => simp at hab
  | succ k ih =>
    rw [pow_succ]
    exact cf_mul_eq_zero_of_ord (fun a' b' h' => ih h') hf (by rw [Nat.succ_mul] at hab; exact hab)

lemma cf_subP_eq_zero_of_ord {ψ : Fin 2 → P2} {m : ℕ} (hm : 1 ≤ m)
    (hψ : ∀ i a b, a + b < m → cf a b (ψ i) = 0)
    {f : P2} {k : ℕ} (hf : ∀ a b, a + b < k → cf a b f = 0)
    {a b : ℕ} (hab : a + b < k * m) : cf a b (subP ψ f) = 0 := by
  have hcc : ∀ i, cc (ψ i) = 0 := fun i => by
    rw [← cf_zero_zero]; exact hψ i 0 0 (by omega)
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.subst ψ f) = 0
  rw [MvPowerSeries.coeff_subst (hasSubst_of_cc_zero hcc)]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  by_cases hd : d 0 + d 1 < k
  · have hfd : MvPowerSeries.coeff d f = 0 := by
      rw [eq_idx d]; exact hf (d 0) (d 1) hd
    simp [hfd]
  · have hprod : MvPowerSeries.coeff (idx a b) (d.prod fun i e => ψ i ^ e) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
      exact cf_mul_eq_zero_of_ord (fun _ _ h => cf_pow_eq_zero_of_ord (hψ 0) h)
        (fun _ _ h => cf_pow_eq_zero_of_ord (hψ 1) h) (by
          have : k * m ≤ (d 0 + d 1) * m := Nat.mul_le_mul_right m (by omega)
          nlinarith)
    rw [hprod, smul_zero]

lemma cf_subP_eq_jetPoly {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2)
    {N a b : ℕ} (hab : a + b < N) :
    cf a b (subP ψ f) = cf a b (subP ψ (jetPoly N f : P2)) := by
  rw [← sub_eq_zero, ← cf_sub, ← subP_sub hψ]
  have hψ1 : ∀ i a' b', a' + b' < 1 → cf a' b' (ψ i) = 0 := by
    intro i a' b' h'
    have : a' = 0 ∧ b' = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hψ i
  exact cf_subP_eq_zero_of_ord le_rfl hψ1 (fun _ _ h => cf_sub_jetPoly f h) (by omega)

lemma cf_subP_congr_ord {ψ₁ ψ₂ : Fin 2 → P2}
    (h1 : ∀ i, cc (ψ₁ i) = 0) (h2 : ∀ i, cc (ψ₂ i) = 0)
    {N : ℕ} (hagree : ∀ i a b, a + b < N → cf a b (ψ₁ i) = cf a b (ψ₂ i))
    (f : P2) {a b : ℕ} (hab : a + b < N) :
    cf a b (subP ψ₁ f) = cf a b (subP ψ₂ f) := by
  have hmul_congr : ∀ {u₁ u₂ v₁ v₂ : P2},
      (∀ c d, c + d < N → cf c d u₁ = cf c d u₂) →
      (∀ c d, c + d < N → cf c d v₁ = cf c d v₂) →
      ∀ c d, c + d < N → cf c d (u₁ * v₁) = cf c d (u₂ * v₂) := by
    intro u₁ u₂ v₁ v₂ hu hv c d hcd
    rw [cf_mul, cf_mul]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hp hq
    rw [hu p.1 q.1 (by omega), hv p.2 q.2 (by omega)]
  have hpow_congr : ∀ {u₁ u₂ : P2},
      (∀ c d, c + d < N → cf c d u₁ = cf c d u₂) →
      ∀ r c d, c + d < N → cf c d (u₁ ^ r) = cf c d (u₂ ^ r) := by
    intro u₁ u₂ hu r
    induction r with
    | zero => intro c d _; simp
    | succ r ih => intro c d hcd; rw [pow_succ, pow_succ]; exact hmul_congr ih hu c d hcd
  rw [cf_subP_eq_jetPoly h1 f hab, cf_subP_eq_jetPoly h2 f hab,
    subP_coe h1, subP_coe h2]
  simp only [jetPoly, map_sum, aeval_monomial_idx, cf_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hmul_congr (hpow_congr (hagree 0) i) (hpow_congr (hagree 1) j) a b hab]

/-- Weighted-order substitution bound for arbitrary positive weights `(w₀, w₁)`. -/
lemma cf_mul_eq_zero_of_wt {w₀ w₁ : ℕ} {f g : P2} {m n : ℕ}
    (hf : ∀ a b, w₀ * a + w₁ * b < m → cf a b f = 0)
    (hg : ∀ a b, w₀ * a + w₁ * b < n → cf a b g = 0)
    {a b : ℕ} (hab : w₀ * a + w₁ * b < m + n) : cf a b (f * g) = 0 := by
  rw [cf_mul]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hp hq
  by_cases h1 : w₀ * p.1 + w₁ * q.1 < m
  · rw [hf p.1 q.1 h1, zero_mul]
  · rw [hg p.2 q.2 (by nlinarith), mul_zero]

lemma cf_pow_eq_zero_of_wt {w₀ w₁ : ℕ} {f : P2} {m k : ℕ}
    (hf : ∀ a b, w₀ * a + w₁ * b < m → cf a b f = 0)
    {a b : ℕ} (hab : w₀ * a + w₁ * b < k * m) : cf a b (f ^ k) = 0 := by
  induction k generalizing a b with
  | zero => simp at hab
  | succ k ih =>
    rw [pow_succ]
    exact cf_mul_eq_zero_of_wt (fun a' b' h' => ih h') hf (by rw [Nat.succ_mul] at hab; exact hab)

lemma cf_subP_eq_zero_of_wt {w₀ w₁ v₀ v₁ : ℕ} (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁)
    {ψ : Fin 2 → P2}
    (hψ0 : ∀ a b, w₀ * a + w₁ * b < v₀ → cf a b (ψ 0) = 0)
    (hψ1 : ∀ a b, w₀ * a + w₁ * b < v₁ → cf a b (ψ 1) = 0)
    {f : P2} {M : ℕ} (hf : ∀ a b, v₀ * a + v₁ * b < M → cf a b f = 0)
    {a b : ℕ} (hab : w₀ * a + w₁ * b < M) : cf a b (subP ψ f) = 0 := by
  have hcc : ∀ i, cc (ψ i) = 0 := by
    intro i; fin_cases i
    · rw [← cf_zero_zero]; exact hψ0 0 0 (by omega)
    · rw [← cf_zero_zero]; exact hψ1 0 0 (by omega)
  change MvPowerSeries.coeff (idx a b) (MvPowerSeries.subst ψ f) = 0
  rw [MvPowerSeries.coeff_subst (hasSubst_of_cc_zero hcc)]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  by_cases hd : v₀ * d 0 + v₁ * d 1 < M
  · have hfd : MvPowerSeries.coeff d f = 0 := by rw [eq_idx d]; exact hf (d 0) (d 1) hd
    simp [hfd]
  · have hprod : MvPowerSeries.coeff (idx a b) (d.prod fun i e => ψ i ^ e) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
      exact cf_mul_eq_zero_of_wt (fun _ _ h => cf_pow_eq_zero_of_wt hψ0 h)
        (fun _ _ h => cf_pow_eq_zero_of_wt hψ1 h) (by nlinarith)
    rw [hprod, smul_zero]

/-- Setting `x = 0` (`sliceY f = f(0, y)`), setting `y = 0` (`sliceX f = f(x, 0)`), and swapping. -/
noncomputable def sliceY (f : P2) : P2 := subP ![0, yP] f
noncomputable def sliceX (f : P2) : P2 := subP ![xP, 0] f
noncomputable def swapXY (f : P2) : P2 := subP ![yP, xP] f

lemma cc_sliceY_map : ∀ i : Fin 2, cc (![(0 : P2), yP] i) = 0 := cc_pair (map_zero _) cc_yP
lemma cc_sliceX_map : ∀ i : Fin 2, cc (![xP, (0 : P2)] i) = 0 := cc_pair cc_xP (map_zero _)
lemma cc_swap_map : ∀ i : Fin 2, cc (![yP, xP] i) = 0 := cc_pair cc_yP cc_xP

lemma cf_sliceY (a b : ℕ) (f : P2) : cf a b (sliceY f) = if a = 0 then cf 0 b f else 0 := by
  dsimp only [sliceY]
  rw [cf_subP_eq_jetPoly cc_sliceY_map f (show a + b < a + b + 1 by omega),
    subP_coe cc_sliceY_map]
  simp only [jetPoly, map_sum, aeval_monomial_idx,
    Matrix.cons_val_zero, Matrix.cons_val_one, cf_smul]
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, tsub_zero]
      rw [Finset.sum_eq_single b]
      · have h1 : cf 0 b (yP ^ b) = 1 := by simpa using cf_monomial 0 b 0 b
        rw [h1, mul_one]
      · intro j _ hj
        have h0 : cf 0 b (yP ^ j) = 0 := by simpa [hj.symm] using cf_monomial 0 b 0 j
        rw [h0, mul_zero]
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zero_pow hi, zero_mul, cf_zero, mul_zero]
    · simp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i = 0
    · subst hi; simp only [pow_zero, one_mul]
      have h0 : cf a b (yP ^ j) = 0 := by simpa [ha] using cf_monomial a b 0 j
      rw [h0, mul_zero]
    · rw [zero_pow hi, zero_mul, cf_zero, mul_zero]

lemma cf_sliceX (a b : ℕ) (f : P2) : cf a b (sliceX f) = if b = 0 then cf a 0 f else 0 := by
  dsimp only [sliceX]
  rw [cf_subP_eq_jetPoly cc_sliceX_map f (show a + b < a + b + 1 by omega),
    subP_coe cc_sliceX_map]
  simp only [jetPoly, map_sum, aeval_monomial_idx,
    Matrix.cons_val_zero, Matrix.cons_val_one, cf_smul]
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte, add_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one]
        have h1 : cf a 0 (xP ^ a) = 1 := by simpa using cf_monomial a 0 a 0
        rw [h1, mul_one]
      · intro j _ hj; rw [zero_pow hj, mul_zero, cf_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0
      · subst hj; simp only [pow_zero, mul_one]
        have h0 : cf a 0 (xP ^ i) = 0 := by simpa [hi.symm] using cf_monomial a 0 i 0
        rw [h0, mul_zero]
      · rw [zero_pow hj, mul_zero, cf_zero, mul_zero]
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp only [pow_zero, mul_one]
      have h0 : cf a b (xP ^ i) = 0 := by simpa [hb] using cf_monomial a b i 0
      rw [h0, mul_zero]
    · rw [zero_pow hj, mul_zero, cf_zero, mul_zero]

lemma cf_swapXY (a b : ℕ) (f : P2) : cf a b (swapXY f) = cf b a f := by
  dsimp only [swapXY]
  rw [cf_subP_eq_jetPoly cc_swap_map f (show a + b < a + b + 1 by omega),
    subP_coe cc_swap_map]
  simp only [jetPoly, map_sum, aeval_monomial_idx,
    Matrix.cons_val_zero, Matrix.cons_val_one, cf_smul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · rw [mul_comm (yP ^ b) (xP ^ a), cf_monomial, if_pos ⟨rfl, rfl⟩, mul_one]
    · intro j _ hj
      rw [mul_comm (yP ^ b) (xP ^ j), cf_monomial, if_neg (by intro h; exact hj h.1.symm), mul_zero]
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_comm (yP ^ i) (xP ^ j), cf_monomial, if_neg (by intro h; exact hi h.2.symm), mul_zero]
  · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb

lemma swapXY_swapXY (f : P2) : swapXY (swapXY f) = f :=
  P2_ext fun a b => by rw [cf_swapXY, cf_swapXY]

lemma swapXY_injective : Function.Injective swapXY := fun f g h =>
  by rw [← swapXY_swapXY f, h, swapXY_swapXY g]

lemma sliceY_idem (f : P2) : sliceY (sliceY f) = sliceY f :=
  P2_ext fun a b => by simp [cf_sliceY]

lemma sliceY_eq_iff (f : P2) : sliceY f = f ↔ ∀ a b, a ≠ 0 → cf a b f = 0 := by
  constructor
  · intro h a b ha; rw [← h, cf_sliceY, if_neg ha]
  · intro h; refine P2_ext fun a b => ?_
    rw [cf_sliceY]; split_ifs with ha
    · subst ha; rfl
    · exact (h a b ha).symm

lemma sliceX_eq_iff (f : P2) : sliceX f = f ↔ ∀ a b, b ≠ 0 → cf a b f = 0 := by
  constructor
  · intro h a b hb; rw [← h, cf_sliceX, if_neg hb]
  · intro h; refine P2_ext fun a b => ?_
    rw [cf_sliceX]; split_ifs with hb
    · subst hb; rfl
    · exact (h a b hb).symm

lemma subP_of_sliceY {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (hψ1 : ψ 1 = yP)
    {f : P2} (hf : sliceY f = f) : subP ψ f = f := by
  calc subP ψ f = subP ψ (sliceY f) := by rw [hf]
    _ = subP (fun i => subP ψ (![0, yP] i)) f := subP_comp cc_sliceY_map hψ f
    _ = sliceY f := by
      congr 1; ext i; fin_cases i
      · change MvPowerSeries.coeff _ (subP ψ 0) = MvPowerSeries.coeff _ 0
        rw [subP_eq_algHom hψ, map_zero]
      · change MvPowerSeries.coeff _ (subP ψ yP) = MvPowerSeries.coeff _ yP
        rw [subP_X hψ, hψ1]
    _ = f := hf

lemma swapXY_mem_Ah {f : P2} (hf : f ∈ Ah) : swapXY f ∈ Ah := by
  obtain ⟨P, hPne, hPeval⟩ := (mem_Ah_iff_poly f).mp hf
  let sw : Poly2 →+* Poly2 := (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  have hsw : ∀ p : Poly2, swapXY (p : P2) = (sw p : P2) := by
    intro p
    change subP ![yP, xP] (p : P2) = _
    rw [subP_coe cc_swap_map]
    induction p using MvPolynomial.induction_on with
    | C z => simp [sw, MvPolynomial.C_eq_smul_one]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, MvPolynomial.aeval_X, ih, map_mul, MvPolynomial.coe_mul]
      have hXi : ![yP, xP] i = (sw (MvPolynomial.X i) : P2) := by
        fin_cases i <;> simp [sw]
      rw [hXi]
  refine (mem_Ah_iff_poly (swapXY f)).mpr ⟨P.map sw, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
    intro h0
    have hc : sw (P.coeff n) = 0 := by simpa using congrArg (fun Q => Q.coeff n) h0
    apply hn
    have h1 := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) hc
    rw [map_zero] at h1
    change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P.coeff n)) = 0 at h1
    have hsw2 : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
      ext i; simp
    rwa [MvPolynomial.rename_rename, hsw2, MvPolynomial.rename_id] at h1
  · rw [Polynomial.eval₂_map]
    have h0 := congrArg swapXY hPeval
    dsimp only [swapXY] at h0
    rw [subP_eq_algHom cc_swap_map, subP_eq_algHom cc_swap_map, map_zero] at h0
    rw [← RingHom.coe_coe, Polynomial.hom_eval₂] at h0
    have hfg : MvPolynomial.coeToMvPowerSeries.ringHom.comp sw =
        (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_swap_map)).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_; change (sw p : P2) = MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_swap_map) (p : P2)
      rw [← subP_eq_algHom cc_swap_map, ← hsw p]; rfl
    have hf' : swapXY f = MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_swap_map) f := subP_eq_algHom cc_swap_map f
    rwa [hfg, hf']

lemma poly_div_X0 {p : Poly2}
    (hp : MvPolynomial.aeval (![0, MvPolynomial.X 1] : Fin 2 → Poly2) p = 0) :
    ∃ q : Poly2, p = MvPolynomial.X 0 * q := by
  classical
  have h0 : ∀ b, MvPolynomial.coeff (idx 0 b) p = 0 := by
    intro b
    have hval := congrArg (MvPolynomial.coeff (idx 0 b)) hp
    simp only [MvPolynomial.coeff_zero] at hval
    rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at hval
    rw [Finset.sum_eq_single (idx 0 b)] at hval
    · rw [aeval_monomial_idx] at hval
      simpa [MvPolynomial.X_pow_eq_monomial, idx] using hval
    · intro d _ hd
      rw [eq_idx d, aeval_monomial_idx]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hd0 : d 0 = 0
      · have hd1 : d 1 ≠ b := fun hb => hd (by rw [eq_idx d, hd0, hb])
        rw [hd0, pow_zero, one_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          if_neg (by intro he; exact hd1 (by simpa [idx] using congrArg (fun e => e 1) he)),
          mul_zero]
      · rw [zero_pow hd0, zero_mul, MvPolynomial.coeff_zero, mul_zero]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  refine ⟨∑ d ∈ p.support, if d 0 = 0 then (0 : Poly2)
      else MvPolynomial.monomial (idx (d 0 - 1) (d 1)) (MvPolynomial.coeff d p), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hd0 : d 0 = 0
  · exfalso; apply MvPolynomial.mem_support_iff.mp hd
    rw [eq_idx d, hd0]; exact h0 (d 1)
  · rw [if_neg hd0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hidx : Finsupp.single (0 : Fin 2) 1 + idx (d 0 - 1) (d 1) = d := by
      ext i; fin_cases i
      · have ha : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 1 := Finsupp.single_eq_same
        have hb : (idx (d 0 - 1) (d 1)) 0 = d 0 - 1 := idx_apply_zero _ _
        change (Finsupp.single (0 : Fin 2) 1) 0 + (idx (d 0 - 1) (d 1)) 0 = d 0
        rw [ha, hb]; omega
      · simp [idx]
    rw [hidx]

lemma totalDegree_X0_mul {q : Poly2} (hq : q ≠ 0) :
    (MvPolynomial.X 0 * q).totalDegree = 1 + q.totalDegree := by
  classical
  refine le_antisymm ((MvPolynomial.totalDegree_mul _ _).trans ?_) ?_
  · rw [MvPolynomial.totalDegree_X]
  obtain ⟨d, hd, hdeg⟩ : ∃ d ∈ q.support, d.sum (fun _ e => e) = q.totalDegree := by
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image q.support (fun d => d.sum fun _ e => e) ⟨d₀, hd₀⟩
    refine ⟨d, hd, le_antisymm (Finset.le_sup (f := fun d => d.sum fun _ e => e) hd) ?_⟩
    exact Finset.sup_le fun e he => hmax e he
  have hmem : Finsupp.single 0 1 + d ∈ (MvPolynomial.X 0 * q).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hd
  have hsum : 1 + q.totalDegree = (Finsupp.single (0 : Fin 2) 1 + d).sum (fun _ e => e) := by
    rw [← hdeg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; simp
  rw [hsum]; exact Finset.le_sup (f := fun e => e.sum fun _ k => k) hmem

lemma sliceY_mem_Ah {f : P2} (hf : f ∈ Ah) : sliceY f ∈ Ah := by
  obtain ⟨P, hPne, hPeval⟩ := (mem_Ah_iff_poly f).mp hf
  let ev : Poly2 →+* Poly2 :=
    (MvPolynomial.aeval (![0, MvPolynomial.X 1] : Fin 2 → Poly2)).toRingHom
  -- Factor out powers of `X 0` from all coefficients of `P` until `P.map ev ≠ 0`.
  have hfactor : ∀ (M : ℕ) (Q : Polynomial Poly2), Q ≠ 0 →
      (∃ n, Q.coeff n ≠ 0 ∧ (Q.coeff n).totalDegree ≤ M) →
      Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f Q = 0 →
      ∃ R : Polynomial Poly2, R.map ev ≠ 0 ∧
        Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f R = 0 := by
    intro M
    induction M with
    | zero =>
      intro Q hQne ⟨n, hqn, hdeg⟩ hQev
      refine ⟨Q, ?_, hQev⟩
      intro hmap0
      have hev0 : ev (Q.coeff n) = 0 := by simpa [ev] using congrArg (fun S => S.coeff n) hmap0
      obtain ⟨q, hq⟩ := poly_div_X0 hev0
      have hqne : q ≠ 0 := fun h => hqn (by simp [hq, h])
      rw [hq, totalDegree_X0_mul hqne] at hdeg
      omega
    | succ M ih =>
      intro Q _ ⟨n, hqn, hdeg⟩ hQev
      by_cases hmap : Q.map ev = 0
      · have hdiv : ∀ k, ∃ q : Poly2, Q.coeff k = MvPolynomial.X 0 * q := fun k =>
          poly_div_X0 (by simpa [ev] using congrArg (fun S => S.coeff k) hmap)
        choose qFn hqFn using hdiv
        classical
        let Q' : Polynomial Poly2 := ∑ k ∈ Q.support, Polynomial.monomial k (qFn k)
        have hqn' : qFn n ≠ 0 := fun h => hqn (by simp [hqFn n, h])
        have hn_supp : n ∈ Q.support := Polynomial.mem_support_iff.mpr hqn
        have hcoeff' : Q'.coeff n = qFn n := by
          simp [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn_supp]
        have hQ'ne : Q' ≠ 0 := fun h => hqn' (by rw [← hcoeff', h]; simp)
        have hdeg' : (Q'.coeff n).totalDegree ≤ M := by
          rw [hcoeff']
          rw [hqFn n, totalDegree_X0_mul hqn'] at hdeg
          omega
        have hQ'ev : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f Q' = 0 := by
          have hmul : xP * Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f Q' = 0 := by
            simp only [Q', Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, Finset.mul_sum]
            rw [← hQev, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hqFn k, map_mul, mul_assoc]; simp
          exact (mul_eq_zero.mp hmul).resolve_left (by
            intro hx; have := cf_xP 1 0; simp [hx] at this)
        exact ih Q' hQ'ne ⟨n, by rwa [hcoeff'], hdeg'⟩ hQ'ev
      · exact ⟨Q, hmap, hQev⟩
  obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
  obtain ⟨R, hRne, hRev⟩ := hfactor (P.coeff n).totalDegree P hPne ⟨n, hn, le_rfl⟩ hPeval
  refine (mem_Ah_iff_poly (sliceY f)).mpr ⟨R.map ev, hRne, ?_⟩
  rw [Polynomial.eval₂_map]
  have h0 := congrArg sliceY hRev
  dsimp only [sliceY] at h0
  rw [subP_eq_algHom cc_sliceY_map, subP_eq_algHom cc_sliceY_map, map_zero] at h0
  rw [← RingHom.coe_coe, Polynomial.hom_eval₂] at h0
  have hfg : MvPolynomial.coeToMvPowerSeries.ringHom.comp ev =
      (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_sliceY_map)).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    refine RingHom.ext fun p => ?_; change (ev p : P2) = MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_sliceY_map) (p : P2)
    rw [← subP_eq_algHom cc_sliceY_map]
    rw [subP_coe cc_sliceY_map]
    induction p using MvPolynomial.induction_on with
    | C z => simp [ev, MvPolynomial.C_eq_smul_one]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, ← ih, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      fin_cases i <;> simp
  have hf' : sliceY f = MvPowerSeries.substAlgHom (hasSubst_of_cc_zero cc_sliceY_map) f := subP_eq_algHom cc_sliceY_map f
  rwa [hfg, hf']

lemma sliceX_mem_Ah {f : P2} (hf : f ∈ Ah) : sliceX f ∈ Ah := by
  have heq : sliceX f = swapXY (sliceY (swapXY f)) :=
    P2_ext fun a b => by simp [cf_sliceX, cf_swapXY, cf_sliceY]
  rw [heq]
  exact swapXY_mem_Ah (sliceY_mem_Ah (swapXY_mem_Ah hf))

lemma xP_ne_zero : xP ≠ 0 := fun h => by simpa [h] using cf_xP 1 0
lemma yP_ne_zero : yP ≠ 0 := fun h => by simpa [h] using cf_yP 0 1

lemma div_xP_pow {f : P2} {k : ℕ} (hf : ∀ a b, a < k → cf a b f = 0) :
    ∃ q : P2, f = xP ^ k * q ∧ (∀ a b, cf a b q = cf (a + k) b f) ∧
      (f ∈ Ah → q ∈ Ah) := by
  let q : P2 := show P2 from fun d => cf (d 0 + k) (d 1) f
  have hq : ∀ a b, cf a b q = cf (a + k) b f := fun a b => by
    change cf ((idx a b) 0 + k) ((idx a b) 1) f = _; rw [idx_apply_zero, idx_apply_one]
  have heq : f = xP ^ k * q := P2_ext fun a b => by
    rw [cf_xP_pow_mul]
    by_cases h : k ≤ a
    · rw [if_pos h, hq, Nat.sub_add_cancel h]
    · rw [if_neg h]; exact hf a b (by omega)
  exact ⟨q, heq, hq, fun hfA =>
    mem_Ah_of_mul hfA (Ah.pow_mem xP_mem_Ah k) (pow_ne_zero k xP_ne_zero) heq.symm⟩

lemma div_yP_pow {f : P2} {k : ℕ} (hf : ∀ a b, b < k → cf a b f = 0) :
    ∃ q : P2, f = yP ^ k * q ∧ (∀ a b, cf a b q = cf a (b + k) f) ∧
      (f ∈ Ah → q ∈ Ah) := by
  let q : P2 := show P2 from fun d => cf (d 0) (d 1 + k) f
  have hq : ∀ a b, cf a b q = cf a (b + k) f := fun a b => by
    change cf ((idx a b) 0) ((idx a b) 1 + k) f = _; rw [idx_apply_zero, idx_apply_one]
  have heq : f = yP ^ k * q := P2_ext fun a b => by
    rw [cf_yP_pow_mul]
    by_cases h : k ≤ b
    · rw [if_pos h, hq, Nat.sub_add_cancel h]
    · rw [if_neg h]; exact hf a b (by omega)
  exact ⟨q, heq, hq, fun hfA =>
    mem_Ah_of_mul hfA (Ah.pow_mem yP_mem_Ah k) (pow_ne_zero k yP_ne_zero) heq.symm⟩

lemma div_yP_pow_sliceY {f : P2} (hslice : sliceY f = f) {k : ℕ}
    (hf : ∀ b < k, cf 0 b f = 0) :
    ∃ q : P2, f = yP ^ k * q ∧ sliceY q = q ∧ cc q = cf 0 k f ∧ (f ∈ Ah → q ∈ Ah) := by
  obtain ⟨q, heq, hq, hqA⟩ := div_yP_pow (f := f) (k := k) fun a b hb => by
    by_cases ha : a = 0
    · subst ha; exact hf b hb
    · exact (sliceY_eq_iff f).mp hslice a b ha
  refine ⟨q, heq, (sliceY_eq_iff q).mpr fun a b ha => ?_, ?_, hqA⟩
  · rw [hq]; exact (sliceY_eq_iff f).mp hslice a (b + k) ha
  · rw [← cf_zero_zero, hq, zero_add]

lemma exists_ord_sliceY {f : P2} (hf : f ∈ Ah) (hslice : sliceY f = f) (hne : f ≠ 0) :
    ∃ (m : ℕ) (u : P2), u ∈ Ah ∧ sliceY u = u ∧ cc u ≠ 0 ∧
      (∀ b < m, cf 0 b f = 0) ∧ f = yP ^ m * u := by
  have hex : ∃ b, cf 0 b f ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    refine P2_ext fun a b => ?_
    by_cases ha : a = 0
    · subst ha; simp [hall b]
    · simp [(sliceY_eq_iff f).mp hslice a b ha]
  classical
  let m := Nat.find hex
  have hm : cf 0 m f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ b < m, cf 0 b f = 0 := fun b hb => not_not.mp (Nat.find_min hex hb)
  obtain ⟨u, heq, hsu, hcc, huA⟩ := div_yP_pow_sliceY hslice hlt
  exact ⟨m, u, huA hf, hsu, by rwa [hcc], hlt, heq⟩

lemma taylor1_xP {f : P2} (hf : f ∈ Ah) :
    ∃ q : P2, q ∈ Ah ∧ f = sliceY f + xP * q ∧ ∀ a b, cf a b q = cf (a + 1) b f := by
  have h0 : ∀ a b, a < 1 → cf a b (f - sliceY f) = 0 := by
    intro a b ha; have : a = 0 := by omega
    subst this; simp [cf_sub, cf_sliceY]
  obtain ⟨q, heq, hq, hqA⟩ := div_xP_pow h0
  rw [pow_one] at heq
  refine ⟨q, hqA (Ah.sub_mem hf (sliceY_mem_Ah hf)), eq_add_of_sub_eq' heq, fun a b => ?_⟩
  rw [hq, cf_sub, cf_sliceY, if_neg (Nat.succ_ne_zero a), sub_zero]

lemma taylor3_xP {f : P2} (hf : f ∈ Ah) :
    ∃ f₀ f₁ f₂ q₃ : P2,
      f₀ ∈ Ah ∧ f₁ ∈ Ah ∧ f₂ ∈ Ah ∧ q₃ ∈ Ah ∧
      sliceY f₀ = f₀ ∧ sliceY f₁ = f₁ ∧ sliceY f₂ = f₂ ∧
      (∀ b, cf 0 b f₀ = cf 0 b f) ∧
      (∀ b, cf 0 b f₁ = cf 1 b f) ∧
      (∀ b, cf 0 b f₂ = cf 2 b f) ∧
      (∀ a b, cf a b q₃ = cf (a + 3) b f) ∧
      f = f₀ + xP * f₁ + xP ^ 2 * f₂ + xP ^ 3 * q₃ := by
  obtain ⟨q₁, hq₁, he₁, hcf₁⟩ := taylor1_xP hf
  obtain ⟨q₂, hq₂, he₂, hcf₂⟩ := taylor1_xP hq₁
  obtain ⟨q₃, hq₃, he₃, hcf₃⟩ := taylor1_xP hq₂
  refine ⟨sliceY f, sliceY q₁, sliceY q₂, q₃,
    sliceY_mem_Ah hf, sliceY_mem_Ah hq₁, sliceY_mem_Ah hq₂, hq₃,
    sliceY_idem _, sliceY_idem _, sliceY_idem _,
    fun b => by simp [cf_sliceY],
    fun b => by simp [cf_sliceY, hcf₁],
    fun b => by simp [cf_sliceY, hcf₂, hcf₁],
    fun a b => by rw [hcf₃, hcf₂, hcf₁], ?_⟩
  have h3 := congrArg (fun t => sliceY q₁ + xP * t) he₃
  have h2 := congrArg (fun t => sliceY f + xP * t) (he₂.trans h3)
  exact (he₁.trans h2).trans (by ring)

lemma mem_henselMaximalIdeal_iff (f : Ah) : f ∈ henselMaximalIdeal ↔ cc f.1 = 0 := by
  change f.1 ∈ IsLocalRing.maximalIdeal P2 ↔ cc f.1 = 0
  exact mem_maxIdeal_P2_iff f.1

lemma xA_mem_max : (⟨xP, xP_mem_Ah⟩ : Ah) ∈ henselMaximalIdeal := by
  rw [mem_henselMaximalIdeal_iff]; exact cc_xP

lemma yA_mem_max : (⟨yP, yP_mem_Ah⟩ : Ah) ∈ henselMaximalIdeal := by
  rw [mem_henselMaximalIdeal_iff]; exact cc_yP

lemma mem_henselMaximalIdeal_pow_iff (k : ℕ) (f : Ah) :
    f ∈ henselMaximalIdeal ^ k ↔ ∀ a b, a + b < k → cf a b f.1 = 0 := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hf
      rw [pow_succ'] at hf
      refine Submodule.smul_induction_on hf (fun r hr s hs a b hab => ?_)
        (fun u v hu hv a b hab => by rw [Subalgebra.coe_add, cf_add, hu a b hab, hv a b hab, add_zero])
      change cf a b (r.1 * s.1) = 0
      have hr' : ∀ a' b', a' + b' < 1 → cf a' b' r.1 = 0 := by
        intro a' b' h'
        have : a' = 0 ∧ b' = 0 := by omega
        rcases this with ⟨rfl, rfl⟩
        rw [cf_zero_zero]; exact (mem_henselMaximalIdeal_iff r).mp hr
      exact cf_mul_eq_zero_of_ord hr' ((ih s).mp hs) (by omega)
    · intro hord
      obtain ⟨q, hq, heq, hcfq⟩ := taylor1_xP f.2
      have h0 : ∀ b < k + 1, cf 0 b (sliceY f.1) = 0 := fun b hb => by
        rw [cf_sliceY, if_pos rfl]; exact hord 0 b (by omega)
      obtain ⟨r, hreq, _, _, hrA⟩ := div_yP_pow_sliceY (sliceY_idem f.1) h0
      have hr_mem : r ∈ Ah := hrA (sliceY_mem_Ah f.2)
      have hqA : (⟨q, hq⟩ : Ah) ∈ henselMaximalIdeal ^ k :=
        (ih ⟨q, hq⟩).mpr fun a b hab => by rw [hcfq]; exact hord (a + 1) b (by omega)
      have hyk : (⟨yP, yP_mem_Ah⟩ : Ah) ^ k ∈ henselMaximalIdeal ^ k :=
        Ideal.pow_mem_pow yA_mem_max k
      have hf_eq : f = ⟨xP, xP_mem_Ah⟩ * ⟨q, hq⟩ +
          ⟨yP, yP_mem_Ah⟩ * (⟨yP, yP_mem_Ah⟩ ^ k * ⟨r, hr_mem⟩) := by
        ext1; change f.1 = xP * q + yP * (yP ^ k * r)
        rw [heq, hreq, pow_succ']; ring
      rw [hf_eq, pow_succ']
      exact Ideal.add_mem _ (Ideal.mul_mem_mul xA_mem_max hqA)
        (Ideal.mul_mem_mul yA_mem_max (Ideal.mul_mem_right _ _ hyk))

/-! #### Master 1-variable algebraic implicit function theorem -/

lemma exists_formal_ift_Y {H : P2} (h00 : cf 0 0 H = 0) (h10 : cf 1 0 H ≠ 0) :
    ∃ ζ : P2, sliceY ζ = ζ ∧ cc ζ = 0 ∧ subP ![ζ, yP] H = 0 := by
  let c : ℂ := cf 1 0 H
  have hc : c ≠ 0 := h10
  let step : ∀ n : ℕ, (∀ k < n, ℂ) → ℂ := fun n prev =>
    if n = 0 then 0
    else
      -(c⁻¹ * cf 0 n (subP ![∑ k : Fin n, cP (prev k.1 k.2) * yP ^ k.1, yP] H))
  let zSeq : ℕ → ℂ := fun n => Nat.strongRecOn n step
  have hzSeq : ∀ n, zSeq n = step n (fun k _ => zSeq k) := fun n => by
    exact WellFounded.fix_eq Nat.lt_wfRel.wf step n
  have hz0 : zSeq 0 = 0 := by rw [hzSeq 0]; simp [step]
  let partSum : ℕ → P2 := fun N => ∑ k ∈ Finset.range N, cP (zSeq k) * yP ^ k
  have hcc_part : ∀ N, cc (partSum N) = 0 := by
    intro N
    simp only [partSum, map_sum, map_mul, map_pow, cc_yP]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [cP, hz0]
    · simp [zero_pow hk]
  let ζ : P2 := show P2 from fun d => if d 0 = 0 then zSeq (d 1) else 0
  have hcf_ζ : ∀ a b, cf a b ζ = if a = 0 then zSeq b else 0 := fun a b => by
    change (if (idx a b) 0 = 0 then zSeq ((idx a b) 1) else 0) = _; rw [idx_apply_zero, idx_apply_one]
  have hslice_ζ : sliceY ζ = ζ := (sliceY_eq_iff ζ).mpr fun a b ha => by simp [hcf_ζ, ha]
  have hcc_ζ : cc ζ = 0 := by rw [← cf_zero_zero, hcf_ζ, if_pos rfl, hz0]
  have hcf_part : ∀ N a b, cf a b (partSum N) = if a = 0 ∧ b < N then zSeq b else 0 := by
    intro N a b
    simp only [partSum, map_sum, cf_cP_mul]
    have hterm : ∀ k, cf a b (yP ^ k) = if a = 0 ∧ b = k then 1 else 0 := fun k => by
      simpa using cf_monomial a b 0 k
    simp only [hterm, mul_ite, mul_one, mul_zero]
    by_cases h : a = 0 ∧ b < N
    · rcases h with ⟨rfl, hb⟩
      simp only [true_and, hb, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk; exact if_neg hk.symm
      · intro hb'; exact absurd (Finset.mem_range.mpr hb) hb'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h ⟨rfl, hk⟩
  -- Key linear step: adding `z * y^n` (`n ≥ 1`) to `s` (`cc s = 0`) shifts `cf 0 n (H(s, y))` by `c * z`.
  have hshift : ∀ (n : ℕ), 1 ≤ n → ∀ (s : P2) (z : ℂ), cc s = 0 → sliceY s = s →
      cf 0 n (subP ![s + cP z * yP ^ n, yP] H) =
        cf 0 n (subP ![s, yP] H) + c * z := by
    intro n hn s z hcs hss
    have hcz : cc (s + cP z * yP ^ n) = 0 := by
      rw [cc_add, hcs, cc_mul, cc_pow, cc_yP, zero_pow (show n ≠ 0 by omega), mul_zero, add_zero]
    have hmul_lt : ∀ (u : P2), cc u = 0 → ∀ r ≥ 1,
        cf 0 n ((u + cP z * yP ^ n) ^ r) =
          cf 0 n (u ^ r) + if r = 1 then z else 0 := by
      intro u hcu r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp only [zero_add, pow_one, ↓reduceIte, cf_add, cf_cP_mul,
            show cf 0 n (yP ^ n) = 1 by simpa using cf_monomial 0 n 0 n, mul_one]
        | succ r =>
          have ih' := ih (by omega)
          have hpow0 : cc (u ^ (r + 1)) = 0 := by rw [cc_pow, hcu, zero_pow (Nat.succ_ne_zero r)]
          have hlt_eq : ∀ b < n, cf 0 b (u + cP z * yP ^ n) = cf 0 b u := by
            intro b hb
            have hy : cf 0 b (yP ^ n) = 0 := by
              simpa [show b ≠ n by omega] using cf_monomial 0 b 0 n
            rw [cf_add, cf_cP_mul, hy, mul_zero, add_zero]
          have hpow_lt : ∀ b < n,
              cf 0 b ((u + cP z * yP ^ n) ^ (r + 1)) = cf 0 b (u ^ (r + 1)) := by
            intro b hb
            have hag : ∀ a' b', a' + b' < n →
                cf a' b' (u + cP z * yP ^ n) = cf a' b' u := by
              intro a' b' h'
              have hy : cf a' b' (yP ^ n) = 0 := by
                simpa [show b' ≠ n by omega] using cf_monomial a' b' 0 n
              rw [cf_add, cf_cP_mul, hy, mul_zero, add_zero]
            clear ih' ih
            induction (r + 1) generalizing b with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, pow_succ, cf_mul, cf_mul]
              refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mem_antidiagonal] at hp hq
              have hp0 : p.1 = 0 ∧ p.2 = 0 := by omega
              rcases hp0 with ⟨hp1, hp2⟩
              rw [hp1, hp2, ihk q.1 (by omega), hag 0 q.2 (by omega)]
          rw [if_neg (by omega), add_zero, pow_succ u (r + 1), pow_succ _ (r + 1), cf_mul, cf_mul]
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_antidiagonal] at hp hq
          have hp0 : p.1 = 0 ∧ p.2 = 0 := by omega
          rcases hp0 with ⟨hp1, hp2⟩
          rw [hp1, hp2]
          by_cases hq1 : q.1 = n
          · have hq2 : q.2 = 0 := by omega
            rw [hq1, hq2, cf_zero_zero, cf_zero_zero, hcu,
              show cc (u + cP z * yP ^ n) = 0 by rw [cc_add, hcu, cc_mul, cc_pow, cc_yP, zero_pow (show n ≠ 0 by omega), mul_zero, add_zero],
              mul_zero, mul_zero]
          · by_cases hq2 : q.2 = n
            · have hq10 : q.1 = 0 := by omega
              rw [hq10, hq2, cf_zero_zero, cf_zero_zero, hpow0,
                show cc ((u + cP z * yP ^ n) ^ (r + 1)) = 0 by
                  rw [cc_pow, cc_add, hcu, cc_mul, cc_pow, cc_yP, zero_pow (show n ≠ 0 by omega), mul_zero, add_zero, zero_pow (Nat.succ_ne_zero r)],
                zero_mul, zero_mul]
            · rw [hpow_lt q.1 (by omega), hlt_eq q.2 (by omega)]
    rw [cf_subP_eq_jetPoly (cc_pair hcz cc_yP) H (show 0 + n < n + 1 by omega),
      cf_subP_eq_jetPoly (cc_pair hcs cc_yP) H (show 0 + n < n + 1 by omega),
      subP_coe (cc_pair hcz cc_yP), subP_coe (cc_pair hcs cc_yP)]
    simp only [jetPoly, map_sum, aeval_monomial_idx,
      Matrix.cons_val_zero, Matrix.cons_val_one, cf_smul]
    have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1 - i),
        cf i j H * cf 0 n ((s + cP z * yP ^ n) ^ i * yP ^ j) =
          cf i j H * cf 0 n (s ^ i * yP ^ j) +
            if i = 1 ∧ j = 0 then c * z else 0 := by
      intro i _ j _
      rw [mul_comm _ (yP ^ j), mul_comm (s ^ i) (yP ^ j), cf_yP_pow_mul, cf_yP_pow_mul]
      by_cases hj : j = 0
      · subst hj
        simp only [zero_le, ↓reduceIte, tsub_zero, and_true]
        by_cases hi : i = 0
        · subst hi; simp
        · rw [hmul_lt s hcs i (by omega)]
          by_cases hi1 : i = 1
          · subst hi1; simp [c]; ring
          · simp [hi1]
      · simp only [hj, and_false, ↓reduceIte, add_zero]
        by_cases hjn : j ≤ n
        · simp only [hjn, ↓reduceIte]
          have hlt : n - j < n := by omega
          congr 1
          -- `(s + z y^n)^i` and `s^i` agree at `(0, n - j)` since `n - j < n`.
          have hpow_eq : ∀ (k m : ℕ), m < n → cf 0 m ((s + cP z * yP ^ n) ^ k) = cf 0 m (s ^ k) := by
            intro k; induction k with
            | zero => intro m _; rfl
            | succ k ihk =>
              intro m hm; rw [pow_succ, pow_succ, cf_mul, cf_mul]
              refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mem_antidiagonal] at hp hq
              have hp0 : p.1 = 0 ∧ p.2 = 0 := by omega
              have h2 : cf 0 q.2 (s + cP z * yP ^ n) = cf 0 q.2 s := by
                have hy : cf 0 q.2 (yP ^ n) = 0 := by
                  simpa [show q.2 ≠ n by omega] using cf_monomial 0 q.2 0 n
                rw [cf_add, cf_cP_mul, hy, mul_zero, add_zero]
              rw [hp0.1, hp0.2, ihk q.1 (by omega), h2]
          exact hpow_eq i (n - j) hlt
        · simp only [hjn, ↓reduceIte]
    have hsum1 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        cf i j H * cf 0 n ((s + cP z * yP ^ n) ^ i * yP ^ j) =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          cf i j H * cf 0 n (s ^ i * yP ^ j)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          (if i = 1 ∧ j = 0 then c * z else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [hsum1]; congr 1
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.1
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  refine ⟨ζ, hslice_ζ, hcc_ζ, P2_ext fun a b => ?_⟩
  rw [cf_zero]
  by_cases ha : a = 0
  · subst ha
    have hag : ∀ i a' b', a' + b' < b + 1 →
        cf a' b' (![ζ, yP] i) = cf a' b' (![partSum (b + 1), yP] i) := by
      intro i a' b' h'
      fin_cases i
      · change cf a' b' ζ = cf a' b' (partSum (b + 1))
        rw [hcf_ζ, hcf_part]
        by_cases ha' : a' = 0
        · subst ha'; rw [if_pos rfl, if_pos ⟨rfl, by omega⟩]
        · rw [if_neg ha', if_neg (fun h => ha' h.1)]
      · rfl
    rw [cf_subP_congr_ord (cc_pair hcc_ζ cc_yP) (cc_pair (hcc_part _) cc_yP) hag H (by omega)]
    cases b with
    | zero =>
      rw [cf_zero_zero, cc_subP (cc_pair (hcc_part 1) cc_yP), ← cf_zero_zero, h00]
    | succ n =>
      have hps : partSum (n + 2) = partSum (n + 1) + cP (zSeq (n + 1)) * yP ^ (n + 1) :=
        Finset.sum_range_succ _ (n + 1)
      have hss : sliceY (partSum (n + 1)) = partSum (n + 1) :=
        (sliceY_eq_iff _).mpr fun a' b' ha' => by simp [hcf_part, ha']
      rw [hps, hshift (n + 1) (by omega) (partSum (n + 1)) (zSeq (n + 1)) (hcc_part _) hss]
      have hzn : zSeq (n + 1) = -(c⁻¹ * cf 0 (n + 1) (subP ![partSum (n + 1), yP] H)) := by
        rw [hzSeq (n + 1)]; dsimp only [step]; rw [if_neg (Nat.succ_ne_zero n)]
        have hps' : (∑ k : Fin (n + 1), cP (zSeq k.1) * yP ^ k.1) = partSum (n + 1) :=
          Fin.sum_univ_eq_sum_range (fun k => cP (zSeq k) * yP ^ k) (n + 1)
        rw [hps']
      rw [hzn]
      have : c * (-(c⁻¹ * cf 0 (n + 1) (subP ![partSum (n + 1), yP] H))) =
          -cf 0 (n + 1) (subP ![partSum (n + 1), yP] H) := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [this, add_neg_cancel]
  · -- `subP ![ζ, yP] H` is a pure `y`-series since `sliceY ζ = ζ`.
    have hpure : sliceY (subP ![ζ, yP] H) = subP ![ζ, yP] H := by
      dsimp only [sliceY]
      rw [subP_comp (cc_pair hcc_ζ cc_yP) cc_sliceY_map]
      have hf' : (fun i => subP ![0, yP] (![ζ, yP] i)) = ![ζ, yP] := funext fun i => by
        fin_cases i
        · exact hslice_ζ
        · exact subP_X cc_sliceY_map 1
      rw [hf']
    exact (sliceY_eq_iff _).mp hpure a b ha

/-- If `G ∈ Ah` is nonzero and `G(y^k * η(y), y) = 0` with `k ≥ 1`, then `η ∈ Ah`. -/
lemma mem_Ah_of_vanish_Y {G η : P2} (hG : G ∈ Ah) (hGne : G ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hvan : subP ![yP ^ k * η, yP] G = 0) : η ∈ Ah := by
  have hcc_yk : cc (yP ^ k * η) = 0 := by rw [cc_mul, cc_pow, cc_yP, zero_pow (show k ≠ 0 by omega), zero_mul]
  obtain ⟨P, hPne, hPeval⟩ := (mem_Ah_iff_poly G).mp hG
  -- Divide `P` by `X` until `P.coeff 0 ≠ 0`.
  have hdiv0 : ∀ (D : ℕ) (Q : Polynomial Poly2), Q ≠ 0 → Q.natDegree ≤ D →
      Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom G Q = 0 →
      ∃ q : Poly2, q ≠ 0 ∧ subP ![yP ^ k * η, yP] (q : P2) = 0 := by
    intro D
    induction D with
    | zero =>
      intro Q hQne hdeg hQev
      have hq0 : Q.coeff 0 ≠ 0 := by
        intro h0; apply hQne
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), h0, map_zero]
      refine ⟨Q.coeff 0, hq0, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),
        Polynomial.eval₂_C] at hQev
      exact absurd hQev (coe_poly_ne_zero hq0)
    | succ D ih =>
      intro Q hQne hdeg hQev
      by_cases h0 : Q.coeff 0 = 0
      · classical
        let Q' : Polynomial Poly2 :=
          ∑ n ∈ Q.support, Polynomial.monomial (n - 1) (Q.coeff n)
        have hQeq : Q = Polynomial.X * Q' := by
          refine Polynomial.ext fun m => ?_; cases m with
          | zero => rw [h0, Polynomial.coeff_X_mul_zero]
          | succ m =>
          rw [Polynomial.coeff_X_mul]; dsimp only [Q']; rw [Polynomial.finsetSum_coeff]
          by_cases hm : m + 1 ∈ Q.support
          · symm; rw [Finset.sum_eq_single (m + 1)]
            · simp
            · intro n hn hne
              have hn0 : n ≠ 0 := fun e => Polynomial.mem_support_iff.mp hn (e ▸ h0)
              rw [Polynomial.coeff_monomial, if_neg (by omega)]
            · intro hnot; exact absurd hm hnot
          · have hqm : Q.coeff (m + 1) = 0 := Polynomial.notMem_support_iff.mp hm
            rw [hqm]; symm; refine Finset.sum_eq_zero fun n hn => ?_
            have hn0 : n ≠ 0 := fun e => Polynomial.mem_support_iff.mp hn (e ▸ h0)
            have hne : n - 1 ≠ m := fun he => hm ((show n = m + 1 by omega) ▸ hn)
            rw [Polynomial.coeff_monomial, if_neg hne]
        have hQ'ne : Q' ≠ 0 := fun h => hQne (by simp [hQeq, h])
        have hQ'deg : Q'.natDegree ≤ D := by
          have := Polynomial.natDegree_X_mul hQ'ne
          rw [← hQeq] at this; omega
        have hQ'ev : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom G Q' = 0 := by
          rw [hQeq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hQev
          exact (mul_eq_zero.mp hQev).resolve_left hGne
        exact ih Q' hQ'ne hQ'deg hQ'ev
      · refine ⟨Q.coeff 0, h0, ?_⟩
        have hsub := congrArg (subP ![yP ^ k * η, yP]) hQev
        rw [subP_eq_algHom (cc_pair hcc_yk cc_yP), subP_eq_algHom (cc_pair hcc_yk cc_yP), map_zero] at hsub
        rw [← RingHom.coe_coe, Polynomial.hom_eval₂] at hsub
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_eq_single 0] at hsub
        · simp only [pow_zero, mul_one] at hsub
          exact (subP_eq_algHom (cc_pair hcc_yk cc_yP) (Q.coeff 0 : P2)).trans hsub
        · intro n _ hn
          have hG0 : MvPowerSeries.substAlgHom (hasSubst_of_cc_zero (cc_pair hcc_yk cc_yP)) G = 0 := by
            rw [← subP_eq_algHom (cc_pair hcc_yk cc_yP), hvan]
          change _ * (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero (cc_pair hcc_yk cc_yP)) G) ^ n = 0
          rw [hG0, zero_pow hn, mul_zero]
        · exact fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  obtain ⟨q, hqne, hqvan⟩ := hdiv0 P.natDegree P hPne le_rfl hPeval
  -- Convert `q(y^k * η, y) = 0` into a nonzero polynomial `R ∈ Poly2[T]` with `R(η) = 0`.
  classical
  let R : Polynomial Poly2 :=
    ∑ d ∈ q.support,
      Polynomial.monomial (d 0)
        (MvPolynomial.monomial (idx 0 (k * d 0 + d 1)) (MvPolynomial.coeff d q))
  refine (mem_Ah_iff_poly η).mpr ⟨R, ?_, ?_⟩
  · obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hqne
    intro hR0
    have hc : MvPolynomial.coeff (idx 0 (k * d₀ 0 + d₀ 1)) (R.coeff (d₀ 0)) = 0 := by
      simp [hR0]
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single d₀] at hc
    · simp only [↓reduceIte, MvPolynomial.coeff_monomial] at hc
      exact MvPolynomial.mem_support_iff.mp hd₀ hc
    · intro d _ hne
      split_ifs with hd0
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hidx
        have hd1 : d 1 = d₀ 1 := by have h2 := (idx_inj hidx).2; rw [hd0] at h2; omega
        exact hne (by rw [eq_idx d, eq_idx d₀, hd0, hd1])
      · simp
    · intro hnot; exact absurd hd₀ hnot
  · simp only [R, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    rw [subP_coe (cc_pair hcc_yk cc_yP), q.as_sum, map_sum] at hqvan
    rw [← hqvan]
    refine Finset.sum_congr rfl fun d _ => ?_
    have haev := aeval_monomial_idx ![yP ^ k * η, yP] (d 0) (d 1) (MvPolynomial.coeff d q)
    rw [← eq_idx d] at haev; rw [haev]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmon : ((MvPolynomial.monomial (idx 0 (k * d 0 + d 1)) (MvPolynomial.coeff d q) : Poly2) : P2) =
        MvPolynomial.coeff d q • yP ^ (k * d 0 + d 1) := by
      refine P2_ext fun a b => ?_
      change (MvPowerSeries.coeff (idx a b)) _ = _
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, cf_smul,
        show cf a b (yP ^ (k * d 0 + d 1)) = if a = 0 ∧ b = k * d 0 + d 1 then 1 else 0 by
          simpa using cf_monomial a b 0 (k * d 0 + d 1)]
      by_cases he : idx 0 (k * d 0 + d 1) = idx a b
      · obtain ⟨h1, h2⟩ := idx_inj he; simp [he, h1.symm, h2.symm]
      · have hne' : ¬(a = 0 ∧ b = k * d 0 + d 1) := fun ⟨h1, h2⟩ => he (by rw [h1, h2])
        simp [he, hne']
    have h1 : MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.monomial (idx 0 (k * d 0 + d 1)) (MvPolynomial.coeff d q)) * η ^ d 0 =
        (MvPolynomial.coeff d q • yP ^ (k * d 0 + d 1)) * η ^ d 0 := congrArg (fun t : P2 => t * η ^ d 0) hmon
    rw [h1, smul_mul_assoc]; congr 1; rw [mul_pow, ← pow_mul, pow_add]; ring

/-- Master 1-variable algebraic IFT (in `y`): solves `G(y^k * η(y), y) = 0` with `η ∈ Ah`,
`sliceY η = η`, and `cc η = h₀`. -/
lemma exists_alg_ift_Y {G : P2} (hG : G ∈ Ah) (hGne : G ≠ 0) {k r : ℕ} (hk : 1 ≤ k) (h₀ : ℂ)
    (hdiv : ∀ a b, b < r → cf a b (subP ![yP ^ k * (cP h₀ + xP), yP] G) = 0)
    (hval : cf 0 r (subP ![yP ^ k * (cP h₀ + xP), yP] G) = 0)
    (hder : cf 1 r (subP ![yP ^ k * (cP h₀ + xP), yP] G) ≠ 0) :
    ∃ η : P2, η ∈ Ah ∧ sliceY η = η ∧ cc η = h₀ ∧ subP ![yP ^ k * η, yP] G = 0 := by
  let F : P2 := subP ![yP ^ k * (cP h₀ + xP), yP] G
  obtain ⟨H, hFH, hcfH, _⟩ := div_yP_pow (f := F) (k := r) hdiv
  have h00 : cf 0 0 H = 0 := by rw [hcfH, zero_add]; exact hval
  have h10 : cf 1 0 H ≠ 0 := by rw [hcfH, zero_add]; exact hder
  obtain ⟨ζ, hsζ, hccζ, hvanH⟩ := exists_formal_ift_Y h00 h10
  let η : P2 := cP h₀ + ζ
  have hsη : sliceY η = η := (sliceY_eq_iff η).mpr fun a b ha => by
    rw [cf_add, cf_cP, if_neg (fun h => ha h.1), (sliceY_eq_iff ζ).mp hsζ a b ha, add_zero]
  have hccη : cc η = h₀ := by simp [η, cP, hccζ]
  have hcc_F : ∀ i, cc (![yP ^ k * (cP h₀ + xP), yP] i) = 0 :=
    cc_pair (by rw [cc_mul, cc_pow, cc_yP, zero_pow (show k ≠ 0 by omega), zero_mul]) cc_yP
  have hvanG : subP ![yP ^ k * η, yP] G = 0 := by
    have hcomp : subP ![ζ, yP] F = subP ![yP ^ k * η, yP] G := by
      dsimp only [F]
      rw [subP_comp hcc_F (cc_pair hccζ cc_yP)]
      have hc' := cc_pair hccζ cc_yP
      have hfun : (fun i => subP ![ζ, yP] (![yP ^ k * (cP h₀ + xP), yP] i)) = ![yP ^ k * η, yP] := by
        ext i : 1; fin_cases i
        · change subP ![ζ, yP] (yP ^ k * (cP h₀ + xP)) = yP ^ k * η
          rw [subP_mul hc', subP_pow hc', subP_add hc', subP_cP hc',
            show subP ![ζ, yP] yP = yP from subP_X hc' 1,
            show subP ![ζ, yP] xP = ζ from subP_X hc' 0]
        · exact subP_X hc' 1
      rw [hfun]
    rw [← hcomp, hFH, subP_mul (cc_pair hccζ cc_yP), hvanH, mul_zero]
  exact ⟨η, mem_Ah_of_vanish_Y hG hGne hk hvanG, hsη, hccη, hvanG⟩

/-- Master 1-variable algebraic IFT (in `x`): solves `G(x, x^k * η(x)) = 0` with `η ∈ Ah`,
`sliceX η = η`, and `cc η = h₀`. -/
lemma exists_alg_ift_X {G : P2} (hG : G ∈ Ah) (hGne : G ≠ 0) {k r : ℕ} (hk : 1 ≤ k) (h₀ : ℂ)
    (hdiv : ∀ a b, b < r → cf a b (subP ![yP, yP ^ k * (cP h₀ + xP)] G) = 0)
    (hval : cf 0 r (subP ![yP, yP ^ k * (cP h₀ + xP)] G) = 0)
    (hder : cf 1 r (subP ![yP, yP ^ k * (cP h₀ + xP)] G) ≠ 0) :
    ∃ η : P2, η ∈ Ah ∧ sliceX η = η ∧ cc η = h₀ ∧ subP ![xP, xP ^ k * η] G = 0 := by
  have hG' : swapXY G ∈ Ah := swapXY_mem_Ah hG
  have hG'ne : swapXY G ≠ 0 := fun h => hGne (swapXY_injective (by
    rw [h]; change (0 : P2) = subP ![yP, xP] 0; rw [subP_eq_algHom cc_swap_map, map_zero]))
  have hcc1 : ∀ i, cc (![yP ^ k * (cP h₀ + xP), yP] i) = 0 :=
    cc_pair (by rw [cc_mul, cc_pow, cc_yP, zero_pow (show k ≠ 0 by omega), zero_mul]) cc_yP
  have heqF : subP ![yP ^ k * (cP h₀ + xP), yP] (swapXY G) =
      subP ![yP, yP ^ k * (cP h₀ + xP)] G := by
    dsimp only [swapXY]
    rw [subP_comp cc_swap_map hcc1]
    have hfun : (fun i => subP ![yP ^ k * (cP h₀ + xP), yP] (![yP, xP] i)) =
        ![yP, yP ^ k * (cP h₀ + xP)] := by
      ext i : 1; fin_cases i
      · exact subP_X hcc1 1
      · exact subP_X hcc1 0
    rw [hfun]
  rw [← heqF] at hdiv hval hder
  obtain ⟨η, hηA, hsη, hccη, hvan⟩ := exists_alg_ift_Y hG' hG'ne hk h₀ hdiv hval hder
  refine ⟨swapXY η, swapXY_mem_Ah hηA,
    (sliceX_eq_iff _).mpr fun a b hb => by rw [cf_swapXY]; exact (sliceY_eq_iff η).mp hsη b a hb,
    by rw [← cf_zero_zero, cf_swapXY, cf_zero_zero, hccη], ?_⟩
  have h0 := congrArg swapXY hvan
  dsimp only [swapXY] at h0 ⊢
  have hcc2 : ∀ i, cc (![yP ^ k * η, yP] i) = 0 :=
    cc_pair (by rw [cc_mul, cc_pow, cc_yP, zero_pow (show k ≠ 0 by omega), zero_mul]) cc_yP
  have h0' : subP ![yP, xP] (subP ![yP ^ k * η, yP] (subP ![yP, xP] G)) = 0 := by
    calc subP ![yP, xP] (subP ![yP ^ k * η, yP] (subP ![yP, xP] G))
        = subP ![yP, xP] 0 := h0
      _ = 0 := by rw [subP_eq_algHom cc_swap_map, map_zero]
  have hcc3 := cc_pair cc_xP (by rw [cc_mul, cc_pow, cc_xP, zero_pow (show k ≠ 0 by omega), zero_mul])
  rw [subP_comp hcc2 cc_swap_map, subP_comp cc_swap_map] at h0'
  · have hfun : (fun i => subP (fun j => subP ![yP, xP] (![yP ^ k * η, yP] j)) (![yP, xP] i)) =
        ![xP, xP ^ k * subP ![yP, xP] η] := by
      ext i : 1; fin_cases i
      · rw [← subP_comp hcc2 cc_swap_map]
        change subP ![yP, xP] (subP ![yP ^ k * η, yP] (MvPowerSeries.X 1)) = xP
        rw [subP_X hcc2 1]; exact subP_X cc_swap_map 1
      · rw [← subP_comp hcc2 cc_swap_map]
        change subP ![yP, xP] (subP ![yP ^ k * η, yP] (MvPowerSeries.X 0)) = xP ^ k * subP ![yP, xP] η
        rw [subP_X hcc2 0]; change subP ![yP, xP] (yP ^ k * η) = _
        rw [subP_mul cc_swap_map, subP_pow cc_swap_map, show subP ![yP, xP] yP = xP from subP_X cc_swap_map 1]
    rwa [hfun] at h0'
  · intro i; fin_cases i
    · change cc (subP ![yP, xP] (yP ^ k * η)) = 0
      rw [subP_mul cc_swap_map, subP_pow cc_swap_map, show subP ![yP, xP] yP = xP from subP_X cc_swap_map 1]
      rw [cc_mul, cc_pow, cc_xP, zero_pow (show k ≠ 0 by omega), zero_mul]
    · change cc (subP ![yP, xP] yP) = 0; rw [subP_X cc_swap_map 1]; exact cc_xP

/-! ### Section 2: Algebraic coordinate changes, `RightEquiv`, chain rule, and Milnor invariance -/

noncomputable def jacDet (ψ : Fin 2 → P2) : ℂ :=
  cf 1 0 (ψ 0) * cf 0 1 (ψ 1) - cf 0 1 (ψ 0) * cf 1 0 (ψ 1)

def IsAlgCoord (ψ : Fin 2 → P2) : Prop :=
  (∀ i, ψ i ∈ Ah) ∧ (∀ i, cc (ψ i) = 0) ∧ jacDet ψ ≠ 0

lemma cf_linear_subP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (f : P2) :
    cf 1 0 (subP ψ f) = cf 1 0 f * cf 1 0 (ψ 0) + cf 0 1 f * cf 1 0 (ψ 1) ∧
    cf 0 1 (subP ψ f) = cf 1 0 f * cf 0 1 (ψ 0) + cf 0 1 f * cf 0 1 (ψ 1) := by
  have hcomp : ∀ a b, a + b = 1 →
      cf a b (subP ψ f) = cf 1 0 f * cf a b (ψ 0) + cf 0 1 f * cf a b (ψ 1) := by
    intro a b hab
    rw [cf_subP_eq_jetPoly hψ f (show a + b < 2 by omega), subP_coe hψ]
    simp only [jetPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      map_add, aeval_monomial_idx, pow_zero, pow_one, mul_one, cf_smul, cf_one]
    rw [if_neg (by omega)]; ring
  exact ⟨hcomp 1 0 rfl, hcomp 0 1 rfl⟩

-- Linear shift lemma for `n ≥ 2`: adding homogeneous degree-`n` `(w₀, w₁)` to `s` (`cc s = 0`)
-- shifts degree-`n` of `subP s g` by `(cf 1 0 g) * w₀ + (cf 0 1 g) * w₁`.
lemma formal_inv_shift {n : ℕ} (hn : 2 ≤ n) (s w : Fin 2 → P2)
    (hcs : ∀ i, cc (s i) = 0) (hw : ∀ i a b, a + b ≠ n → cf a b (w i) = 0)
    (g : P2) {a b : ℕ} (hab : a + b = n) :
    cf a b (subP (fun i => s i + w i) g) =
      cf a b (subP s g) + cf 1 0 g * cf a b (w 0) + cf 0 1 g * cf a b (w 1) := by
  have hcw : ∀ i, cc (w i) = 0 := fun i => by rw [← cf_zero_zero]; exact hw i 0 0 (by omega)
  have hcsw : ∀ i, cc (s i + w i) = 0 := fun i => by rw [cc_add, hcs i, hcw i, add_zero]
  have hprod_eq : ∀ i j, 2 ≤ i + j →
      cf a b ((s 0 + w 0) ^ i * (s 1 + w 1) ^ j) = cf a b (s 0 ^ i * s 1 ^ j) := by
    intro i j hij
    -- Any contribution involving `w` is multiplied by at least one `s` or `w` (`cc = 0`),
    -- so has total degree ≥ `n + 1 > n`!
    have hpow_diff : ∀ (t : Fin 2) (k : ℕ), 1 ≤ k →
        ∀ c d, c + d < n + (if k = 1 then 0 else 1) →
          cf c d ((s t + w t) ^ k - s t ^ k) = 0 := by
      intro t k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          intro c d hcd; rw [pow_one, pow_one, add_sub_cancel_left]
          exact hw t c d (by simp at hcd; omega)
        | succ k =>
          intro c d hcd
          have heq : (s t + w t) ^ (k + 2) - s t ^ (k + 2) =
              ((s t + w t) ^ (k + 1) - s t ^ (k + 1)) * (s t + w t) +
              s t ^ (k + 1) * w t := by ring
          rw [heq, cf_add]
          have h1 : cf c d (((s t + w t) ^ (k + 1) - s t ^ (k + 1)) * (s t + w t)) = 0 :=
            cf_mul_eq_zero_of_ord (m := n) (n := 1)
              (fun c' d' h' => ih (by omega) c' d' (by split_ifs <;> omega))
              (fun c' d' h' => by
                have : c' = 0 ∧ d' = 0 := by omega
                rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hcsw t)
              (by simp at hcd; omega)
          have h2 : cf c d (s t ^ (k + 1) * w t) = 0 :=
            cf_mul_eq_zero_of_ord (m := 1) (n := n)
              (fun c' d' h' => by
                have : c' = 0 ∧ d' = 0 := by omega
                rcases this with ⟨rfl, rfl⟩
                rw [cf_zero_zero]; change MvPowerSeries.constantCoeff _ = 0; rw [map_pow]; change cc (s t) ^ _ = 0; rw [hcs t, zero_pow (Nat.succ_ne_zero k)])
              (fun c' d' h' => hw t c' d' (by omega)) (by simp at hcd; omega)
          rw [h1, h2, add_zero]
    rw [← sub_eq_zero, ← cf_sub]
    have hsplit : (s 0 + w 0) ^ i * (s 1 + w 1) ^ j - s 0 ^ i * s 1 ^ j =
        ((s 0 + w 0) ^ i - s 0 ^ i) * (s 1 + w 1) ^ j +
        s 0 ^ i * ((s 1 + w 1) ^ j - s 1 ^ j) := by ring
    rw [hsplit, cf_add]
    have hp1 : cf a b (((s 0 + w 0) ^ i - s 0 ^ i) * (s 1 + w 1) ^ j) = 0 := by
      by_cases hi : i = 0
      · subst hi; simp
      · by_cases hj : j = 0
        · subst hj; simp only [pow_zero, mul_one]
          exact hpow_diff 0 i (by omega) a b (by rw [if_neg (by omega)]; omega)
        · exact cf_mul_eq_zero_of_ord (m := n) (n := 1)
            (fun c d h => hpow_diff 0 i (by omega) c d (by split_ifs <;> omega))
            (fun c d h => by
              have : c = 0 ∧ d = 0 := by omega
              rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; change MvPowerSeries.constantCoeff _ = 0; rw [map_pow]; change cc _ ^ _ = 0; rw [hcsw 1, zero_pow hj])
            (by omega)
    have hp2 : cf a b (s 0 ^ i * ((s 1 + w 1) ^ j - s 1 ^ j)) = 0 := by
      by_cases hj : j = 0
      · subst hj; simp
      · by_cases hi : i = 0
        · subst hi; simp only [pow_zero, one_mul]
          exact hpow_diff 1 j (by omega) a b (by rw [if_neg (by omega)]; omega)
        · exact cf_mul_eq_zero_of_ord (m := 1) (n := n)
            (fun c d h => by
              have : c = 0 ∧ d = 0 := by omega
              rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; change MvPowerSeries.constantCoeff _ = 0; rw [map_pow]; change cc _ ^ _ = 0; rw [hcs 0, zero_pow hi])
            (fun c d h => hpow_diff 1 j (by omega) c d (by split_ifs <;> omega))
            (by omega)
    rw [hp1, hp2, add_zero]
  rw [cf_subP_eq_jetPoly hcsw g (show a + b < n + 1 by omega),
    cf_subP_eq_jetPoly hcs g (show a + b < n + 1 by omega),
    subP_coe hcsw, subP_coe hcs]
  simp only [jetPoly, map_sum, aeval_monomial_idx, cf_smul]
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1 - i),
      cf i j g * cf a b ((s 0 + w 0) ^ i * (s 1 + w 1) ^ j) =
        cf i j g * cf a b (s 0 ^ i * s 1 ^ j) +
          (if i = 1 ∧ j = 0 then cf 1 0 g * cf a b (w 0) else 0) +
          (if i = 0 ∧ j = 1 then cf 0 1 g * cf a b (w 1) else 0) := by
    intro i _ j _
    by_cases hij : 2 ≤ i + j
    · rw [hprod_eq i j hij, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · have : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [cf_add]; ring
      · simp [cf_add]; ring
  simp only [add_assoc]
  have hsum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      cf i j g * cf a b ((s 0 + w 0) ^ i * (s 1 + w 1) ^ j) =
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        cf i j g * cf a b (s 0 ^ i * s 1 ^ j)) +
      ((∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        if i = 1 ∧ j = 0 then cf 1 0 g * cf a b (w 0) else 0) +
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        if i = 0 ∧ j = 1 then cf 0 1 g * cf a b (w 1) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      simpa [add_assoc] using hterm i hi j hj
  rw [hsum]; congr 2
  · rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.1
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj; simp [hj]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.1
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

-- `subP ρ` is injective on `P2` since its linear part is invertible: check `subP ρ g = 0 → g = 0`!
lemma subP_eq_zero_of_right_inv {ψ ρ : Fin 2 → P2} (hcc_ρ : ∀ i, cc (ρ i) = 0)
    (hright : ∀ i, subP ρ (ψ i) = MvPowerSeries.X i) (g : P2) (hg : subP ρ g = 0) : g = 0 := by
  suffices ∀ N a b, a + b < N → cf a b g = 0 from P2_ext fun a b => this (a + b + 1) a b (by omega)
  intro N
  induction N with
  | zero => intro a b h; omega
  | succ N ih =>
    intro a b hab
    by_cases hlt : a + b < N
    · exact ih a b hlt
    · -- `g` has order ≥ `N`, so degree-`N` of `subP ρ g` is the homogeneous polynomial `g_N`
      -- evaluated at the invertible linear form `(ρ₀_lin, ρ₁_lin)`!
      let pN : Poly2 := ∑ i ∈ Finset.range (N + 1),
        MvPolynomial.monomial (idx i (N - i)) (cf i (N - i) g)
      let rLin : Fin 2 → Poly2 := fun t =>
        MvPolynomial.C (cf 1 0 (ρ t)) * MvPolynomial.X 0 +
          MvPolynomial.C (cf 0 1 (ρ t)) * MvPolynomial.X 1
      have hq0 : MvPolynomial.aeval rLin pN = 0 := by
        apply coe_poly_injective
        refine P2_ext fun c d => ?_
        change cf c d (MvPolynomial.aeval rLin pN : P2) = cf c d (0 : P2); rw [cf_zero]
        by_cases hcd : c + d = N
        · have hsub0 : cf c d (subP ρ g) = 0 := by rw [hg, cf_zero]
          rw [← hsub0, cf_subP_eq_jetPoly hcc_ρ g (N := N + 1) (by omega), subP_coe hcc_ρ]
          have hjet : jetPoly (N + 1) g = pN := by
            ext e; rw [eq_idx e]
            simp only [jetPoly, pN, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            by_cases heN : e 0 + e 1 < N
            · trans (0 : ℂ)
              · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
                split_ifs with he
                · obtain ⟨h1, h2⟩ := idx_inj he; rw [h1, h2]; exact ih (e 0) (e 1) heN
                · rfl
              · symm; refine Finset.sum_eq_zero fun i _ => if_neg fun he => by obtain ⟨h1, h2⟩ := idx_inj he; omega
            · by_cases heEq : e 0 + e 1 = N
              · trans cf (e 0) (e 1) g
                · rw [Finset.sum_eq_single (e 0)]
                  · rw [Finset.sum_eq_single (e 1)]
                    · simp
                    · intro j _ hj; exact if_neg fun he => hj (idx_inj he).2
                    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
                  · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun he => hi (idx_inj he).1
                  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
                · symm; rw [Finset.sum_eq_single (e 0)]
                  · have hsub : N - e 0 = e 1 := by omega
                    rw [hsub, if_pos rfl]
                  · intro i _ hi; exact if_neg fun he => hi (idx_inj he).1
                  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
              · trans (0 : ℂ)
                · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
                  rw [Finset.mem_range] at hi hj; exact if_neg fun he => by obtain ⟨h1, h2⟩ := idx_inj he; omega
                · symm; refine Finset.sum_eq_zero fun i hi => ?_
                  rw [Finset.mem_range] at hi; exact if_neg fun he => by obtain ⟨h1, h2⟩ := idx_inj he; omega
          rw [hjet]
          -- On homogeneous degree `N`, `ρ` and `(rLin : P2)` agree in degree `N`!
          have hrcc : ∀ t, cc (rLin t : P2) = 0 := by
            intro t; rw [cc_coe_poly]; simp [rLin]
          have hterm_eq : ∀ i ≤ N,
              cf c d (ρ 0 ^ i * ρ 1 ^ (N - i)) =
                cf c d ((rLin 0 : P2) ^ i * (rLin 1 : P2) ^ (N - i)) := by
            intro i hi
            have hlin_ag : ∀ t, ∀ u v, u + v < 2 → cf u v (ρ t) = cf u v (rLin t : P2) := by
              intro t u v huv
              have : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [cf_zero_zero, cf_zero_zero, hcc_ρ t, hrcc t]
              · simp [rLin, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]
              · simp [rLin, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]
            have hmul_hom : ∀ (m₁ m₂ : ℕ) (u₁ u₂ v₁ v₂ : P2),
                (∀ x y, x + y < m₁ → cf x y u₁ = 0) →
                (∀ x y, x + y < m₁ → cf x y u₂ = 0) →
                (∀ x y, x + y = m₁ → cf x y u₁ = cf x y u₂) →
                (∀ x y, x + y < m₂ → cf x y v₁ = 0) →
                (∀ x y, x + y < m₂ → cf x y v₂ = 0) →
                (∀ x y, x + y = m₂ → cf x y v₁ = cf x y v₂) →
                ∀ x y, x + y = m₁ + m₂ → cf x y (u₁ * v₁) = cf x y (u₂ * v₂) := by
              intro m₁ m₂ u₁ u₂ v₁ v₂ hu1 hu2 hue hv1 hv2 hve x y hxy
              rw [cf_mul, cf_mul]
              refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mem_antidiagonal] at hp hq
              by_cases h1 : p.1 + q.1 < m₁
              · rw [hu1 _ _ h1, hu2 _ _ h1, zero_mul, zero_mul]
              · by_cases h2 : p.2 + q.2 < m₂
                · rw [hv1 _ _ h2, hv2 _ _ h2, mul_zero, mul_zero]
                · rw [hue _ _ (by omega), hve _ _ (by omega)]
            have hpow_hom : ∀ (t : Fin 2) (m : ℕ) (x y : ℕ), x + y = m →
                cf x y (ρ t ^ m) = cf x y ((rLin t : P2) ^ m) := by
              intro t m
              induction m with
              | zero => intro x y _; simp
              | succ m ihm =>
                intro x y hxy; rw [pow_succ, pow_succ]
                refine hmul_hom m 1 _ _ _ _
                  (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                    (fun u v huv => by
                      have : u = 0 ∧ v = 0 := by omega
                      rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hcc_ρ t]) (by omega))
                  (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                    (fun u v huv => by
                      have : u = 0 ∧ v = 0 := by omega
                      rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hrcc t]) (by omega))
                  ihm
                  (fun u v huv => by
                    have : u = 0 ∧ v = 0 := by omega
                    rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hcc_ρ t])
                  (fun u v huv => by
                    have : u = 0 ∧ v = 0 := by omega
                    rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hrcc t])
                  (fun u v huv => hlin_ag t u v (by omega)) x y (by omega)
            refine hmul_hom i (N - i) _ _ _ _
              (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                (fun u v huv => by
                  have : u = 0 ∧ v = 0 := by omega
                  rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hcc_ρ 0]) (by omega))
              (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                (fun u v huv => by
                  have : u = 0 ∧ v = 0 := by omega
                  rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hrcc 0]) (by omega))
              (hpow_hom 0 i)
              (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                (fun u v huv => by
                  have : u = 0 ∧ v = 0 := by omega
                  rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hcc_ρ 1]) (by omega))
              (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1)
                (fun u v huv => by
                  have : u = 0 ∧ v = 0 := by omega
                  rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, hrcc 1]) (by omega))
              (hpow_hom 1 (N - i)) c d (by omega)
          simp only [pN, map_sum, aeval_monomial_idx, cf_smul]
          calc cf c d ((∑ i ∈ Finset.range (N + 1), cf i (N - i) g • (rLin 0 ^ i * rLin 1 ^ (N - i)) : Poly2) : P2)
              = (MvPowerSeries.coeff (idx c d)) (polyToP2AlgHom (∑ i ∈ Finset.range (N + 1), cf i (N - i) g • (rLin 0 ^ i * rLin 1 ^ (N - i)))) := rfl
            _ = ∑ i ∈ Finset.range (N + 1), (MvPowerSeries.coeff (idx c d)) (polyToP2AlgHom (cf i (N - i) g • (rLin 0 ^ i * rLin 1 ^ (N - i)))) := by rw [map_sum, map_sum]
            _ = ∑ i ∈ Finset.range (N + 1), cf i (N - i) g * cf c d (ρ 0 ^ i * ρ 1 ^ (N - i)) := Finset.sum_congr rfl fun i hi => by
                rw [map_smul, map_mul, map_pow, map_pow, map_smul, smul_eq_mul]
                exact congrArg (cf i (N - i) g * ·)
                  (hterm_eq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
        · -- `aeval rLin pN` is homogeneous of degree `N`, so zero outside `c + d = N`!
          have hhom : ∀ i ≤ N,
              cf c d (((rLin 0 ^ i * rLin 1 ^ (N - i) : Poly2) : P2)) = 0 := by
            intro i hi
            have hdeg : ∀ (k : ℕ) (t : Fin 2) (u v : ℕ), u + v ≠ k →
                cf u v ((rLin t ^ k : Poly2) : P2) = 0 := by
              intro k t
              induction k with
              | zero =>
                intro u v huv; simp [cf_one]; intro h1 h2; omega
              | succ k ihk =>
                intro u v huv
                rw [pow_succ, MvPolynomial.coe_mul, cf_mul]
                refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
                rw [Finset.mem_antidiagonal] at hp hq
                by_cases h1 : p.1 + q.1 ≠ k
                · rw [ihk _ _ h1, zero_mul]
                · have h2 : p.2 + q.2 ≠ 1 := by omega
                  have hr0 : cf p.2 q.2 (rLin t : P2) = 0 := by
                    simp [rLin, map_add, cf_xP, cf_yP,
                      show ¬(p.2 = 1 ∧ q.2 = 0) by omega, show ¬(p.2 = 0 ∧ q.2 = 1) by omega]
                  rw [hr0, mul_zero]
            rw [MvPolynomial.coe_mul, cf_mul]
            refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
            rw [Finset.mem_antidiagonal] at hp hq
            by_cases h1 : p.1 + q.1 ≠ i
            · rw [hdeg i 0 _ _ h1, zero_mul]
            · rw [hdeg (N - i) 1 _ _ (by omega), mul_zero]
          simp only [pN, map_sum, aeval_monomial_idx]
          change (MvPowerSeries.coeff (idx c d)) (polyToP2AlgHom (∑ i ∈ Finset.range (N + 1), cf i (N - i) g • (rLin 0 ^ i * rLin 1 ^ (N - i)))) = 0
          rw [map_sum, map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [map_smul]; have h0 := hhom i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          change cf i (N - i) g * cf c d ((rLin 0 ^ i * rLin 1 ^ (N - i) : Poly2) : P2) = 0; rw [h0, mul_zero]
      -- Apply inverse linear map `pLin` of `rLin` to `hq0` to conclude `pN = 0`!
      let pLin : Fin 2 → Poly2 := fun t =>
        MvPolynomial.C (cf 1 0 (ψ t)) * MvPolynomial.X 0 +
          MvPolynomial.C (cf 0 1 (ψ t)) * MvPolynomial.X 1
      have hpN : MvPolynomial.aeval pLin (MvPolynomial.aeval rLin pN) = pN := by
        rw [← AlgHom.comp_apply]
        have hid : (MvPolynomial.aeval pLin).comp (MvPolynomial.aeval rLin) = AlgHom.id ℂ Poly2 := by
          apply MvPolynomial.algHom_ext; intro t
          simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, rLin, pLin,
            map_add, map_mul, MvPolynomial.aeval_C]
          have h0 := cf_linear_subP hcc_ρ (ψ 0)
          have h1 := cf_linear_subP hcc_ρ (ψ 1)
          rw [hright 0] at h0; rw [hright 1] at h1
          simp only [cf_xP, cf_yP, and_self, ↓reduceIte, one_ne_zero, zero_ne_one] at h0 h1
          have hmul : Matrix.of ![![cf 1 0 (ψ 0), cf 0 1 (ψ 0)], ![cf 1 0 (ψ 1), cf 0 1 (ψ 1)]] *
              Matrix.of ![![cf 1 0 (ρ 0), cf 0 1 (ρ 0)], ![cf 1 0 (ρ 1), cf 0 1 (ρ 1)]] = 1 := by
            ext u v
            rcases (show u = 0 ∨ u = 1 by fin_cases u <;> simp) with rfl | rfl <;>
              rcases (show v = 0 ∨ v = 1 by fin_cases v <;> simp) with rfl | rfl
            · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]; simpa [mul_comm] using h0.1.symm
            · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne Fin.zero_ne_one]; simpa [mul_comm] using h0.2.symm
            · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one)]; simpa [mul_comm] using h1.1.symm
            · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]; simpa [mul_comm] using h1.2.symm
          have hmul' := mul_eq_one_comm.mp hmul
          have e00 : cf 1 0 (ρ 0) * cf 1 0 (ψ 0) + cf 0 1 (ρ 0) * cf 1 0 (ψ 1) = 1 := by
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul' 0) 0
          have e01 : cf 1 0 (ρ 0) * cf 0 1 (ψ 0) + cf 0 1 (ρ 0) * cf 0 1 (ψ 1) = 0 := by
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul' 0) 1
          have e10 : cf 1 0 (ρ 1) * cf 1 0 (ψ 0) + cf 0 1 (ρ 1) * cf 1 0 (ψ 1) = 0 := by
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul' 1) 0
          have e11 : cf 1 0 (ρ 1) * cf 0 1 (ψ 0) + cf 0 1 (ρ 1) * cf 0 1 (ψ 1) = 1 := by
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul' 1) 1
          rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl
          · have he : MvPolynomial.C (cf 1 0 (ρ 0) * cf 1 0 (ψ 0) + cf 0 1 (ρ 0) * cf 1 0 (ψ 1)) *
                (MvPolynomial.X 0 : Poly2) +
              MvPolynomial.C (cf 1 0 (ρ 0) * cf 0 1 (ψ 0) + cf 0 1 (ρ 0) * cf 0 1 (ψ 1)) *
                MvPolynomial.X 1 = MvPolynomial.X 0 := by rw [e00, e01]; simp
            conv_rhs => rw [← he]
            simp only [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; module
          · have he : MvPolynomial.C (cf 1 0 (ρ 1) * cf 1 0 (ψ 0) + cf 0 1 (ρ 1) * cf 1 0 (ψ 1)) *
                (MvPolynomial.X 0 : Poly2) +
              MvPolynomial.C (cf 1 0 (ρ 1) * cf 0 1 (ψ 0) + cf 0 1 (ρ 1) * cf 0 1 (ψ 1)) *
                MvPolynomial.X 1 = MvPolynomial.X 1 := by rw [e10, e11]; simp
            conv_rhs => rw [← he]
            simp only [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; module
        rw [hid]; rfl
      rw [hq0, map_zero] at hpN
      have hcoeff := congrArg (MvPolynomial.coeff (idx a b)) hpN.symm
      simp only [pN, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single a] at hcoeff
      · rwa [show N - a = b by omega, if_pos rfl] at hcoeff
      · intro i _ hi; exact if_neg fun he => hi (idx_inj he).1
      · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha

lemma exists_formal_inv {ψ : Fin 2 → P2} (hcc : ∀ i, cc (ψ i) = 0) (hdet : jacDet ψ ≠ 0) :
    ∃ χ : Fin 2 → P2, (∀ i, cc (χ i) = 0) ∧
      (∀ i, subP χ (ψ i) = MvPowerSeries.X i) ∧
      (∀ i, subP ψ (χ i) = MvPowerSeries.X i) := by
  -- Invert linear part `A_{ij} = coeff_j (ψ i)` so `ψ' = A⁻¹ ψ` has identity linear part.
  let a00 := cf 1 0 (ψ 0); let a01 := cf 0 1 (ψ 0)
  let a10 := cf 1 0 (ψ 1); let a11 := cf 0 1 (ψ 1)
  let D := jacDet ψ
  have hD : D = a00 * a11 - a01 * a10 := rfl
  let linInv : Fin 2 → P2 := fun i =>
    if i = 0 then D⁻¹ • (a11 • xP - a01 • yP) else D⁻¹ • (-a10 • xP + a00 • yP)
  have hcc_li : ∀ i, cc (linInv i) = 0 := by
    intro i; fin_cases i <;> simp [linInv]
  -- Build right inverse `ρ` of `ψ` (`ψ(ρ) = X`), degree by degree!
  let solveLin : ℂ → ℂ → Fin 2 → ℂ := fun r0 r1 i =>
    if i = 0 then D⁻¹ * (a11 * r0 - a01 * r1) else D⁻¹ * (-a10 * r0 + a00 * r1)
  have hsolve0 : ∀ r0 r1, a00 * solveLin r0 r1 0 + a01 * solveLin r0 r1 1 = r0 := by
    intro r0 r1; simp only [solveLin, ↓reduceIte, Fin.one_eq_zero_iff]
    have : D * (a00 * (D⁻¹ * (a11 * r0 - a01 * r1)) + a01 * (D⁻¹ * (-a10 * r0 + a00 * r1))) = D * r0 := by
      calc D * (a00 * (D⁻¹ * (a11 * r0 - a01 * r1)) + a01 * (D⁻¹ * (-a10 * r0 + a00 * r1)))
          = (D * D⁻¹) * ((a00 * a11 - a01 * a10) * r0) := by ring
        _ = D * r0 := by rw [mul_inv_cancel₀ hdet, one_mul, ← hD]
    exact mul_left_cancel₀ hdet this
  have hsolve1 : ∀ r0 r1, a10 * solveLin r0 r1 0 + a11 * solveLin r0 r1 1 = r1 := by
    intro r0 r1; simp only [solveLin, ↓reduceIte, Fin.one_eq_zero_iff]
    refine mul_left_cancel₀ hdet ?_
    calc D * (a10 * (D⁻¹ * (a11 * r0 - a01 * r1)) + a11 * (D⁻¹ * (-a10 * r0 + a00 * r1)))
        = (D * D⁻¹) * ((a00 * a11 - a01 * a10) * r1) := by ring
      _ = D * r1 := by rw [mul_inv_cancel₀ hdet, one_mul, ← hD]
  let step : ∀ n : ℕ, (∀ k < n, Fin 2 → P2) → Fin 2 → P2 := fun n prev =>
    if n = 0 then 0
    else if n = 1 then linInv
    else
      let s : Fin 2 → P2 := fun i => ∑ k : Fin n, prev k.1 k.2 i
      let e0 : P2 := xP - subP s (ψ 0)
      let e1 : P2 := yP - subP s (ψ 1)
      fun i => show P2 from fun d =>
        if d 0 + d 1 = n then solveLin (MvPowerSeries.coeff d e0) (MvPowerSeries.coeff d e1) i
        else 0
  let rSeq : ℕ → Fin 2 → P2 := fun n => Nat.strongRecOn n step
  have hrSeq : ∀ n, rSeq n = step n (fun k _ => rSeq k) := fun n => by
    exact WellFounded.fix_eq Nat.lt_wfRel.wf step n
  have hsupp : ∀ n i a b, a + b ≠ n → cf a b (rSeq n i) = 0 := by
    intro n i a b hab
    rw [hrSeq n]
    rcases n with _ | _ | m
    · rfl
    · fin_cases i <;> simp [step, linInv, cf_sub, cf_add, cf_neg, cf_xP, cf_yP, show ¬(a = 1 ∧ b = 0) by omega, show ¬(a = 0 ∧ b = 1) by omega]
    · exact if_neg (by rw [idx_apply_zero, idx_apply_one]; exact hab)
  let partR : ℕ → Fin 2 → P2 := fun N i => ∑ k ∈ Finset.range N, rSeq k i
  have hcc_partR : ∀ N i, cc (partR N i) = 0 := by
    intro N i
    rw [← cf_zero_zero]; simp only [partR, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; rw [hrSeq 0]; simp [step]
    · exact hsupp k i 0 0 (by omega)
  let ρ : Fin 2 → P2 := fun i => show P2 from fun d => cf (d 0) (d 1) (rSeq (d 0 + d 1) i)
  have hcf_ρ : ∀ i a b, cf a b (ρ i) = cf a b (rSeq (a + b) i) := fun i a b => by
    show cf ((idx a b) 0) ((idx a b) 1) (rSeq ((idx a b) 0 + (idx a b) 1) i) = _
    rw [idx_apply_zero, idx_apply_one]
  have hcc_ρ : ∀ i, cc (ρ i) = 0 := fun i => by
    rw [← cf_zero_zero, hcf_ρ, zero_add, hrSeq 0]; simp [step]
  have hright : ∀ i, subP ρ (ψ i) = MvPowerSeries.X i := by
    intro i; refine P2_ext fun a b => ?_
    let n := a + b
    have hag : ∀ t a' b', a' + b' < n + 1 → cf a' b' (ρ t) = cf a' b' (partR (n + 1) t) := by
      intro t a' b' h'
      rw [hcf_ρ]; symm
      calc cf a' b' (partR (n + 1) t) = ∑ k ∈ Finset.range (n + 1), cf a' b' (rSeq k t) := map_sum _ _ _
        _ = cf a' b' (rSeq (a' + b') t) := Finset.sum_eq_single (a' + b')
            (fun k _ hk => hsupp k t a' b' hk.symm)
            (fun hnot => absurd (Finset.mem_range.mpr h') hnot)

    rw [cf_subP_congr_ord hcc_ρ (hcc_partR _) hag (ψ i) (show a + b < n + 1 by omega)]
    by_cases hn0 : n = 0
    · have : a = 0 ∧ b = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [cf_zero_zero, cc_subP (hcc_partR _), hcc i, cf_zero_zero]
      fin_cases i <;> simp
    · by_cases hn1 : n = 1
      · have hpr2 : partR 2 = linInv := by
          ext t d
          simp only [partR, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          rw [hrSeq 0, hrSeq 1]; simp [step]
        have heq2 : n + 1 = 2 := by omega
        rw [heq2, hpr2]
        have hlin := cf_linear_subP hcc_li (ψ i)
        have : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
        fin_cases i <;> rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hlin.1]; dsimp only [linInv]; simp only [↓reduceIte, cf_smul, cf_sub, cf_add, cf_xP, cf_yP, and_self, one_ne_zero, zero_ne_one]
          change a00 * (D⁻¹ * (a11 * 1 - a01 * 0)) + a01 * (D⁻¹ * (-a10 * 1 + a00 * 0)) = cf 1 0 xP
          rw [cf_xP, if_pos ⟨rfl, rfl⟩]; simpa [solveLin] using hsolve0 1 0
        · rw [hlin.2]; dsimp only [linInv]; simp only [↓reduceIte, cf_smul, cf_sub, cf_add, cf_xP, cf_yP, and_self, one_ne_zero, zero_ne_one]
          change a00 * (D⁻¹ * (a11 * 0 - a01 * 1)) + a01 * (D⁻¹ * (-a10 * 0 + a00 * 1)) = cf 0 1 xP
          rw [cf_xP, if_neg (by omega)]; simpa [solveLin] using hsolve0 0 1
        · rw [hlin.1]; dsimp only [linInv]; simp only [↓reduceIte, cf_smul, cf_sub, cf_add, cf_xP, cf_yP, and_self, one_ne_zero, zero_ne_one]
          change a10 * (D⁻¹ * (a11 * 1 - a01 * 0)) + a11 * (D⁻¹ * (-a10 * 1 + a00 * 0)) = cf 1 0 yP
          rw [cf_yP, if_neg (by omega)]; simpa [solveLin] using hsolve1 1 0
        · rw [hlin.2]; dsimp only [linInv]; simp only [↓reduceIte, cf_smul, cf_sub, cf_add, cf_xP, cf_yP, and_self, one_ne_zero, zero_ne_one]
          change a10 * (D⁻¹ * (a11 * 0 - a01 * 1)) + a11 * (D⁻¹ * (-a10 * 0 + a00 * 1)) = cf 0 1 yP
          rw [cf_yP, if_pos ⟨rfl, rfl⟩]; simpa [solveLin] using hsolve1 0 1
      · have hn2 : 2 ≤ n := by omega
        have hpr : partR (n + 1) = fun t => partR n t + rSeq n t := by
          ext t d; simp [partR, Finset.sum_range_succ]
        rw [hpr, formal_inv_shift hn2 (partR n) (rSeq n) (hcc_partR n) (hsupp n) (ψ i) rfl]
        have hrn : ∀ t, cf a b (rSeq n t) =
            solveLin (cf a b (xP - subP (partR n) (ψ 0)))
              (cf a b (yP - subP (partR n) (ψ 1))) t := by
          intro t; rw [hrSeq n]
          have hstep : step n (fun k _ => rSeq k) =
              (fun t => show P2 from fun d => if d 0 + d 1 = n then
                solveLin (MvPowerSeries.coeff d (xP - subP (partR n) (ψ 0)))
                  (MvPowerSeries.coeff d (yP - subP (partR n) (ψ 1))) t else 0) := by
            have hps : (fun i => ∑ k : Fin n, rSeq k.1 i) = partR n := by
              ext i : 1; exact Fin.sum_univ_eq_sum_range (fun k => rSeq k i) n
            have h01 : step n (fun k _ => rSeq k) = (fun t => show P2 from fun d => if d 0 + d 1 = n then solveLin (MvPowerSeries.coeff d (xP - subP (fun i => ∑ k : Fin n, rSeq k.1 i) (ψ 0))) (MvPowerSeries.coeff d (yP - subP (fun i => ∑ k : Fin n, rSeq k.1 i) (ψ 1))) t else 0) := by
              rcases n with _ | _ | _
              · exact absurd rfl hn0
              · exact absurd rfl hn1
              · rfl
            rw [h01, hps]
          rw [hstep]; exact if_pos (by rw [idx_apply_zero, idx_apply_one])
        rw [hrn 0, hrn 1, add_assoc]
        fin_cases i
        · change cf a b (subP (partR n) (ψ 0)) +
            (a00 * solveLin _ _ 0 + a01 * solveLin _ _ 1) = cf a b xP
          rw [hsolve0, cf_sub]; ring
        · change cf a b (subP (partR n) (ψ 1)) +
            (a10 * solveLin _ _ 0 + a11 * solveLin _ _ 1) = cf a b yP
          rw [hsolve1, cf_sub]; ring
  have hcomp_id : ∀ f, subP ρ (subP ψ f) = f := by
    intro f
    rw [subP_comp hcc hcc_ρ]
    have : (fun i => subP ρ (ψ i)) = MvPowerSeries.X := funext hright
    rw [this, subP_self]
  refine ⟨ρ, hcc_ρ, hright, fun i => ?_⟩
  refine eq_of_sub_eq_zero (subP_eq_zero_of_right_inv hcc_ρ hright (subP ψ (ρ i) - MvPowerSeries.X i) ?_)
  rw [subP_sub hcc_ρ, hcomp_id, subP_X hcc_ρ, sub_self]

lemma subP_injective_of_inv {ψ χ : Fin 2 → P2}
    (hψ : ∀ i, cc (ψ i) = 0) (hχ : ∀ i, cc (χ i) = 0)
    (hinv : ∀ i, subP χ (ψ i) = MvPowerSeries.X i) :
    Function.Injective (subP ψ) := by
  intro f g hfg
  have h := congrArg (subP χ) hfg
  have hid : (fun i => subP χ (ψ i)) = MvPowerSeries.X := funext hinv
  rwa [subP_comp hψ hχ, subP_comp hψ hχ, hid, subP_self, subP_self] at h

lemma subP_mem_Ah {ψ : Fin 2 → P2} (hψ : IsAlgCoord ψ) {f : P2} (hf : f ∈ Ah) :
    subP ψ f ∈ Ah := by
  rcases hψ with ⟨hψA, hψcc, hψdet⟩
  obtain ⟨χ, hχcc, hright, _⟩ := exists_formal_inv hψcc hψdet
  have hinj := subP_injective_of_inv hψcc hχcc hright
  obtain ⟨P, hPne, hPeval⟩ := (mem_Ah_iff_poly f).mp hf
  have hsubA : ∀ p : Poly2, algebraMap P2 K2 (subP ψ (p : P2)) ∈ algField := fun p => by
    rw [← mem_Ah_iff_algField, subP_coe hψcc]
    induction p using MvPolynomial.induction_on with
      | C z => rw [MvPolynomial.aeval_C]; exact Ah.algebraMap_mem z
      | add q r hq hr => rw [map_add]; exact Ah.add_mem hq hr
      | mul_X q j ih => rw [map_mul, MvPolynomial.aeval_X]; exact Ah.mul_mem ih (hψA j)
  let phi : Poly2 →+* algField :=
    { toFun := fun p => ⟨algebraMap P2 K2 (subP ψ (p : P2)), hsubA p⟩
      map_one' := Subtype.ext (by change algebraMap P2 K2 (subP ψ ((1 : Poly2) : P2)) = 1; rw [MvPolynomial.coe_one, subP_eq_algHom hψcc, map_one, map_one])
      map_mul' := fun a b => Subtype.ext (by change algebraMap P2 K2 (subP ψ ((a * b : Poly2) : P2)) = algebraMap P2 K2 (subP ψ a) * algebraMap P2 K2 (subP ψ b); rw [MvPolynomial.coe_mul, subP_mul hψcc, map_mul])
      map_zero' := Subtype.ext (by change algebraMap P2 K2 (subP ψ ((0 : Poly2) : P2)) = 0; rw [MvPolynomial.coe_zero, subP_eq_algHom hψcc, map_zero, map_zero])
      map_add' := fun a b => Subtype.ext (by change algebraMap P2 K2 (subP ψ ((a + b : Poly2) : P2)) = algebraMap P2 K2 (subP ψ a) + algebraMap P2 K2 (subP ψ b); rw [MvPolynomial.coe_add, subP_add hψcc, map_add]) }
  refine mem_Ah_of_poly_algField (P := P.map phi) ?_ ?_
  · obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
    intro h0
    have hc : algebraMap P2 K2 (subP ψ (P.coeff n : P2)) = 0 := by
      simpa [phi] using congrArg (fun Q : Polynomial algField => (Q.coeff n).1) h0
    have hsp : subP ψ (P.coeff n : P2) = subP ψ 0 := by
      have h1 : subP ψ (P.coeff n : P2) = 0 := IsFractionRing.injective P2 K2 (by simpa using hc)
      have h2 : subP ψ 0 = 0 := by rw [subP_eq_algHom hψcc, map_zero]
      rw [h1, h2]
    exact coe_poly_ne_zero hn (hinj hsp)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    let G : P2 →+* K2 := (algebraMap P2 K2).comp (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hψcc)).toRingHom
    have h0 := congrArg G hPeval
    rw [map_zero, Polynomial.hom_eval₂] at h0
    have hcomp : (algebraMap algField K2).comp phi = G.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_; change algebraMap P2 K2 (subP ψ (p : P2)) = algebraMap P2 K2 (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hψcc) (p : P2))
      rw [← subP_eq_algHom hψcc]
    have hGf : G f = algebraMap P2 K2 (subP ψ f) := by
      change algebraMap P2 K2 (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hψcc) f) = _; rw [← subP_eq_algHom hψcc]
    rwa [hcomp, ← hGf]

/-- 1-for-1 Steinitz exchange for algebraic dependence over a subfield `E` of a field `K`. -/
lemma isAlgebraic_exchange {K : Type*} [Field K] (E : Subfield K) {u v : K}
    (huv : IsAlgebraic (IntermediateField.adjoin E ({u} : Set K)) v)
    (hv : ¬IsAlgebraic E v) :
    IsAlgebraic (IntermediateField.adjoin E ({v} : Set K)) u := by
  -- Clear denominators in `E(u)`: `v` satisfies a nonzero polynomial over `Algebra.adjoin E {u}`!
  rw [isAlgebraic_iff_isIntegral] at huv
  have h1 : IsAlgebraic (Algebra.adjoin E ({u} : Set K)) v := by
    obtain ⟨P, hPne, hPev⟩ := huv.isAlgebraic
    -- Every element of `IntermediateField.adjoin E {u}` is a ratio of elements of `Algebra.adjoin E {u}`.
    let A := Algebra.adjoin E ({u} : Set K)
    have hrat : ∀ x : IntermediateField.adjoin E ({u} : Set K),
        ∃ a b : A, b ≠ 0 ∧ (b : K) * (x : K) = (a : K) := by
      let F : IntermediateField E K :=
        { carrier := { z | ∃ a b : A, b ≠ 0 ∧ (b : K) * z = (a : K) }
          mul_mem' := by
            rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
            exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
              push_cast; calc ((b₁ : K) * b₂) * (x * y) = ((b₁ : K) * x) * ((b₂ : K) * y) := by ring
                _ = a₁ * a₂ := by rw [h₁, h₂]⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
            exact ⟨b₂ * a₁ + b₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
              push_cast
              calc ((b₁ : K) * b₂) * (x + y) = b₂ * (b₁ * x) + b₁ * (b₂ * y) := by ring
                _ = b₂ * a₁ + b₁ * a₂ := by rw [h₁, h₂]⟩
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          inv_mem' := by
            rintro x ⟨a, b, hb, h⟩
            by_cases ha : a = 0
            · have hx : x = 0 := (mul_eq_zero.mp (by simpa [ha] using h)).resolve_left
                (fun e => hb (Subtype.ext e))
              exact ⟨0, 1, one_ne_zero, by simp [hx]⟩
            · have hx : x ≠ 0 := fun hx0 => ha (Subtype.ext (by simpa [hx0] using h.symm))
              exact ⟨b, a, ha, by rw [← h, mul_assoc, mul_inv_cancel₀ hx, mul_one]⟩
          algebraMap_mem' := fun e => ⟨algebraMap E A e, 1, one_ne_zero, by simp⟩ }
      have hle : IntermediateField.adjoin E ({u} : Set K) ≤ F :=
        IntermediateField.adjoin_le_iff.mpr fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]
          exact ⟨⟨u, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, by simp⟩
      exact fun x => hle x.2
    classical
    choose aFn bFn hbFn heqFn using fun n => hrat (P.coeff n)
    let B : A := ∏ n ∈ P.support, bFn n
    have hBne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hbFn n
    let cFn : ℕ → A := fun n =>
      if n ∈ P.support then aFn n * ∏ m ∈ P.support.erase n, bFn m else 0
    have hcFn : ∀ n, (cFn n : K) = (B : K) * (P.coeff n : K) := by
      intro n
      by_cases hn : n ∈ P.support
      · simp only [cFn, hn, ↓reduceIte, B]
        rw [← Finset.mul_prod_erase P.support bFn hn]
        push_cast
        calc (aFn n : K) * ∏ m ∈ P.support.erase n, (bFn m : K)
            = ((bFn n : K) * (P.coeff n : K)) * ∏ m ∈ P.support.erase n, (bFn m : K) := by
                rw [heqFn n]
          _ = ((bFn n : K) * ∏ m ∈ P.support.erase n, (bFn m : K)) * (P.coeff n : K) := by ring
      · simp [cFn, Polynomial.notMem_support_iff.mp hn]
    let Q : Polynomial A := ∑ n ∈ P.support, Polynomial.monomial n (cFn n)
    refine ⟨Q, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hPne
      intro hQ0
      have hc0 : (cFn n₀ : K) = 0 := by
        have := congrArg (fun S : Polynomial A => (S.coeff n₀ : K)) hQ0
        simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn₀] using this
      rw [hcFn n₀] at hc0
      rcases mul_eq_zero.mp hc0 with hB0 | hP0
      · exact hBne (Subtype.ext hB0)
      · exact Polynomial.mem_support_iff.mp hn₀ (Subtype.ext hP0)
    · simp only [Q, map_sum, Polynomial.aeval_monomial]
      calc ∑ n ∈ P.support, cFn n • v ^ n = ∑ n ∈ P.support, (cFn n : K) * v ^ n := rfl
        _ = (B : K) * Polynomial.aeval v P := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by rw [hcFn n, mul_assoc]; rfl
        _ = 0 := by rw [hPev, mul_zero]
  obtain ⟨Q, hQne, hQev⟩ := h1
  -- Lift each coeff of `Q` from `Algebra.adjoin E {u}` to `Polynomial E`.
  have hlift : ∀ n, ∃ p : Polynomial E, Polynomial.aeval u p = (Q.coeff n : K) := fun n => by
    have hm : (Q.coeff n : K) ∈ (Polynomial.aeval u : Polynomial E →ₐ[E] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (Q.coeff n).2
    exact hm
  classical
  choose pFn hpFn using hlift
  -- Swap variables: `R(U) = ∑_{n ∈ Q.support} (∑_m C(pFn n .coeff m * v^n) * U^m)`.
  let Ev := IntermediateField.adjoin E ({v} : Set K)
  have hv_mem : v ∈ Ev := IntermediateField.mem_adjoin_simple_self E v
  let vEv : Ev := ⟨v, hv_mem⟩
  let R : Polynomial Ev :=
    ∑ n ∈ Q.support, (pFn n).map (algebraMap E Ev) * Polynomial.C (vEv ^ n)
  refine ⟨R, ?_, ?_⟩
  · -- If `R = 0`, then for every `m`, `S_m(V) = ∑_{n ∈ Q.support} (pFn n .coeff m) V^n` kills `v`,
    -- hence `S_m = 0` (since `v` is transcendental over `E`), hence all `pFn n = 0`, contradicting `Q ≠ 0`!
    intro hR0
    obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hQne
    have hpn0 : pFn n₀ ≠ 0 := by
      intro h0
      have := hpFn n₀; rw [h0, map_zero] at this
      exact Polynomial.mem_support_iff.mp hn₀ (Subtype.ext this.symm)
    obtain ⟨m₀, hm₀⟩ := poly_exists_coeff_ne_zero hpn0
    let S : Polynomial E := ∑ n ∈ Q.support, Polynomial.monomial n ((pFn n).coeff m₀)
    have hSne : S ≠ 0 := by
      intro h0
      have := congrArg (fun T => T.coeff n₀) h0
      simp only [S, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at this
      rw [Finset.sum_eq_single n₀] at this
      · exact hm₀ (by simpa using this)
      · intro n _ hne; exact if_neg hne
      · exact fun h => absurd hn₀ h
    have hSev : Polynomial.aeval v S = 0 := by
      have hc := congrArg (fun T : Polynomial Ev => (T.coeff m₀ : K)) hR0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hR0' : ∑ n ∈ Q.support, algebraMap E K ((pFn n).coeff m₀) * v ^ n = 0 := by
        have hc' : (R.coeff m₀ : K) = 0 := by simpa using hc
        rw [← hc']
        simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map,
          AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]; rfl
      rw [← hR0']
      trans ∑ n ∈ Q.support, algebraMap E K (S.coeff n) * v ^ n
      · refine Finset.sum_subset (fun n hn => by
          by_contra hns; apply Polynomial.mem_support_iff.mp hn
          simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          exact Finset.sum_eq_zero fun k hk => if_neg (fun e : k = n => hns (e ▸ hk))) fun n _ hns => by
          rw [Polynomial.notMem_support_iff.mp hns, map_zero, zero_mul]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hSc : S.coeff n = (pFn n).coeff m₀ := by
          simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_eq_single n]; · simp
          · intro k _ hk; exact if_neg hk
          · exact fun h => absurd hn h
        rw [hSc]
    exact hv ⟨S, hSne, hSev⟩
  · simp only [R, map_sum, map_mul, Polynomial.aeval_C]
    have hsum : ∑ n ∈ Q.support,
        Polynomial.aeval u ((pFn n).map (algebraMap E Ev)) * (algebraMap Ev K (vEv ^ n)) =
        Polynomial.aeval v Q := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hev : Polynomial.aeval u ((pFn n).map (algebraMap E Ev)) = Polynomial.aeval u (pFn n) := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [hev, hpFn n]; rfl
    rw [hsum, hQev]

lemma x1_not_algebraic_Ex0 :
    let E0 : Subfield K2 := (algebraMap ℂ K2).fieldRange
    let x0 : K2 := algebraMap P2 K2 xP
    let Ex0 : Subfield K2 := (IntermediateField.adjoin E0 ({x0} : Set K2)).toSubfield
    ¬IsAlgebraic Ex0 (algebraMap P2 K2 yP) := by
  intro E0 x0 Ex0 ⟨P, hPne, hPev⟩
  let x1 : K2 := algebraMap P2 K2 yP
  let subX0 : Subring Poly2 :=
    { carrier := { p | ∀ d ∈ p.support, d 1 = 0 }
      mul_mem' := fun {a b} ha hb d hd => by
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hd)
        simp [ha d₁ hd₁, hb d₂ hd₂]
      one_mem' := fun d hd => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
        split_ifs at hd with h0; · subst h0; rfl
        · exact absurd rfl hd
      add_mem' := fun {a b} ha hb d hd => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · exact ha d h
        · exact hb d h
      zero_mem' := fun d hd => by simp at hd
      neg_mem' := fun {a} ha d hd => ha d (by simpa using hd) }
  have hrat0 : ∀ r : Ex0, ∃ p q : Poly2, p ∈ subX0 ∧ q ∈ subX0 ∧ q ≠ 0 ∧
      polyToK2 q * (r : K2) = polyToK2 p := by
    let F : IntermediateField E0 K2 :=
      { carrier := { z | ∃ p q : Poly2, p ∈ subX0 ∧ q ∈ subX0 ∧ q ≠ 0 ∧
            polyToK2 q * z = polyToK2 p }
        mul_mem' := by
          rintro a b ⟨p₁, q₁, hp₁, hq₁, hqn₁, h₁⟩ ⟨p₂, q₂, hp₂, hq₂, hqn₂, h₂⟩
          exact ⟨p₁ * p₂, q₁ * q₂, subX0.mul_mem hp₁ hp₂, subX0.mul_mem hq₁ hq₂,
            mul_ne_zero hqn₁ hqn₂, by
              simp only [map_mul]
              calc (polyToK2 q₁ * polyToK2 q₂) * (a * b) =
                  (polyToK2 q₁ * a) * (polyToK2 q₂ * b) := by ring
                _ = _ := by rw [h₁, h₂]⟩
        one_mem' := ⟨1, 1, subX0.one_mem, subX0.one_mem, one_ne_zero, by simp⟩
        add_mem' := by
          rintro a b ⟨p₁, q₁, hp₁, hq₁, hqn₁, h₁⟩ ⟨p₂, q₂, hp₂, hq₂, hqn₂, h₂⟩
          exact ⟨q₂ * p₁ + q₁ * p₂, q₁ * q₂,
            subX0.add_mem (subX0.mul_mem hq₂ hp₁) (subX0.mul_mem hq₁ hp₂),
            subX0.mul_mem hq₁ hq₂, mul_ne_zero hqn₁ hqn₂, by
              simp only [map_mul, map_add]
              calc (polyToK2 q₁ * polyToK2 q₂) * (a + b) =
                  polyToK2 q₂ * (polyToK2 q₁ * a) + polyToK2 q₁ * (polyToK2 q₂ * b) := by ring
                _ = _ := by rw [h₁, h₂]⟩
        zero_mem' := ⟨0, 1, subX0.zero_mem, subX0.one_mem, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro a ⟨p, q, hp, hq, hqn, h⟩
          by_cases hpn : p = 0
          · have ha : a = 0 := (mul_eq_zero.mp (by simpa [hpn] using h)).resolve_left
              (fun e => hqn (polyToK2_injective (by simpa using e)))
            exact ⟨0, 1, subX0.zero_mem, subX0.one_mem, one_ne_zero, by simp [ha]⟩
          · have ha : a ≠ 0 := fun ha0 => hpn (polyToK2_injective (by simpa [ha0] using h.symm))
            exact ⟨q, p, hq, hp, hpn, by rw [← h, mul_assoc, mul_inv_cancel₀ ha, mul_one]⟩
        algebraMap_mem' := fun e => by
          obtain ⟨z, hz⟩ := e.2
          refine ⟨MvPolynomial.C z, 1, fun d hd => ?_, subX0.one_mem, one_ne_zero, ?_⟩
          · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
            split_ifs at hd with h0; · simp [← h0]
            · exact absurd rfl hd
          · rw [map_one, one_mul]; change (e : K2) = polyToK2 (MvPolynomial.C z : Poly2); rw [← hz]; symm
            change algebraMap P2 K2 ((MvPolynomial.C z : Poly2) : P2) = _; rw [MvPolynomial.coe_C]; rfl }
    have hle : IntermediateField.adjoin E0 ({x0} : Set K2) ≤ F :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        refine ⟨MvPolynomial.X 0, 1, fun d hd => ?_, subX0.one_mem, one_ne_zero, by simp [x0, polyToK2]⟩
        rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
        split_ifs at hd with he; · simp [← he]
        · exact absurd rfl hd
    exact fun r => hle r.2
  classical
  choose pFn qFn hpFn hqFn hqnFn heqFn using fun n => hrat0 (P.coeff n)
  let Q : Poly2 := ∏ n ∈ P.support, qFn n
  have hQsub : Q ∈ subX0 := subX0.prod_mem fun n _ => hqFn n
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hqnFn n
  let rFn : ℕ → Poly2 := fun n =>
    if n ∈ P.support then pFn n * ∏ m ∈ P.support.erase n, qFn m else 0
  have hrSub : ∀ n, rFn n ∈ subX0 := fun n => by
    dsimp only [rFn]; split_ifs
    · exact subX0.mul_mem (hpFn n) (subX0.prod_mem fun m _ => hqFn m)
    · exact subX0.zero_mem
  have hrEq : ∀ n, polyToK2 (rFn n) = polyToK2 Q * (P.coeff n : K2) := by
    intro n
    by_cases hn : n ∈ P.support
    · dsimp only [rFn, Q]; split_ifs
      rw [← Finset.mul_prod_erase P.support qFn hn, map_mul, map_mul, map_prod]
      calc polyToK2 (pFn n) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m)
          = (polyToK2 (qFn n) * (P.coeff n : K2)) * ∏ m ∈ P.support.erase n, polyToK2 (qFn m) := by
              rw [heqFn n]
        _ = _ := by ring
    · simp [rFn, Polynomial.notMem_support_iff.mp hn]
  let S : Poly2 := ∑ n ∈ P.support, rFn n * MvPolynomial.X 1 ^ n
  have hS0 : polyToK2 S = 0 := by
    simp only [S, map_sum, map_mul, map_pow]
    have : ∑ n ∈ P.support, polyToK2 (rFn n) * (polyToK2 (MvPolynomial.X 1)) ^ n =
        polyToK2 Q * Polynomial.aeval x1 P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hx1e : polyToK2 (MvPolynomial.X 1) = x1 := by change algebraMap P2 K2 ((MvPolynomial.X 1 : Poly2) : P2) = _; rw [MvPolynomial.coe_X]
      have hpe : (algebraMap Ex0 K2) (P.coeff n) = (P.coeff n : K2) := rfl
      rw [hx1e, hpe, hrEq n, mul_assoc]
    rw [this, hPev, mul_zero]
  have hSe : S = 0 := polyToK2_injective (by simpa using hS0)
  obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hPne
  have hrn0 : rFn n₀ ≠ 0 := by
    intro h0
    have := hrEq n₀; rw [h0, map_zero] at this
    rcases mul_eq_zero.mp this.symm with hQ0 | hP0
    · exact hQne (polyToK2_injective (by simpa using hQ0))
    · exact Polynomial.mem_support_iff.mp hn₀ (Subtype.ext hP0)
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hrn0
  have hd₀1 : d₀ 1 = 0 := hrSub n₀ d₀ hd₀
  have hc := congrArg (MvPolynomial.coeff (idx (d₀ 0) n₀)) hSe
  simp only [S, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
  rw [Finset.sum_eq_single n₀] at hc
  · have hidx : idx (d₀ 0) n₀ = d₀ + Finsupp.single 1 n₀ := by
      ext t; fin_cases t <;> simp [idx, hd₀1]
    rw [hidx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one] at hc
    exact MvPolynomial.mem_support_iff.mp hd₀ hc
  · intro n _ hne
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · rw [mul_one, ← MvPolynomial.notMem_support_iff]; intro hmem
      have h1 := hrSub n _ hmem
      have hle1 : n ≤ n₀ := by simpa [idx] using hle 1
      have hsub1 : ((idx (d₀ 0) n₀ - Finsupp.single 1 n : Fin 2 →₀ ℕ)) 1 = n₀ - n := by simp [idx]
      omega
    · rfl
  · intro hnot; exact absurd hn₀ hnot


lemma inv_isAlgCoord {ψ χ : Fin 2 → P2} (hψ : IsAlgCoord ψ)
    (hχcc : ∀ i, cc (χ i) = 0)
    (hright : ∀ i, subP χ (ψ i) = MvPowerSeries.X i)
    (hleft : ∀ i, subP ψ (χ i) = MvPowerSeries.X i) :
    IsAlgCoord χ := by
  rcases hψ with ⟨hψA, hψcc, hψdet⟩
  have hinj_χ := subP_injective_of_inv hχcc hψcc hleft
  -- Embed `ℂ` as a subfield `E0` of `K2`, and let `x₀ = X 0`, `x₁ = X 1`, `u₀ = χ 0`, `u₁ = χ 1` in `K2`.
  let E0 : Subfield K2 := (algebraMap ℂ K2).fieldRange
  let x0 : K2 := algebraMap P2 K2 xP
  let x1 : K2 := algebraMap P2 K2 yP
  let u0 : K2 := algebraMap P2 K2 (χ 0)
  let u1 : K2 := algebraMap P2 K2 (χ 1)
  let Eu01 : Subfield K2 := (IntermediateField.adjoin E0 ({u0, u1} : Set K2)).toSubfield
  -- Each `x_i` is algebraic over `Eu01` via `P_i(χ₀, χ₁, X_i) = 0`!
  have hx_alg : ∀ i : Fin 2, IsAlgebraic Eu01 (algebraMap P2 K2 (MvPowerSeries.X i)) := by
    intro i
    obtain ⟨P, hPne, hPeval⟩ := (mem_Ah_iff_poly (ψ i)).mp (hψA i)
    have hmem : ∀ p : Poly2, algebraMap P2 K2 (subP χ (p : P2)) ∈ Eu01 := fun p => by
      rw [subP_coe hχcc]
      induction p using MvPolynomial.induction_on with
      | C z =>
        rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
        exact IntermediateField.algebraMap_mem _ (⟨algebraMap ℂ K2 z, z, rfl⟩ : E0)
      | add p q hp hq => rw [map_add, map_add]; exact Eu01.add_mem hp hq
      | mul_X p j ih =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul]
        refine Eu01.mul_mem ih (IntermediateField.subset_adjoin E0 ({u0, u1} : Set K2) ?_)
        fin_cases j <;> simp [u0, u1]
    let phi : Poly2 →+* Eu01 :=
      { toFun := fun p => ⟨algebraMap P2 K2 (subP χ (p : P2)), hmem p⟩
        map_one' := Subtype.ext (by change algebraMap P2 K2 (subP χ ((1 : Poly2) : P2)) = 1; rw [MvPolynomial.coe_one, subP_eq_algHom hχcc, map_one, map_one])
        map_mul' := fun a b => Subtype.ext (by change algebraMap P2 K2 (subP χ ((a * b : Poly2) : P2)) = algebraMap P2 K2 (subP χ a) * algebraMap P2 K2 (subP χ b); rw [MvPolynomial.coe_mul, subP_mul hχcc, map_mul])
        map_zero' := Subtype.ext (by change algebraMap P2 K2 (subP χ ((0 : Poly2) : P2)) = 0; rw [MvPolynomial.coe_zero, subP_eq_algHom hχcc, map_zero, map_zero])
        map_add' := fun a b => Subtype.ext (by change algebraMap P2 K2 (subP χ ((a + b : Poly2) : P2)) = algebraMap P2 K2 (subP χ a) + algebraMap P2 K2 (subP χ b); rw [MvPolynomial.coe_add, subP_add hχcc, map_add]) }
    refine ⟨P.map phi, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
      intro h0
      have hc : algebraMap P2 K2 (subP χ (P.coeff n : P2)) = 0 := by
        simpa [phi] using congrArg (fun Q : Polynomial Eu01 => (Q.coeff n).1) h0
      have hsp : subP χ (P.coeff n : P2) = subP χ 0 := by
        have h1 : subP χ (P.coeff n : P2) = 0 := IsFractionRing.injective P2 K2 (by simpa using hc)
        have h2 : subP χ 0 = 0 := by rw [subP_eq_algHom hχcc, map_zero]
        rw [h1, h2]
      exact coe_poly_ne_zero hn (hinj_χ hsp)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      let G : P2 →+* K2 := (algebraMap P2 K2).comp (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hχcc)).toRingHom
      have h0 := congrArg G hPeval
      rw [map_zero, Polynomial.hom_eval₂] at h0
      have hcomp : (algebraMap Eu01 K2).comp phi = G.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
        refine RingHom.ext fun p => ?_
        change algebraMap P2 K2 (subP χ (p : P2)) = algebraMap P2 K2 (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hχcc) (p : P2))
        rw [← subP_eq_algHom hχcc]
      have hGi : G (ψ i) = algebraMap P2 K2 (MvPowerSeries.X i) := by
        change algebraMap P2 K2 (MvPowerSeries.substAlgHom (hasSubst_of_cc_zero hχcc) (ψ i)) = _
        rw [← subP_eq_algHom hχcc, hright i]
      rwa [hcomp, ← hGi]
  -- `x0` is not algebraic over `E0`, and `x1` is not algebraic over `E0(x0)`!
  have hx0_tr : ¬IsAlgebraic E0 x0 := by
    rintro ⟨P, hPne, hPev⟩
    obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
    have hcoeff : ∀ k, ∃ z : ℂ, (P.coeff k : K2) = algebraMap ℂ K2 z := fun k => by
      obtain ⟨z, hz⟩ := (P.coeff k).2; exact ⟨z, hz.symm⟩
    choose zFn hzFn using hcoeff
    let q : Poly2 := ∑ k ∈ P.support, MvPolynomial.C (zFn k) * MvPolynomial.X 0 ^ k
    have hq0 : polyToK2 q = 0 := by
      simp only [q, map_sum, map_mul, map_pow]
      rw [← hPev, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hx0e : polyToK2 (MvPolynomial.X 0) = x0 := by change algebraMap P2 K2 ((MvPolynomial.X 0 : Poly2) : P2) = _; rw [MvPolynomial.coe_X]
      have hpe : (algebraMap E0 K2) (P.coeff k) = (P.coeff k : K2) := rfl
      rw [hx0e, hpe, hzFn k]; congr 1
      change algebraMap P2 K2 ((MvPolynomial.C (zFn k) : Poly2) : P2) = algebraMap ℂ K2 (zFn k)
      rw [MvPolynomial.coe_C]; rfl
    have hqe : q = 0 := polyToK2_injective (by simpa using hq0)
    have hc : MvPolynomial.coeff (idx n 0) q = 0 := by rw [hqe, MvPolynomial.coeff_zero]
    dsimp only [q] at hc; rw [MvPolynomial.coeff_sum] at hc
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single n] at hc
    · have hzn : zFn n = 0 := by simpa [idx] using hc
      exact hn (Subtype.ext (by rw [hzFn n, hzn, map_zero]; rfl))
    · intro k _ hk; rw [if_neg (by intro he; exact hk (by simpa [idx] using congrArg (fun d => d 0) he)), mul_zero]
    · intro hnot; exact absurd (Polynomial.mem_support_iff.mpr hn) hnot
  let Ex0 : Subfield K2 := (IntermediateField.adjoin E0 ({x0} : Set K2)).toSubfield
  have hx1_tr : ¬IsAlgebraic Ex0 x1 := x1_not_algebraic_Ex0
  -- Helper: algebraic closure transitivity over subfields of `K2`.
  have halg_mono : ∀ {F₁ F₂ : Subfield K2} {z : K2},
      (∀ w ∈ F₁, IsAlgebraic F₂ w) → IsAlgebraic F₁ z → IsAlgebraic F₂ z := by
    intro F₁ F₂ z hF hz
    let ac := (algebraicClosure F₂ K2).toSubfield
    have hle : F₁ ≤ ac := fun w hw => mem_algebraicClosure_iff.mpr (hF w hw)
    obtain ⟨P, hPne, hPev⟩ := hz
    let phi : F₁ →+* algebraicClosure F₂ K2 :=
      { toFun := fun w => ⟨w.1, hle w.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hzac : IsAlgebraic (algebraicClosure F₂ K2) z := by
      refine ⟨P.map phi, ?_, ?_⟩
      · obtain ⟨n, hn⟩ := poly_exists_coeff_ne_zero hPne
        intro h0; apply hn; apply Subtype.ext
        simpa [phi] using congrArg (fun Q : Polynomial (algebraicClosure F₂ K2) => (Q.coeff n).1) h0
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hPev
    have : Algebra.IsIntegral F₂ (algebraicClosure F₂ K2) :=
      Algebra.isIntegral_def.mpr fun x =>
        isIntegral_algebraMap_iff Subtype.val_injective |>.mp (mem_algebraicClosure_iff.mp x.2).isIntegral
    rw [isAlgebraic_iff_isIntegral]
    exact isIntegral_trans _ hzac.isIntegral
  have hadjoin_alg : ∀ (F₁ F₂ : Subfield K2) (w : K2),
      (∀ a ∈ F₁, IsAlgebraic F₂ a) → IsAlgebraic F₂ w →
      ∀ z ∈ (IntermediateField.adjoin F₁ ({w} : Set K2)).toSubfield, IsAlgebraic F₂ z := by
    intro F₁ F₂ w hle hw
    let ac := (algebraicClosure F₂ K2).toSubfield
    let G : IntermediateField F₁ K2 :=
      { ac with algebraMap_mem' := fun a => mem_algebraicClosure_iff.mpr (hle a.1 a.2) }
    have hGle : IntermediateField.adjoin F₁ ({w} : Set K2) ≤ G :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; exact mem_algebraicClosure_iff.mpr hw
    exact fun z hz => mem_algebraicClosure_iff.mp (hGle hz)
  let Ex01 : Subfield K2 := (IntermediateField.adjoin Ex0 ({x1} : Set K2)).toSubfield
  have hEx01_le : Ex01 ≤ ratFuncSubfield := by
    have hE0 : E0 ≤ ratFuncSubfield := by
      rintro _ ⟨z, rfl⟩
      have : algebraMap ℂ K2 z = polyToK2 (MvPolynomial.C z : Poly2) := by
        change algebraMap ℂ K2 z = algebraMap P2 K2 ((MvPolynomial.C z : Poly2) : P2)
        simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
      rw [this]; exact polyToK2_mem_ratFunc _
    have hEx0 : Ex0 ≤ ratFuncSubfield := by
      let G : IntermediateField E0 K2 :=
        { ratFuncSubfield with algebraMap_mem' := fun a => hE0 a.2 }
      have hle : IntermediateField.adjoin E0 ({x0} : Set K2) ≤ G :=
        IntermediateField.adjoin_le_iff.mpr fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]; have hx0e : x0 = polyToK2 (MvPolynomial.X 0) := by change _ = algebraMap P2 K2 ((MvPolynomial.X 0 : Poly2) : P2); rw [MvPolynomial.coe_X]
          rw [hx0e]; exact polyToK2_mem_ratFunc (MvPolynomial.X 0)
      exact fun z hz => hle hz
    let G1 : IntermediateField Ex0 K2 :=
      { ratFuncSubfield with algebraMap_mem' := fun a => hEx0 a.2 }
    have hle1 : IntermediateField.adjoin Ex0 ({x1} : Set K2) ≤ G1 :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; have hx1e : x1 = polyToK2 (MvPolynomial.X 1) := by change _ = algebraMap P2 K2 ((MvPolynomial.X 1 : Poly2) : P2); rw [MvPolynomial.coe_X]
        rw [hx1e]; exact polyToK2_mem_ratFunc (MvPolynomial.X 1)
    exact fun z hz => hle1 hz
  let Eu1 : Subfield K2 := (IntermediateField.adjoin E0 ({u1} : Set K2)).toSubfield
  have hEu01_le : ∀ z ∈ Eu01, z ∈ (IntermediateField.adjoin Eu1 ({u0} : Set K2)).toSubfield := by
    let H := (IntermediateField.adjoin Eu1 ({u0} : Set K2)).toSubfield
    have hE0H : E0 ≤ H := fun a ha =>
      IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : E0)⟩ : Eu1)
    let G : IntermediateField E0 K2 := { H with algebraMap_mem' := fun a => hE0H a.2 }
    have hle : IntermediateField.adjoin E0 ({u0, u1} : Set K2) ≤ G :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rcases hz with rfl | rfl
        · exact IntermediateField.mem_adjoin_simple_self Eu1 u0
        · exact IntermediateField.algebraMap_mem _
            (⟨u1, IntermediateField.mem_adjoin_simple_self E0 u1⟩ : Eu1)
    exact fun z hz => hle hz
  have hx0_Eu1_u0 : IsAlgebraic (IntermediateField.adjoin Eu1 ({u0} : Set K2)) x0 :=
    halg_mono (fun z hz => isAlgebraic_algebraMap
      (⟨z, hEu01_le z hz⟩ : IntermediateField.adjoin Eu1 ({u0} : Set K2))) (hx_alg 0)
  have hx1_Eu1_u0 : IsAlgebraic (IntermediateField.adjoin Eu1 ({u0} : Set K2)) x1 :=
    halg_mono (fun z hz => isAlgebraic_algebraMap
      (⟨z, hEu01_le z hz⟩ : IntermediateField.adjoin Eu1 ({u0} : Set K2))) (hx_alg 1)
  have hu_alg : IsAlgebraic Ex01 u0 ∧ IsAlgebraic Ex01 u1 := by
    by_cases hx0_u1 : IsAlgebraic Eu1 x0
    · -- `u1` is algebraic over `Ex0`, and `x1` is algebraic over `Ex0(u0)` so `u0` is alg over `Ex01`!
      have hu1_Ex0 : IsAlgebraic Ex0 u1 := isAlgebraic_exchange E0 hx0_u1 hx0_tr
      have hu1_Ex01 : IsAlgebraic Ex01 u1 :=
        halg_mono (fun z hz => isAlgebraic_algebraMap
          (⟨z, IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : Ex0)⟩ : Ex01)) hu1_Ex0
      let Ex0_u0 := (IntermediateField.adjoin Ex0 ({u0} : Set K2)).toSubfield
      have hEu1_le : ∀ z ∈ Eu1, IsAlgebraic Ex0_u0 z :=
        hadjoin_alg E0 Ex0_u0 u1
          (fun a ha => isAlgebraic_algebraMap (⟨a, IntermediateField.algebraMap_mem _
            (⟨a, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : E0)⟩ : Ex0)⟩ : Ex0_u0))
          (halg_mono (fun z hz => isAlgebraic_algebraMap
            (⟨z, IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : Ex0)⟩ : Ex0_u0)) hu1_Ex0)
      have hx1_Ex0_u0 : IsAlgebraic (IntermediateField.adjoin Ex0 ({u0} : Set K2)) x1 :=
        halg_mono (hadjoin_alg Eu1 Ex0_u0 u0 hEu1_le
          (isAlgebraic_algebraMap (⟨u0, IntermediateField.mem_adjoin_simple_self Ex0 u0⟩ : Ex0_u0)))
          hx1_Eu1_u0
      exact ⟨isAlgebraic_exchange Ex0 hx1_Ex0_u0 hx1_tr, hu1_Ex01⟩
    · -- `u0` is algebraic over `Eu1(x0) = Ex0(u1)`, then `x1` is algebraic over `Ex0(u1)`, so `u1`
      -- is algebraic over `Ex01`, and hence `u0` is algebraic over `Ex01`!
      have hu0_Eu1x0 : IsAlgebraic (IntermediateField.adjoin Eu1 ({x0} : Set K2)) u0 :=
        isAlgebraic_exchange Eu1 hx0_Eu1_u0 hx0_u1
      let Ex0_u1 := (IntermediateField.adjoin Ex0 ({u1} : Set K2)).toSubfield
      have hEu1_sub : Eu1 ≤ Ex0_u1 := by
        let G : IntermediateField E0 K2 :=
          { Ex0_u1 with algebraMap_mem' := fun a =>
              IntermediateField.algebraMap_mem _ (⟨a.1, IntermediateField.algebraMap_mem _ a⟩ : Ex0) }
        have hle : IntermediateField.adjoin E0 ({u1} : Set K2) ≤ G :=
          IntermediateField.adjoin_le_iff.mpr fun z hz => by
            rw [Set.mem_singleton_iff.mp hz]; exact IntermediateField.mem_adjoin_simple_self Ex0 u1
        exact fun z hz => hle hz
      have hEu1x0_sub : (IntermediateField.adjoin Eu1 ({x0} : Set K2)).toSubfield ≤ Ex0_u1 := by
        let G : IntermediateField Eu1 K2 :=
          { Ex0_u1 with algebraMap_mem' := fun a => hEu1_sub a.2 }
        have hle : IntermediateField.adjoin Eu1 ({x0} : Set K2) ≤ G :=
          IntermediateField.adjoin_le_iff.mpr fun z hz => by
            rw [Set.mem_singleton_iff.mp hz]
            exact IntermediateField.algebraMap_mem _ (⟨x0, IntermediateField.mem_adjoin_simple_self E0 x0⟩ : Ex0)
        exact fun z hz => hle hz
      have hu0_Ex0u1 : IsAlgebraic Ex0_u1 u0 :=
        halg_mono (fun z hz => isAlgebraic_algebraMap (⟨z, hEu1x0_sub hz⟩ : Ex0_u1)) hu0_Eu1x0
      have hx1_Ex0u1 : IsAlgebraic (IntermediateField.adjoin Ex0 ({u1} : Set K2)) x1 :=
        halg_mono (hadjoin_alg Eu1 Ex0_u1 u0
          (fun a ha => isAlgebraic_algebraMap (⟨a, hEu1_sub ha⟩ : Ex0_u1)) hu0_Ex0u1) hx1_Eu1_u0
      have hu1_Ex01 : IsAlgebraic Ex01 u1 := isAlgebraic_exchange Ex0 hx1_Ex0u1 hx1_tr
      have hu0_Ex01 : IsAlgebraic Ex01 u0 :=
        halg_mono (hadjoin_alg Ex0 Ex01 u1
          (fun a ha => isAlgebraic_algebraMap
            (⟨a, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : Ex0)⟩ : Ex01)) hu1_Ex01) hu0_Ex0u1
      exact ⟨hu0_Ex01, hu1_Ex01⟩
  refine ⟨fun i => ?_, hχcc, ?_⟩
  · rw [mem_Ah_iff_algField, mem_algField_iff]
    fin_cases i
    · exact halg_mono (fun z hz => isAlgebraic_algebraMap (⟨z, hEx01_le hz⟩ : ratFuncSubfield)) hu_alg.1
    · exact halg_mono (fun z hz => isAlgebraic_algebraMap (⟨z, hEx01_le hz⟩ : ratFuncSubfield)) hu_alg.2
  · have h0 := cf_linear_subP hχcc (ψ 0)
    have h1 := cf_linear_subP hχcc (ψ 1)
    rw [hright 0] at h0; rw [hright 1] at h1
    simp only [cf_xP, cf_yP, and_self, ↓reduceIte, one_ne_zero, zero_ne_one] at h0 h1
    intro h0det
    have : (1 : ℂ) = 0 := calc
      (1 : ℂ) = 1 * 1 - 0 * 0 := by ring
      _ = (cf 1 0 (ψ 0) * cf 1 0 (χ 0) + cf 0 1 (ψ 0) * cf 1 0 (χ 1)) *
            (cf 1 0 (ψ 1) * cf 0 1 (χ 0) + cf 0 1 (ψ 1) * cf 0 1 (χ 1)) -
          (cf 1 0 (ψ 0) * cf 0 1 (χ 0) + cf 0 1 (ψ 0) * cf 0 1 (χ 1)) *
            (cf 1 0 (ψ 1) * cf 1 0 (χ 0) + cf 0 1 (ψ 1) * cf 1 0 (χ 1)) := by
            rw [← h0.1, ← h1.2, ← h0.2, ← h1.1]
      _ = jacDet ψ * jacDet χ := by simp only [jacDet]; ring
      _ = 0 := by simp [h0det]
    exact one_ne_zero this

/-- Every `IsAlgCoord ψ` induces an automorphism `Ah ≃ₐ[ℂ] Ah`. -/
noncomputable def algEquivOfCoord {ψ : Fin 2 → P2} (hψ : IsAlgCoord ψ) : Ah ≃ₐ[ℂ] Ah := by
  classical
  have hex := exists_formal_inv hψ.2.1 hψ.2.2
  let χ := hex.choose
  have hχcc := hex.choose_spec.1
  have hright := hex.choose_spec.2.1
  have hleft := hex.choose_spec.2.2
  have hχ : IsAlgCoord χ := inv_isAlgCoord hψ hχcc hright hleft
  exact
    { toFun := fun f => ⟨subP ψ f.1, subP_mem_Ah hψ f.2⟩
      invFun := fun f => ⟨subP χ f.1, subP_mem_Ah hχ f.2⟩
      left_inv := fun f => Subtype.ext (by
        change subP χ (subP ψ f.1) = f.1
        rw [subP_comp hψ.2.1 hχcc, show (fun i => subP χ (ψ i)) = MvPowerSeries.X from funext hright,
          subP_self])
      right_inv := fun f => Subtype.ext (by
        change subP ψ (subP χ f.1) = f.1
        rw [subP_comp hχcc hψ.2.1, show (fun i => subP ψ (χ i)) = MvPowerSeries.X from funext hleft,
          subP_self])
      map_mul' := fun a b => Subtype.ext (subP_mul hψ.2.1 a.1 b.1)
      map_add' := fun a b => Subtype.ext (subP_add hψ.2.1 a.1 b.1)
      commutes' := fun z => Subtype.ext (by
        change subP ψ (algebraMap ℂ P2 z) = algebraMap ℂ P2 z
        rw [subP_eq_algHom hψ.2.1, AlgHom.commutes]) }

@[simp]
lemma algEquivOfCoord_apply {ψ : Fin 2 → P2} (hψ : IsAlgCoord ψ) (f : Ah) :
    (algEquivOfCoord hψ f).1 = subP ψ f.1 := rfl

lemma rightEquiv_refl (f : Ah) : RightEquiv f f := ⟨AlgEquiv.refl, rfl⟩

lemma rightEquiv_symm {f g : Ah} : RightEquiv f g → RightEquiv g f := by
  rintro ⟨φ, rfl⟩; exact ⟨φ.symm, φ.symm_apply_apply f⟩

lemma rightEquiv_trans {f g h : Ah} : RightEquiv f g → RightEquiv g h → RightEquiv f h := by
  rintro ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩; exact ⟨φ₁.trans φ₂, rfl⟩

lemma rightEquiv_of_coord {ψ : Fin 2 → P2} (hψ : IsAlgCoord ψ) {f g : Ah}
    (heq : subP ψ f.1 = g.1) : RightEquiv f g :=
  ⟨algEquivOfCoord hψ, Subtype.ext heq⟩

lemma rightEquiv_of_coord_symm {ψ : Fin 2 → P2} (hψ : IsAlgCoord ψ) {f g : Ah}
    (heq : subP ψ g.1 = f.1) : RightEquiv f g :=
  rightEquiv_symm (rightEquiv_of_coord hψ heq)

/-- Conversely, every `φ : Ah ≃ₐ[ℂ] Ah` is given by substitution along an `IsAlgCoord ψ`! -/
lemma algEquiv_map_max (φ : Ah ≃ₐ[ℂ] Ah) (f : Ah) :
    φ f ∈ henselMaximalIdeal ↔ f ∈ henselMaximalIdeal := by
  rw [mem_henselMaximalIdeal_iff, mem_henselMaximalIdeal_iff, ← not_iff_not,
    ← ne_eq, ← ne_eq, ← isUnit_Ah_iff, ← isUnit_Ah_iff]
  exact ⟨fun ⟨u, hu⟩ => ⟨Units.map φ.symm.toRingHom.toMonoidHom u, by
      simpa using congrArg φ.symm hu⟩,
    fun h => h.map φ.toRingHom.toMonoidHom⟩

lemma algEquiv_map_max_pow (φ : Ah ≃ₐ[ℂ] Ah) (k : ℕ) (f : Ah) :
    f ∈ henselMaximalIdeal ^ k → φ f ∈ henselMaximalIdeal ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    intro hf; rw [pow_succ'] at hf ⊢
    refine Submodule.smul_induction_on hf (fun r hr s hs => ?_)
      (fun u v hu hv => by rw [map_add]; exact Ideal.add_mem _ hu hv)
    change φ (r * s) ∈ _
    rw [map_mul]
    exact Ideal.mul_mem_mul ((algEquiv_map_max φ r).mpr hr) (ih s hs)

lemma coord_of_algEquiv (φ : Ah ≃ₐ[ℂ] Ah) :
    ∃ ψ : Fin 2 → P2, IsAlgCoord ψ ∧ ∀ f : Ah, (φ f).1 = subP ψ f.1 := by
  let xA : Fin 2 → Ah := fun i => ⟨MvPowerSeries.X i, by fin_cases i; exact xP_mem_Ah; exact yP_mem_Ah⟩
  let ψ : Fin 2 → P2 := fun i => (φ (xA i)).1
  let χ : Fin 2 → P2 := fun i => (φ.symm (xA i)).1
  have hψcc : ∀ i, cc (ψ i) = 0 := fun i => by
    rw [← mem_henselMaximalIdeal_iff, algEquiv_map_max, mem_henselMaximalIdeal_iff]
    fin_cases i <;> simp [xA]
  have hχcc : ∀ i, cc (χ i) = 0 := fun i => by
    rw [← mem_henselMaximalIdeal_iff, algEquiv_map_max, mem_henselMaximalIdeal_iff]
    fin_cases i <;> simp [xA]
  have hsub_eq : ∀ (Φ : Ah ≃ₐ[ℂ] Ah) (ω : Fin 2 → P2),
      (∀ i, ω i = (Φ (xA i)).1) → (∀ i, cc (ω i) = 0) →
      ∀ f : Ah, (Φ f).1 = subP ω f.1 := by
    intro Φ ω hω hωcc f
    refine P2_ext fun a b => ?_
    let N := a + b + 1
    let p := jetPoly N f.1
    let pA : Ah := polyToHenselization p
    have hrem : f - pA ∈ henselMaximalIdeal ^ N :=
      (mem_henselMaximalIdeal_pow_iff N _).mpr fun c d hcd => cf_sub_jetPoly f.1 hcd
    have hΦrem : cf a b (Φ (f - pA)).1 = 0 :=
      (mem_henselMaximalIdeal_pow_iff N _).mp (algEquiv_map_max_pow Φ N _ hrem) a b (by omega)
    have hΦp : (Φ pA).1 = subP ω (p : P2) := by
      rw [subP_coe hωcc]
      have : pA = MvPolynomial.aeval xA p := by
        ext1
        change (p : P2) = (MvPolynomial.aeval xA p).1
        induction p using MvPolynomial.induction_on with
        | C z => simp [MvPolynomial.C_eq_smul_one]
        | add q r hq hr => simp [map_add, hq, hr]
        | mul_X q i ih => simp [map_mul, ih, xA]
      rw [this, show Φ (MvPolynomial.aeval xA p) = MvPolynomial.aeval (fun i => Φ (xA i)) p by
        induction p using MvPolynomial.induction_on with
        | C z => simp
        | add q r hq hr => simp [map_add, hq, hr]
        | mul_X q i ih => simp [map_mul, ih]]
      change (MvPolynomial.aeval (fun i => Φ (xA i)) p).1 = MvPolynomial.aeval ω p
      induction p using MvPolynomial.induction_on with
      | C z => simp
      | add q r hq hr => simp [map_add, hq, hr]
      | mul_X q i ih => simp [map_mul, ih, hω i]
    rw [map_sub, Subalgebra.coe_sub, cf_sub, sub_eq_zero] at hΦrem
    rw [hΦrem, hΦp, ← cf_subP_eq_jetPoly hωcc f.1 (show a + b < N by omega)]
  have hφ := hsub_eq φ ψ (fun _ => rfl) hψcc
  have hφs := hsub_eq φ.symm χ (fun _ => rfl) hχcc
  have hinv : ∀ i, subP χ (ψ i) = MvPowerSeries.X i := fun i => by
    change subP χ (φ (xA i)).1 = (xA i).1
    rw [← hφs (φ (xA i)), φ.symm_apply_apply]
  have hdet : jacDet ψ ≠ 0 := by
    have h0 := cf_linear_subP hχcc (ψ 0)
    have h1 := cf_linear_subP hχcc (ψ 1)
    rw [hinv 0] at h0; rw [hinv 1] at h1
    simp only [cf_xP, cf_yP, and_self, ↓reduceIte, one_ne_zero, zero_ne_one] at h0 h1
    intro h0det
    have : (1 : ℂ) = 0 := calc
      (1 : ℂ) = 1 * 1 - 0 * 0 := by ring
      _ = (cf 1 0 (ψ 0) * cf 1 0 (χ 0) + cf 0 1 (ψ 0) * cf 1 0 (χ 1)) *
            (cf 1 0 (ψ 1) * cf 0 1 (χ 0) + cf 0 1 (ψ 1) * cf 0 1 (χ 1)) -
          (cf 1 0 (ψ 0) * cf 0 1 (χ 0) + cf 0 1 (ψ 0) * cf 0 1 (χ 1)) *
            (cf 1 0 (ψ 1) * cf 1 0 (χ 0) + cf 0 1 (ψ 1) * cf 1 0 (χ 1)) := by
            rw [← h0.1, ← h1.2, ← h0.2, ← h1.1]
      _ = jacDet ψ * jacDet χ := by simp only [jacDet]; ring
      _ = 0 := by simp [h0det]
    exact one_ne_zero this
  exact ⟨ψ, ⟨fun i => (φ (xA i)).2, hψcc, hdet⟩, hφ⟩

/-! #### Chain rule on `ℂ[[x, y]]`, Milnor invariance, and `RightEquiv`-invariance of simplicity -/

lemma pd_subP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (j : Fin 2) (f : P2) :
    pd j (subP ψ f) = subP ψ (pd 0 f) * pd j (ψ 0) + subP ψ (pd 1 f) * pd j (ψ 1) := by
  have hpoly : ∀ p : Poly2,
      pd j (subP ψ (p : P2)) =
        subP ψ (pd 0 (p : P2)) * pd j (ψ 0) + subP ψ (pd 1 (p : P2)) * pd j (ψ 1) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z =>
      have hc : ((MvPolynomial.C z : Poly2) : P2) = cP z := MvPolynomial.coe_C z
      rw [hc, subP_cP hψ]
      have hC0 : ∀ k : Fin 2, pd k (cP z) = 0 := fun k => Derivation.map_algebraMap (MvPowerSeries.pderiv ℂ k) z
      rw [hC0, hC0, hC0, subP_eq_algHom hψ, map_zero, zero_mul, zero_mul, add_zero]
    | add q r hq hr =>
      simp only [MvPolynomial.coe_add, subP_add hψ, pd, map_add] at hq hr ⊢
      rw [hq, hr]; ring
    | mul_X q i ih =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subP_mul hψ, subP_X hψ]
      have hleib : ∀ (k : Fin 2) (a b : P2), pd k (a * b) = a * pd k b + b * pd k a := fun k a b => by
        simp [pd, smul_eq_mul, (MvPowerSeries.pderiv ℂ k).leibniz a b]
      rw [hleib, hleib, hleib, ih]
      simp only [subP_add hψ, subP_mul hψ, subP_X hψ]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [show subP ψ (pd 0 (MvPowerSeries.X 0)) = 1 by rw [pd, MvPowerSeries.pderiv_X_self, subP_eq_algHom hψ, map_one],
          show subP ψ (pd 1 (MvPowerSeries.X 0)) = 0 by rw [pd, MvPowerSeries.pderiv_X_of_ne Fin.zero_ne_one, subP_eq_algHom hψ, map_zero]]; ring
      · rw [show subP ψ (pd 0 (MvPowerSeries.X 1)) = 0 by rw [pd, MvPowerSeries.pderiv_X_of_ne (Ne.symm Fin.zero_ne_one), subP_eq_algHom hψ, map_zero],
          show subP ψ (pd 1 (MvPowerSeries.X 1)) = 1 by rw [pd, MvPowerSeries.pderiv_X_self, subP_eq_algHom hψ, map_one]]; ring
  refine P2_ext fun a b => ?_
  let N := a + b + 2
  have hord1 : ∀ i c d, c + d < 1 → cf c d (ψ i) = 0 := fun i c d h => by
    have : c = 0 ∧ d = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hψ i
  have hpd_eq : ∀ g : P2, (∀ c d, c + d < N → cf c d g = 0) →
      cf a b (pd j g) = 0 := by
    intro g hg; fin_cases j
    · change cf a b (pd 0 g) = 0; rw [cf_pd_zero, hg (a + 1) b (by omega), mul_zero]
    · change cf a b (pd 1 g) = 0; rw [cf_pd_one, hg a (b + 1) (by omega), mul_zero]
  let p := jetPoly N f
  have hlhs : cf a b (pd j (subP ψ f)) = cf a b (pd j (subP ψ (p : P2))) := by
    rw [← sub_eq_zero, ← cf_sub, ← map_sub, ← subP_sub hψ]
    exact hpd_eq _ fun c d hcd =>
      cf_subP_eq_zero_of_ord le_rfl hord1 (fun _ _ h => cf_sub_jetPoly f h) (by omega)
  have hrhs : ∀ i : Fin 2,
      cf a b (subP ψ (pd i f) * pd j (ψ i)) = cf a b (subP ψ (pd i (p : P2)) * pd j (ψ i)) := by
    intro i
    rw [← sub_eq_zero, ← cf_sub, ← sub_mul, ← subP_sub hψ, ← map_sub]
    refine cf_mul_eq_zero_of_ord (m := a + b + 1) (n := 0) ?_ (fun _ _ h => by omega) (by omega)
    intro c d hcd
    refine cf_subP_eq_zero_of_ord (k := a + b + 1) le_rfl hord1 (fun u v huv => ?_) (by omega)
    fin_cases i
    · change cf u v (pd 0 _) = 0; rw [cf_pd_zero, cf_sub_jetPoly f (by omega), mul_zero]
    · change cf u v (pd 1 _) = 0; rw [cf_pd_one, cf_sub_jetPoly f (by omega), mul_zero]
  rw [hlhs, hpoly p, cf_add, cf_add, hrhs 0, hrhs 1]

lemma subP_algEquiv_of_coord {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) (hdet : jacDet ψ ≠ 0) :
    ∃ Φ : P2 ≃ₐ[ℂ] P2, ∀ g, Φ g = subP ψ g := by
  obtain ⟨χ, hχ, hright, hleft⟩ := exists_formal_inv hψ hdet
  exact ⟨{ toFun := subP ψ
           invFun := subP χ
           left_inv := fun g => by
             rw [subP_comp hψ hχ, show (fun i => subP χ (ψ i)) = MvPowerSeries.X from funext hright,
               subP_self]
           right_inv := fun g => by
             rw [subP_comp hχ hψ, show (fun i => subP ψ (χ i)) = MvPowerSeries.X from funext hleft,
               subP_self]
           map_mul' := subP_mul hψ
           map_add' := subP_add hψ
           commutes' := fun z => by rw [subP_eq_algHom hψ, AlgHom.commutes] }, fun _ => rfl⟩

lemma jacobian_quotient_equiv {f g : Ah} (h : RightEquiv f g) :
    Nonempty ((P2 ⧸ jacobianIdeal f) ≃ₗ[ℂ] (P2 ⧸ jacobianIdeal g)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ, hsub⟩ := coord_of_algEquiv φ
  have hfg : subP ψ f.1 = g.1 := by rw [← hsub f, hφ]
  obtain ⟨Φ, hΦ⟩ := subP_algEquiv_of_coord hψ.2.1 hψ.2.2
  have hJ : Ideal.map Φ.toRingHom (jacobianIdeal f) = jacobianIdeal g := by
    let j00 := pd 0 (ψ 0); let j01 := pd 1 (ψ 0)
    let j10 := pd 0 (ψ 1); let j11 := pd 1 (ψ 1)
    have hch0 : pd 0 g.1 = Φ (pd 0 f.1) * j00 + Φ (pd 1 f.1) * j10 := by
      rw [← hfg, hΦ, hΦ]; exact pd_subP hψ.2.1 0 f.1
    have hch1 : pd 1 g.1 = Φ (pd 0 f.1) * j01 + Φ (pd 1 f.1) * j11 := by
      rw [← hfg, hΦ, hΦ]; exact pd_subP hψ.2.1 1 f.1
    let detP : P2 := j00 * j11 - j01 * j10
    have hcc_det : cc detP = jacDet ψ := by
      simp only [detP, j00, j01, j10, j11, map_sub, map_mul, ← cf_zero_zero,
        cf_pd_zero, cf_pd_one, Nat.cast_zero, zero_add, one_mul, jacDet]
    obtain ⟨u, hu⟩ := (isUnit_iff_cc_ne_zero detP).mpr (by rw [hcc_det]; exact hψ.2.2)
    have hinvP : detP * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, jacobianIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · change Φ (pd 0 f.1) ∈ jacobianIdeal g
        have heq : Φ (pd 0 f.1) = (j11 * ↑u⁻¹) * pd 0 g.1 + (-j10 * ↑u⁻¹) * pd 1 g.1 := by
          calc Φ (pd 0 f.1) = Φ (pd 0 f.1) * (detP * ↑u⁻¹) := by rw [hinvP, mul_one]
            _ = (j11 * ↑u⁻¹) * (Φ (pd 0 f.1) * j00 + Φ (pd 1 f.1) * j10) +
                (-j10 * ↑u⁻¹) * (Φ (pd 0 f.1) * j01 + Φ (pd 1 f.1) * j11) := by
                simp only [detP]; ring
            _ = _ := by rw [← hch0, ← hch1]
        rw [heq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · change Φ (pd 1 f.1) ∈ jacobianIdeal g
        have heq : Φ (pd 1 f.1) = (-j01 * ↑u⁻¹) * pd 0 g.1 + (j00 * ↑u⁻¹) * pd 1 g.1 := by
          calc Φ (pd 1 f.1) = Φ (pd 1 f.1) * (detP * ↑u⁻¹) := by rw [hinvP, mul_one]
            _ = (-j01 * ↑u⁻¹) * (Φ (pd 0 f.1) * j00 + Φ (pd 1 f.1) * j10) +
                (j00 * ↑u⁻¹) * (Φ (pd 0 f.1) * j01 + Φ (pd 1 f.1) * j11) := by
                simp only [detP]; ring
            _ = _ := by rw [← hch0, ← hch1]
        rw [heq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [jacobianIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · change pd 0 g.1 ∈ _; rw [hch0]
        exact Ideal.add_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
      · change pd 1 g.1 ∈ _; rw [hch1]
        exact Ideal.add_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
  let re : (P2 ⧸ jacobianIdeal f) ≃+* (P2 ⧸ jacobianIdeal g) :=
    Ideal.quotientEquiv (jacobianIdeal f) (jacobianIdeal g) Φ.toRingEquiv hJ.symm
  exact ⟨{ toFun := re
           invFun := re.symm
           left_inv := re.left_inv
           right_inv := re.right_inv
           map_add' := re.map_add'
           map_smul' := fun z x => by
             induction x using Quotient.inductionOn with
             | h p =>
               change Ideal.Quotient.mk _ (Φ (z • p)) = z • Ideal.Quotient.mk _ (Φ p)
               rw [map_smul]; rfl }⟩

lemma rightEquiv_mem_max_pow {f g : Ah} (h : RightEquiv f g) (k : ℕ) :
    f ∈ henselMaximalIdeal ^ k ↔ g ∈ henselMaximalIdeal ^ k := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨algEquiv_map_max_pow φ k f, fun hg => by
    simpa using algEquiv_map_max_pow φ.symm k (φ f) hg⟩

lemma isIsolated_of_rightEquiv {f g : Ah} (h : RightEquiv f g) :
    IsIsolatedSingularity f → IsIsolatedSingularity g := by
  rintro ⟨hm, hfin⟩
  obtain ⟨e⟩ := jacobian_quotient_equiv h
  exact ⟨(rightEquiv_mem_max_pow h 2).mp hm, Module.Finite.equiv e⟩

lemma finrank_jacobian_eq_of_rightEquiv {f g : Ah} (h : RightEquiv f g) :
    Module.finrank ℂ (P2 ⧸ jacobianIdeal f) = Module.finrank ℂ (P2 ⧸ jacobianIdeal g) := by
  obtain ⟨e⟩ := jacobian_quotient_equiv h
  exact LinearEquiv.finrank_eq e

lemma isSimple_of_rightEquiv {f g : Ah} (h : RightEquiv f g) :
    IsSimpleSingularity f → IsSimpleSingularity g := by
  rintro ⟨hiso, S, hS⟩
  obtain ⟨φ, rfl⟩ := h
  refine ⟨isIsolated_of_rightEquiv ⟨φ, rfl⟩ hiso, S, fun k gFn hgFn => ?_⟩
  obtain ⟨ε, hε, hdef⟩ := hS k (fun i => φ.symm (gFn i))
    (fun i => algEquiv_map_max_pow φ.symm 2 _ (hgFn i))
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨s, hsS, hre⟩ := hdef t ht
  refine ⟨s, hsS, rightEquiv_trans ⟨φ.symm, ?_⟩ hre⟩
  simp [map_add, map_sum, map_smul]


/-! ### Section 3: Algebraic normal forms (`A_n`, `D_n`, `E_6`, `E_7`, `E_8`) and master dichotomy -/

lemma pd_add (i : Fin 2) (f g : P2) : pd i (f + g) = pd i f + pd i g :=
  map_add (MvPowerSeries.pderiv ℂ i) f g

lemma pd_sub (i : Fin 2) (f g : P2) : pd i (f - g) = pd i f - pd i g :=
  map_sub (MvPowerSeries.pderiv ℂ i) f g

lemma pd_mul (i : Fin 2) (f g : P2) : pd i (f * g) = f * pd i g + g * pd i f := by
  simp [pd, smul_eq_mul, (MvPowerSeries.pderiv ℂ i).leibniz f g]

lemma pd_smul (i : Fin 2) (z : ℂ) (f : P2) : pd i (z • f) = z • pd i f :=
  (MvPowerSeries.pderiv ℂ i).map_smul z f

lemma pd_pow (i : Fin 2) (f : P2) (k : ℕ) :
    pd i (f ^ k) = cP (k : ℂ) * f ^ (k - 1) * pd i f := by
  induction k with
  | zero => simp [show pd i (1 : P2) = 0 from Derivation.map_one_eq_zero _]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, pd_mul, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [show f ^ (k + 1) = f ^ k * f from pow_succ f k]; ring

lemma sliceY_mul (a b : P2) : sliceY (a * b) = sliceY a * sliceY b :=
  subP_mul cc_sliceY_map a b

lemma sliceY_pow (a : P2) (k : ℕ) : sliceY (a ^ k) = sliceY a ^ k :=
  subP_pow cc_sliceY_map a k

lemma sliceY_cP (z : ℂ) : sliceY (cP z) = cP z :=
  subP_cP cc_sliceY_map z

lemma sliceY_one : sliceY (1 : P2) = 1 := by
  simpa using sliceY_cP 1

lemma cc_sub (f g : P2) : cc (f - g) = cc f - cc g :=
  map_sub (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℂ)) f g

lemma cc_neg (f : P2) : cc (-f) = -cc f :=
  map_neg (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℂ)) f

lemma cf_sum {ι : Type*} (a b : ℕ) (s : Finset ι) (f : ι → P2) :
    cf a b (∑ i ∈ s, f i) = ∑ i ∈ s, cf a b (f i) :=
  map_sum (MvPowerSeries.coeff (idx a b)) f s

lemma subP_xP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) : subP ψ xP = ψ 0 :=
  subP_X hψ 0

lemma subP_yP {ψ : Fin 2 → P2} (hψ : ∀ i, cc (ψ i) = 0) : subP ψ yP = ψ 1 :=
  subP_X hψ 1

lemma linCoord_isAlgCoord {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    IsAlgCoord ![cP a * xP + cP b * yP, cP c * xP + cP d * yP] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Ah.add_mem (Ah.mul_mem (cP_mem_Ah a) xP_mem_Ah) (Ah.mul_mem (cP_mem_Ah b) yP_mem_Ah)
    · exact Ah.add_mem (Ah.mul_mem (cP_mem_Ah c) xP_mem_Ah) (Ah.mul_mem (cP_mem_Ah d) yP_mem_Ah)
  · exact cc_pair (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
      (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
  · simp only [jacDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      cf_add, cf_cP_mul, cf_xP, cf_yP]
    simpa using hdet

lemma isAlgCoord_shiftX {ξ : P2} (hξ : ξ ∈ Ah) (hcc : cc ξ = 0) (hslice : sliceY ξ = ξ) :
    IsAlgCoord ![xP + ξ, yP] := by
  refine ⟨?_, cc_pair (by rw [cc_add, cc_xP, hcc, add_zero]) cc_yP, ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact Ah.add_mem xP_mem_Ah hξ
    · exact yP_mem_Ah
  · have h10 : cf 1 0 ξ = 0 := (sliceY_eq_iff ξ).mp hslice 1 0 one_ne_zero
    simp [jacDet, cf_add, cf_xP, cf_yP, h10]

lemma isAlgCoord_shiftY {η : P2} (hη : η ∈ Ah) (hcc : cc η = 0) (hslice : sliceX η = η) :
    IsAlgCoord ![xP, yP + η] := by
  refine ⟨?_, cc_pair cc_xP (by rw [cc_add, cc_yP, hcc, add_zero]), ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact xP_mem_Ah
    · exact Ah.add_mem yP_mem_Ah hη
  · have h01 : cf 0 1 η = 0 := (sliceX_eq_iff η).mp hslice 0 1 one_ne_zero
    simp [jacDet, cf_add, cf_xP, cf_yP, h01]

lemma subP_sliceY_mem_Ah {ξ f : P2} (hξ : ξ ∈ Ah) (hcc : cc ξ = 0) (hslice : sliceY ξ = ξ)
    (hf : f ∈ Ah) : subP ![ξ, yP] f ∈ Ah := by
  have h1 : sliceY (subP ![xP + ξ, yP] f) ∈ Ah :=
    sliceY_mem_Ah (subP_mem_Ah (isAlgCoord_shiftX hξ hcc hslice) hf)
  have hcc1 : ∀ i, cc (![xP + ξ, yP] i) = 0 :=
    cc_pair (by rw [cc_add, cc_xP, hcc, add_zero]) cc_yP
  have heq : sliceY (subP ![xP + ξ, yP] f) = subP ![ξ, yP] f := by
    dsimp only [sliceY]
    rw [subP_comp hcc1 cc_sliceY_map]
    have hfun : (fun i => subP ![0, yP] (![xP + ξ, yP] i)) = ![ξ, yP] := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · change subP ![0, yP] (xP + ξ) = ξ
        rw [subP_add cc_sliceY_map, subP_xP cc_sliceY_map]
        change (0 : P2) + sliceY ξ = ξ; rw [zero_add, hslice]
      · exact subP_yP cc_sliceY_map
    rw [hfun]
  rwa [heq] at h1

lemma sliceY_subP_sliceY {ξ : P2} (hcc : cc ξ = 0) (hslice : sliceY ξ = ξ) (f : P2) :
    sliceY (subP ![ξ, yP] f) = subP ![ξ, yP] f := by
  dsimp only [sliceY]
  rw [subP_comp (cc_pair hcc cc_yP) cc_sliceY_map]
  have hfun : (fun i => subP ![0, yP] (![ξ, yP] i)) = ![ξ, yP] := funext fun i => by
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact hslice
    · exact subP_yP cc_sliceY_map
  rw [hfun]

lemma not_finite_quotient_of_le_span_xP {I : Ideal P2} (hI : I ≤ Ideal.span {xP}) :
    ¬Module.Finite ℂ (P2 ⧸ I) := by
  intro hfin
  have : Module.Finite ℂ (P2 ⧸ I) := hfin
  have hvan : ∀ g ∈ I, ∀ n, cf 0 n g = 0 := by
    intro g hg n
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp (hI hg)
    have h1 := cf_xP_pow_mul 1 0 n q
    rw [pow_one, mul_comm] at h1
    simpa using h1
  have hli : LinearIndependent ℂ (fun n : ℕ => Ideal.Quotient.mk I (yP ^ n)) := by
    rw [linearIndependent_iff']
    intro s c hsum m hm
    have hmem : ∑ n ∈ s, c n • (yP ^ n : P2) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hmk : Ideal.Quotient.mk I (∑ n ∈ s, c n • (yP ^ n : P2)) =
          ∑ n ∈ s, c n • Ideal.Quotient.mk I (yP ^ n) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact Submodule.Quotient.mk_smul I (c n) (yP ^ n)
      rw [hmk]; exact hsum
    have h0 := hvan _ hmem m
    simp only [map_sum, cf_smul] at h0
    rw [Finset.sum_eq_single m] at h0
    · have h1 : cf 0 m (yP ^ m) = 1 := by simpa using cf_monomial 0 m 0 m
      simpa [h1] using h0
    · intro n _ hne
      have h0' : cf 0 m (yP ^ n) = 0 := by simpa [hne.symm] using cf_monomial 0 m 0 n
      rw [h0', mul_zero]
    · exact fun h => absurd hm h
  let d := Module.finrank ℂ (P2 ⧸ I)
  have hli_fin : LinearIndependent ℂ
      (fun i : Fin (d + 1) => Ideal.Quotient.mk I (yP ^ (i : ℕ))) :=
    hli.comp (fun i : Fin (d + 1) => (i : ℕ)) Fin.val_injective
  have hle := hli_fin.fintype_card_le_finrank
  simp [d] at hle

lemma pd_zero_of_sliceY {r : P2} (hr : sliceY r = r) : pd 0 r = 0 :=
  P2_ext fun a b => by
    rw [cf_zero, cf_pd_zero, (sliceY_eq_iff r).mp hr (a + 1) b (Nat.succ_ne_zero a), mul_zero]

lemma normalForm_val (t : ADEType) : (t.normalForm).1 = (t.normalFormPoly : P2) := rfl

lemma normalForm_A_val (n : ℕ) (hn : 1 ≤ n) :
    ((ADEType.A n hn).normalForm).1 = xP ^ 2 + yP ^ (n + 1) := by
  simp [normalForm_val, ADEType.normalFormPoly]

lemma normalForm_D_val (n : ℕ) (hn : 4 ≤ n) :
    ((ADEType.D n hn).normalForm).1 = xP ^ 2 * yP + yP ^ (n - 1) := by
  simp [normalForm_val, ADEType.normalFormPoly]

lemma normalForm_E6_val : (ADEType.E6.normalForm).1 = xP ^ 3 + yP ^ 4 := by
  simp [normalForm_val, ADEType.normalFormPoly]

lemma normalForm_E7_val : (ADEType.E7.normalForm).1 = xP ^ 3 + xP * yP ^ 3 := by
  simp [normalForm_val, ADEType.normalFormPoly]

lemma normalForm_E8_val : (ADEType.E8.normalForm).1 = xP ^ 3 + yP ^ 5 := by
  simp [normalForm_val, ADEType.normalFormPoly]

/-! #### Algebraic splitting lemma and `A_n` (`n ≥ 1`) normal form -/

lemma splitting_lemma_Ah {f : P2} (hf : f ∈ Ah)
    (hord : ∀ a b, a + b < 2 → cf a b f = 0) (h20 : cf 2 0 f ≠ 0) :
    ∃ ξ r u : P2,
      ξ ∈ Ah ∧ sliceY ξ = ξ ∧ cc ξ = 0 ∧
      r ∈ Ah ∧ sliceY r = r ∧ (∀ b < 2, cf 0 b r = 0) ∧
      u ∈ Ah ∧ cc u = cf 2 0 f ∧
      subP ![xP + ξ, yP] f = r + xP ^ 2 * u := by
  let G : P2 := pd 0 f
  have hGA : G ∈ Ah := pderiv_mem_Ah 0 hf
  have hG10 : cf 1 0 G = 2 * cf 2 0 f := by
    have := cf_pd_zero 1 0 f; norm_num at this; exact this
  have hG10_ne : cf 1 0 G ≠ 0 := hG10 ▸ mul_ne_zero two_ne_zero h20
  have hGne : G ≠ 0 := fun h => hG10_ne (by simp [h])
  have hG00 : cf 0 0 G = 0 := by rw [cf_pd_zero, hord 1 0 (by omega), mul_zero]
  let h₀ : ℂ := -(cf 1 0 G)⁻¹ * cf 0 1 G
  let ψ₀ : Fin 2 → P2 := ![yP ^ 1 * (cP h₀ + xP), yP]
  have hψ₀ : ∀ i, cc (ψ₀ i) = 0 :=
    cc_pair (by rw [cc_mul, pow_one, cc_yP, zero_mul]) cc_yP
  have hψ₀_0 : ∀ c d, 0 * c + 1 * d < 1 → cf c d (ψ₀ 0) = 0 := fun c d h => by
    have hd0 : d = 0 := by omega
    subst hd0; simp only [ψ₀, Matrix.cons_val_zero]
    rw [cf_yP_pow_mul, if_neg (by omega)]
  have hψ₀_1 : ∀ c d, 0 * c + 1 * d < 1 → cf c d (ψ₀ 1) = 0 := fun c d h => by
    have hd0 : d = 0 := by omega
    subst hd0; simp [ψ₀, cf_yP]
  have hF_ord : ∀ a b, b < 1 → cf a b (subP ψ₀ G) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 1) (v₁ := 1) le_rfl le_rfl hψ₀_0 hψ₀_1
      (M := 1) (fun c d h => by
        have : c = 0 ∧ d = 0 := by omega
        rcases this with ⟨rfl, rfl⟩; exact hG00) (by omega)
  have hF_b1 : ∀ a ≤ 1,
      cf a 1 (subP ψ₀ G) = cf a 1 (cP (cf 1 0 G) * (yP * (cP h₀ + xP)) + cP (cf 0 1 G) * yP) := by
    intro a _
    let G₁ : P2 := cP (cf 1 0 G) * xP + cP (cf 0 1 G) * yP
    have hrem : ∀ c d, 1 * c + 1 * d < 2 → cf c d (G - G₁) = 0 := by
      intro c d hcd
      have : (c = 0 ∧ d = 0) ∨ (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [G₁, cf_sub, cf_add, cf_cP_mul, cf_xP, cf_yP, hG00] <;> norm_num
    have hdiff := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 1) (v₁ := 1) le_rfl le_rfl
      hψ₀_0 hψ₀_1 hrem (a := a) (b := 1) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hdiff; rw [hdiff]
    rw [show subP ψ₀ G₁ = cP (cf 1 0 G) * (yP * (cP h₀ + xP)) + cP (cf 0 1 G) * yP by
      simp only [G₁, subP_add hψ₀, subP_mul hψ₀, subP_cP hψ₀, subP_xP hψ₀, subP_yP hψ₀]
      change cP (cf 1 0 G) * (yP ^ 1 * (cP h₀ + xP)) + cP (cf 0 1 G) * yP = _
      rw [pow_one]]
  have hF01 : cf 0 1 (subP ψ₀ G) = 0 := by
    rw [hF_b1 0 (by omega)]
    have hy1 : cf 0 1 (yP * (cP h₀ + xP)) = h₀ := by
      have := cf_yP_pow_mul 1 0 1 (cP h₀ + xP); rw [pow_one] at this
      simp [this, cf_add, cf_cP, cf_xP]
    simp only [cf_add, cf_cP_mul, hy1, cf_yP, and_self, ↓reduceIte, mul_one, h₀]
    field_simp [hG10_ne]; ring
  have hF11 : cf 1 1 (subP ψ₀ G) ≠ 0 := by
    rw [hF_b1 1 le_rfl]
    have hy1 : cf 1 1 (yP * (cP h₀ + xP)) = 1 := by
      have := cf_yP_pow_mul 1 1 1 (cP h₀ + xP); rw [pow_one] at this
      simp [this, cf_add, cf_cP, cf_xP]
    simp only [cf_add, cf_cP_mul, hy1, cf_yP]; simpa using hG10_ne
  obtain ⟨η, hηA, hsη, _, hvan⟩ := exists_alg_ift_Y hGA hGne le_rfl h₀ hF_ord hF01 hF11
  let ξ : P2 := yP * η
  have hξA : ξ ∈ Ah := Ah.mul_mem yP_mem_Ah hηA
  have hsξ : sliceY ξ = ξ := (sliceY_eq_iff ξ).mpr fun a b ha => by
    have := cf_yP_pow_mul 1 a b η; rw [pow_one] at this
    rw [this]
    split_ifs
    · exact (sliceY_eq_iff η).mp hsη a _ ha
    · rfl
  have hccξ : cc ξ = 0 := by rw [cc_mul, cc_yP, zero_mul]
  have hsh := isAlgCoord_shiftX hξA hccξ hsξ
  let f₁ : P2 := subP ![xP + ξ, yP] f
  have hf₁A : f₁ ∈ Ah := subP_mem_Ah hsh hf
  have hpd_f₁ : sliceY (pd 0 f₁) = 0 := by
    have hch : pd 0 f₁ = subP ![xP + ξ, yP] G := by
      rw [pd_subP hsh.2.1 0 f]
      have hp0 : pd 0 (xP + ξ) = 1 := by
        rw [pd_add 0, pd_zero_of_sliceY hsξ, add_zero]; exact MvPowerSeries.pderiv_X_self
      have hp1 : pd 0 yP = 0 := MvPowerSeries.pderiv_X_of_ne (fun h : (1 : Fin 2) = 0 => by cases h)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp0, hp1,
        mul_one, mul_zero, add_zero]; rfl
    rw [hch]; dsimp only [sliceY]; rw [subP_comp hsh.2.1 cc_sliceY_map]
    have hfun : (fun i => subP ![0, yP] (![xP + ξ, yP] i)) = ![yP ^ 1 * η, yP] := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · change subP ![0, yP] (xP + ξ) = yP ^ 1 * η
        rw [subP_add cc_sliceY_map, subP_xP cc_sliceY_map, pow_one]
        change (0 : P2) + sliceY ξ = ξ; rw [zero_add, hsξ]
      · exact subP_yP cc_sliceY_map
    rw [hfun, hvan]
  obtain ⟨r, f₁₁, f₁₂, q₃, hrA, _, hf₁₂A, hq₃A, hsr, hsf₁₁, _, hcfr, hcff₁₁, hcff₁₂, _, hteq⟩ :=
    taylor3_xP hf₁A
  have hf₁₁0 : f₁₁ = 0 := P2_ext fun a b => by
    rw [cf_zero]
    by_cases ha : a = 0
    · subst ha; rw [hcff₁₁]
      have h0 : cf 0 b (sliceY (pd 0 f₁)) = 0 := by rw [hpd_f₁, cf_zero]
      rw [cf_sliceY, if_pos rfl, cf_pd_zero, Nat.cast_zero, zero_add, one_mul] at h0
      exact h0
    · exact (sliceY_eq_iff f₁₁).mp hsf₁₁ a b ha
  have hf₁_ord : ∀ a b, a + b < 2 → cf a b f₁ = 0 := fun a b hab =>
    cf_subP_eq_zero_of_ord (m := 1) (k := 2) le_rfl
      (fun i c d hcd => by
        have : c = 0 ∧ d = 0 := by omega
        rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hsh.2.1 i)
      hord (by omega)
  have hr_ord : ∀ b < 2, cf 0 b r = 0 := fun b hb => by rw [hcfr]; exact hf₁_ord 0 b (by omega)
  let u : P2 := f₁₂ + xP * q₃
  have huA : u ∈ Ah := Ah.add_mem hf₁₂A (Ah.mul_mem xP_mem_Ah hq₃A)
  have hccu : cc u = cf 2 0 f := by
    rw [cc_add, cc_mul, cc_xP, zero_mul, add_zero, ← cf_zero_zero, hcff₁₂]
    have hsx : cf 2 0 f₁ = cf 2 0 (sliceX f₁) := by rw [cf_sliceX, if_pos rfl]
    have hsx2 : sliceX f₁ = sliceX f := by
      dsimp only [sliceX, f₁]; rw [subP_comp hsh.2.1 cc_sliceX_map]
      have hf' : (fun i => subP ![xP, 0] (![xP + ξ, yP] i)) = ![xP, 0] := funext fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · change subP ![xP, 0] (xP + yP * η) = xP
          rw [subP_add cc_sliceX_map, subP_xP cc_sliceX_map, subP_mul cc_sliceX_map,
            subP_yP cc_sliceX_map]
          change xP + 0 * subP ![xP, 0] η = xP; rw [zero_mul, add_zero]
        · exact subP_yP cc_sliceX_map
      rw [hf']
    rw [hsx, hsx2, cf_sliceX, if_pos rfl]
  refine ⟨ξ, r, u, hξA, hsξ, hccξ, hrA, hsr, hr_ord, huA, hccu, ?_⟩
  change f₁ = r + xP ^ 2 * (f₁₂ + xP * q₃)
  rw [hteq, hf₁₁0]; ring

lemma normalForm_A {f : Ah} (hiso : IsIsolatedSingularity f)
    (h2 : ∃ a b, a + b = 2 ∧ cf a b f.1 ≠ 0) :
    ∃ (n : ℕ) (hn : 1 ≤ n), RightEquiv f (ADEType.A n hn).normalForm := by
  have hred : ∃ g : Ah, RightEquiv f g ∧ cf 2 0 g.1 ≠ 0 := by
    by_cases h20 : cf 2 0 f.1 ≠ 0
    · exact ⟨f, rightEquiv_refl f, h20⟩
    · push Not at h20
      by_cases h02 : cf 0 2 f.1 ≠ 0
      · have hsw : IsAlgCoord ![yP, xP] := by
          simpa using linCoord_isAlgCoord (a := 0) (b := 1) (c := 1) (d := 0) (by norm_num)
        refine ⟨algEquivOfCoord hsw f, ⟨algEquivOfCoord hsw, rfl⟩, ?_⟩
        change cf 2 0 (swapXY f.1) ≠ 0; rw [cf_swapXY]; exact h02
      · push Not at h02
        obtain ⟨a, b, hab, hne⟩ := h2
        have h11 : cf 1 1 f.1 ≠ 0 := by
          have : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd h20 hne
          · exact absurd h02 hne
          · exact hne
        have hsh : IsAlgCoord ![xP + yP, xP - yP] := by
          simpa [sub_eq_add_neg] using
            linCoord_isAlgCoord (a := 1) (b := 1) (c := 1) (d := -1) (by norm_num)
        refine ⟨algEquivOfCoord hsh f, ⟨algEquivOfCoord hsh, rfl⟩, ?_⟩
        change cf 2 0 (subP ![xP + yP, xP - yP] f.1) ≠ 0
        rw [cf_subP_eq_jetPoly hsh.2.1 f.1 (N := 3) (by omega), subP_coe hsh.2.1]
        have hord := (mem_henselMaximalIdeal_pow_iff 2 f).mp hiso.1
        simp only [jetPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          map_add, aeval_monomial_idx, Matrix.cons_val_zero, Matrix.cons_val_one,
          hord 0 0 (by omega), hord 1 0 (by omega), hord 0 1 (by omega), h20, h02,
          zero_smul, add_zero, pow_one, cf_smul]
        have hval : cf 2 0 ((xP + yP) * (xP - yP)) = 1 := by
          rw [show (xP + yP) * (xP - yP) = xP ^ 2 - yP ^ 2 by ring, cf_sub,
            show cf 2 0 (xP ^ 2) = 1 by simpa using cf_monomial 2 0 2 0,
            show cf 2 0 (yP ^ 2) = 0 by simpa using cf_monomial 2 0 0 2, sub_zero]
        rw [hval, mul_one]; exact h11
  obtain ⟨g, hfg, hg20⟩ := hred
  have hg_iso : IsIsolatedSingularity g := isIsolated_of_rightEquiv hfg hiso
  have hg_ord := (mem_henselMaximalIdeal_pow_iff 2 g).mp hg_iso.1
  obtain ⟨ξ, r, u, hξA, hsξ, hccξ, hrA, hsr, hr_ord, huA, hccu, hsplit⟩ :=
    splitting_lemma_Ah g.2 hg_ord hg20
  let g₁ : Ah := ⟨r + xP ^ 2 * u, Ah.add_mem hrA (Ah.mul_mem (Ah.pow_mem xP_mem_Ah 2) huA)⟩
  have hgg₁ : RightEquiv g g₁ :=
    rightEquiv_of_coord (isAlgCoord_shiftX hξA hccξ hsξ) hsplit
  have hg₁_iso : IsIsolatedSingularity g₁ := isIsolated_of_rightEquiv hgg₁ hg_iso
  have hr_ne : r ≠ 0 := by
    intro hr0
    refine not_finite_quotient_of_le_span_xP ?_ hg₁_iso.2
    rw [jacobianIdeal, Ideal.span_le]
    have hleib : ∀ (k : Fin 2) (a b : P2), pd k (a * b) = a * pd k b + b * pd k a := fun k a b => by
      simp [pd, smul_eq_mul, (MvPowerSeries.pderiv ℂ k).leibniz a b]
    rintro _ (rfl | rfl)
    · change pd 0 (r + xP ^ 2 * u) ∈ Ideal.span {xP}
      rw [hr0, zero_add, pow_two, mul_assoc, hleib, hleib,
        show pd 0 xP = 1 from MvPowerSeries.pderiv_X_self]
      exact Ideal.mem_span_singleton'.mpr ⟨xP * pd 0 u + 2 * u, by ring⟩
    · change pd 1 (r + xP ^ 2 * u) ∈ Ideal.span {xP}
      rw [hr0, zero_add, pow_two, mul_assoc, hleib, hleib,
        show pd 1 xP = 0 from MvPowerSeries.pderiv_X_of_ne Fin.zero_ne_one]
      exact Ideal.mem_span_singleton'.mpr ⟨xP * pd 1 u, by ring⟩
  obtain ⟨m, v, hvA, _, hccv, _, hreq⟩ := exists_ord_sliceY hrA hsr hr_ne
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h0 := hr_ord m (by omega)
    have hcm : cf 0 m r = cc v := by
      rw [hreq, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_zero_zero]
    exact hccv (hcm.symm.trans h0)
  let n : ℕ := m - 1
  have hn : 1 ≤ n := by omega
  obtain ⟨su, hsuA, hccsu, hsu2⟩ := exists_root_Ah huA (by rw [hccu]; exact hg20) (m := 2) (by omega)
  obtain ⟨sv, hsvA, hccsv, hsvm⟩ := exists_root_Ah hvA hccv (m := n + 1) (by omega)
  let ψ : Fin 2 → P2 := ![xP * su, yP * sv]
  have hψ : IsAlgCoord ψ := by
    refine ⟨fun i => by fin_cases i; exact Ah.mul_mem xP_mem_Ah hsuA; exact Ah.mul_mem yP_mem_Ah hsvA,
      cc_pair (by rw [cc_mul, cc_xP, zero_mul]) (by rw [cc_mul, cc_yP, zero_mul]), ?_⟩
    have h00 : cf 1 0 (xP * su) = cc su := by
      have := cf_xP_pow_mul 1 1 0 su; rw [pow_one] at this; simpa [cf_zero_zero] using this
    have h01 : cf 0 1 (xP * su) = 0 := by
      have := cf_xP_pow_mul 1 0 1 su; rw [pow_one] at this; simpa using this
    have h10 : cf 1 0 (yP * sv) = 0 := by
      have := cf_yP_pow_mul 1 1 0 sv; rw [pow_one] at this; simpa using this
    have h11 : cf 0 1 (yP * sv) = cc sv := by
      have := cf_yP_pow_mul 1 0 1 sv; rw [pow_one] at this; simpa [cf_zero_zero] using this
    simp only [jacDet, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h00, h01, h10, h11, zero_mul, sub_zero]
    exact mul_ne_zero hccsu hccsv
  refine ⟨n, hn, rightEquiv_trans (rightEquiv_trans hfg hgg₁) (rightEquiv_of_coord_symm hψ ?_)⟩
  rw [normalForm_A_val, subP_add hψ.2.1, subP_pow hψ.2.1, subP_pow hψ.2.1,
    subP_xP hψ.2.1, subP_yP hψ.2.1]
  simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_pow, hsu2, hsvm]
  change xP ^ 2 * u + yP ^ (n + 1) * v = r + xP ^ 2 * u
  rw [hreq, show m = n + 1 by omega, add_comm]

/-! #### Binary cubic classification and `D_n` (`n ≥ 4`) normal form -/

def IsCube3 (f : P2) : Prop :=
  ∃ α β : ℂ,
    cf 3 0 f = α ^ 3 ∧ cf 2 1 f = 3 * α ^ 2 * β ∧
    cf 1 2 f = 3 * α * β ^ 2 ∧ cf 0 3 f = β ^ 3

lemma cf_linear_subP_hom3 {a b c d : ℂ} {f : P2} (hord : ∀ u v, u + v < 3 → cf u v f = 0) :
    let ψ : Fin 2 → P2 := ![cP a * xP + cP b * yP, cP c * xP + cP d * yP]
    let p : Poly2 :=
      MvPolynomial.C (cf 3 0 f) * (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ^ 3 +
      MvPolynomial.C (cf 2 1 f) * ((MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ^ 2 *
        (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1)) +
      MvPolynomial.C (cf 1 2 f) * ((MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) *
        (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1) ^ 2) +
      MvPolynomial.C (cf 0 3 f) * (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1) ^ 3
    ∀ u v, u + v = 3 → cf u v (subP ψ f) = MvPolynomial.coeff (idx u v) p := by
  intro ψ p u v huv
  have hcc : ∀ i, cc (ψ i) = 0 :=
    cc_pair (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
      (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
  rw [cf_subP_eq_jetPoly hcc f (N := 4) (by omega), subP_coe hcc]
  have hval : MvPolynomial.aeval ψ (jetPoly 4 f) = (p : P2) := by
    simp only [jetPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      map_add, aeval_monomial_idx, hord 0 0 (by omega), hord 1 0 (by omega), hord 0 1 (by omega),
      hord 2 0 (by omega), hord 1 1 (by omega), hord 0 2 (by omega), zero_smul, add_zero,
      pow_zero, pow_one, one_mul, mul_one]
    simp only [p, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C,
      MvPolynomial.coe_X, Algebra.smul_def]
    change cP (cf 0 3 f) * (cP c * xP + cP d * yP) ^ 3 +
      cP (cf 1 2 f) * ((cP a * xP + cP b * yP) * (cP c * xP + cP d * yP) ^ 2) +
      cP (cf 2 1 f) * ((cP a * xP + cP b * yP) ^ 2 * (cP c * xP + cP d * yP)) +
      cP (cf 3 0 f) * (cP a * xP + cP b * yP) ^ 3 =
      cP (cf 3 0 f) * (cP a * xP + cP b * yP) ^ 3 +
      cP (cf 2 1 f) * ((cP a * xP + cP b * yP) ^ 2 * (cP c * xP + cP d * yP)) +
      cP (cf 1 2 f) * ((cP a * xP + cP b * yP) * (cP c * xP + cP d * yP) ^ 2) +
      cP (cf 0 3 f) * (cP c * xP + cP d * yP) ^ 3
    ac_rfl
  rw [hval]; change (MvPowerSeries.coeff (idx u v)) (p : P2) = _; rw [MvPolynomial.coeff_coe]

lemma poly_coeff_hom3 (c3 c2 c1 c0 : ℂ) :
    let q : Poly2 :=
      MvPolynomial.C c3 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C c2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
      MvPolynomial.C c1 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C c0 * MvPolynomial.X 1 ^ 3
    MvPolynomial.coeff (idx 3 0) q = c3 ∧ MvPolynomial.coeff (idx 2 1) q = c2 ∧
    MvPolynomial.coeff (idx 1 2) q = c1 ∧ MvPolynomial.coeff (idx 0 3) q = c0 := by
  intro q
  have hm : ∀ u v i j,
      MvPolynomial.coeff (idx u v) ((MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : Poly2)) =
        if u = i ∧ v = j then 1 else 0 := fun u v i j => by
    rw [← MvPolynomial.coeff_coe]; simpa using cf_monomial u v i j
  have hm0 : ∀ u v i, MvPolynomial.coeff (idx u v) ((MvPolynomial.X 0 ^ i : Poly2)) =
      if u = i ∧ v = 0 then 1 else 0 := fun u v i => by simpa using hm u v i 0
  have hm1 : ∀ u v j, MvPolynomial.coeff (idx u v) ((MvPolynomial.X 1 ^ j : Poly2)) =
      if u = 0 ∧ v = j then 1 else 0 := fun u v j => by simpa using hm u v 0 j
  have h1 : ∀ u v i, MvPolynomial.coeff (idx u v) ((MvPolynomial.X 0 ^ i * MvPolynomial.X 1 : Poly2)) =
      if u = i ∧ v = 1 then 1 else 0 := fun u v i => by simpa using hm u v i 1
  have h2 : ∀ u v j, MvPolynomial.coeff (idx u v) ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ j : Poly2)) =
      if u = 1 ∧ v = j then 1 else 0 := fun u v j => by simpa using hm u v 1 j
  simp [q, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hm0, hm1, h1, h2]

lemma hom3_expand (f3 f2 f1 f0 a b c d : ℂ) :
    MvPolynomial.C f3 * (MvPolynomial.C a * (MvPolynomial.X 0 : Poly2) + MvPolynomial.C b * MvPolynomial.X 1) ^ 3 +
    MvPolynomial.C f2 * ((MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ^ 2 *
      (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1)) +
    MvPolynomial.C f1 * ((MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) *
      (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1) ^ 2) +
    MvPolynomial.C f0 * (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1) ^ 3 =
    MvPolynomial.C (f3 * a ^ 3 + f2 * (a ^ 2 * c) + f1 * (a * c ^ 2) + f0 * c ^ 3) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C (3 * f3 * (a ^ 2 * b) + f2 * (a ^ 2 * d + 2 * a * b * c) +
      f1 * (b * c ^ 2 + 2 * a * c * d) + 3 * f0 * (c ^ 2 * d)) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
    MvPolynomial.C (3 * f3 * (a * b ^ 2) + f2 * (b ^ 2 * c + 2 * a * b * d) +
      f1 * (a * d ^ 2 + 2 * b * c * d) + 3 * f0 * (c * d ^ 2)) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
    MvPolynomial.C (f3 * b ^ 3 + f2 * (b ^ 2 * d) + f1 * (b * d ^ 2) + f0 * d ^ 3) * MvPolynomial.X 1 ^ 3 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]; ring

lemma isCube3_of_rightEquiv {f g : Ah} (h : RightEquiv f g)
    (hf3 : f ∈ henselMaximalIdeal ^ 3) (hc : IsCube3 f.1) : IsCube3 g.1 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ, hsub⟩ := coord_of_algEquiv φ
  obtain ⟨α, β, h30, h21, h12, h03⟩ := hc
  let a := cf 1 0 (ψ 0); let b := cf 0 1 (ψ 0)
  let c := cf 1 0 (ψ 1); let d := cf 0 1 (ψ 1)
  refine ⟨α * a + β * c, α * b + β * d, ?_⟩
  have hfg : g.1 = subP ψ f.1 := by rw [← hφ, hsub]
  have hord := (mem_henselMaximalIdeal_pow_iff 3 f).mp hf3
  let ψL : Fin 2 → P2 := ![cP a * xP + cP b * yP, cP c * xP + cP d * yP]
  have hccL : ∀ i, cc (ψL i) = 0 :=
    cc_pair (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
      (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
  have heq3 : ∀ u v, u + v = 3 → cf u v g.1 = cf u v (subP ψL f.1) := by
    intro u v huv
    rw [hfg, cf_subP_eq_jetPoly hψ.2.1 f.1 (N := 4) (by omega),
      cf_subP_eq_jetPoly hccL f.1 (N := 4) (by omega), subP_coe hψ.2.1, subP_coe hccL]
    have hlin : ∀ t x y, x + y = 1 → cf x y (ψ t) = cf x y (ψL t) := by
      intro t x y hxy
      have : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
      rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl <;>
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [ψL, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one, cf_add, cf_cP_mul,
          cf_xP, cf_yP] <;> norm_num
    have hm1 : ∀ (m₁ m₂ : ℕ) (p₁ p₂ q₁ q₂ : P2),
        (∀ x y, x + y < m₁ → cf x y p₁ = 0) → (∀ x y, x + y < m₁ → cf x y p₂ = 0) →
        (∀ x y, x + y = m₁ → cf x y p₁ = cf x y p₂) →
        (∀ x y, x + y < m₂ → cf x y q₁ = 0) → (∀ x y, x + y < m₂ → cf x y q₂ = 0) →
        (∀ x y, x + y = m₂ → cf x y q₁ = cf x y q₂) →
        ∀ x y, x + y = m₁ + m₂ → cf x y (p₁ * q₁) = cf x y (p₂ * q₂) := by
      intro m₁ m₂ p₁ p₂ q₁ q₂ hp1 hp2 hpe hq1 hq2 hqe x y hxy
      rw [cf_mul, cf_mul]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_antidiagonal] at hr hs
      by_cases h1 : r.1 + s.1 < m₁
      · rw [hp1 _ _ h1, hp2 _ _ h1, zero_mul, zero_mul]
      · by_cases h2 : r.2 + s.2 < m₂
        · rw [hq1 _ _ h2, hq2 _ _ h2, mul_zero, mul_zero]
        · rw [hpe _ _ (by omega), hqe _ _ (by omega)]
    have h0ψ : ∀ t x y, x + y < 1 → cf x y (ψ t) = 0 := fun t x y h => by
      have h0 : x = 0 ∧ y = 0 := by omega
      rcases h0 with ⟨rfl, rfl⟩
      rw [cf_zero_zero]
      exact hψ.2.1 t
    have h0L : ∀ t x y, x + y < 1 → cf x y (ψL t) = 0 := fun t x y h => by
      have h0 : x = 0 ∧ y = 0 := by omega
      rcases h0 with ⟨rfl, rfl⟩
      rw [cf_zero_zero]
      exact hccL t
    have hpw : ∀ t m x y, x + y = m → cf x y (ψ t ^ m) = cf x y (ψL t ^ m) := by
      intro t m; induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro x y hxy; rw [pow_succ, pow_succ]
        exact hm1 m 1 _ _ _ _
          (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ t) (by omega))
          (fun _ _ h => cf_pow_eq_zero_of_ord (h0L t) (by omega)) ihm
          (h0ψ t) (h0L t) (hlin t) x y (by omega)
    simp only [jetPoly, map_sum, aeval_monomial_idx, cf_smul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    by_cases hij : i + j < 3
    · rw [hord i j hij, zero_mul, zero_mul]
    · congr 1
      exact hm1 i j _ _ _ _
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 0) (by omega))
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 0) (by omega)) (hpw 0 i)
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 1) (by omega))
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 1) (by omega)) (hpw 1 j) u v (by omega)
  have hhom := cf_linear_subP_hom3 (a := a) (b := b) (c := c) (d := d) hord
  have hex := hom3_expand (cf 3 0 f.1) (cf 2 1 f.1) (cf 1 2 f.1) (cf 0 3 f.1) a b c d
  have hc4 := poly_coeff_hom3
    (cf 3 0 f.1 * a ^ 3 + cf 2 1 f.1 * (a ^ 2 * c) + cf 1 2 f.1 * (a * c ^ 2) + cf 0 3 f.1 * c ^ 3)
    (3 * cf 3 0 f.1 * (a ^ 2 * b) + cf 2 1 f.1 * (a ^ 2 * d + 2 * a * b * c) +
      cf 1 2 f.1 * (b * c ^ 2 + 2 * a * c * d) + 3 * cf 0 3 f.1 * (c ^ 2 * d))
    (3 * cf 3 0 f.1 * (a * b ^ 2) + cf 2 1 f.1 * (b ^ 2 * c + 2 * a * b * d) +
      cf 1 2 f.1 * (a * d ^ 2 + 2 * b * c * d) + 3 * cf 0 3 f.1 * (c * d ^ 2))
    (cf 3 0 f.1 * b ^ 3 + cf 2 1 f.1 * (b ^ 2 * d) + cf 1 2 f.1 * (b * d ^ 2) + cf 0 3 f.1 * d ^ 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq3 3 0 rfl, hhom 3 0 rfl, hex, hc4.1, h30, h21, h12, h03]; ring
  · rw [heq3 2 1 rfl, hhom 2 1 rfl, hex, hc4.2.1, h30, h21, h12, h03]; ring
  · rw [heq3 1 2 rfl, hhom 1 2 rfl, hex, hc4.2.2.1, h30, h21, h12, h03]; ring
  · rw [heq3 0 3 rfl, hhom 0 3 rfl, hex, hc4.2.2.2, h30, h21, h12, h03]; ring

lemma apply_lin_hom3 {f : Ah} (hf3 : f ∈ henselMaximalIdeal ^ 3) {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) :
    ∃ g : Ah, RightEquiv f g ∧
      cf 3 0 g.1 = cf 3 0 f.1 * a ^ 3 + cf 2 1 f.1 * (a ^ 2 * c) + cf 1 2 f.1 * (a * c ^ 2) + cf 0 3 f.1 * c ^ 3 ∧
      cf 2 1 g.1 = 3 * cf 3 0 f.1 * (a ^ 2 * b) + cf 2 1 f.1 * (a ^ 2 * d + 2 * a * b * c) +
        cf 1 2 f.1 * (b * c ^ 2 + 2 * a * c * d) + 3 * cf 0 3 f.1 * (c ^ 2 * d) ∧
      cf 1 2 g.1 = 3 * cf 3 0 f.1 * (a * b ^ 2) + cf 2 1 f.1 * (b ^ 2 * c + 2 * a * b * d) +
        cf 1 2 f.1 * (a * d ^ 2 + 2 * b * c * d) + 3 * cf 0 3 f.1 * (c * d ^ 2) ∧
      cf 0 3 g.1 = cf 3 0 f.1 * b ^ 3 + cf 2 1 f.1 * (b ^ 2 * d) + cf 1 2 f.1 * (b * d ^ 2) + cf 0 3 f.1 * d ^ 3 := by
  have hord := (mem_henselMaximalIdeal_pow_iff 3 f).mp hf3
  have hL := linCoord_isAlgCoord hdet
  have hhom := cf_linear_subP_hom3 (a := a) (b := b) (c := c) (d := d) hord
  have hex := hom3_expand (cf 3 0 f.1) (cf 2 1 f.1) (cf 1 2 f.1) (cf 0 3 f.1) a b c d
  have hc4 := poly_coeff_hom3
    (cf 3 0 f.1 * a ^ 3 + cf 2 1 f.1 * (a ^ 2 * c) + cf 1 2 f.1 * (a * c ^ 2) + cf 0 3 f.1 * c ^ 3)
    (3 * cf 3 0 f.1 * (a ^ 2 * b) + cf 2 1 f.1 * (a ^ 2 * d + 2 * a * b * c) +
      cf 1 2 f.1 * (b * c ^ 2 + 2 * a * c * d) + 3 * cf 0 3 f.1 * (c ^ 2 * d))
    (3 * cf 3 0 f.1 * (a * b ^ 2) + cf 2 1 f.1 * (b ^ 2 * c + 2 * a * b * d) +
      cf 1 2 f.1 * (a * d ^ 2 + 2 * b * c * d) + 3 * cf 0 3 f.1 * (c * d ^ 2))
    (cf 3 0 f.1 * b ^ 3 + cf 2 1 f.1 * (b ^ 2 * d) + cf 1 2 f.1 * (b * d ^ 2) + cf 0 3 f.1 * d ^ 3)
  refine ⟨algEquivOfCoord hL f, ⟨algEquivOfCoord hL, rfl⟩,
    by change cf 3 0 (subP _ f.1) = _; rw [hhom 3 0 rfl, hex]; exact hc4.1,
    by change cf 2 1 (subP _ f.1) = _; rw [hhom 2 1 rfl, hex]; exact hc4.2.1,
    by change cf 1 2 (subP _ f.1) = _; rw [hhom 1 2 rfl, hex]; exact hc4.2.2.1,
    by change cf 0 3 (subP _ f.1) = _; rw [hhom 0 3 rfl, hex]; exact hc4.2.2.2⟩

lemma cubic_jet_reduce {f : Ah} (hf3 : f ∈ henselMaximalIdeal ^ 3)
    (hne : ∃ u v, u + v = 3 ∧ cf u v f.1 ≠ 0) :
    (IsCube3 f.1 → ∃ g : Ah, RightEquiv f g ∧
      cf 3 0 g.1 = 1 ∧ cf 2 1 g.1 = 0 ∧ cf 1 2 g.1 = 0 ∧ cf 0 3 g.1 = 0) ∧
    (¬IsCube3 f.1 → ∃ (g : Ah) (c : ℂ), RightEquiv f g ∧
      cf 3 0 g.1 = 0 ∧ cf 2 1 g.1 = 1 ∧ cf 1 2 g.1 = 0 ∧ cf 0 3 g.1 = c) := by
  constructor
  · rintro ⟨α, β, h30, h21, h12, h03⟩
    have hαβ : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
      obtain ⟨u, v, huv, hne'⟩ := hne
      have : (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    rcases hαβ with hα | hβ
    · obtain ⟨g, hfg, e3, e2, e1, e0⟩ :=
        apply_lin_hom3 hf3 (a := α⁻¹) (b := -α⁻¹ * β) (c := 0) (d := 1) (by simp [hα])
      exact ⟨g, hfg,
        by rw [e3, h30, h21, h12, h03]; field_simp [hα]; ring,
        by rw [e2, h30, h21, h12, h03]; field_simp [hα]; ring,
        by rw [e1, h30, h21, h12, h03]; field_simp [hα]; ring,
        by rw [e0, h30, h21, h12, h03]; field_simp [hα]; ring⟩
    · obtain ⟨g, hfg, e3, e2, e1, e0⟩ :=
        apply_lin_hom3 hf3 (a := 0) (b := 1) (c := β⁻¹) (d := -β⁻¹ * α) (by simp [hβ])
      exact ⟨g, hfg,
        by rw [e3, h30, h21, h12, h03]; field_simp [hβ]; ring,
        by rw [e2, h30, h21, h12, h03]; field_simp [hβ]; ring,
        by rw [e1, h30, h21, h12, h03]; field_simp [hβ]; ring,
        by rw [e0, h30, h21, h12, h03]; field_simp [hβ]; ring⟩
  · intro hnc
    have hstep1 : ∃ g : Ah, RightEquiv f g ∧ cf 3 0 g.1 = 0 := by
      by_cases h30 : cf 3 0 f.1 = 0
      · exact ⟨f, rightEquiv_refl f, h30⟩
      · let P : Polynomial ℂ :=
          Polynomial.C (cf 3 0 f.1) * Polynomial.X ^ 3 +
          Polynomial.C (cf 2 1 f.1) * Polynomial.X ^ 2 +
          Polynomial.C (cf 1 2 f.1) * Polynomial.X +
          Polynomial.C (cf 0 3 f.1)
        have hPdeg : P.degree ≠ 0 := by
          have hP3 : P.coeff 3 = cf 3 0 f.1 := by simp [P]
          intro hd0
          rw [Polynomial.eq_C_of_degree_eq_zero hd0] at hP3
          simp at hP3; exact h30 hP3.symm
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hPdeg
        have hrev : cf 3 0 f.1 * r ^ 3 + cf 2 1 f.1 * r ^ 2 + cf 1 2 f.1 * r + cf 0 3 f.1 = 0 := by
          simpa [P, Polynomial.IsRoot] using hr
        obtain ⟨g, hfg, e3, _, _, _⟩ :=
          apply_lin_hom3 hf3 (a := r) (b := 1) (c := 1) (d := 0) (by norm_num)
        exact ⟨g, hfg, by rw [e3]; linear_combination hrev⟩
    obtain ⟨g, hfg, hg30⟩ := hstep1
    have hg3 : g ∈ henselMaximalIdeal ^ 3 := (rightEquiv_mem_max_pow hfg 3).mp hf3
    have hgnc : ¬IsCube3 g.1 := fun hc => hnc (isCube3_of_rightEquiv (rightEquiv_symm hfg) hg3 hc)
    have h21_or_12 : cf 2 1 g.1 ≠ 0 ∨ cf 1 2 g.1 ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (cf 0 3 g.1) (by omega : 0 < 3)
      exact hgnc ⟨0, β, by simp [hg30], by simp [h0.1], by simp [h0.2], hβ.symm⟩
    have hstep2 : ∃ h : Ah, RightEquiv g h ∧ cf 3 0 h.1 = 0 ∧ cf 2 1 h.1 ≠ 0 := by
      by_cases h21 : cf 2 1 g.1 ≠ 0
      · exact ⟨g, rightEquiv_refl g, hg30, h21⟩
      · push Not at h21
        have h12 : cf 1 2 g.1 ≠ 0 := h21_or_12.resolve_left (not_not.mpr h21)
        obtain ⟨h, hgh, e3, e2, _, _⟩ :=
          apply_lin_hom3 hg3 (a := -(cf 1 2 g.1)⁻¹ * cf 0 3 g.1) (b := (cf 1 2 g.1)⁻¹)
            (c := 1) (d := 0) (by simp [h12])
        refine ⟨h, hgh, ?_, ?_⟩
        · rw [e3, hg30, h21]; field_simp [h12]; ring
        · rw [e2, hg30, h21]
          have heq : 3 * 0 * ((-(cf 1 2 g.1)⁻¹ * cf 0 3 g.1) ^ 2 * (cf 1 2 g.1)⁻¹) +
              0 * ((-(cf 1 2 g.1)⁻¹ * cf 0 3 g.1) ^ 2 * 0 +
                2 * (-(cf 1 2 g.1)⁻¹ * cf 0 3 g.1) * (cf 1 2 g.1)⁻¹ * 1) +
              cf 1 2 g.1 * ((cf 1 2 g.1)⁻¹ * 1 ^ 2 +
                2 * (-(cf 1 2 g.1)⁻¹ * cf 0 3 g.1) * 1 * 0) +
              3 * cf 0 3 g.1 * (1 ^ 2 * 0) = cf 1 2 g.1 * (cf 1 2 g.1)⁻¹ := by ring
          rw [heq, mul_inv_cancel₀ h12]; exact one_ne_zero
    obtain ⟨h, hgh, hh30, hh21⟩ := hstep2
    have hh3 : h ∈ henselMaximalIdeal ^ 3 := (rightEquiv_mem_max_pow hgh 3).mp hg3
    obtain ⟨w, hhw, e3, e2, e1, _⟩ :=
      apply_lin_hom3 hh3 (a := 1) (b := -(2 : ℂ)⁻¹ * cf 1 2 h.1 * ((cf 2 1 h.1)⁻¹) ^ 2)
        (c := 0) (d := (cf 2 1 h.1)⁻¹) (by simp [hh21])
    refine ⟨w, cf 0 3 w.1, rightEquiv_trans (rightEquiv_trans hfg hgh) hhw, ?_, ?_, ?_, rfl⟩
    · rw [e3, hh30]; ring
    · rw [e2, hh30]; field_simp [hh21]; ring
    · rw [e1, hh30]
      set u := cf 2 1 h.1
      set v := cf 1 2 h.1
      have heq : 3 * 0 * (1 * (-(2 : ℂ)⁻¹ * v * u⁻¹ ^ 2) ^ 2) +
          u * ((-(2 : ℂ)⁻¹ * v * u⁻¹ ^ 2) ^ 2 * 0 +
            2 * 1 * (-(2 : ℂ)⁻¹ * v * u⁻¹ ^ 2) * u⁻¹) +
          v * (1 * u⁻¹ ^ 2 + 2 * (-(2 : ℂ)⁻¹ * v * u⁻¹ ^ 2) * 0 * u⁻¹) +
          3 * cf 0 3 h.1 * (0 * u⁻¹ ^ 2) =
          v * u⁻¹ ^ 2 * (1 - u * u⁻¹) := by ring
      rw [heq, mul_inv_cancel₀ hh21, sub_self, mul_zero]

lemma normalForm_D {f : Ah} (hiso : IsIsolatedSingularity f) (hf3 : f ∈ henselMaximalIdeal ^ 3)
    (hne : ∃ u v, u + v = 3 ∧ cf u v f.1 ≠ 0) (hnc : ¬IsCube3 f.1) :
    ∃ (n : ℕ) (hn : 4 ≤ n), RightEquiv f (ADEType.D n hn).normalForm := by
  obtain ⟨g, _, hfg, hg30, hg21, hg12, _⟩ := (cubic_jet_reduce hf3 hne).2 hnc
  have hg3 : g ∈ henselMaximalIdeal ^ 3 := (rightEquiv_mem_max_pow hfg 3).mp hf3
  have hgord := (mem_henselMaximalIdeal_pow_iff 3 g).mp hg3
  have hgne : g.1 ≠ 0 := fun h => one_ne_zero (by rw [← hg21, h, cf_zero])
  let h₀ : ℂ := -cf 4 0 g.1
  let ψ₀ : Fin 2 → P2 := ![yP, yP ^ 2 * (cP h₀ + xP)]
  have hψ₀ : ∀ i, cc (ψ₀ i) = 0 :=
    cc_pair cc_yP (by rw [cc_mul, cc_pow, cc_yP]; norm_num)
  have hψ₀_0 : ∀ u v, 0 * u + 1 * v < 1 → cf u v (ψ₀ 0) = 0 := fun u v h => by
    have hv0 : v = 0 := by omega
    subst hv0; simp only [ψ₀, Matrix.cons_val_zero, cf_yP]; exact if_neg (by omega)
  have hψ₀_1 : ∀ u v, 0 * u + 1 * v < 2 → cf u v (ψ₀ 1) = 0 := fun u v h => by
    simp only [ψ₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [cf_yP_pow_mul, if_neg (by omega)]
  have hg_w : ∀ u v, 1 * u + 2 * v < 4 → cf u v g.1 = 0 := fun u v huv => by
    by_cases hlt : u + v < 3
    · exact hgord u v hlt
    · have h30' : u = 3 ∧ v = 0 := by omega
      rcases h30' with ⟨rfl, rfl⟩; exact hg30
  have hdiv : ∀ a b, b < 4 → cf a b (subP ψ₀ g.1) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 1) (v₁ := 2) le_rfl (by omega)
      hψ₀_0 hψ₀_1 hg_w (by omega)
  have hb4 : ∀ a ≤ 1, cf a 4 (subP ψ₀ g.1) =
      cf a 4 (yP ^ 4 * (cP h₀ + xP) + cP (cf 4 0 g.1) * yP ^ 4) := by
    intro a _
    let G₁ : P2 := xP ^ 2 * yP + cP (cf 4 0 g.1) * xP ^ 4
    have hrem : ∀ u v, 1 * u + 2 * v < 5 → cf u v (g.1 - G₁) = 0 := by
      intro u v huv
      have hx4 : cf u v (xP ^ 4) = if u = 4 ∧ v = 0 then 1 else 0 := by simpa using cf_monomial u v 4 0
      have hxy : cf u v (xP ^ 2 * yP) = if u = 2 ∧ v = 1 then 1 else 0 := by simpa using cf_monomial u v 2 1
      by_cases hw4 : 1 * u + 2 * v < 4
      · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hg_w u v hw4, hx4, hxy]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      · have hcs : (u = 4 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := by omega
        rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hx4, hxy]; norm_num
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hx4, hxy, hg21]; norm_num
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hx4, hxy, hgord 0 2 (by omega)]; norm_num
    have hdiff := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 1) (v₁ := 2) le_rfl (by omega)
      hψ₀_0 hψ₀_1 hrem (a := a) (b := 4) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hdiff; rw [hdiff]
    have heqG : subP ψ₀ G₁ = yP ^ 4 * (cP h₀ + xP) + cP (cf 4 0 g.1) * yP ^ 4 := by
      simp only [G₁, subP_add hψ₀, subP_mul hψ₀, subP_pow hψ₀, subP_cP hψ₀, subP_xP hψ₀,
        subP_yP hψ₀]
      change yP ^ 2 * (yP ^ 2 * (cP h₀ + xP)) + cP (cf 4 0 g.1) * yP ^ 4 = _
      ring
    rw [heqG]
  have hval : cf 0 4 (subP ψ₀ g.1) = 0 := by
    rw [hb4 0 (by omega), cf_add, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_add, cf_cP, cf_xP,
      cf_cP_mul, show cf 0 4 (yP ^ 4) = 1 by simpa using cf_monomial 0 4 0 4]
    simp [h₀]
  have hder : cf 1 4 (subP ψ₀ g.1) ≠ 0 := by
    rw [hb4 1 le_rfl, cf_add, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_add, cf_cP, cf_xP,
      cf_cP_mul, show cf 1 4 (yP ^ 4) = 0 by simpa using cf_monomial 1 4 0 4]
    norm_num
  obtain ⟨η, hηA, hsη, _, hvan⟩ :=
    exists_alg_ift_X g.2 hgne (k := 2) (r := 4) (by omega) h₀ hdiv hval hder
  let ζ : P2 := xP ^ 2 * η
  have hζA : ζ ∈ Ah := Ah.mul_mem (Ah.pow_mem xP_mem_Ah 2) hηA
  have hccζ : cc ζ = 0 := by rw [cc_mul, cc_pow, cc_xP]; norm_num
  have hsζ : sliceX ζ = ζ := (sliceX_eq_iff ζ).mpr fun a b hb => by
    dsimp only [ζ]; rw [cf_xP_pow_mul]
    split_ifs
    · exact (sliceX_eq_iff η).mp hsη _ b hb
    · rfl
  have hshY := isAlgCoord_shiftY hζA hccζ hsζ
  let g₁ : P2 := subP ![xP, yP + ζ] g.1
  have hg₁A : g₁ ∈ Ah := subP_mem_Ah hshY g.2
  have hg₁_y0 : ∀ a b, b < 1 → cf a b g₁ = 0 := by
    intro a b hb
    have hb0 : b = 0 := by omega
    rw [hb0]
    have hcs := cf_sliceX a 0 g₁; simp only [↓reduceIte] at hcs; rw [← hcs]
    have hsx : sliceX g₁ = 0 := by
      dsimp only [sliceX, g₁]; rw [subP_comp hshY.2.1 cc_sliceX_map]
      have hfun : (fun i => subP ![xP, 0] (![xP, yP + ζ] i)) = ![xP, xP ^ 2 * η] := funext fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · exact subP_xP cc_sliceX_map
        · change subP ![xP, 0] (yP + ζ) = ζ
          rw [subP_add cc_sliceX_map, subP_yP cc_sliceX_map]
          change (0 : P2) + sliceX ζ = ζ; rw [zero_add, hsζ]
      rw [hfun, hvan]
    rw [hsx, cf_zero]
  obtain ⟨q, hg₁q, hcfq, hqA_fn⟩ := div_yP_pow hg₁_y0
  rw [pow_one] at hg₁q
  have hqA : q ∈ Ah := hqA_fn hg₁A
  have hg₁_ord : ∀ a b, a + b < 3 → cf a b g₁ = 0 := fun a b hab =>
    cf_subP_eq_zero_of_ord (m := 1) (k := 3) le_rfl
      (fun i u v huv => by
        have : u = 0 ∧ v = 0 := by omega
        rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hshY.2.1 i)
      hgord (by omega)
  have hq_ord : ∀ a b, a + b < 2 → cf a b q = 0 := fun a b hab => by
    rw [hcfq]; exact hg₁_ord a (b + 1) (by omega)
  have hq20 : cf 2 0 q = 1 := by
    rw [hcfq]; change cf 2 1 (subP ![xP, yP + ζ] g.1) = 1
    rw [cf_subP_eq_jetPoly hshY.2.1 g.1 (N := 4) (by omega), subP_coe hshY.2.1]
    simp only [jetPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      map_add, aeval_monomial_idx, Matrix.cons_val_zero, Matrix.cons_val_one,
      hgord 0 0 (by omega), hgord 1 0 (by omega), hgord 0 1 (by omega),
      hgord 2 0 (by omega), hgord 1 1 (by omega), hgord 0 2 (by omega),
      hg30, hg21, hg12, zero_smul, one_smul, add_zero, pow_zero, pow_one, one_mul, mul_one]
    have hz1 : cf 2 1 (xP ^ 2 * (yP + ζ)) = 1 := by
      rw [mul_add, cf_add, show cf 2 1 (xP ^ 2 * yP) = 1 by simpa using cf_monomial 2 1 2 1,
        show xP ^ 2 * ζ = xP ^ 4 * η by dsimp only [ζ]; ring, cf_xP_pow_mul, if_neg (by omega), add_zero]
    have hz2 : cf 2 1 ((yP + ζ) ^ 3) = 0 :=
      cf_pow_eq_zero_of_wt (w₀ := 1) (w₁ := 2) (m := 2) (k := 3)
        (fun u v h => by
          rw [cf_add, cf_yP, if_neg (by omega), zero_add]; dsimp only [ζ]; rw [cf_xP_pow_mul, if_neg (by omega)])
        (by omega)
    change cf 2 1 (cf 0 3 g.1 • (yP + ζ) ^ 3 + xP ^ 2 * (yP + ζ)) = 1
    rw [cf_add, cf_smul, hz1, hz2, mul_zero, zero_add]
  obtain ⟨ξ, r, u, hξA, hsξ, hccξ, hrA, hsr, hr_ord, huA, hccu, hqsplit⟩ :=
    splitting_lemma_Ah hqA hq_ord (by rw [hq20]; exact one_ne_zero)
  let g₂A : Ah := ⟨yP * (r + xP ^ 2 * u),
    Ah.mul_mem yP_mem_Ah (Ah.add_mem hrA (Ah.mul_mem (Ah.pow_mem xP_mem_Ah 2) huA))⟩
  have hfg₂ : RightEquiv f g₂A := by
    have h1 : RightEquiv g ⟨g₁, hg₁A⟩ := rightEquiv_of_coord hshY rfl
    have hshX := isAlgCoord_shiftX hξA hccξ hsξ
    have h2 : RightEquiv ⟨g₁, hg₁A⟩ g₂A := rightEquiv_of_coord hshX (by
      change subP ![xP + ξ, yP] g₁ = yP * (r + xP ^ 2 * u)
      rw [hg₁q, subP_mul hshX.2.1, subP_yP hshX.2.1, hqsplit]; rfl)
    exact rightEquiv_trans hfg (rightEquiv_trans h1 h2)
  have hg₂_iso : IsIsolatedSingularity g₂A := isIsolated_of_rightEquiv hfg₂ hiso
  have hr_ne : r ≠ 0 := by
    intro hr0
    refine not_finite_quotient_of_le_span_xP ?_ hg₂_iso.2
    rw [jacobianIdeal, Ideal.span_le]
    have hleib : ∀ (k : Fin 2) (a b : P2), pd k (a * b) = a * pd k b + b * pd k a := fun k a b => by
      simp [pd, smul_eq_mul, (MvPowerSeries.pderiv ℂ k).leibniz a b]
    rintro _ (rfl | rfl)
    · change pd 0 (yP * (r + xP ^ 2 * u)) ∈ Ideal.span {xP}
      rw [hr0, zero_add, pow_two, mul_assoc xP, hleib, hleib, hleib,
        show pd 0 xP = 1 from MvPowerSeries.pderiv_X_self,
        show pd 0 yP = 0 from MvPowerSeries.pderiv_X_of_ne (fun h : (1 : Fin 2) = 0 => by cases h)]
      exact Ideal.mem_span_singleton'.mpr ⟨yP * (xP * pd 0 u + 2 * u), by ring⟩
    · change pd 1 (yP * (r + xP ^ 2 * u)) ∈ Ideal.span {xP}
      rw [hr0, zero_add, pow_two, mul_assoc xP, hleib, hleib, hleib,
        show pd 1 yP = 1 from MvPowerSeries.pderiv_X_self,
        show pd 1 xP = 0 from MvPowerSeries.pderiv_X_of_ne Fin.zero_ne_one]
      exact Ideal.mem_span_singleton'.mpr ⟨xP * (u + yP * pd 1 u), by ring⟩
  obtain ⟨m, v, hvA, _, hccv, _, hreq⟩ := exists_ord_sliceY hrA hsr hr_ne
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h0 := hr_ord m (by omega)
    have hcm : cf 0 m r = cc v := by
      rw [hreq, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_zero_zero]
    exact hccv (hcm.symm.trans h0)
  let n : ℕ := m + 2
  have hn : 4 ≤ n := by omega
  obtain ⟨s, hsA, hccs, hs2⟩ :=
    exists_root_Ah huA (by rw [hccu, hq20]; exact one_ne_zero) (m := 2) (by omega)
  obtain ⟨w, hwA, hccw, hwm⟩ := exists_root_Ah hvA hccv (m := 2 * (n - 1)) (by omega)
  obtain ⟨wi, hwiA, hccwi, hwwi⟩ := inv_mem_Ah hwA hccw
  let ψ : Fin 2 → P2 := ![xP * (s * wi), yP * w ^ 2]
  have hψ : IsAlgCoord ψ := by
    refine ⟨fun i => by
        fin_cases i
        · exact Ah.mul_mem xP_mem_Ah (Ah.mul_mem hsA hwiA)
        · exact Ah.mul_mem yP_mem_Ah (Ah.pow_mem hwA 2),
      cc_pair (by rw [cc_mul, cc_xP, zero_mul]) (by rw [cc_mul, cc_yP, zero_mul]), ?_⟩
    have h00 : cf 1 0 (xP * (s * wi)) = cc s * cc wi := by
      have := cf_xP_pow_mul 1 1 0 (s * wi); rw [pow_one] at this; simpa [cf_zero_zero, cc_mul] using this
    have h01 : cf 0 1 (xP * (s * wi)) = 0 := by
      have := cf_xP_pow_mul 1 0 1 (s * wi); rw [pow_one] at this; simpa using this
    have h10 : cf 1 0 (yP * w ^ 2) = 0 := by
      have := cf_yP_pow_mul 1 1 0 (w ^ 2); rw [pow_one] at this; simpa using this
    have h11 : cf 0 1 (yP * w ^ 2) = cc w ^ 2 := by
      have := cf_yP_pow_mul 1 0 1 (w ^ 2); rw [pow_one] at this; simpa [cf_zero_zero, cc_pow] using this
    simp only [jacDet, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h00, h01, h10, h11, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero hccs (by rw [hccwi]; exact inv_ne_zero hccw)) (pow_ne_zero 2 hccw)
  refine ⟨n, hn, rightEquiv_trans hfg₂ (rightEquiv_of_coord_symm hψ ?_)⟩
  rw [normalForm_D_val, subP_add hψ.2.1, subP_mul hψ.2.1, subP_pow hψ.2.1, subP_pow hψ.2.1,
    subP_xP hψ.2.1, subP_yP hψ.2.1]
  simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (xP * (s * wi)) ^ 2 * (yP * w ^ 2) + (yP * w ^ 2) ^ (n - 1) = yP * (r + xP ^ 2 * u)
  have h1 : (xP * (s * wi)) ^ 2 * (yP * w ^ 2) = yP * (xP ^ 2 * u) := by
    calc (xP * (s * wi)) ^ 2 * (yP * w ^ 2) = yP * (xP ^ 2 * (s ^ 2 * (w * wi) ^ 2)) := by ring
      _ = yP * (xP ^ 2 * u) := by rw [hs2, hwwi, one_pow, mul_one]
  have h2 : (yP * w ^ 2) ^ (n - 1) = yP * r := by
    rw [mul_pow, ← pow_mul, hwm, hreq, show n - 1 = m + 1 by omega, pow_succ']; ring
  rw [h1, h2]; ring

/-! #### Unified `E_6` (`m = 4`) and `E_8` (`m = 5`) algebraic normal form -/

lemma exists_E6_E8_shift {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5)
    (h30 : cf 3 0 f.1 = 1) (h0m : cf 0 m f.1 = 1)
    (hwt_lt : ∀ a b, m * a + 3 * b < 3 * m → cf a b f.1 = 0) :
    ∃ η : P2, η ∈ Ah ∧ sliceY η = η ∧
      subP ![yP ^ 2 * η, yP]
        (cP (m : ℂ) * (f.1 * pd 0 (pd 0 f.1)) -
          cP ((m - 1 : ℕ) : ℂ) * (pd 0 f.1 * pd 0 f.1)) = 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hm with rfl | rfl <;> omega)
  let fx : P2 := pd 0 f.1
  let fxx : P2 := pd 0 fx
  let G : P2 := cP (m : ℂ) * (f.1 * fxx) - cP ((m - 1 : ℕ) : ℂ) * (fx * fx)
  have hfxA : fx ∈ Ah := pderiv_mem_Ah 0 f.2
  have hfxxA : fxx ∈ Ah := pderiv_mem_Ah 0 hfxA
  have hGA : G ∈ Ah :=
    Ah.sub_mem (Ah.mul_mem (cP_mem_Ah _) (Ah.mul_mem f.2 hfxxA))
      (Ah.mul_mem (cP_mem_Ah _) (Ah.mul_mem hfxA hfxA))
  have hGne : G ≠ 0 := by
    intro hG0
    have hc : cf 1 m G = 0 := by rw [hG0, cf_zero]
    have h1 : cf 1 m (f.1 * fxx) = 6 := by
      rw [cf_mul]
      have hterm : ∀ p ∈ Finset.antidiagonal 1, ∀ q ∈ Finset.antidiagonal m,
          cf p.1 q.1 f.1 * cf p.2 q.2 fxx = if p.1 = 0 ∧ q.1 = m then 6 else 0 := by
        intro p hp q hq; rw [Finset.mem_antidiagonal] at hp hq
        by_cases hpm : p.1 = 0 ∧ q.1 = m
        · rw [if_pos hpm, hpm.1, hpm.2, show p.2 = 1 by omega, show q.2 = 0 by omega, h0m, one_mul]
          simp only [fxx, fx, cf_pd_zero, h30]; norm_num
        · rw [if_neg hpm]
          by_cases hf0 : m * p.1 + 3 * q.1 < 3 * m
          · rw [hwt_lt p.1 q.1 hf0, zero_mul]
          · have hp2 : p.2 = 0 := by rcases hm with rfl | rfl <;> omega
            rw [hp2]; simp only [fxx, fx, cf_pd_zero]
            rw [hwt_lt 2 q.2 (by rcases hm with rfl | rfl <;> omega), mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm p hp q hq,
        Finset.sum_eq_single (0, 1)]
      · rw [Finset.sum_eq_single (m, 0)]
        · simp
        · intro q hq hne; rw [Finset.mem_antidiagonal] at hq; exact if_neg fun h => hne (Prod.ext h.2 (by omega))
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) h
      · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
        exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hne (Prod.ext h.1 (by omega))
      · simp
    have h2 : cf 1 m (fx * fx) = 0 := by
      rw [cf_mul]
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_antidiagonal] at hp hq
      have hlt : m * (p.1 + 1) + 3 * q.1 < 3 * m ∨ m * (p.2 + 1) + 3 * q.2 < 3 * m := by
        rcases hm with rfl | rfl <;> omega
      rcases hlt with h | h
      · simp only [fx, cf_pd_zero, hwt_lt _ _ h, mul_zero, zero_mul]
      · simp only [fx, cf_pd_zero, hwt_lt _ _ h, mul_zero]
    simp only [G, cf_sub, cf_cP_mul, h1, h2, mul_zero, sub_zero] at hc
    exact mul_ne_zero hmC (by norm_num) hc
  let c1 : ℂ := cf 1 (m - 1) f.1
  let d2 : ℂ := cf 2 2 f.1
  let h₀ : ℂ := if m = 4 then (3 * c1 ^ 2 - 8 * d2) / 24 else -d2 / 3
  let ψ₀ : Fin 2 → P2 := ![yP ^ 2 * (cP h₀ + xP), yP]
  have hψ₀ : ∀ i, cc (ψ₀ i) = 0 :=
    cc_pair (by rw [cc_mul, cc_pow, cc_yP]; norm_num) cc_yP
  have hψ₀_0 : ∀ a b, 0 * a + 1 * b < 2 → cf a b (ψ₀ 0) = 0 := fun a b h => by
    simp only [ψ₀, Matrix.cons_val_zero]; rw [cf_yP_pow_mul, if_neg (by omega)]
  have hψ₀_1 : ∀ a b, 0 * a + 1 * b < 1 → cf a b (ψ₀ 1) = 0 := fun a b h => by
    have hb0 : b = 0 := by omega
    subst hb0; simp only [ψ₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, cf_yP]
    exact if_neg (by omega)
  have hf_ord : ∀ a b, b < m → cf a b (subP ψ₀ f.1) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 (M := m) (fun u v _ => hwt_lt u v (by rcases hm with rfl | rfl <;> omega)) (by omega)
  have hf_m : ∀ a, cf a m (subP ψ₀ f.1) = if a = 0 then 1 else 0 := by
    intro a
    have hrem : ∀ u v, 2 * u + 1 * v < m + 1 → cf u v (f.1 - yP ^ m) = 0 := fun u v _ => by
      by_cases heq : u = 0 ∧ v = m
      · rw [heq.1, heq.2, cf_sub, h0m,
          show cf 0 m (yP ^ m) = 1 by simpa using cf_monomial 0 m 0 m, sub_self]
      · rw [cf_sub, hwt_lt u v (by rcases hm with rfl | rfl <;> omega),
          show cf u v (yP ^ m) = 0 by simpa [heq] using cf_monomial u v 0 m, sub_zero]
    have hd := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 hrem (a := a) (b := m) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hd
    rw [hd, subP_pow hψ₀, subP_yP hψ₀]; simpa [ψ₀] using cf_monomial a m 0 m
  have hfx_ord : ∀ a b, b < m - 1 → cf a b (subP ψ₀ fx) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 (M := m - 1) (fun u v _ => by
        simp only [fx, cf_pd_zero]
        rw [hwt_lt (u + 1) v (by rcases hm with rfl | rfl <;> omega), mul_zero]) (by omega)
  have hfx_4 : m = 4 → ∀ a, cf a 3 (subP ψ₀ fx) = if a = 0 then c1 else 0 := by
    rintro rfl a
    have hrem : ∀ u v, 2 * u + 1 * v < 4 → cf u v (fx - cP c1 * yP ^ 3) = 0 := fun u v _ => by
      have hy : cf u v (yP ^ 3) = if u = 0 ∧ v = 3 then 1 else 0 := by simpa using cf_monomial u v 0 3
      by_cases heq : u = 0 ∧ v = 3
      · rcases heq with ⟨rfl, rfl⟩
        simp only [fx, cf_sub, cf_cP_mul, cf_pd_zero, hy, c1]; norm_num
      · rw [cf_sub, cf_cP_mul, hy, if_neg heq, mul_zero, sub_zero]
        simp only [fx, cf_pd_zero]; rw [hwt_lt (u + 1) v (by omega), mul_zero]
    have hd := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 hrem (a := a) (b := 3) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hd
    rw [hd, subP_mul hψ₀, subP_cP hψ₀, subP_pow hψ₀, subP_yP hψ₀, cf_cP_mul]
    have hy : cf a 3 (yP ^ 3) = if a = 0 then 1 else 0 := by simpa using cf_monomial a 3 0 3
    simp [ψ₀, hy]
  have hfxx_ord : ∀ a b, b < 2 → cf a b (subP ψ₀ fxx) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 (M := 2) (fun u v _ => by
        simp only [fxx, fx, cf_pd_zero]
        rw [hwt_lt (u + 2) v (by rcases hm with rfl | rfl <;> omega), mul_zero, mul_zero]) (by omega)
  have hfxx_2 : ∀ a ≤ 1, cf a 2 (subP ψ₀ fxx) = if a = 0 then 6 * h₀ + 2 * d2 else 6 := by
    intro a ha
    let H₁ : P2 := cP 6 * xP + cP (2 * d2) * yP ^ 2
    have hrem : ∀ u v, 2 * u + 1 * v < 3 → cf u v (fxx - H₁) = 0 := fun u v _ => by
      have : (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [H₁, fxx, fx, cf_sub, cf_add, cf_cP_mul, cf_pd_zero, cf_xP,
          show cf 0 0 (yP ^ 2) = 0 by simpa using cf_monomial 0 0 0 2,
          hwt_lt 2 0 (by rcases hm with rfl | rfl <;> omega)]; norm_num
      · simp only [H₁, fxx, fx, cf_sub, cf_add, cf_cP_mul, cf_pd_zero, cf_xP,
          show cf 0 1 (yP ^ 2) = 0 by simpa using cf_monomial 0 1 0 2,
          hwt_lt 2 1 (by rcases hm with rfl | rfl <;> omega)]; norm_num
      · simp only [H₁, fxx, fx, cf_sub, cf_add, cf_cP_mul, cf_pd_zero, cf_xP,
          show cf 0 2 (yP ^ 2) = 1 by simpa using cf_monomial 0 2 0 2, d2]; norm_num
      · simp only [H₁, fxx, fx, cf_sub, cf_add, cf_cP_mul, cf_pd_zero, cf_xP,
          show cf 1 0 (yP ^ 2) = 0 by simpa using cf_monomial 1 0 0 2, h30]; norm_num
    have hd := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 hrem (a := a) (b := 2) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hd; rw [hd]
    simp only [H₁, subP_add hψ₀, subP_mul hψ₀, subP_cP hψ₀, subP_pow hψ₀, subP_xP hψ₀,
      subP_yP hψ₀, ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      cf_add, cf_cP_mul, cf_yP_pow_mul, le_rfl, ↓reduceIte, Nat.sub_self, cf_cP, cf_xP]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp [show cf 0 2 (yP ^ 2) = 1 by simpa using cf_monomial 0 2 0 2]
    · simp [show cf 1 2 (yP ^ 2) = 0 by simpa using cf_monomial 1 2 0 2]
  have hG_div : ∀ a b, b < m + 2 → cf a b (subP ψ₀ G) = 0 := fun a b hb => by
    simp only [G, subP_sub hψ₀, subP_mul hψ₀, subP_cP hψ₀, cf_sub, cf_cP_mul]
    rw [cf_mul_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (m := m) (n := 2)
          (fun u v h => hf_ord u v (by omega)) (fun u v h => hfxx_ord u v (by omega)) (by omega),
        cf_mul_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (m := m - 1) (n := m - 1)
          (fun u v h => hfx_ord u v (by omega)) (fun u v h => hfx_ord u v (by omega))
          (by rcases hm with rfl | rfl <;> omega), mul_zero, mul_zero, sub_zero]
  have hG_m2 : ∀ a ≤ 1, cf a (m + 2) (subP ψ₀ G) =
      (m : ℂ) * (if a = 0 then 6 * h₀ + 2 * d2 else 6) -
      if m = 4 ∧ a = 0 then 3 * c1 ^ 2 else 0 := by
    intro a ha
    simp only [G, subP_sub hψ₀, subP_mul hψ₀, subP_cP hψ₀, cf_sub, cf_cP_mul]
    have h1 : cf a (m + 2) (subP ψ₀ f.1 * subP ψ₀ fxx) =
        if a = 0 then 6 * h₀ + 2 * d2 else 6 := by
      rw [cf_mul]
      have hq : ∀ p ∈ Finset.antidiagonal a, ∀ q ∈ Finset.antidiagonal (m + 2),
          cf p.1 q.1 (subP ψ₀ f.1) * cf p.2 q.2 (subP ψ₀ fxx) =
            if p.1 = 0 ∧ q.1 = m then cf a 2 (subP ψ₀ fxx) else 0 := by
        intro p hp q hq; rw [Finset.mem_antidiagonal] at hp hq
        by_cases hq1 : q.1 < m
        · rw [hf_ord p.1 q.1 hq1, zero_mul, if_neg (by omega)]
        · by_cases hq2 : q.2 < 2
          · rw [hfxx_ord p.2 q.2 hq2, mul_zero, if_neg (by omega)]
          · rw [show q.1 = m by omega, show q.2 = 2 by omega, hf_m p.1]
            by_cases hp1 : p.1 = 0
            · simp [hp1, show p.2 = a by omega]
            · simp [hp1]
      rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hqm => hq p hp q hqm,
        Finset.sum_eq_single (0, a)]
      · rw [Finset.sum_eq_single (m, 2)]
        · simp [hfxx_2 a ha]
        · intro q hq' hne; rw [Finset.mem_antidiagonal] at hq'; exact if_neg fun h => hne (Prod.ext h.2 (by omega))
        · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
      · intro p hp' hne; rw [Finset.mem_antidiagonal] at hp'
        exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hne (Prod.ext h.1 (by omega))
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add a)) h
    have h2 : ((m - 1 : ℕ) : ℂ) * cf a (m + 2) (subP ψ₀ fx * subP ψ₀ fx) =
        if m = 4 ∧ a = 0 then 3 * c1 ^ 2 else 0 := by
      rcases hm with rfl | rfl
      · norm_num; rw [cf_mul]
        have hq : ∀ p ∈ Finset.antidiagonal a, ∀ q ∈ Finset.antidiagonal 6,
            cf p.1 q.1 (subP ψ₀ fx) * cf p.2 q.2 (subP ψ₀ fx) =
              if p.1 = 0 ∧ p.2 = 0 ∧ q.1 = 3 then c1 ^ 2 else 0 := by
          intro p hp q hq; rw [Finset.mem_antidiagonal] at hp hq
          by_cases hq1 : q.1 < 3
          · rw [hfx_ord p.1 q.1 hq1, zero_mul, if_neg (by omega)]
          · by_cases hq2 : q.2 < 3
            · rw [hfx_ord p.2 q.2 hq2, mul_zero, if_neg (by omega)]
            · rw [show q.1 = 3 by omega, show q.2 = 3 by omega, hfx_4 rfl p.1, hfx_4 rfl p.2]
              by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [hp1, hp2, pow_two]
        rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hqm => hq p hp q hqm]
        by_cases ha0 : a = 0
        · subst ha0; simp only [↓reduceIte]
          rw [Finset.sum_eq_single (0, 0)]
          · rw [Finset.sum_eq_single (3, 3)]
            · simp
            · intro q hq' hne; rw [Finset.mem_antidiagonal] at hq'; exact if_neg fun h => hne (Prod.ext h.2.2 (by omega))
            · simp
          · intro p _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hne (Prod.ext h.1 h.2.1)
          · simp
        · simp only [ha0, ↓reduceIte]
          rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun _ _ => by
            rw [Finset.mem_antidiagonal] at hp; exact if_neg (by omega), mul_zero]
      · have h0 : cf a 7 (subP ψ₀ fx * subP ψ₀ fx) = 0 :=
          cf_mul_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (m := 4) (n := 4)
            (fun u v h => hfx_ord u v (by omega)) (fun u v h => hfx_ord u v (by omega)) (by omega)
        simp [h0]
    rw [h1, h2]
  have hG_val : cf 0 (m + 2) (subP ψ₀ G) = 0 := by
    rw [hG_m2 0 (by omega)]; rcases hm with rfl | rfl <;> (simp [h₀]; ring)
  have hG_der : cf 1 (m + 2) (subP ψ₀ G) ≠ 0 := by
    rw [hG_m2 1 le_rfl]; rcases hm with rfl | rfl <;> norm_num
  obtain ⟨η, hηA, hsη, _, hGvan⟩ :=
    exists_alg_ift_Y hGA hGne (k := 2) (r := m + 2) (by omega) h₀ hG_div hG_val hG_der
  exact ⟨η, hηA, hsη, hGvan⟩

lemma exists_E6_E8_v {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5) (hmC : (m : ℂ) ≠ 0)
    (hwt_lt : ∀ a b, m * a + 3 * b < 3 * m → cf a b f.1 = 0)
    {ξ : P2} (hξA : ξ ∈ Ah) (hccξ : cc ξ = 0) (hsξ : sliceY ξ = ξ)
    (hξ_w : ∀ a b, 0 * a + 1 * b < 2 → cf a b ξ = 0)
    (hy_w : ∀ a b, 0 * a + 1 * b < 1 → cf a b yP = 0)
    (_hcc_ξ : ∀ i, cc (![ξ, yP] i) = 0)
    (hfxA : pd 0 f.1 ∈ Ah) {uY : P2} (huYA : uY ∈ Ah) (hsuY : sliceY uY = uY) (hccuY : cc uY = 1) :
    ∃ v : P2, v ∈ Ah ∧ sliceY v = v ∧
      subP ![ξ, yP] (pd 0 f.1) = yP ^ (m - 1) * (cP (m : ℂ) * uY ^ (m - 1) * v) := by
  have hfxξ_ord : ∀ b < m - 1, cf 0 b (subP ![ξ, yP] (pd 0 f.1)) = 0 := fun b hb =>
    cf_subP_eq_zero_of_wt (ψ := ![ξ, yP]) (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hξ_w hy_w (M := m - 1) (fun u v huv => by
        rw [cf_pd_zero, hwt_lt (u + 1) v (by rcases hm with rfl | rfl <;> omega), mul_zero])
      (by omega)
  have hfxξA : subP ![ξ, yP] (pd 0 f.1) ∈ Ah := subP_sliceY_mem_Ah hξA hccξ hsξ hfxA
  have hsfxξ : sliceY (subP ![ξ, yP] (pd 0 f.1)) = subP ![ξ, yP] (pd 0 f.1) :=
    sliceY_subP_sliceY hccξ hsξ (pd 0 f.1)
  generalize subP ![ξ, yP] (pd 0 f.1) = fxξ at hfxξ_ord hfxξA hsfxξ ⊢
  obtain ⟨B, hfxξ_eq, hsB, _, hBA_fn⟩ := div_yP_pow_sliceY hsfxξ hfxξ_ord
  have hBA : B ∈ Ah := hBA_fn hfxξA
  obtain ⟨ui, huiA, _, huui⟩ :=
    inv_mem_Ah (Ah.mul_mem (cP_mem_Ah (m : ℂ)) (Ah.pow_mem huYA (m - 1)))
      (by rw [cc_mul, cc_pow, hccuY, one_pow, mul_one]; exact hmC)
  have hsv : sliceY (B * sliceY ui) = B * sliceY ui := by
    rw [sliceY_mul, hsB, sliceY_idem]
  have hsui : (cP (m : ℂ) * uY ^ (m - 1)) * sliceY ui = 1 := by
    have h0 := congrArg sliceY huui
    rwa [sliceY_mul, sliceY_mul, sliceY_cP, sliceY_pow, hsuY, sliceY_one] at h0
  refine ⟨B * sliceY ui, Ah.mul_mem hBA (sliceY_mem_Ah huiA), hsv, ?_⟩
  have hmv : cP (m : ℂ) * uY ^ (m - 1) * (B * sliceY ui) = B := by
    calc cP (m : ℂ) * uY ^ (m - 1) * (B * sliceY ui)
        = B * ((cP (m : ℂ) * uY ^ (m - 1)) * sliceY ui) := by ring
      _ = B := by rw [hsui, mul_one]
  rw [hmv, ← hfxξ_eq]

lemma exists_E6_E8_uv {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5)
    (_h30 : cf 3 0 f.1 = 1) (h0m : cf 0 m f.1 = 1)
    (hwt_lt : ∀ a b, m * a + 3 * b < 3 * m → cf a b f.1 = 0)
    (η : P2) (hηA : η ∈ Ah) (hsη : sliceY η = η) :
    ∃ uY v : P2, uY ∈ Ah ∧ sliceY uY = uY ∧ cc uY = 1 ∧
      (yP * uY) ^ m = subP ![yP ^ 2 * η, yP] f.1 ∧
      v ∈ Ah ∧ sliceY v = v ∧
      subP ![yP ^ 2 * η, yP] (pd 0 f.1) = yP ^ (m - 1) * (cP (m : ℂ) * uY ^ (m - 1) * v) := by
  have hm_pos : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let fx : P2 := pd 0 f.1
  have hfxA : fx ∈ Ah := pderiv_mem_Ah 0 f.2
  let ξ : P2 := yP ^ 2 * η
  have hξA : ξ ∈ Ah := Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hηA
  have hccξ : cc ξ = 0 := by rw [cc_mul, cc_pow, cc_yP]; norm_num
  have hsξ : sliceY ξ = ξ := (sliceY_eq_iff ξ).mpr fun a b ha => by
    dsimp only [ξ]; rw [cf_yP_pow_mul]
    split_ifs
    · exact (sliceY_eq_iff η).mp hsη a _ ha
    · rfl
  have hξ_w : ∀ a b, 0 * a + 1 * b < 2 → cf a b ξ = 0 := fun a b h => by
    dsimp only [ξ]; rw [cf_yP_pow_mul, if_neg (by omega)]
  have hy_w : ∀ a b, 0 * a + 1 * b < 1 → cf a b yP = 0 := fun a b h => by
    have hb0 : b = 0 := by omega
    subst hb0; rw [cf_yP, if_neg (by omega)]
  have hcc_ξ : ∀ i, cc (![ξ, yP] i) = 0 := cc_pair hccξ cc_yP
  let fξ : P2 := subP ![ξ, yP] f.1
  have hfξA : fξ ∈ Ah := subP_sliceY_mem_Ah hξA hccξ hsξ f.2
  have hsfξ : sliceY fξ = fξ := sliceY_subP_sliceY hccξ hsξ f.1
  have hfξ_ord : ∀ b < m, cf 0 b fξ = 0 := fun b hb =>
    cf_subP_eq_zero_of_wt (ψ := ![ξ, yP]) (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hξ_w hy_w (M := m) (fun u v _ => hwt_lt u v (by rcases hm with rfl | rfl <;> omega)) (by omega)
  have hfξ_m : cf 0 m fξ = 1 := by
    have hrem : ∀ u v, 2 * u + 1 * v < m + 1 → cf u v (f.1 - yP ^ m) = 0 := fun u v _ => by
      by_cases heq : u = 0 ∧ v = m
      · rw [heq.1, heq.2, cf_sub, h0m,
          show cf 0 m (yP ^ m) = 1 by simpa using cf_monomial 0 m 0 m, sub_self]
      · rw [cf_sub, hwt_lt u v (by rcases hm with rfl | rfl <;> omega),
          show cf u v (yP ^ m) = 0 by simpa [heq] using cf_monomial u v 0 m, sub_zero]
    have hd := cf_subP_eq_zero_of_wt (ψ := ![ξ, yP]) (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hξ_w hy_w hrem (a := 0) (b := m) (by omega)
    rw [subP_sub hcc_ξ, cf_sub, sub_eq_zero] at hd
    rw [hd, subP_pow hcc_ξ, subP_yP hcc_ξ]; change cf 0 m (yP ^ m) = 1; simpa using cf_monomial 0 m 0 m
  have huY_ex : ∃ uY : P2, uY ∈ Ah ∧ sliceY uY = uY ∧ cc uY = 1 ∧ (yP * uY) ^ m = fξ := by
    generalize hfξ_g : fξ = g at hfξA hsfξ hfξ_ord hfξ_m ⊢
    obtain ⟨A, hg_eq, hsA_sl, hccA, hAA_fn⟩ := div_yP_pow_sliceY hsfξ hfξ_ord
    rw [hfξ_m] at hccA
    obtain ⟨u, huA, hccu, hum⟩ := exists_root_one_Ah (hAA_fn hfξA) hccA hm_pos
    have hsuY : sliceY (sliceY u) = sliceY u := sliceY_idem u
    have hccuY : cc (sliceY u) = 1 := by
      rw [← cf_zero_zero, cf_sliceY, if_pos rfl, cf_zero_zero, hccu]
    have huYm : (sliceY u) ^ m = A := by rw [← sliceY_pow, hum, hsA_sl]
    exact ⟨sliceY u, sliceY_mem_Ah huA, hsuY, hccuY, by rw [mul_pow, huYm, ← hg_eq]⟩
  obtain ⟨uY, huYA, hsuY, hccuY, huYeq⟩ := huY_ex
  obtain ⟨v, hvA, hsv, hveq⟩ :=
    exists_E6_E8_v hm hmC hwt_lt hξA hccξ hsξ hξ_w hy_w hcc_ξ hfxA huYA hsuY hccuY
  exact ⟨uY, v, huYA, hsuY, hccuY, huYeq, hvA, hsv, hveq⟩

lemma exists_E6_E8_jet {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5)
    (h30 : cf 3 0 f.1 = 1) (h0m : cf 0 m f.1 = 1)
    (hwt : ∀ a b, m * a + 3 * b ≤ 3 * m → (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = m) ∨ cf a b f.1 = 0) :
    ∃ ξ φ₁ : P2, ξ ∈ Ah ∧ cc ξ = 0 ∧ sliceY ξ = ξ ∧ (∀ a b, b < 2 → cf a b ξ = 0) ∧
      φ₁ ∈ Ah ∧ cc φ₁ = 0 ∧ cf 0 1 φ₁ = 1 ∧
      subP ![ξ, yP] (f.1 - φ₁ ^ m) = 0 ∧
      subP ![ξ, yP] (pd 0 (f.1 - φ₁ ^ m)) = 0 ∧
      subP ![ξ, yP] (pd 0 (pd 0 (f.1 - φ₁ ^ m))) = 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hm with rfl | rfl <;> omega)
  have hwt_lt : ∀ a b, m * a + 3 * b < 3 * m → cf a b f.1 = 0 := fun a b h => by
    rcases hwt a b (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · omega
    · omega
    · exact h0
  let fx : P2 := pd 0 f.1
  let fxx : P2 := pd 0 fx
  let G : P2 := cP (m : ℂ) * (f.1 * fxx) - cP ((m - 1 : ℕ) : ℂ) * (fx * fx)
  obtain ⟨η, hηA, hsη, hGvan⟩ := exists_E6_E8_shift hm h30 h0m hwt_lt
  obtain ⟨uY, v, huYA, hsuY, hccuY, hfξ_uY, hvA, hsv, hfxξ_v⟩ :=
    exists_E6_E8_uv hm h30 h0m hwt_lt η hηA hsη
  let ξ : P2 := yP ^ 2 * η
  have hξA : ξ ∈ Ah := Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hηA
  have hccξ : cc ξ = 0 := by rw [cc_mul, cc_pow, cc_yP]; norm_num
  have hsξ : sliceY ξ = ξ := (sliceY_eq_iff ξ).mpr fun a b ha => by
    dsimp only [ξ]; rw [cf_yP_pow_mul]
    split_ifs
    · exact (sliceY_eq_iff η).mp hsη a _ ha
    · rfl
  have hcc_ξ : ∀ i, cc (![ξ, yP] i) = 0 := cc_pair hccξ cc_yP
  let fξ : P2 := subP ![ξ, yP] f.1
  let fxξ : P2 := subP ![ξ, yP] fx
  have hfξ_ne : fξ ≠ 0 := fun h0 => by
    have h1 : (yP * uY) ^ m = 0 := by rw [hfξ_uY, ← h0]
    have h2 : yP * uY = 0 := (pow_eq_zero_iff (by rcases hm with rfl | rfl <;> omega)).mp h1
    have h3 : cf 0 1 (yP * uY) = 0 := by rw [h2, cf_zero]
    have h4 := cf_yP_pow_mul 1 0 1 uY; rw [pow_one] at h4
    rw [h4, if_pos le_rfl, Nat.sub_self, cf_zero_zero, hccuY] at h3
    exact one_ne_zero h3
  let s : P2 := uY - yP * η * v
  have hsA : s ∈ Ah := Ah.sub_mem huYA (Ah.mul_mem (Ah.mul_mem yP_mem_Ah hηA) hvA)
  have hccs : cc s = 1 := by rw [cc_sub, cc_mul, cc_mul, cc_yP, hccuY]; ring
  have hss : sliceY s = s := by
    dsimp only [s, sliceY]
    rw [subP_sub cc_sliceY_map, subP_mul cc_sliceY_map, subP_mul cc_sliceY_map, subP_yP cc_sliceY_map]
    change sliceY uY - yP * sliceY η * sliceY v = _; rw [hsuY, hsη, hsv]
  let φ₁ : P2 := yP * s + xP * v
  have hφ₁A : φ₁ ∈ Ah := Ah.add_mem (Ah.mul_mem yP_mem_Ah hsA) (Ah.mul_mem xP_mem_Ah hvA)
  have hccφ₁ : cc φ₁ = 0 := by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP]; ring
  let H : P2 := f.1 - φ₁ ^ m
  have hHA : H ∈ Ah := Ah.sub_mem f.2 (Ah.pow_mem hφ₁A m)
  have hφ₁_ξ : subP ![ξ, yP] φ₁ = yP * uY := by
    dsimp only [φ₁]
    rw [subP_add hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ, subP_yP hcc_ξ, subP_xP hcc_ξ,
      subP_of_sliceY hcc_ξ rfl hss, subP_of_sliceY hcc_ξ rfl hsv]
    change yP * (uY - yP * η * v) + yP ^ 2 * η * v = yP * uY; ring
  have hH0 : subP ![ξ, yP] H = 0 := by
    dsimp only [H]; rw [subP_sub hcc_ξ, subP_pow hcc_ξ, hφ₁_ξ, hfξ_uY, sub_self]
  have hleib0 : ∀ a b : P2, pd 0 (a * b) = a * pd 0 b + b * pd 0 a := fun a b => by
    simp [pd, smul_eq_mul, (MvPowerSeries.pderiv ℂ 0).leibniz a b]
  have hpd_φ₁ : pd 0 φ₁ = v := by
    dsimp only [φ₁]; rw [pd_add 0, hleib0, hleib0, pd_zero_of_sliceY hss, pd_zero_of_sliceY hsv,
      show pd 0 xP = 1 from MvPowerSeries.pderiv_X_self,
      show pd 0 yP = 0 from MvPowerSeries.pderiv_X_of_ne (fun h : (1 : Fin 2) = 0 => by cases h)]; ring
  have hpd_H : pd 0 H = fx - cP (m : ℂ) * φ₁ ^ (m - 1) * v := by
    dsimp only [H]; rw [pd_sub 0]; congr 1
    rw [pd_pow, hpd_φ₁]
  have hH1 : subP ![ξ, yP] (pd 0 H) = 0 := by
    rw [hpd_H, subP_sub hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ, subP_cP hcc_ξ, subP_pow hcc_ξ,
      hφ₁_ξ, subP_of_sliceY hcc_ξ rfl hsv, mul_pow]
    change fxξ - cP (m : ℂ) * (yP ^ (m - 1) * uY ^ (m - 1)) * v = 0
    rw [show cP (m : ℂ) * (yP ^ (m - 1) * uY ^ (m - 1)) * v =
      yP ^ (m - 1) * (cP (m : ℂ) * uY ^ (m - 1) * v) by ring, ← hfxξ_v, sub_self]
  have hpd2_H : pd 0 (pd 0 H) =
      fxx - cP (m : ℂ) * cP ((m - 1 : ℕ) : ℂ) * φ₁ ^ (m - 2) * (v * v) := by
    rw [hpd_H, pd_sub 0]; congr 1
    have hdp : pd 0 (φ₁ ^ (m - 1)) = cP ((m - 1 : ℕ) : ℂ) * φ₁ ^ (m - 2) * v := by
      rw [pd_pow, hpd_φ₁, show m - 1 - 1 = m - 2 by omega]
    have hdc : pd 0 (cP (m : ℂ)) = 0 := Derivation.map_algebraMap _ _
    rw [hleib0, hleib0, pd_zero_of_sliceY hsv, hdc, hdp]; ring
  have hH2 : subP ![ξ, yP] (pd 0 (pd 0 H)) = 0 := by
    have hmul : cP (m : ℂ) * fξ * subP ![ξ, yP] (pd 0 (pd 0 H)) = 0 := by
      rw [hpd2_H, subP_sub hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ,
        subP_cP hcc_ξ, subP_cP hcc_ξ, subP_pow hcc_ξ, hφ₁_ξ, subP_mul hcc_ξ, subP_of_sliceY hcc_ξ rfl hsv]
      have hG0 : cP (m : ℂ) * fξ * subP ![ξ, yP] fxx -
          cP ((m - 1 : ℕ) : ℂ) * (fxξ * fxξ) = 0 := by
        have h0 : subP ![ξ, yP]
            (cP (m : ℂ) * (f.1 * fxx) - cP ((m - 1 : ℕ) : ℂ) * (fx * fx)) = 0 := hGvan
        rw [subP_sub hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ, subP_mul hcc_ξ,
          subP_cP hcc_ξ, subP_cP hcc_ξ, ← mul_assoc] at h0
        exact h0
      have hpow_m : (yP * uY) ^ m * (yP * uY) ^ (m - 2) =
          (yP * uY) ^ (m - 1) * (yP * uY) ^ (m - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; rcases hm with rfl | rfl <;> omega
      have hterm : cP (m : ℂ) * fξ *
          (cP (m : ℂ) * cP ((m - 1 : ℕ) : ℂ) * (yP * uY) ^ (m - 2) * (v * v)) =
          cP ((m - 1 : ℕ) : ℂ) * (fxξ * fxξ) := by
        have hfx_u : fxξ = cP (m : ℂ) * (yP * uY) ^ (m - 1) * v := by
          change subP ![yP ^ 2 * η, yP] (pd 0 f.1) = _
          rw [hfxξ_v, mul_pow]; ring
        have hf_u : fξ = (yP * uY) ^ m := hfξ_uY.symm
        rw [hf_u, hfx_u]
        calc cP (m : ℂ) * (yP * uY) ^ m *
              (cP (m : ℂ) * cP ((m - 1 : ℕ) : ℂ) * (yP * uY) ^ (m - 2) * (v * v))
            = cP ((m - 1 : ℕ) : ℂ) * cP (m : ℂ) ^ 2 *
                ((yP * uY) ^ m * (yP * uY) ^ (m - 2)) * (v * v) := by ring
          _ = _ := by rw [hpow_m]; ring
      rw [mul_sub, hterm]; exact hG0
    have hcm_ne : cP (m : ℂ) * fξ ≠ 0 :=
      mul_ne_zero (fun h => hmC (by simpa [cP] using congrArg cc h))
        hfξ_ne
    exact (mul_eq_zero.mp hmul).resolve_left hcm_ne
  exact ⟨ξ, φ₁, hξA, hccξ, hsξ,
    fun a b hab => by dsimp only [ξ]; rw [cf_yP_pow_mul, if_neg (by omega)],
    hφ₁A, hccφ₁, by
      dsimp only [φ₁]; rw [cf_add]
      have h1 : cf 0 1 (yP * s) = 1 := by
        have := cf_yP_pow_mul 1 0 1 s; rw [pow_one] at this; simpa [cf_zero_zero, hccs] using this
      have h2 : cf 0 1 (xP * v) = 0 := by
        have := cf_xP_pow_mul 1 0 1 v; rw [pow_one] at this; simpa using this
      rw [h1, h2, add_zero],
    hH0, hH1, hH2⟩

lemma exists_E6_E8_decomp {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5)
    (h30 : cf 3 0 f.1 = 1) (h0m : cf 0 m f.1 = 1)
    (hwt : ∀ a b, m * a + 3 * b ≤ 3 * m → (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = m) ∨ cf a b f.1 = 0) :
    ∃ ξ φ₁ U : P2, ξ ∈ Ah ∧ cc ξ = 0 ∧ sliceY ξ = ξ ∧ (∀ a b, b < 2 → cf a b ξ = 0) ∧
      φ₁ ∈ Ah ∧ cc φ₁ = 0 ∧ cf 0 1 φ₁ = 1 ∧
      U ∈ Ah ∧ cc U = 1 ∧ subP ![xP + ξ, yP] (f.1 - φ₁ ^ m) = xP ^ 3 * U := by
  obtain ⟨ξ, φ₁, hξA, hccξ, hsξ, hξ_b2, hφ₁A, hccφ₁, h11, hH0, hH1, hH2⟩ :=
    exists_E6_E8_jet hm h30 h0m hwt
  let H : P2 := f.1 - φ₁ ^ m
  have hHA : H ∈ Ah := Ah.sub_mem f.2 (Ah.pow_mem hφ₁A m)
  have hsh := isAlgCoord_shiftX hξA hccξ hsξ
  let Hs : P2 := subP ![xP + ξ, yP] H
  have hHsA : Hs ∈ Ah := subP_mem_Ah hsh hHA
  have hpd_Hs : ∀ g : P2, pd 0 (subP ![xP + ξ, yP] g) = subP ![xP + ξ, yP] (pd 0 g) := fun g => by
    rw [pd_subP hsh.2.1 0 g]
    have hp0 : pd 0 (xP + ξ) = 1 := by
      rw [pd_add 0, pd_zero_of_sliceY hsξ, add_zero]; exact MvPowerSeries.pderiv_X_self
    have hp1 : pd 0 yP = 0 := MvPowerSeries.pderiv_X_of_ne (fun h : (1 : Fin 2) = 0 => by cases h)
    simp [hp0, hp1]
  have hslice_sh : ∀ g : P2, sliceY (subP ![xP + ξ, yP] g) = subP ![ξ, yP] g := fun g => by
    dsimp only [sliceY]; rw [subP_comp hsh.2.1 cc_sliceY_map]
    have hf' : (fun i => subP ![0, yP] (![xP + ξ, yP] i)) = ![ξ, yP] := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · change subP ![0, yP] (xP + ξ) = ξ
        rw [subP_add cc_sliceY_map, subP_xP cc_sliceY_map]
        change (0 : P2) + sliceY ξ = ξ; rw [zero_add, hsξ]
      · exact subP_yP cc_sliceY_map
    rw [hf']
  have hHs_div : ∀ a b, a < 3 → cf a b Hs = 0 := by
    intro a b ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · simpa [cf_sliceY] using congrArg (cf 0 b) ((hslice_sh H).trans hH0)
    · have h := congrArg (cf 0 b) ((hslice_sh (pd 0 H)).trans hH1)
      rw [← hpd_Hs H, cf_sliceY, if_pos rfl, cf_pd_zero, Nat.cast_zero, zero_add, one_mul, cf_zero] at h
      exact h
    · have h := congrArg (cf 0 b) ((hslice_sh (pd 0 (pd 0 H))).trans hH2)
      rw [← hpd_Hs (pd 0 H), ← hpd_Hs H, cf_sliceY, if_pos rfl, cf_pd_zero, cf_pd_zero, cf_zero] at h
      norm_num at h; exact h
  obtain ⟨U, hHsU, hcfU, hUA_fn⟩ := div_xP_pow hHs_div
  exact ⟨ξ, φ₁, U, hξA, hccξ, hsξ, hξ_b2, hφ₁A, hccφ₁, h11,
    hUA_fn hHsA, by
      rw [← cf_zero_zero, hcfU, zero_add]
      have h6 : (6 : ℂ) * cf 3 0 Hs = cc (pd 0 (pd 0 (pd 0 Hs))) := by
        rw [← cf_zero_zero, cf_pd_zero, cf_pd_zero, cf_pd_zero]; ring
      have hpd3 : cc (pd 0 (pd 0 (pd 0 Hs))) = cc (pd 0 (pd 0 (pd 0 H))) := by
        dsimp only [Hs]; rw [hpd_Hs, hpd_Hs, hpd_Hs, cc_subP hsh.2.1]
      have hH3 : cf 3 0 H = 1 := by
        dsimp only [H]; rw [cf_sub, h30,
          cf_pow_eq_zero_of_ord (m := 1) (k := m)
            (fun c d h => by
              have h0 : c = 0 ∧ d = 0 := by omega
              rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero, hccφ₁])
            (by rcases hm with rfl | rfl <;> omega), sub_zero]
      have h6' : cc (pd 0 (pd 0 (pd 0 H))) = 6 := by
        rw [← cf_zero_zero, cf_pd_zero, cf_pd_zero, cf_pd_zero, hH3]; norm_num
      rw [hpd3, h6'] at h6; linear_combination h6 / 6,
    hHsU⟩

lemma normalForm_E6_E8 {f : Ah} {m : ℕ} (hm : m = 4 ∨ m = 5)
    (h30 : cf 3 0 f.1 = 1) (h0m : cf 0 m f.1 = 1)
    (hwt : ∀ a b, m * a + 3 * b ≤ 3 * m → (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = m) ∨ cf a b f.1 = 0) :
    RightEquiv f (polyToHenselization (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ m)) := by
  obtain ⟨ξ, φ₁, U, hξA, hccξ, hsξ, hξ_b2, hφ₁A, hccφ₁, h11, hUA, hccU, hHsU⟩ :=
    exists_E6_E8_decomp hm h30 h0m hwt
  let H : P2 := f.1 - φ₁ ^ m
  have hsh := isAlgCoord_shiftX hξA hccξ hsξ
  have hsh_inv := isAlgCoord_shiftX (Ah.neg_mem hξA) (by rw [cc_neg, hccξ, neg_zero])
    ((sliceY_eq_iff _).mpr fun a b ha => by rw [cf_neg, (sliceY_eq_iff ξ).mp hsξ a b ha, neg_zero])
  let W : P2 := subP ![xP + -ξ, yP] U
  have hWA : W ∈ Ah := subP_mem_Ah hsh_inv hUA
  have hccW : cc W = 1 := by rw [cc_subP hsh_inv.2.1, hccU]
  have hHW : H = (xP - ξ) ^ 3 * W := by
    have h0 := congrArg (subP ![xP + -ξ, yP]) hHsU
    rw [subP_comp hsh.2.1 hsh_inv.2.1] at h0
    have hid : (fun i => subP ![xP + -ξ, yP] (![xP + ξ, yP] i)) = MvPowerSeries.X := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · change subP ![xP + -ξ, yP] (xP + ξ) = xP
        rw [subP_add hsh_inv.2.1, subP_xP hsh_inv.2.1, subP_of_sliceY hsh_inv.2.1 rfl hsξ]
        change (xP + -ξ) + ξ = xP; ring
      · exact subP_yP hsh_inv.2.1
    rw [hid, subP_self, subP_mul hsh_inv.2.1, subP_pow hsh_inv.2.1, subP_xP hsh_inv.2.1] at h0
    change H = (xP + -ξ) ^ 3 * W at h0
    rwa [← sub_eq_add_neg] at h0
  obtain ⟨w, hwA, hccw, hw3⟩ := exists_root_one_Ah hWA hccW (m := 3) (by omega)
  let φ₀ : P2 := (xP - ξ) * w
  let φ : Fin 2 → P2 := ![φ₀, φ₁]
  have hφ : IsAlgCoord φ := by
    refine ⟨fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · exact Ah.mul_mem (Ah.sub_mem xP_mem_Ah hξA) hwA
        · exact hφ₁A,
      cc_pair (by rw [cc_mul, cc_sub, cc_xP, hccξ, sub_self, zero_mul]) hccφ₁, ?_⟩
    have h00 : cf 1 0 φ₀ = 1 := by
      dsimp only [φ₀]; rw [sub_mul, cf_sub]
      have h1 : cf 1 0 (xP * w) = 1 := by
        have := cf_xP_pow_mul 1 1 0 w; rw [pow_one] at this; simpa [cf_zero_zero, hccw] using this
      have h2 : cf 1 0 (ξ * w) = 0 :=
        cf_mul_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (m := 2) (n := 0)
          (fun _ _ h => hξ_b2 _ _ (by omega)) (fun _ _ h => by omega) (by omega)
      rw [h1, h2, sub_zero]
    have h01 : cf 0 1 φ₀ = 0 := by
      dsimp only [φ₀]; rw [sub_mul, cf_sub]
      have h1 : cf 0 1 (xP * w) = 0 := by
        have := cf_xP_pow_mul 1 0 1 w; rw [pow_one] at this; simpa using this
      have h2 : cf 0 1 (ξ * w) = 0 :=
        cf_mul_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (m := 2) (n := 0)
          (fun _ _ h => hξ_b2 _ _ (by omega)) (fun _ _ h => by omega) (by omega)
      rw [h1, h2, sub_zero]
    simp [jacDet, φ, h00, h01, h11]
  refine rightEquiv_of_coord_symm hφ ?_
  change subP φ ((MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ m : Poly2) : P2) = f.1
  simp only [MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_X,
    subP_add hφ.2.1, subP_pow hφ.2.1, subP_xP hφ.2.1, subP_yP hφ.2.1,
    φ, φ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_pow, hw3, ← hHW, H, sub_add_cancel]

/-! #### 4-step algebraic normal form for `E_7` (`x^3 + x y^3`) -/

lemma exists_E7_shift {f : Ah} (h30 : cf 3 0 f.1 = 1) (h13 : cf 1 3 f.1 = 1)
    (hwt_lt : ∀ a b, 3 * a + 2 * b < 9 → cf a b f.1 = 0) :
    ∃ η : P2, η ∈ Ah ∧ sliceY η = η ∧ subP ![yP ^ 2 * η, yP] f.1 = 0 := by
  have hfne : f.1 ≠ 0 := fun h => one_ne_zero (by rw [← h30, h, cf_zero])
  let h₀ : ℂ := -cf 0 5 f.1
  let ψ₀ : Fin 2 → P2 := ![yP ^ 2 * (cP h₀ + xP), yP]
  have hψ₀ : ∀ i, cc (ψ₀ i) = 0 :=
    cc_pair (by rw [cc_mul, cc_pow, cc_yP]; norm_num) cc_yP
  have hψ₀_0 : ∀ a b, 0 * a + 1 * b < 2 → cf a b (ψ₀ 0) = 0 := fun a b h => by
    simp only [ψ₀, Matrix.cons_val_zero]; rw [cf_yP_pow_mul, if_neg (by omega)]
  have hψ₀_1 : ∀ a b, 0 * a + 1 * b < 1 → cf a b (ψ₀ 1) = 0 := fun a b h => by
    have hb0 : b = 0 := by omega
    subst hb0; simp only [ψ₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, cf_yP]
    exact if_neg (by omega)
  have hfw5 : ∀ u v, 2 * u + 1 * v < 5 → cf u v f.1 = 0 := fun u v h => hwt_lt u v (by omega)
  have hdiv : ∀ a b, b < 5 → cf a b (subP ψ₀ f.1) = 0 := fun a b hb =>
    cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 hfw5 (by omega)
  have hb5 : ∀ a ≤ 1, cf a 5 (subP ψ₀ f.1) =
      cf a 5 (yP ^ 5 * (cP h₀ + xP) + cP (cf 0 5 f.1) * yP ^ 5) := by
    intro a _
    let G₁ : P2 := xP * yP ^ 3 + cP (cf 0 5 f.1) * yP ^ 5
    have hrem : ∀ u v, 2 * u + 1 * v < 6 → cf u v (f.1 - G₁) = 0 := fun u v huv => by
      have hxy : cf u v (xP * yP ^ 3) = if u = 1 ∧ v = 3 then 1 else 0 := by simpa using cf_monomial u v 1 3
      have hy5 : cf u v (yP ^ 5) = if u = 0 ∧ v = 5 then 1 else 0 := by simpa using cf_monomial u v 0 5
      by_cases h5 : 2 * u + 1 * v < 5
      · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hfw5 u v h5, hxy, hy5]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      · have hcs : (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 1) := by omega
        rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hxy, hy5]; norm_num
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hxy, hy5, h13]; norm_num
        · simp only [G₁, cf_sub, cf_add, cf_cP_mul, hxy, hy5, hwt_lt 2 1 (by omega)]; norm_num
    have hd := cf_subP_eq_zero_of_wt (w₀ := 0) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ₀_0 hψ₀_1 hrem (a := a) (b := 5) (by omega)
    rw [subP_sub hψ₀, cf_sub, sub_eq_zero] at hd; rw [hd]
    have heqG : subP ψ₀ G₁ = yP ^ 5 * (cP h₀ + xP) + cP (cf 0 5 f.1) * yP ^ 5 := by
      simp only [G₁, subP_add hψ₀, subP_mul hψ₀, subP_pow hψ₀, subP_cP hψ₀, subP_xP hψ₀,
        subP_yP hψ₀]
      change yP ^ 2 * (cP h₀ + xP) * yP ^ 3 + cP (cf 0 5 f.1) * yP ^ 5 = _
      ring
    rw [heqG]
  have hval : cf 0 5 (subP ψ₀ f.1) = 0 := by
    rw [hb5 0 (by omega), cf_add, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_add, cf_cP, cf_xP,
      cf_cP_mul, show cf 0 5 (yP ^ 5) = 1 by simpa using cf_monomial 0 5 0 5]
    simp [h₀]
  have hder : cf 1 5 (subP ψ₀ f.1) ≠ 0 := by
    rw [hb5 1 le_rfl, cf_add, cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_add, cf_cP, cf_xP,
      cf_cP_mul, show cf 1 5 (yP ^ 5) = 0 by simpa using cf_monomial 1 5 0 5]
    norm_num
  obtain ⟨η, hηA, hsη, _, hvan⟩ :=
    exists_alg_ift_Y f.2 hfne (k := 2) (r := 5) (by omega) h₀ hdiv hval hder
  exact ⟨η, hηA, hsη, hvan⟩

lemma normalForm_E7 {f : Ah} (h30 : cf 3 0 f.1 = 1) (h13 : cf 1 3 f.1 = 1)
    (hwt : ∀ a b, 3 * a + 2 * b ≤ 9 → (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ cf a b f.1 = 0) :
    RightEquiv f ADEType.E7.normalForm := by
  have hwt_lt : ∀ a b, 3 * a + 2 * b < 9 → cf a b f.1 = 0 := fun a b h => by
    rcases hwt a b (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · omega
    · omega
    · exact h0
  obtain ⟨η, hηA, hsη, hvan⟩ := exists_E7_shift h30 h13 hwt_lt
  let ξ : P2 := yP ^ 2 * η
  have hξA : ξ ∈ Ah := Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hηA
  have hccξ : cc ξ = 0 := by rw [cc_mul, cc_pow, cc_yP]; norm_num
  have hsξ : sliceY ξ = ξ := (sliceY_eq_iff ξ).mpr fun a b ha => by
    dsimp only [ξ]; rw [cf_yP_pow_mul]
    split_ifs
    · exact (sliceY_eq_iff η).mp hsη a _ ha
    · rfl
  have hsh := isAlgCoord_shiftX hξA hccξ hsξ
  let f₁ : P2 := subP ![xP + ξ, yP] f.1
  have hf₁A : f₁ ∈ Ah := subP_mem_Ah hsh f.2
  have hf₁_x0 : ∀ a b, a < 1 → cf a b f₁ = 0 := by
    intro a b ha
    have ha0 : a = 0 := by omega
    rw [ha0]
    have hcs := cf_sliceY 0 b f₁; simp only [↓reduceIte] at hcs; rw [← hcs]
    have hsy : sliceY f₁ = 0 := by
      dsimp only [sliceY, f₁]; rw [subP_comp hsh.2.1 cc_sliceY_map]
      have hf' : (fun i => subP ![0, yP] (![xP + ξ, yP] i)) = ![yP ^ 2 * η, yP] := funext fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · change subP ![0, yP] (xP + ξ) = ξ
          rw [subP_add cc_sliceY_map, subP_xP cc_sliceY_map]
          change (0 : P2) + sliceY ξ = ξ; rw [zero_add, hsξ]
        · exact subP_yP cc_sliceY_map
      rw [hf', hvan]
    rw [hsy, cf_zero]
  obtain ⟨g, hf₁g, hcfg, hgA_fn⟩ := div_xP_pow hf₁_x0
  rw [pow_one] at hf₁g
  have hgA : g ∈ Ah := hgA_fn hf₁A
  have hsh0 : ∀ a b, 3 * a + 2 * b < 3 → cf a b (![xP + ξ, yP] 0) = 0 := fun a b h => by
    simp only [Matrix.cons_val_zero, cf_add, cf_xP, if_neg (show ¬(a = 1 ∧ b = 0) by omega), zero_add]
    dsimp only [ξ]; rw [cf_yP_pow_mul, if_neg (by omega)]
  have hsh1 : ∀ a b, 3 * a + 2 * b < 2 → cf a b (![xP + ξ, yP] 1) = 0 := fun a b h => by
    simp [cf_yP, show ¬(a = 0 ∧ b = 1) by omega]
  have hf₁_wt : ∀ a b, 3 * a + 2 * b < 9 → cf a b f₁ = 0 := fun a b h =>
    cf_subP_eq_zero_of_wt (w₀ := 3) (w₁ := 2) (v₀ := 3) (v₁ := 2) (by omega) (by omega) hsh0 hsh1 hwt_lt h
  have hf₁_lead : cf 3 0 f₁ = 1 ∧ cf 1 3 f₁ = 1 := by
    have hrem : ∀ u v, 3 * u + 2 * v < 10 → cf u v (f.1 - (xP ^ 3 + xP * yP ^ 3)) = 0 := fun u v huv => by
      have h1 : cf u v (xP ^ 3) = if u = 3 ∧ v = 0 then 1 else 0 := by simpa using cf_monomial u v 3 0
      have h2 : cf u v (xP * yP ^ 3) = if u = 1 ∧ v = 3 then 1 else 0 := by simpa using cf_monomial u v 1 3
      rcases hwt u v (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · simp [cf_sub, cf_add, h1, h2, h30]
      · simp [cf_sub, cf_add, h1, h2, h13]
      · rw [cf_sub, h0, cf_add, h1, h2]
        by_cases e1 : u = 3 ∧ v = 0
        · rcases e1 with ⟨rfl, rfl⟩; exact absurd h0 (by rw [h30]; exact one_ne_zero)
        · by_cases e2 : u = 1 ∧ v = 3
          · rcases e2 with ⟨rfl, rfl⟩; exact absurd h0 (by rw [h13]; exact one_ne_zero)
          · simp [e1, e2]
    have hfeq : ∀ a b, 3 * a + 2 * b = 9 →
        cf a b f₁ = cf a b ((xP + ξ) ^ 3 + (xP + ξ) * yP ^ 3) := fun a b hab => by
      have hd := cf_subP_eq_zero_of_wt (w₀ := 3) (w₁ := 2) (v₀ := 3) (v₁ := 2) (by omega) (by omega)
        hsh0 hsh1 hrem (a := a) (b := b) (by omega)
      rw [subP_sub hsh.2.1, cf_sub, sub_eq_zero] at hd
      change cf a b (subP ![xP + ξ, yP] f.1) = _; rw [hd]
      simp [subP_add hsh.2.1, subP_mul hsh.2.1, subP_pow hsh.2.1, subP_xP hsh.2.1, subP_yP hsh.2.1]
    have hc3 : cP 3 = (3 : P2) := map_ofNat (algebraMap ℂ P2) 3
    have hexp : (xP + ξ) ^ 3 + (xP + ξ) * yP ^ 3 =
        xP ^ 3 + xP * yP ^ 3 + yP ^ 2 * (xP ^ 2 * (cP 3 * η) + yP ^ 2 * (cP 3 * xP * η ^ 2) +
          yP ^ 4 * η ^ 3 + yP ^ 3 * η) := by rw [hc3]; dsimp only [ξ]; ring
    constructor
    · rw [hfeq 3 0 rfl, hexp, cf_add, cf_add, cf_yP_pow_mul, if_neg (by omega),
        show cf 3 0 (xP ^ 3) = 1 by simpa using cf_monomial 3 0 3 0,
        show cf 3 0 (xP * yP ^ 3) = 0 by simpa using cf_monomial 3 0 1 3]; ring
    · rw [hfeq 1 3 rfl, hexp, cf_add, cf_add, cf_yP_pow_mul, if_pos (by omega),
        show cf 1 3 (xP ^ 3) = 0 by simpa using cf_monomial 1 3 3 0,
        show cf 1 3 (xP * yP ^ 3) = 1 by simpa using cf_monomial 1 3 1 3]
      simp only [cf_add, cf_xP_pow_mul, cf_yP_pow_mul]
      norm_num
  obtain ⟨g₀, g₁, g₂, g₃, hg₀A, hg₁A, hg₂A, hg₃A, hsg₀, hsg₁, _, hcfg₀, hcfg₁, hcfg₂, _, hgeq⟩ :=
    taylor3_xP hgA
  obtain ⟨a, hg₀eq, hsa, hcca, haA_fn⟩ := div_yP_pow_sliceY hsg₀ (k := 3) fun j hj => by
    rw [hcfg₀, hcfg]; exact hf₁_wt 1 j (by omega)
  have haA : a ∈ Ah := haA_fn hg₀A
  rw [hcfg₀, hcfg, hf₁_lead.2] at hcca
  obtain ⟨sa, hsaA, hccsa, hsa3⟩ := exists_root_one_Ah haA hcca (m := 3) (by omega)
  let saY := sliceY sa
  have hsaYA : saY ∈ Ah := sliceY_mem_Ah hsaA
  have hccsaY : cc saY = 1 := by rw [← cf_zero_zero, cf_sliceY, if_pos rfl, cf_zero_zero, hccsa]
  have hsaY3 : (yP * saY) ^ 3 = g₀ := by
    rw [mul_pow, hg₀eq]; congr 1
    dsimp only [saY, sliceY]; rw [← subP_pow cc_sliceY_map, hsa3]; exact hsa
  let ψ₂ : Fin 2 → P2 := ![xP, yP * saY]
  have hψ₂ : IsAlgCoord ψ₂ := by
    refine ⟨fun i => by fin_cases i; exact xP_mem_Ah; exact Ah.mul_mem yP_mem_Ah hsaYA,
      cc_pair cc_xP (by rw [cc_mul, cc_yP, zero_mul]), ?_⟩
    have h01 : cf 0 1 (yP * saY) = 1 := by
      have := cf_yP_pow_mul 1 0 1 saY; rw [pow_one] at this; simpa [cf_zero_zero, hccsaY] using this
    have h10 : cf 1 0 (yP * saY) = 0 := by
      have := cf_yP_pow_mul 1 1 0 saY; rw [pow_one] at this; simpa using this
    simp [jacDet, ψ₂, cf_xP, h01, h10]
  obtain ⟨χ₂, hχ₂cc, hχ₂r, hχ₂l⟩ := exists_formal_inv hψ₂.2.1 hψ₂.2.2
  have hχ₂ : IsAlgCoord χ₂ := inv_isAlgCoord hψ₂ hχ₂cc hχ₂r hχ₂l
  have hχ₂0 : χ₂ 0 = xP := by simpa [ψ₂, subP_xP hχ₂cc] using hχ₂r 0
  obtain ⟨b, hg₁eq, hsb, _, hbA_fn⟩ := div_yP_pow_sliceY hsg₁ (k := 2) fun j hj => by
    rw [hcfg₁, hcfg]; exact hf₁_wt 2 j (by omega)
  have hbA : b ∈ Ah := hbA_fn hg₁A
  let y₂ : P2 := χ₂ 1
  have hy₂_x0 : sliceY y₂ = y₂ := by
    have hcc_sy : cc (sliceY y₂) = 0 := by
      rw [← cf_zero_zero, cf_sliceY, if_pos rfl, cf_zero_zero]; exact hχ₂cc 1
    have hc1 := cc_pair (map_zero _) hcc_sy
    have hc2 := cc_pair cc_xP hcc_sy
    have hr1 := congrArg sliceY (hχ₂r 1)
    have hsy : sliceY yP = yP := (sliceY_eq_iff yP).mpr fun c d hc => by simp [cf_yP, hc]
    simp only [ψ₂, Matrix.cons_val_one, Matrix.cons_val_fin_one, subP_mul hχ₂cc,
      subP_yP hχ₂cc] at hr1
    change sliceY (y₂ * subP χ₂ saY) = sliceY yP at hr1
    rw [hsy] at hr1
    dsimp only [sliceY] at hr1
    rw [subP_mul cc_sliceY_map, subP_comp hχ₂cc cc_sliceY_map] at hr1
    have hsm : (fun i => subP ![0, yP] (χ₂ i)) = ![0, sliceY y₂] := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · rw [hχ₂0]; exact subP_xP cc_sliceY_map
      · rfl
    have hsa_eq : subP ![0, sliceY y₂] saY = subP ![xP, sliceY y₂] saY := by
      have h1 := subP_comp cc_sliceY_map hc1 sa
      have h2 := subP_comp cc_sliceY_map hc2 sa
      change subP ![0, sliceY y₂] saY = _ at h1
      change subP ![xP, sliceY y₂] saY = _ at h2
      rw [h1, h2]
      have hf' : (fun i => subP ![0, sliceY y₂] (![0, yP] i)) =
          (fun i => subP ![xP, sliceY y₂] (![0, yP] i)) := funext fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · change subP ![0, sliceY y₂] 0 = subP ![xP, sliceY y₂] 0
          rw [subP_eq_algHom hc1, subP_eq_algHom hc2, map_zero, map_zero]
        · change subP ![0, sliceY y₂] yP = subP ![xP, sliceY y₂] yP
          rw [subP_yP hc1, subP_yP hc2]; rfl
      rw [hf']
    change sliceY y₂ * subP (fun i => subP ![0, yP] (χ₂ i)) saY = yP at hr1
    rw [hsm, hsa_eq] at hr1
    have hcomp2 : (fun t => subP ![xP, sliceY y₂] (ψ₂ t)) = MvPowerSeries.X := funext fun t => by
      rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl
      · exact subP_xP hc2
      · change subP ![xP, sliceY y₂] (yP * saY) = yP
        rw [subP_mul hc2, subP_yP hc2]; exact hr1
    have hl := congrArg (subP ![xP, sliceY y₂]) (hχ₂l 1)
    rw [subP_comp hψ₂.2.1 hc2, hcomp2, subP_self, subP_yP hc2] at hl
    exact hl.symm
  obtain ⟨y₂q, hy₂eq, hsy₂q, _, hy₂qA_fn⟩ := div_yP_pow_sliceY hy₂_x0 (k := 1) fun j hj => by
    have hj0 : j = 0 := by omega
    rw [hj0, cf_zero_zero]; exact hχ₂cc 1
  rw [pow_one] at hy₂eq
  have hy₂qA : y₂q ∈ Ah := hy₂qA_fn (hχ₂.1 1)
  let b₁ : P2 := y₂q ^ 2 * subP χ₂ b
  have hb₁A : b₁ ∈ Ah := Ah.mul_mem (Ah.pow_mem hy₂qA 2) (subP_mem_Ah hχ₂ hbA)
  have hsb₁ : sliceY b₁ = b₁ := by
    have hsb' : sliceY (subP χ₂ b) = subP χ₂ b := by
      have hc0 : ∀ i, cc (![(0 : P2), y₂] i) = 0 := cc_pair (map_zero _) (hχ₂cc 1)
      have h1 : subP χ₂ b = subP ![0, y₂] b := by
        conv_lhs => rw [← hsb]
        dsimp only [sliceY]; rw [subP_comp cc_sliceY_map hχ₂cc]
        have hf' : (fun i => subP χ₂ (![0, yP] i)) = ![0, y₂] := funext fun i => by
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
          · change subP χ₂ 0 = 0; rw [subP_eq_algHom hχ₂cc, map_zero]
          · exact subP_yP hχ₂cc
        rw [hf']
      rw [h1]; dsimp only [sliceY]; rw [subP_comp hc0 cc_sliceY_map]
      have hf' : (fun i => subP ![0, yP] (![0, y₂] i)) = ![0, y₂] := funext fun i => by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · change subP ![0, yP] 0 = 0; rw [subP_eq_algHom cc_sliceY_map, map_zero]
        · exact hy₂_x0
      rw [hf']
    dsimp only [b₁, sliceY]; rw [subP_mul cc_sliceY_map, subP_pow cc_sliceY_map]
    change (sliceY y₂q) ^ 2 * sliceY (subP χ₂ b) = _; rw [hsy₂q, hsb']
  let u₁ : P2 := subP χ₂ (g₂ + xP * g₃)
  have hu₁A : u₁ ∈ Ah := subP_mem_Ah hχ₂ (Ah.add_mem hg₂A (Ah.mul_mem xP_mem_Ah hg₃A))
  have hccu₁ : cc u₁ = 1 := by
    rw [cc_subP hχ₂cc, cc_add, cc_mul, cc_xP, zero_mul, add_zero, ← cf_zero_zero, hcfg₂, hcfg, hf₁_lead.1]
  have hf₂_eq : subP χ₂ f₁ = xP * (yP ^ 3 + xP * (yP ^ 2 * b₁) + xP ^ 2 * u₁) := by
    have hg₀_χ : subP χ₂ g₀ = yP ^ 3 := by
      rw [← hsaY3, subP_pow hχ₂cc, show subP χ₂ (yP * saY) = yP from hχ₂r 1]
    have hg₁_χ : subP χ₂ g₁ = yP ^ 2 * b₁ := by
      rw [hg₁eq, subP_mul hχ₂cc, subP_pow hχ₂cc, subP_yP hχ₂cc]
      change y₂ ^ 2 * subP χ₂ b = yP ^ 2 * (y₂q ^ 2 * subP χ₂ b)
      rw [hy₂eq]; ring
    have hg_eq' : g = g₀ + xP * g₁ + xP ^ 2 * (g₂ + xP * g₃) := by rw [hgeq]; ring
    rw [hf₁g, hg_eq', subP_mul hχ₂cc, subP_add hχ₂cc, subP_add hχ₂cc, subP_mul hχ₂cc,
      subP_mul hχ₂cc, subP_pow hχ₂cc, subP_xP hχ₂cc, hχ₂0, hg₀_χ, hg₁_χ]
  let f₂A : Ah := ⟨xP * (yP ^ 3 + xP * (yP ^ 2 * b₁) + xP ^ 2 * u₁),
    Ah.mul_mem xP_mem_Ah (Ah.add_mem (Ah.add_mem (Ah.pow_mem yP_mem_Ah 3)
      (Ah.mul_mem xP_mem_Ah (Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hb₁A)))
      (Ah.mul_mem (Ah.pow_mem xP_mem_Ah 2) hu₁A))⟩
  have hff₂ : RightEquiv f f₂A :=
    rightEquiv_trans (rightEquiv_of_coord hsh (f := f) (g := ⟨f₁, hf₁A⟩) rfl)
      (rightEquiv_of_coord hχ₂ (f := ⟨f₁, hf₁A⟩) (g := f₂A) hf₂_eq)
  let v₃ : P2 := cP (-(3 : ℂ)⁻¹) * b₁
  have hv₃A : v₃ ∈ Ah := Ah.mul_mem (cP_mem_Ah _) hb₁A
  let ψ₃ : Fin 2 → P2 := ![xP, yP + xP * v₃]
  have hψ₃ : IsAlgCoord ψ₃ := by
    refine ⟨fun i => by
        fin_cases i; exact xP_mem_Ah; exact Ah.add_mem yP_mem_Ah (Ah.mul_mem xP_mem_Ah hv₃A),
      cc_pair cc_xP (by rw [cc_add, cc_yP, cc_mul, cc_xP, zero_mul, add_zero]), ?_⟩
    have h01 : cf 0 1 (xP * v₃) = 0 := by
      have := cf_xP_pow_mul 1 0 1 v₃; rw [pow_one] at this; simpa using this
    simp [jacDet, ψ₃, cf_add, cf_xP, cf_yP, h01]
  let rem₃ : P2 := subP ψ₃ (yP ^ 2 * b₁) - yP ^ 2 * b₁
  have hrem₃_x0 : ∀ c d, c < 1 → cf c d rem₃ = 0 := by
    intro c d hc
    have hc0 : c = 0 := by omega
    rw [hc0]; dsimp only [rem₃]
    have hcs := cf_sliceY 0 d (subP ψ₃ (yP ^ 2 * b₁)); simp only [↓reduceIte] at hcs
    rw [cf_sub, sub_eq_zero, ← hcs]
    dsimp only [sliceY]; rw [subP_comp hψ₃.2.1 cc_sliceY_map]
    have hf' : (fun i => subP ![0, yP] (ψ₃ i)) = ![0, yP] := funext fun i => by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · exact subP_xP cc_sliceY_map
      · change subP ![0, yP] (yP + xP * v₃) = yP
        rw [subP_add cc_sliceY_map, subP_mul cc_sliceY_map, subP_xP cc_sliceY_map,
          subP_yP cc_sliceY_map]
        change yP + 0 * subP ![0, yP] v₃ = yP; rw [zero_mul, add_zero]
    have hsy_eq : subP ![0, yP] (yP ^ 2 * b₁) = yP ^ 2 * b₁ := by
      rw [subP_mul cc_sliceY_map, subP_pow cc_sliceY_map, subP_yP cc_sliceY_map]
      exact congrArg (yP ^ 2 * ·) hsb₁
    rw [hf', hsy_eq]
  obtain ⟨q₃, hrem₃_eq, hcfq₃, hq₃A_fn⟩ := div_xP_pow hrem₃_x0
  rw [pow_one] at hrem₃_eq
  have hq₃A : q₃ ∈ Ah := hq₃A_fn (Ah.sub_mem
    (subP_mem_Ah hψ₃ (Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hb₁A))
    (Ah.mul_mem (Ah.pow_mem yP_mem_Ah 2) hb₁A))
  have hccq₃ : cc q₃ = 0 := by
    rw [← cf_zero_zero, hcfq₃, zero_add]; dsimp only [rem₃]
    rw [cf_sub, subP_mul hψ₃.2.1, subP_pow hψ₃.2.1]
    have h1 : cf 1 0 ((subP ψ₃ yP) ^ 2 * subP ψ₃ b₁) = 0 :=
      cf_mul_eq_zero_of_ord (m := 2) (n := 0)
        (fun _ _ h => cf_pow_eq_zero_of_ord (m := 1) (k := 2)
          (fun c d h' => by
            have : c = 0 ∧ d = 0 := by omega
            rcases this with ⟨rfl, rfl⟩; rw [cf_zero_zero, cc_subP hψ₃.2.1, cc_yP]) h)
        (fun _ _ h => by omega) (by omega)
    rw [h1, cf_yP_pow_mul, if_neg (by omega), sub_zero]
  let u₂ : P2 := cP 3 * yP * v₃ ^ 2 + xP * v₃ ^ 3 + q₃ + subP ψ₃ u₁
  have hu₂A : u₂ ∈ Ah := Ah.add_mem (Ah.add_mem (Ah.add_mem
    (Ah.mul_mem (Ah.mul_mem (cP_mem_Ah 3) yP_mem_Ah) (Ah.pow_mem hv₃A 2))
    (Ah.mul_mem xP_mem_Ah (Ah.pow_mem hv₃A 3))) hq₃A) (subP_mem_Ah hψ₃ hu₁A)
  have hccu₂ : cc u₂ = 1 := by
    simp only [u₂, cc_add, cc_mul, cc_xP, cc_yP, hccq₃, cc_subP hψ₃.2.1, hccu₁]; ring
  have hf₃_eq : subP ψ₃ f₂A.1 = xP ^ 3 * u₂ + xP * yP ^ 3 := by
    change subP ψ₃ (xP * (yP ^ 3 + xP * (yP ^ 2 * b₁) + xP ^ 2 * u₁)) = _
    have hr3' : subP ψ₃ (yP ^ 2 * b₁) = yP ^ 2 * b₁ + xP * q₃ := eq_add_of_sub_eq' hrem₃_eq
    rw [subP_mul hψ₃.2.1, subP_add hψ₃.2.1, subP_add hψ₃.2.1, subP_pow hψ₃.2.1,
      subP_mul hψ₃.2.1, hr3', subP_mul hψ₃.2.1, subP_pow hψ₃.2.1, subP_xP hψ₃.2.1,
      subP_yP hψ₃.2.1]
    have hc3 : cP 3 = (3 : P2) := map_ofNat (algebraMap ℂ P2) 3
    have hv3_can : (3 : P2) * v₃ + b₁ = 0 := by
      dsimp only [v₃]; rw [← hc3, ← mul_assoc, ← map_mul]; norm_num
    simp only [ψ₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u₂, hc3]
    calc xP * ((yP + xP * v₃) ^ 3 + xP * (yP ^ 2 * b₁ + xP * q₃) + xP ^ 2 * subP ![xP, yP + xP * v₃] u₁)
        = xP ^ 3 * (3 * yP * v₃ ^ 2 + xP * v₃ ^ 3 + q₃ + subP ![xP, yP + xP * v₃] u₁) +
          xP * yP ^ 3 + xP ^ 2 * yP ^ 2 * (3 * v₃ + b₁) := by ring
      _ = _ := by rw [hv3_can, mul_zero, add_zero]
  let f₃A : Ah := ⟨xP ^ 3 * u₂ + xP * yP ^ 3,
    Ah.add_mem (Ah.mul_mem (Ah.pow_mem xP_mem_Ah 3) hu₂A)
      (Ah.mul_mem xP_mem_Ah (Ah.pow_mem yP_mem_Ah 3))⟩
  have hff₃ : RightEquiv f f₃A := rightEquiv_trans hff₂ (rightEquiv_of_coord hψ₃ hf₃_eq)
  obtain ⟨w, hwA, hccw, hw9⟩ := exists_root_one_Ah hu₂A hccu₂ (m := 9) (by omega)
  obtain ⟨wi, hwiA, hccwi, hwwi⟩ := inv_mem_Ah hwA (by rw [hccw]; exact one_ne_zero)
  let ψ₄ : Fin 2 → P2 := ![xP * w ^ 3, yP * wi]
  have hψ₄ : IsAlgCoord ψ₄ := by
    refine ⟨fun i => by
        fin_cases i; exact Ah.mul_mem xP_mem_Ah (Ah.pow_mem hwA 3); exact Ah.mul_mem yP_mem_Ah hwiA,
      cc_pair (by rw [cc_mul, cc_xP, zero_mul]) (by rw [cc_mul, cc_yP, zero_mul]), ?_⟩
    have h00 : cf 1 0 (xP * w ^ 3) = 1 := by
      have := cf_xP_pow_mul 1 1 0 (w ^ 3); rw [pow_one] at this; simpa [cf_zero_zero, cc_pow, hccw] using this
    have h01 : cf 0 1 (xP * w ^ 3) = 0 := by
      have := cf_xP_pow_mul 1 0 1 (w ^ 3); rw [pow_one] at this; simpa using this
    have h10 : cf 1 0 (yP * wi) = 0 := by
      have := cf_yP_pow_mul 1 1 0 wi; rw [pow_one] at this; simpa using this
    have h11 : cf 0 1 (yP * wi) = 1 := by
      have := cf_yP_pow_mul 1 0 1 wi; rw [pow_one] at this; simpa [cf_zero_zero, hccwi, hccw] using this
    simp [jacDet, ψ₄, h00, h01, h10, h11]
  refine rightEquiv_trans hff₃ (rightEquiv_of_coord_symm hψ₄ ?_)
  rw [normalForm_E7_val, subP_add hψ₄.2.1, subP_pow hψ₄.2.1, subP_mul hψ₄.2.1, subP_pow hψ₄.2.1,
    subP_xP hψ₄.2.1, subP_yP hψ₄.2.1]
  simp only [ψ₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (xP * w ^ 3) ^ 3 + xP * w ^ 3 * (yP * wi) ^ 3 = xP ^ 3 * u₂ + xP * yP ^ 3
  calc (xP * w ^ 3) ^ 3 + xP * w ^ 3 * (yP * wi) ^ 3
      = xP ^ 3 * w ^ 9 + xP * yP ^ 3 * (w * wi) ^ 3 := by ring
    _ = xP ^ 3 * u₂ + xP * yP ^ 3 := by rw [hw9, hwwi, one_pow, mul_one]

/-! #### The `J_{10}` wall and the complete Arnold ADE master dichotomy in `A^h` -/

def IsJ10Wall (g : Ah) : Prop :=
  cf 3 0 g.1 = 1 ∧ cf 2 2 g.1 = 0 ∧ ∀ a b, 2 * a + b < 6 → cf a b g.1 = 0

lemma cube3_dichotomy {f : Ah} (hf3 : f ∈ henselMaximalIdeal ^ 3)
    (hne : ∃ u v, u + v = 3 ∧ cf u v f.1 ≠ 0) (hc : IsCube3 f.1) :
    RightEquiv f ADEType.E6.normalForm ∨
    RightEquiv f ADEType.E7.normalForm ∨
    RightEquiv f ADEType.E8.normalForm ∨
    ∃ g : Ah, RightEquiv f g ∧ IsJ10Wall g := by
  obtain ⟨g₀, hfg₀, hg30, hg21, hg12, hg03⟩ := (cubic_jet_reduce hf3 hne).1 hc
  have hg₀_ord := (mem_henselMaximalIdeal_pow_iff 3 g₀).mp ((rightEquiv_mem_max_pow hfg₀ 3).mp hf3)
  obtain ⟨p₀, p₁, p₂, q₃, _, _, hp₂A, _, hsp₀, hsp₁, hsp₂,
    hcfp₀, hcfp₁, hcfp₂, hcfq₃, hgeq⟩ := taylor3_xP g₀.2
  have hcc_p₂ : cc p₂ = 0 := by rw [← cf_zero_zero, hcfp₂]; exact hg₀_ord 2 0 (by omega)
  have hp₂_1 : cf 0 1 p₂ = 0 := by rw [hcfp₂, hg21]
  let ξ : P2 := cP (-(3 : ℂ)⁻¹) * p₂
  have hξA : ξ ∈ Ah := Ah.mul_mem (cP_mem_Ah _) hp₂A
  have hccξ : cc ξ = 0 := by rw [cc_mul, hcc_p₂, mul_zero]
  have hsξ : sliceY ξ = ξ := (sliceY_eq_iff ξ).mpr fun a b ha => by
    rw [cf_cP_mul, (sliceY_eq_iff p₂).mp hsp₂ a b ha, mul_zero]
  have hξ_ord2 : ∀ a b, a + b < 2 → cf a b ξ = 0 := fun a b hab => by
    have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cf_zero_zero, hccξ]
    · exact (sliceY_eq_iff ξ).mp hsξ 1 0 one_ne_zero
    · rw [cf_cP_mul, hp₂_1, mul_zero]
  have hsh := isAlgCoord_shiftX hξA hccξ hsξ
  let g : Ah := algEquivOfCoord hsh g₀
  have hfg : RightEquiv f g := rightEquiv_trans hfg₀ ⟨algEquivOfCoord hsh, rfl⟩
  have hr_cc : cc (subP ![xP + ξ, yP] q₃ - 1) = 0 := by
    rw [cc_sub, cc_subP hsh.2.1, ← cf_zero_zero, hcfq₃,
      zero_add, hg30, cc_one, sub_self]
  have hc3 : cP 3 = (3 : P2) := map_ofNat (algebraMap ℂ P2) 3
  have hc2 : cP 2 = (2 : P2) := map_ofNat (algebraMap ℂ P2) 2
  have hg_clean : g.1 = xP ^ 3 + p₀ + xP * p₁ +
      (ξ * p₁ + xP * (cP 3 * ξ ^ 2) + ξ ^ 3 + xP * (cP 2 * (ξ * p₂)) + ξ ^ 2 * p₂) +
      (xP + ξ) ^ 3 * (subP ![xP + ξ, yP] q₃ - 1) := by
    have hcan : (3 : P2) * ξ + p₂ = 0 := by
      dsimp only [ξ]; rw [← hc3, ← mul_assoc, ← map_mul]; norm_num
    change subP ![xP + ξ, yP] g₀.1 = _
    rw [hgeq]
    simp only [subP_add hsh.2.1, subP_mul hsh.2.1, subP_pow hsh.2.1, subP_xP hsh.2.1,
      subP_of_sliceY hsh.2.1 rfl hsp₀, subP_of_sliceY hsh.2.1 rfl hsp₁,
      subP_of_sliceY hsh.2.1 rfl hsp₂, hc3, hc2]
    calc p₀ + (xP + ξ) * p₁ + (xP + ξ) ^ 2 * p₂ + (xP + ξ) ^ 3 * subP ![xP + ξ, yP] q₃
        = xP ^ 3 + p₀ + xP * p₁ +
            (ξ * p₁ + xP * (3 * ξ ^ 2) + ξ ^ 3 + xP * (2 * (ξ * p₂)) + ξ ^ 2 * p₂) +
            (xP + ξ) ^ 3 * (subP ![xP + ξ, yP] q₃ - 1) + xP ^ 2 * (3 * ξ + p₂) := by ring
      _ = _ := by rw [hcan, mul_zero, add_zero]
  have hp₀_ord : ∀ a b, a + b < 4 → cf a b p₀ = 0 := fun a b hab => by
    by_cases ha : a = 0
    · subst ha; rw [hcfp₀]
      by_cases hb : b < 3
      · exact hg₀_ord 0 b (by omega)
      · have hb3 : b = 3 := by omega
        subst hb3; exact hg03
    · exact (sliceY_eq_iff p₀).mp hsp₀ a b ha
  have hp₁_ord : ∀ a b, a + b < 3 → cf a b p₁ = 0 := fun a b hab => by
    by_cases ha : a = 0
    · subst ha; rw [hcfp₁]
      by_cases hb : b < 2
      · exact hg₀_ord 1 b (by omega)
      · have hb2 : b = 2 := by omega
        subst hb2; exact hg12
    · exact (sliceY_eq_iff p₁).mp hsp₁ a b ha
  have hp₂_ord : ∀ a b, a + b < 2 → cf a b p₂ = 0 := fun a b hab => by
    by_cases ha : a = 0
    · subst ha; rw [hcfp₂]
      by_cases hb : b < 1
      · exact hg₀_ord 2 b (by omega)
      · have hb1 : b = 1 := by omega
        subst hb1; exact hg21
    · exact (sliceY_eq_iff p₂).mp hsp₂ a b ha
  have hpure : ∀ u v : P2, sliceY u = u → sliceY v = v → sliceY (u * v) = u * v := fun u v hu hv => by
    dsimp only [sliceY]; rw [subP_mul cc_sliceY_map]; change sliceY u * sliceY v = _; rw [hu, hv]
  have hsξ2 : sliceY (ξ ^ 2) = ξ ^ 2 := by rw [pow_two]; exact hpure ξ ξ hsξ hsξ
  have hmid_zero : ∀ a b, (a ≤ 1 ∧ a + b < 5) ∨ 2 ≤ a →
      cf a b (ξ * p₁ + xP * (cP 3 * ξ ^ 2) + ξ ^ 3 + xP * (cP 2 * (ξ * p₂)) + ξ ^ 2 * p₂) = 0 := by
    intro a b hab
    have hz : ∀ u : P2, (∀ c d, c + d < 5 → cf c d u = 0) → (∀ c d, 2 ≤ c → cf c d u = 0) →
        cf a b u = 0 := fun u h5 h2 => by
      rcases hab with ⟨_, h⟩ | h; exact h5 a b h; exact h2 a b h
    have hx1 : ∀ c d, 2 ≤ c → ∀ v : P2, sliceY v = v → ∀ z : ℂ, cf c d (xP * (cP z * v)) = 0 := by
      intro c d hc v hv z
      have := cf_xP_pow_mul 1 c d (cP z * v); rw [pow_one] at this
      rw [this, if_pos (by omega), cf_cP_mul, (sliceY_eq_iff v).mp hv (c - 1) d (by omega), mul_zero]
    have h1 := hz (ξ * p₁) (fun _ _ h => cf_mul_eq_zero_of_ord hξ_ord2 hp₁_ord h)
      (fun c d hc => (sliceY_eq_iff _).mp (hpure _ _ hsξ hsp₁) c d (by omega))
    have h2 := hz (xP * (cP 3 * ξ ^ 2))
      (fun _ _ h => cf_mul_eq_zero_of_ord (m := 1) (n := 4)
        (fun x y h' => by simp [cf_xP, show ¬(x = 1 ∧ y = 0) by omega])
        (fun x y h' => by rw [cf_cP_mul, cf_pow_eq_zero_of_ord hξ_ord2 (by omega), mul_zero]) h)
      (fun c d hc => hx1 c d hc _ hsξ2 3)
    have h3 := hz (ξ ^ 3) (fun _ _ h => cf_pow_eq_zero_of_ord hξ_ord2 (by omega))
      (fun c d hc => (sliceY_eq_iff _).mp (by rw [pow_succ]; exact hpure _ _ hsξ2 hsξ) c d (by omega))
    have h4 := hz (xP * (cP 2 * (ξ * p₂)))
      (fun _ _ h => cf_mul_eq_zero_of_ord (m := 1) (n := 4)
        (fun x y h' => by simp [cf_xP, show ¬(x = 1 ∧ y = 0) by omega])
        (fun x y h' => by rw [cf_cP_mul, cf_mul_eq_zero_of_ord hξ_ord2 hp₂_ord h', mul_zero]) h)
      (fun c d hc => hx1 c d hc _ (hpure _ _ hsξ hsp₂) 2)
    have h5 := hz (ξ ^ 2 * p₂)
      (fun _ _ h => cf_mul_eq_zero_of_ord (fun _ _ h' => cf_pow_eq_zero_of_ord hξ_ord2 (by omega)) hp₂_ord (by omega))
      (fun c d hc => (sliceY_eq_iff _).mp (hpure _ _ hsξ2 hsp₂) c d (by omega))
    simp only [cf_add, h1, h2, h3, h4, h5, add_zero]
  have htail_zero : ∀ a b, 2 * a + b ≤ 6 →
      cf a b ((xP + ξ) ^ 3 * (subP ![xP + ξ, yP] q₃ - 1)) = 0 := fun a b hab =>
    cf_mul_eq_zero_of_wt (w₀ := 2) (w₁ := 1) (m := 6) (n := 1)
      (fun _ _ h => cf_pow_eq_zero_of_wt (w₀ := 2) (w₁ := 1) (m := 2) (k := 3)
        (fun c d h' => by rw [cf_add, cf_xP, if_neg (by omega), zero_add]; exact hξ_ord2 c d (by omega)) h)
      (fun c d h => by
        have h0 : c = 0 ∧ d = 0 := by omega
        rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero, hr_cc])
      (by omega)
  have hg_30 : cf 3 0 g.1 = 1 := by
    rw [hg_clean, cf_add, cf_add, hmid_zero 3 0 (Or.inr (by omega)), htail_zero 3 0 (by omega),
      cf_add, cf_add]
    have hxp : cf 3 0 (xP * p₁) = 0 := by
      have := cf_xP_pow_mul 1 3 0 p₁; rw [pow_one] at this
      rw [this, if_pos (by omega)]; exact (sliceY_eq_iff p₁).mp hsp₁ 2 0 (by omega)
    rw [show cf 3 0 (xP ^ 3) = 1 by simpa using cf_monomial 3 0 3 0,
      (sliceY_eq_iff p₀).mp hsp₀ 3 0 (by omega), hxp]; ring
  have hg_2b : ∀ b ≤ 2, cf 2 b g.1 = 0 := fun b hb => by
    rw [hg_clean, cf_add, cf_add, hmid_zero 2 b (Or.inr le_rfl), htail_zero 2 b (by omega),
      cf_add, cf_add]
    have hxp : cf 2 b (xP * p₁) = 0 := by
      have := cf_xP_pow_mul 1 2 b p₁; rw [pow_one] at this
      rw [this, if_pos (by omega)]; exact (sliceY_eq_iff p₁).mp hsp₁ 1 b (by omega)
    rw [show cf 2 b (xP ^ 3) = 0 by simpa using cf_monomial 2 b 3 0,
      (sliceY_eq_iff p₀).mp hsp₀ 2 b (by omega), hxp]; ring
  have hg_1b : ∀ b < 3, cf 1 b g.1 = 0 := fun b hb => by
    rw [hg_clean, cf_add, cf_add, hmid_zero 1 b (Or.inl ⟨le_rfl, by omega⟩),
      htail_zero 1 b (by omega), cf_add, cf_add]
    have hxp : cf 1 b (xP * p₁) = 0 := by
      have := cf_xP_pow_mul 1 1 b p₁; rw [pow_one] at this
      rw [this, if_pos le_rfl]; exact hp₁_ord 0 b (by omega)
    rw [show cf 1 b (xP ^ 3) = 0 by simpa using cf_monomial 1 b 3 0,
      (sliceY_eq_iff p₀).mp hsp₀ 1 b (by omega), hxp]; ring
  have hg_0b : ∀ b < 4, cf 0 b g.1 = 0 := fun b hb => by
    rw [hg_clean, cf_add, cf_add, hmid_zero 0 b (Or.inl ⟨by omega, by omega⟩),
      htail_zero 0 b (by omega), cf_add, cf_add]
    have hxp : cf 0 b (xP * p₁) = 0 := by
      have := cf_xP_pow_mul 1 0 b p₁; rw [pow_one] at this; simpa using this
    rw [show cf 0 b (xP ^ 3) = 0 by simpa using cf_monomial 0 b 3 0,
      hp₀_ord 0 b (by omega), hxp]; ring
  have hrescaleY : ∀ {lam : ℂ}, lam ≠ 0 → ∃ h : Ah, RightEquiv g h ∧
      ∀ a b, cf a b h.1 = lam ^ b * cf a b g.1 := by
    intro lam hlam
    have hL := linCoord_isAlgCoord (a := 1) (b := 0) (c := 0) (d := lam) (by simp [hlam])
    refine ⟨algEquivOfCoord hL g, ⟨algEquivOfCoord hL, rfl⟩, fun a b => ?_⟩
    change cf a b (subP _ g.1) = _
    rw [cf_subP_eq_jetPoly hL.2.1 g.1 (N := a + b + 1) (by omega), subP_coe hL.2.1]
    simp only [jetPoly, map_sum, aeval_monomial_idx, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, cf_smul, mul_pow, ← map_pow]
    have hmon : ∀ i j, cf a b (xP ^ i * (cP (lam ^ j) * yP ^ j)) =
        if a = i ∧ b = j then lam ^ j else 0 := fun i j => by
      rw [show xP ^ i * (cP (lam ^ j) * yP ^ j) = cP (lam ^ j) * (xP ^ i * yP ^ j) by ring,
        cf_cP_mul, cf_monomial]; split_ifs <;> ring
    simp only [hmon, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro j _ hj; exact if_neg fun h => hj h.2.symm
      · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hi h.1.symm
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  by_cases h04 : cf 0 4 g.1 ≠ 0
  · obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (cf 0 4 g.1)⁻¹ (by omega : 0 < 4)
    have hlam0 : lam ≠ 0 := fun e => inv_ne_zero h04 (by rw [← hlam, e]; norm_num)
    obtain ⟨h, hgh, hcfh⟩ := hrescaleY hlam0
    refine Or.inl (rightEquiv_trans (rightEquiv_trans hfg hgh)
      (normalForm_E6_E8 (Or.inl rfl) (by rw [hcfh, pow_zero, one_mul, hg_30])
        (by rw [hcfh, hlam, inv_mul_cancel₀ h04]) fun a b hab => ?_))
    by_cases h1 : a = 3 ∧ b = 0; · exact Or.inl h1
    by_cases h2 : a = 0 ∧ b = 4; · exact Or.inr (Or.inl h2)
    right; right; rw [hcfh]
    have h0 : cf a b g.1 = 0 := by
      rcases a with _ | _ | _ | a
      · exact hg_0b b (by omega)
      · exact hg_1b b (by omega)
      · exact hg_2b b (by omega)
      · omega
    rw [h0, mul_zero]
  · push Not at h04
    by_cases h13 : cf 1 3 g.1 ≠ 0
    · obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (cf 1 3 g.1)⁻¹ (by omega : 0 < 3)
      have hlam0 : lam ≠ 0 := fun e => inv_ne_zero h13 (by rw [← hlam, e]; norm_num)
      obtain ⟨h, hgh, hcfh⟩ := hrescaleY hlam0
      refine Or.inr (Or.inl (rightEquiv_trans (rightEquiv_trans hfg hgh)
        (normalForm_E7 (by rw [hcfh, pow_zero, one_mul, hg_30])
          (by rw [hcfh, hlam, inv_mul_cancel₀ h13]) fun a b hab => ?_)))
      by_cases h1 : a = 3 ∧ b = 0; · exact Or.inl h1
      by_cases h2 : a = 1 ∧ b = 3; · exact Or.inr (Or.inl h2)
      right; right; rw [hcfh]
      have h0 : cf a b g.1 = 0 := by
        rcases a with _ | _ | _ | a
        · by_cases hb4 : b = 4; · subst hb4; exact h04
          · exact hg_0b b (by omega)
        · exact hg_1b b (by omega)
        · exact hg_2b b (by omega)
        · omega
      rw [h0, mul_zero]
    · push Not at h13
      by_cases h05 : cf 0 5 g.1 ≠ 0
      · obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (cf 0 5 g.1)⁻¹ (by omega : 0 < 5)
        have hlam0 : lam ≠ 0 := fun e => inv_ne_zero h05 (by rw [← hlam, e]; norm_num)
        obtain ⟨h, hgh, hcfh⟩ := hrescaleY hlam0
        refine Or.inr (Or.inr (Or.inl (rightEquiv_trans (rightEquiv_trans hfg hgh)
          (normalForm_E6_E8 (Or.inr rfl) (by rw [hcfh, pow_zero, one_mul, hg_30])
            (by rw [hcfh, hlam, inv_mul_cancel₀ h05]) fun a b hab => ?_))))
        by_cases h1 : a = 3 ∧ b = 0; · exact Or.inl h1
        by_cases h2 : a = 0 ∧ b = 5; · exact Or.inr (Or.inl h2)
        right; right; rw [hcfh]
        have h0 : cf a b g.1 = 0 := by
          rcases a with _ | _ | _ | a
          · by_cases hb4 : b = 4; · subst hb4; exact h04
            · exact hg_0b b (by omega)
          · by_cases hb3 : b = 3; · subst hb3; exact h13
            · exact hg_1b b (by omega)
          · exact hg_2b b (by omega)
          · omega
        rw [h0, mul_zero]
      · push Not at h05
        refine Or.inr (Or.inr (Or.inr ⟨g, hfg, hg_30, hg_2b 2 le_rfl, fun a b hab => ?_⟩))
        rcases a with _ | _ | _ | a
        · by_cases hb4 : b < 4
          · exact hg_0b b hb4
          · rcases (show b = 4 ∨ b = 5 by omega) with rfl | rfl
            · exact h04
            · exact h05
        · by_cases hb3 : b < 3
          · exact hg_1b b hb3
          · have hb3' : b = 3 := by omega
            subst hb3'; exact h13
        · exact hg_2b b (by omega)
        · omega

lemma master_dichotomy {f : Ah} (hiso : IsIsolatedSingularity f) :
    (∃ t : ADEType, RightEquiv f t.normalForm) ∨
    f ∈ henselMaximalIdeal ^ 4 ∨
    (∃ g : Ah, RightEquiv f g ∧ IsJ10Wall g) := by
  have hord2 := (mem_henselMaximalIdeal_pow_iff 2 f).mp hiso.1
  by_cases h2 : ∃ a b, a + b = 2 ∧ cf a b f.1 ≠ 0
  · obtain ⟨n, hn, hre⟩ := normalForm_A hiso h2
    exact Or.inl ⟨ADEType.A n hn, hre⟩
  · push Not at h2
    have hf3 : f ∈ henselMaximalIdeal ^ 3 := (mem_henselMaximalIdeal_pow_iff 3 f).mpr fun a b hab => by
      by_cases hlt : a + b < 2; · exact hord2 a b hlt
      · exact h2 a b (by omega)
    by_cases h3 : ∃ a b, a + b = 3 ∧ cf a b f.1 ≠ 0
    · by_cases hc : IsCube3 f.1
      · rcases cube3_dichotomy hf3 h3 hc with h | h | h | hJ
        · exact Or.inl ⟨ADEType.E6, h⟩
        · exact Or.inl ⟨ADEType.E7, h⟩
        · exact Or.inl ⟨ADEType.E8, h⟩
        · exact Or.inr (Or.inr hJ)
      · obtain ⟨n, hn, hre⟩ := normalForm_D hiso hf3 h3 hc
        exact Or.inl ⟨ADEType.D n hn, hre⟩
    · push Not at h3
      refine Or.inr (Or.inl ((mem_henselMaximalIdeal_pow_iff 4 f).mpr fun a b hab => ?_))
      by_cases hlt : a + b < 3
      · exact (mem_henselMaximalIdeal_pow_iff 3 f).mp hf3 a b hlt
      · exact h3 a b (by omega)


open scoped Classical

/-! ### Section 4: Non-simplicity of `X_9` (`f ∈ 𝔪⁴`) and `J_{10}` (`IsJ10Wall`) -/

lemma poly_exists_eval_ne_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    ∃ z : ℂ, Q.eval z ≠ 0 := by
  by_contra hall
  push Not at hall
  let S : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun k : ℕ => (k : ℂ))
  have hcard : S.card = Q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : S ⊆ Q.roots.toFinset := fun z hz => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact hall z
  have hle : S.card ≤ Q.natDegree :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
  omega

lemma mvPoly_exists_eval_mul_ne_zero {m : ℕ} {p₁ p₂ : MvPolynomial (Fin m) ℂ}
    (h₁ : ∃ w, MvPolynomial.eval w p₁ ≠ 0) (h₂ : ∃ w, MvPolynomial.eval w p₂ ≠ 0) :
    ∃ w, MvPolynomial.eval w (p₁ * p₂) ≠ 0 := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  let line : Fin m → Polynomial ℂ :=
    fun i => Polynomial.C (w₁ i) + Polynomial.C (w₂ i - w₁ i) * Polynomial.X
  let φ : MvPolynomial (Fin m) ℂ →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C line
  have hev : ∀ (p : MvPolynomial (Fin m) ℂ) (z : ℂ),
      (φ p).eval z = MvPolynomial.eval (fun i => w₁ i + (w₂ i - w₁ i) * z) p := by
    intro p z
    change Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C line p) = _
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, hf, hg]
    | mul_X f i hf =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
        MvPolynomial.eval_X, hf]
      simp [line]
  have hq₁ : φ p₁ ≠ 0 := fun h => hw₁ (by
    have h0 := hev p₁ 0; simp [h] at h0; exact h0.symm)
  have hq₂ : φ p₂ ≠ 0 := fun h => hw₂ (by
    have h1 := hev p₂ 1; simp [h] at h1; exact h1.symm)
  obtain ⟨z, hz⟩ := poly_exists_eval_ne_zero (mul_ne_zero hq₁ hq₂)
  refine ⟨fun i => w₁ i + (w₂ i - w₁ i) * z, ?_⟩
  rw [← hev (p₁ * p₂) z, map_mul]
  exact hz

lemma mvPoly_exists_ball_eval_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : ∃ w, MvPolynomial.eval w P ≠ 0) (c : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Fin m → ℂ, (∀ i, ‖t i‖ < ε) ∧ MvPolynomial.eval (c + t) P ≠ 0 := by
  obtain ⟨w, hw⟩ := hP
  let line : Fin m → Polynomial ℂ :=
    fun i => Polynomial.C (c i) + Polynomial.C (w i - c i) * Polynomial.X
  let Q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C line P
  have hev : ∀ (p : MvPolynomial (Fin m) ℂ) (z : ℂ),
      (MvPolynomial.eval₂ Polynomial.C line p).eval z =
        MvPolynomial.eval (fun i => c i + (w i - c i) * z) p := by
    intro p z
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, hf, hg]
    | mul_X f i hf =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
        MvPolynomial.eval_X, hf]
      simp [line]
  have hQ : Q ≠ 0 := fun h => hw (by
    have h1 := hev P 1; change Q.eval 1 = _ at h1; simp [h] at h1; exact h1.symm)
  let M : ℝ := 1 + ∑ i : Fin m, ‖w i - c i‖
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin m, ‖w i - c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let zFn : ℕ → ℂ := fun k => (((δ / ((k : ℝ) + 1)) : ℝ) : ℂ)
  have hinj : Function.Injective zFn := by
    intro k₁ k₂ hk
    have hr : δ / ((k₁ : ℝ) + 1) = δ / ((k₂ : ℝ) + 1) := Complex.ofReal_injective hk
    have hp₁ : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
    have hp₂ : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hp₁.ne' hp₂.ne'] at hr
    have hlin : (k₁ : ℝ) = (k₂ : ℝ) := by nlinarith
    exact Nat.cast_injective hlin
  have hex : ∃ k : ℕ, Q.eval (zFn k) ≠ 0 := by
    by_contra hall
    push Not at hall
    let S : Finset ℂ := (Finset.range (Q.natDegree + 1)).image zFn
    have hcard : S.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : S ⊆ Q.roots.toFinset := fun z hz => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
      exact hall k
    have hle : S.card ≤ Q.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
    omega
  obtain ⟨k, hk⟩ := hex
  refine ⟨fun i => (w i - c i) * zFn k, fun i => ?_, ?_⟩
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hzk_pos : 0 < δ / ((k : ℝ) + 1) := div_pos hδ hpos
    have hzk_le : δ / ((k : ℝ) + 1) ≤ δ :=
      div_le_self hδ.le (by linarith [k.cast_nonneg (α := ℝ)])
    have hi_lt : ‖w i - c i‖ < M := by
      have hle : ‖w i - c i‖ ≤ ∑ j : Fin m, ‖w j - c j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (w j - c j)) (Finset.mem_univ i)
      linarith
    have hzn : ‖zFn k‖ = δ / ((k : ℝ) + 1) := by
      dsimp only [zFn]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzk_pos]
    rw [norm_mul, hzn]
    calc ‖w i - c i‖ * (δ / ((k : ℝ) + 1))
        ≤ ‖w i - c i‖ * δ := mul_le_mul_of_nonneg_left hzk_le (norm_nonneg _)
      _ ≤ M * δ := mul_le_mul_of_nonneg_right hi_lt.le hδ.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM.ne']
      _ < ε := by linarith
  · have heq : (c + fun i => (w i - c i) * zFn k) = fun i => c i + (w i - c i) * zFn k := rfl
    rw [heq, ← hev P (zFn k)]
    exact hk

noncomputable def j4 (f : P2) : Fin 5 → ℂ :=
  ![cf 4 0 f, cf 3 1 f, cf 2 2 f, cf 1 3 f, cf 0 4 f]

def qI (q : Fin 5 → ℂ) : ℂ :=
  12 * q 0 * q 4 - 3 * q 1 * q 3 + q 2 ^ 2

def qJ (q : Fin 5 → ℂ) : ℂ :=
  72 * q 0 * q 2 * q 4 + 9 * q 1 * q 2 * q 3 -
    27 * q 0 * q 3 ^ 2 - 27 * q 4 * q 1 ^ 2 - 2 * q 2 ^ 3

def qDisc (q : Fin 5 → ℂ) : ℂ :=
  qI q ^ 3 - 27 * qJ q ^ 2

noncomputable def qRatio (q : Fin 5 → ℂ) : ℂ :=
  qI q ^ 3 / qDisc q

def qAct (a b c d : ℂ) (q : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![q 0 * a ^ 4 + q 1 * (a ^ 3 * c) + q 2 * (a ^ 2 * c ^ 2) + q 3 * (a * c ^ 3) + q 4 * c ^ 4,
    q 0 * (4 * a ^ 3 * b) + q 1 * (3 * a ^ 2 * b * c + a ^ 3 * d) +
      q 2 * (2 * a * b * c ^ 2 + 2 * a ^ 2 * c * d) +
      q 3 * (b * c ^ 3 + 3 * a * c ^ 2 * d) + q 4 * (4 * c ^ 3 * d),
    q 0 * (6 * a ^ 2 * b ^ 2) + q 1 * (3 * a * b ^ 2 * c + 3 * a ^ 2 * b * d) +
      q 2 * (b ^ 2 * c ^ 2 + 4 * a * b * c * d + a ^ 2 * d ^ 2) +
      q 3 * (3 * b * c ^ 2 * d + 3 * a * c * d ^ 2) + q 4 * (6 * c ^ 2 * d ^ 2),
    q 0 * (4 * a * b ^ 3) + q 1 * (b ^ 3 * c + 3 * a * b ^ 2 * d) +
      q 2 * (2 * b ^ 2 * c * d + 2 * a * b * d ^ 2) +
      q 3 * (3 * b * c * d ^ 2 + a * d ^ 3) + q 4 * (4 * c * d ^ 3),
    q 0 * b ^ 4 + q 1 * (b ^ 3 * d) + q 2 * (b ^ 2 * d ^ 2) + q 3 * (b * d ^ 3) + q 4 * d ^ 4]

lemma qAct_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) (q : Fin 5 → ℂ) :
    qAct a₁ b₁ c₁ d₁ (qAct a₂ b₂ c₂ d₂ q) =
      qAct (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
        (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) q := by
  ext i
  fin_cases i <;>
    simp only [qAct, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

lemma qI_qJ_swap (q : Fin 5 → ℂ) :
    qI (qAct 0 1 1 0 q) = qI q ∧ qJ (qAct 0 1 1 0 q) = qJ q := by
  constructor <;>
    simp only [qI, qJ, qAct, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

lemma qI_qJ_diag (a d : ℂ) (q : Fin 5 → ℂ) :
    qI (qAct a 0 0 d q) = (a * d) ^ 4 * qI q ∧
      qJ (qAct a 0 0 d q) = (a * d) ^ 6 * qJ q := by
  constructor <;>
    simp only [qI, qJ, qAct, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

lemma qI_qJ_ushear (b : ℂ) (q : Fin 5 → ℂ) :
    qI (qAct 1 b 0 1 q) = qI q ∧ qJ (qAct 1 b 0 1 q) = qJ q := by
  constructor <;>
    simp only [qI, qJ, qAct, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

lemma qI_qJ_lshear (c : ℂ) (q : Fin 5 → ℂ) :
    qI (qAct 1 0 c 1 q) = qI q ∧ qJ (qAct 1 0 c 1 q) = qJ q := by
  have heq : qAct 1 0 c 1 q = qAct 0 1 1 0 (qAct 1 c 0 1 (qAct 0 1 1 0 q)) := by
    rw [qAct_comp, qAct_comp]; congr 1 <;> ring
  rw [heq, (qI_qJ_swap _).1, (qI_qJ_ushear _ _).1, (qI_qJ_swap _).1,
    (qI_qJ_swap _).2, (qI_qJ_ushear _ _).2, (qI_qJ_swap _).2]
  exact ⟨rfl, rfl⟩

lemma qI_qJ_qAct {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (q : Fin 5 → ℂ) :
    qI (qAct a b c d q) = (a * d - b * c) ^ 4 * qI q ∧
      qJ (qAct a b c d q) = (a * d - b * c) ^ 6 * qJ q := by
  have hcase : ∀ {a' b' c' d' : ℂ}, a' ≠ 0 → ∀ r : Fin 5 → ℂ,
      qI (qAct a' b' c' d' r) = (a' * d' - b' * c') ^ 4 * qI r ∧
        qJ (qAct a' b' c' d' r) = (a' * d' - b' * c') ^ 6 * qJ r := by
    intro a' b' c' d' ha r
    let D : ℂ := a' * d' - b' * c'
    have hfac : qAct a' b' c' d' r =
        qAct 1 (a'⁻¹ * b') 0 1 (qAct a' 0 0 (D * a'⁻¹) (qAct 1 0 (c' * a'⁻¹) 1 r)) := by
      rw [qAct_comp, qAct_comp]
      congr 1
      · ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · dsimp only [D]; field_simp [ha]; ring
    have hD : a' * (D * a'⁻¹) = D := by field_simp [ha]
    rw [hfac, (qI_qJ_ushear _ _).1, (qI_qJ_diag _ _ _).1, (qI_qJ_lshear _ _).1,
      (qI_qJ_ushear _ _).2, (qI_qJ_diag _ _ _).2, (qI_qJ_lshear _ _).2, hD]
    exact ⟨rfl, rfl⟩
  by_cases ha : a ≠ 0
  · exact hcase ha q
  · push Not at ha
    subst ha
    have hc : c ≠ 0 := fun hc0 => hdet (by rw [hc0]; ring)
    have hfac2 : qAct 0 b c d q = qAct c d 0 b (qAct 0 1 1 0 q) := by
      rw [qAct_comp]; congr 1 <;> ring
    obtain ⟨e1, e2⟩ := hcase (a' := c) (b' := d) (c' := 0) (d' := b) hc (qAct 0 1 1 0 q)
    rw [hfac2, e1, e2, (qI_qJ_swap q).1, (qI_qJ_swap q).2]
    exact ⟨by ring, by ring⟩

lemma poly_coeff_hom4 (c4 c3 c2 c1 c0 : ℂ) :
    let q : Poly2 :=
      MvPolynomial.C c4 * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C c3 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1) +
      MvPolynomial.C c2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C c1 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3) +
      MvPolynomial.C c0 * MvPolynomial.X 1 ^ 4
    MvPolynomial.coeff (idx 4 0) q = c4 ∧
    MvPolynomial.coeff (idx 3 1) q = c3 ∧
    MvPolynomial.coeff (idx 2 2) q = c2 ∧
    MvPolynomial.coeff (idx 1 3) q = c1 ∧
    MvPolynomial.coeff (idx 0 4) q = c0 := by
  have hm : ∀ u v a b,
      cf u v (((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : Poly2) : P2)) =
        if u = a ∧ v = b then 1 else 0 := fun u v a b => by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
      MvPolynomial.coe_X, MvPolynomial.coe_X]
    exact cf_monomial u v a b
  have hconv : ∀ (u v : ℕ) (p : Poly2), MvPolynomial.coeff (idx u v) p = cf u v (p : P2) :=
    fun u v p => (MvPolynomial.coeff_coe p (idx u v)).symm
  intro q
  have hq : (q : P2) = cP c4 * (xP ^ 4 * yP ^ 0) + cP c3 * (xP ^ 3 * yP ^ 1) +
      cP c2 * (xP ^ 2 * yP ^ 2) + cP c1 * (xP ^ 1 * yP ^ 3) + cP c0 * (xP ^ 0 * yP ^ 4) := by
    simp [q]
  let _ := hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hconv, hq]; simp only [cf_add, cf_cP_mul, cf_monomial]; norm_num)

lemma j4_of_rightEquiv {f g : Ah} (hf4 : f ∈ henselMaximalIdeal ^ 4) (h : RightEquiv f g) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ j4 g.1 = qAct a b c d (j4 f.1) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ, hψeq⟩ := coord_of_algEquiv φ
  have hfg : g.1 = subP ψ f.1 := by rw [← hφ, hψeq]
  let a : ℂ := cf 1 0 (ψ 0)
  let b : ℂ := cf 0 1 (ψ 0)
  let c : ℂ := cf 1 0 (ψ 1)
  let d : ℂ := cf 0 1 (ψ 1)
  have hdet : a * d - b * c ≠ 0 := hψ.2.2
  have hord := (mem_henselMaximalIdeal_pow_iff 4 f).mp hf4
  let ψL : Fin 2 → P2 := ![cP a * xP + cP b * yP, cP c * xP + cP d * yP]
  have hccL : ∀ i, cc (ψL i) = 0 :=
    cc_pair (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
      (by rw [cc_add, cc_mul, cc_mul, cc_xP, cc_yP, mul_zero, mul_zero, add_zero])
  have hlin : ∀ t x y, x + y = 1 → cf x y (ψ t) = cf x y (ψL t) := by
    intro t x y hxy
    have hcs : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
    rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl <;>
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ψL, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
        cf_add, cf_cP_mul, cf_xP, cf_yP] <;> norm_num
  have h0ψ : ∀ t x y, x + y < 1 → cf x y (ψ t) = 0 := fun t x y hxy => by
    have h0 : x = 0 ∧ y = 0 := by omega
    rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hψ.2.1 t
  have h0L : ∀ t x y, x + y < 1 → cf x y (ψL t) = 0 := fun t x y hxy => by
    have h0 : x = 0 ∧ y = 0 := by omega
    rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hccL t
  have hm1 : ∀ (m₁ m₂ : ℕ) (p₁ p₂ q₁ q₂ : P2),
      (∀ x y, x + y < m₁ → cf x y p₁ = 0) → (∀ x y, x + y < m₁ → cf x y p₂ = 0) →
      (∀ x y, x + y = m₁ → cf x y p₁ = cf x y p₂) →
      (∀ x y, x + y < m₂ → cf x y q₁ = 0) → (∀ x y, x + y < m₂ → cf x y q₂ = 0) →
      (∀ x y, x + y = m₂ → cf x y q₁ = cf x y q₂) →
      ∀ x y, x + y = m₁ + m₂ → cf x y (p₁ * q₁) = cf x y (p₂ * q₂) := by
    intro m₁ m₂ p₁ p₂ q₁ q₂ hp1 hp2 hpe hq1 hq2 hqe x y hxy
    rw [cf_mul, cf_mul]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_antidiagonal] at hr hs
    by_cases h1 : r.1 + s.1 < m₁
    · rw [hp1 _ _ h1, hp2 _ _ h1, zero_mul, zero_mul]
    · by_cases h2 : r.2 + s.2 < m₂
      · rw [hq1 _ _ h2, hq2 _ _ h2, mul_zero, mul_zero]
      · rw [hpe _ _ (by omega), hqe _ _ (by omega)]
  have hpw : ∀ t m x y, x + y = m → cf x y (ψ t ^ m) = cf x y (ψL t ^ m) := by
    intro t m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro x y hxy; rw [pow_succ, pow_succ]
      exact hm1 m 1 _ _ _ _
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ t) (by omega))
        (fun _ _ h => cf_pow_eq_zero_of_ord (h0L t) (by omega)) ihm
        (h0ψ t) (h0L t) (hlin t) x y (by omega)
  let L0 : Poly2 := MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1
  let L1 : Poly2 := MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1
  let P : Poly2 :=
    MvPolynomial.C (cf 4 0 f.1) * L0 ^ 4 +
    MvPolynomial.C (cf 3 1 f.1) * (L0 ^ 3 * L1) +
    MvPolynomial.C (cf 2 2 f.1) * (L0 ^ 2 * L1 ^ 2) +
    MvPolynomial.C (cf 1 3 f.1) * (L0 * L1 ^ 3) +
    MvPolynomial.C (cf 0 4 f.1) * L1 ^ 4
  have heq4 : ∀ u v, u + v = 4 → cf u v g.1 = MvPolynomial.coeff (idx u v) P := by
    intro u v huv
    rw [hfg, cf_subP_eq_jetPoly hψ.2.1 f.1 (N := 5) (by omega), subP_coe hψ.2.1]
    have hag : cf u v (MvPolynomial.aeval ψ (jetPoly 5 f.1)) =
        cf u v (MvPolynomial.aeval ψL (jetPoly 5 f.1)) := by
      simp only [jetPoly, map_sum, aeval_monomial_idx, cf_smul]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      by_cases hij : i + j < 4
      · rw [hord i j hij, zero_mul, zero_mul]
      · by_cases hij4 : i + j = 4
        · congr 1
          exact hm1 i j _ _ _ _
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 0) (by omega))
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 0) (by omega)) (hpw 0 i)
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 1) (by omega))
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 1) (by omega)) (hpw 1 j) u v (by omega)
        · have hgt : 4 < i + j := by omega
          have hz1 : cf u v (ψ 0 ^ i * ψ 1 ^ j) = 0 :=
            cf_mul_eq_zero_of_ord
              (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 0) (by omega))
              (fun _ _ h => cf_pow_eq_zero_of_ord (h0ψ 1) (by omega)) (by omega)
          have hz2 : cf u v (ψL 0 ^ i * ψL 1 ^ j) = 0 :=
            cf_mul_eq_zero_of_ord
              (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 0) (by omega))
              (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 1) (by omega)) (by omega)
          rw [hz1, hz2]
    rw [hag]
    have hPcoe : cf u v (MvPolynomial.aeval ψL (jetPoly 5 f.1)) = cf u v (P : P2) := by
      simp only [jetPoly, map_sum, aeval_monomial_idx, cf_smul]
      have hterm : ∀ i j, i + j ≠ 4 → cf i j f.1 * cf u v (ψL 0 ^ i * ψL 1 ^ j) = 0 := by
        intro i j hij
        by_cases hlt : i + j < 4
        · rw [hord i j hlt, zero_mul]
        · rw [cf_mul_eq_zero_of_ord
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 0) (by omega))
            (fun _ _ h => cf_pow_eq_zero_of_ord (h0L 1) (by omega)) (by omega), mul_zero]
      have hrow : ∀ i ≤ 4, ∑ j ∈ Finset.range (5 - i), cf i j f.1 * cf u v (ψL 0 ^ i * ψL 1 ^ j) =
          cf i (4 - i) f.1 * cf u v (ψL 0 ^ i * ψL 1 ^ (4 - i)) := fun i hi => by
        rw [Finset.sum_eq_single (4 - i)]
        · intro j _ hne; exact hterm i j (by omega)
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have houter : ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
            cf i j f.1 * cf u v (ψL 0 ^ i * ψL 1 ^ j) =
          cf 0 (4 - 0) f.1 * cf u v (ψL 0 ^ 0 * ψL 1 ^ (4 - 0)) +
          cf 1 (4 - 1) f.1 * cf u v (ψL 0 ^ 1 * ψL 1 ^ (4 - 1)) +
          cf 2 (4 - 2) f.1 * cf u v (ψL 0 ^ 2 * ψL 1 ^ (4 - 2)) +
          cf 3 (4 - 3) f.1 * cf u v (ψL 0 ^ 3 * ψL 1 ^ (4 - 3)) +
          cf 4 (4 - 4) f.1 * cf u v (ψL 0 ^ 4 * ψL 1 ^ (4 - 4)) := by
        calc _ = ∑ i ∈ Finset.range 5,
              cf i (4 - i) f.1 * cf u v (ψL 0 ^ i * ψL 1 ^ (4 - i)) :=
              Finset.sum_congr rfl fun i hi => hrow i (by rw [Finset.mem_range] at hi; omega)
          _ = _ := by
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [houter]
      simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one]
      have hL0 : (L0 : P2) = ψL 0 := by simp [L0, ψL]
      have hL1 : (L1 : P2) = ψL 1 := by simp [L1, ψL]
      simp only [P, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
        MvPolynomial.coe_C, hL0, hL1, cf_add, cf_cP_mul]
      ring
    rw [hPcoe, ← MvPolynomial.coeff_coe]
  let r := qAct a b c d (j4 f.1)
  have hexp : P =
      MvPolynomial.C (r 0) * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C (r 1) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1) +
      MvPolynomial.C (r 2) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C (r 3) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3) +
      MvPolynomial.C (r 4) * MvPolynomial.X 1 ^ 4 := by
    simp only [P, L0, L1, r, qAct, j4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hc5 := poly_coeff_hom4 (r 0) (r 1) (r 2) (r 3) (r 4)
  refine ⟨a, b, c, d, hdet, ?_⟩
  ext i
  fin_cases i
  · change cf 4 0 g.1 = r 0; rw [heq4 4 0 rfl, hexp]; exact hc5.1
  · change cf 3 1 g.1 = r 1; rw [heq4 3 1 rfl, hexp]; exact hc5.2.1
  · change cf 2 2 g.1 = r 2; rw [heq4 2 2 rfl, hexp]; exact hc5.2.2.1
  · change cf 1 3 g.1 = r 3; rw [heq4 1 3 rfl, hexp]; exact hc5.2.2.2.1
  · change cf 0 4 g.1 = r 4; rw [heq4 0 4 rfl, hexp]; exact hc5.2.2.2.2

lemma qRatio_eq_of_rightEquiv {f g : Ah} (hf4 : f ∈ henselMaximalIdeal ^ 4)
    (h : RightEquiv f g) :
    qRatio (j4 f.1) = qRatio (j4 g.1) := by
  obtain ⟨a, b, c, d, hdet, hj4⟩ := j4_of_rightEquiv hf4 h
  obtain ⟨hI, hJ⟩ := qI_qJ_qAct hdet (j4 f.1)
  have hD : qDisc (j4 g.1) = (a * d - b * c) ^ 12 * qDisc (j4 f.1) := by
    rw [hj4, qDisc, hI, hJ, qDisc]; ring
  have hI3 : qI (j4 g.1) ^ 3 = (a * d - b * c) ^ 12 * qI (j4 f.1) ^ 3 := by
    rw [hj4, hI]; ring
  have h12 : (a * d - b * c) ^ 12 ≠ 0 := pow_ne_zero 12 hdet
  rw [qRatio, qRatio, hI3, hD, mul_div_mul_left _ _ h12]

lemma polyToAh_monomial_mem_max_sq {a b : ℕ} (hab : 2 ≤ a + b) :
    polyToHenselization (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) ∈
      henselMaximalIdeal ^ 2 := by
  rw [mem_henselMaximalIdeal_pow_iff]
  intro u v huv
  change cf u v (((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : Poly2) : P2)) = 0
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
    MvPolynomial.coe_X, MvPolynomial.coe_X, cf_monomial, if_neg (by omega)]

lemma not_simple_of_mem_pow_four {f : Ah} (hf4 : f ∈ henselMaximalIdeal ^ 4) :
    ¬IsSimpleSingularity f := by
  rintro ⟨_, S, hS⟩
  let g : Fin 5 → Ah := fun i =>
    polyToHenselization (MvPolynomial.X 0 ^ (4 - i.1) * MvPolynomial.X 1 ^ i.1)
  have hg : ∀ i, g i ∈ henselMaximalIdeal ^ 2 := fun i =>
    polyToAh_monomial_mem_max_sq (by have := i.2; omega)
  obtain ⟨ε, hε, hdef⟩ := hS 5 g hg
  let V : Finset ℂ := S.image (fun s => qRatio (j4 s.1))
  let pI : MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.C 12 * MvPolynomial.X 0 * MvPolynomial.X 4 -
      MvPolynomial.C 3 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2
  let pJ : MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.C 72 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 +
      MvPolynomial.C 9 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 -
      MvPolynomial.C 27 * MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 -
      MvPolynomial.C 27 * MvPolynomial.X 4 * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C 2 * MvPolynomial.X 2 ^ 3
  let pD : MvPolynomial (Fin 5) ℂ := pI ^ 3 - MvPolynomial.C 27 * pJ ^ 2
  have hevI : ∀ q, MvPolynomial.eval q pI = qI q := fun q => by simp [pI, qI]
  have hevJ : ∀ q, MvPolynomial.eval q pJ = qJ q := fun q => by simp [pJ, qJ]
  have hevD : ∀ q, MvPolynomial.eval q pD = qDisc q := fun q => by
    simp [pD, hevI, hevJ, qDisc]
  let w₁ : Fin 5 → ℂ := ![1, 0, 0, 0, 1]
  let w₂ : Fin 5 → ℂ := ![1, 0, 0, 1, 0]
  have hw₁ : qI w₁ = 12 ∧ qDisc w₁ = 1728 := by
    simp only [qI, qDisc, qJ, w₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hw₂ : qI w₂ = 0 ∧ qDisc w₂ = -19683 := by
    simp only [qI, qDisc, qJ, w₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  let P : MvPolynomial (Fin 5) ℂ := pD * ∏ v ∈ V, (pI ^ 3 - MvPolynomial.C v * pD)
  have hPne : ∃ w, MvPolynomial.eval w P ≠ 0 := by
    refine mvPoly_exists_eval_mul_ne_zero ⟨w₁, by rw [hevD, hw₁.2]; norm_num⟩ ?_
    refine Finset.prod_induction _ (fun Q => ∃ w, MvPolynomial.eval w Q ≠ 0)
      (fun _ _ => mvPoly_exists_eval_mul_ne_zero) ⟨0, by simp⟩ fun v _ => ?_
    by_cases hv : v = 0
    · refine ⟨w₁, ?_⟩
      simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_C, hevI, hevD, hw₁.1, hw₁.2, hv]
      norm_num
    · refine ⟨w₂, ?_⟩
      simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_C, hevI, hevD, hw₂.1, hw₂.2]
      intro h0
      apply hv
      have : (19683 : ℂ) * v = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  obtain ⟨t, ht, hne⟩ := mvPoly_exists_ball_eval_ne_zero hPne (j4 f.1) hε
  obtain ⟨s, hsS, hre⟩ := hdef t ht
  let ft : Ah := f + ∑ i : Fin 5, t i • g i
  have hft4 : ft ∈ henselMaximalIdeal ^ 4 := by
    refine Ideal.add_mem _ hf4 (Ideal.sum_mem _ fun i _ => ?_)
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    rw [mem_henselMaximalIdeal_pow_iff]
    intro u v huv
    change cf u v (((MvPolynomial.X 0 ^ (4 - i.1) * MvPolynomial.X 1 ^ i.1 : Poly2) : P2)) = 0
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
      MvPolynomial.coe_X, MvPolynomial.coe_X, cf_monomial, if_neg (by have := i.2; omega)]
  have hft_j4 : j4 ft.1 = j4 f.1 + t := by
    have hcf_g : ∀ (i : Fin 5) (a b : ℕ), cf a b (g i).1 =
        if a = 4 - i.1 ∧ b = i.1 then 1 else 0 := fun i a b => by
      change cf a b (((MvPolynomial.X 0 ^ (4 - i.1) * MvPolynomial.X 1 ^ i.1 : Poly2) : P2)) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
        MvPolynomial.coe_X, MvPolynomial.coe_X, cf_monomial]
    have hval : ft.1 = f.1 + ∑ i : Fin 5, t i • (g i).1 := by
      simp [ft, AddSubmonoidClass.coe_finsetSum]
    ext j
    fin_cases j <;>
      simp only [j4, hval, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        cf_add, Fin.sum_univ_five, cf_smul, Fin.isValue, hcf_g] <;>
      norm_num
  rw [← hft_j4] at hne
  simp only [P, map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_C, hevI, hevD] at hne
  have hdisc_ne : qDisc (j4 ft.1) ≠ 0 := left_ne_zero_of_mul hne
  have hprod_ne := right_ne_zero_of_mul hne
  have hrat_eq : qRatio (j4 ft.1) = qRatio (j4 s.1) := qRatio_eq_of_rightEquiv hft4 hre
  have hmemV : qRatio (j4 ft.1) ∈ V := hrat_eq ▸ Finset.mem_image_of_mem _ hsS
  have hfac_ne : qI (j4 ft.1) ^ 3 - qRatio (j4 ft.1) * qDisc (j4 ft.1) ≠ 0 := fun hz =>
    hprod_ne (Finset.prod_eq_zero hmemV hz)
  apply hfac_ne
  rw [qRatio, div_mul_cancel₀ _ hdisc_ne, sub_self]

noncomputable def j10Disc (A B : ℂ) : ℂ :=
  4 * A ^ 3 + 27 * B ^ 2

noncomputable def j10Ratio (A B : ℂ) : ℂ :=
  4 * A ^ 3 / j10Disc A B

lemma j10Wall_rightEquiv {h₁ h₂ : Ah} (hw₁ : IsJ10Wall h₁) (hw₂ : IsJ10Wall h₂)
    (hre : RightEquiv h₁ h₂) :
    ∃ σ : ℂ, σ ≠ 0 ∧
      cf 1 4 h₂.1 ^ 3 = σ ^ 12 * cf 1 4 h₁.1 ^ 3 ∧
      cf 0 6 h₂.1 ^ 2 = σ ^ 12 * cf 0 6 h₁.1 ^ 2 := by
  obtain ⟨φ, hφ⟩ := hre
  obtain ⟨ψ, hψ, hψeq⟩ := coord_of_algEquiv φ
  have h12 : h₂.1 = subP ψ h₁.1 := by rw [← hφ, hψeq]
  have hh₁3 : h₁ ∈ henselMaximalIdeal ^ 3 :=
    (mem_henselMaximalIdeal_pow_iff 3 h₁).mpr fun a b h => hw₁.2.2 a b (by omega)
  let α : ℂ := cf 1 0 (ψ 0)
  let β : ℂ := cf 0 1 (ψ 0)
  let μ : ℂ := cf 1 0 (ψ 1)
  let σ : ℂ := cf 0 1 (ψ 1)
  have hdet : α * σ - β * μ ≠ 0 := hψ.2.2
  -- Extract `α ^ 3 = 1` and `β = 0` from the degree-3 terms of `subP ψ h₁ = h₂`.
  have h3eq : ∀ u v, u + v = 3 → cf u v h₂.1 = cf u v ((cP α * xP + cP β * yP) ^ 3) := by
    intro u v huv
    have hrem : ∀ a b, a + b < 4 → cf a b (h₁.1 - xP ^ 3) = 0 := fun a b hab => by
      have hx3 : cf a b (xP ^ 3) = if a = 3 ∧ b = 0 then 1 else 0 := by
        simpa using cf_monomial a b 3 0
      by_cases h30 : a = 3 ∧ b = 0
      · rcases h30 with ⟨rfl, rfl⟩; simp only [cf_sub, hw₁.1, hx3]; norm_num
      · rw [cf_sub, hx3, if_neg h30, sub_zero]
        exact hw₁.2.2 a b (by omega)
    have hd := cf_subP_eq_zero_of_ord (m := 1) (k := 4) le_rfl
      (fun i x y h => by
        have h0 : x = 0 ∧ y = 0 := by omega
        rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hψ.2.1 i)
      hrem (a := u) (b := v) (by omega)
    rw [subP_sub hψ.2.1, cf_sub, sub_eq_zero] at hd
    rw [h12, hd, subP_pow hψ.2.1, subP_xP hψ.2.1]
    let L : P2 := cP α * xP + cP β * yP
    let r : P2 := ψ 0 - L
    have hL1 : ∀ x y, x + y < 1 → cf x y L = 0 := fun x y h => by
      have h0 : x = 0 ∧ y = 0 := by omega
      rcases h0 with ⟨rfl, rfl⟩; simp only [L, cf_add, cf_cP_mul, cf_xP, cf_yP]; norm_num
    have hr2 : ∀ x y, x + y < 2 → cf x y r = 0 := fun x y h => by
      have hcs : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [r, L, cf_sub, cf_add, cf_cP_mul, cf_xP, cf_yP, cf_zero_zero, hψ.2.1 0]; norm_num
      · simp only [r, L, α, cf_sub, cf_add, cf_cP_mul, cf_xP, cf_yP]; norm_num
      · simp only [r, L, β, cf_sub, cf_add, cf_cP_mul, cf_xP, cf_yP]; norm_num
    have hdecomp : (ψ 0) ^ 3 = L ^ 3 + (cP 3 * (L ^ 2 * r) + cP 3 * (L * r ^ 2) + r ^ 3) := by
      have hψL : ψ 0 = L + r := by simp [r]
      rw [hψL, show cP 3 = (3 : P2) from map_ofNat (algebraMap ℂ P2) 3]; ring
    have hz1 : cf u v (L ^ 2 * r) = 0 :=
      cf_mul_eq_zero_of_ord (fun _ _ h => cf_pow_eq_zero_of_ord hL1 (by omega)) hr2 (by omega)
    have hz2 : cf u v (L * r ^ 2) = 0 :=
      cf_mul_eq_zero_of_ord hL1 (fun _ _ h => cf_pow_eq_zero_of_ord hr2 (by omega)) (by omega)
    have hz3 : cf u v (r ^ 3) = 0 := cf_pow_eq_zero_of_ord hr2 (by omega)
    rw [hdecomp, cf_add, cf_add, cf_add, cf_cP_mul, cf_cP_mul, hz1, hz2, hz3]; ring
  have hα3 : α ^ 3 = 1 := by
    have h := h3eq 3 0 rfl
    rw [hw₂.1] at h
    have hexp : (cP α * xP + cP β * yP) ^ 3 =
        cP (α ^ 3) * xP ^ 3 + cP (3 * α ^ 2 * β) * (xP ^ 2 * yP) +
          cP (3 * α * β ^ 2) * (xP * yP ^ 2) + cP (β ^ 3) * yP ^ 3 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp] at h
    simp only [cf_add, cf_cP_mul,
      show cf 3 0 (xP ^ 3) = 1 by simpa using cf_monomial 3 0 3 0,
      show cf 3 0 (xP ^ 2 * yP) = 0 by simpa using cf_monomial 3 0 2 1,
      show cf 3 0 (xP * yP ^ 2) = 0 by simpa using cf_monomial 3 0 1 2,
      show cf 3 0 (yP ^ 3) = 0 by simpa using cf_monomial 3 0 0 3] at h
    linear_combination -h
  have hβ0 : β = 0 := by
    have h := h3eq 0 3 rfl
    rw [hw₂.2.2 0 3 (by omega)] at h
    have hexp : (cP α * xP + cP β * yP) ^ 3 =
        cP (α ^ 3) * xP ^ 3 + cP (3 * α ^ 2 * β) * (xP ^ 2 * yP) +
          cP (3 * α * β ^ 2) * (xP * yP ^ 2) + cP (β ^ 3) * yP ^ 3 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp] at h
    simp only [cf_add, cf_cP_mul,
      show cf 0 3 (xP ^ 3) = 0 by simpa using cf_monomial 0 3 3 0,
      show cf 0 3 (xP ^ 2 * yP) = 0 by simpa using cf_monomial 0 3 2 1,
      show cf 0 3 (xP * yP ^ 2) = 0 by simpa using cf_monomial 0 3 1 2,
      show cf 0 3 (yP ^ 3) = 1 by simpa using cf_monomial 0 3 0 3] at h
    have hb3 : β ^ 3 = 0 := by linear_combination -h
    exact (pow_eq_zero_iff (by omega)).mp hb3
  have hα_ne : α ≠ 0 := fun h0 => one_ne_zero (by rw [← hα3, h0]; norm_num)
  have hσ_ne : σ ≠ 0 := fun h0 => hdet (by rw [h0, hβ0]; ring)
  -- Compare `(2, 1)`-weighted degree 6 of `h₂ = subP ψ h₁`.
  have hψ0_wt : ∀ a b, 2 * a + 1 * b < 2 → cf a b (ψ 0) = 0 := fun a b h => by
    have hcs : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cf_zero_zero]; exact hψ.2.1 0
    · exact hβ0
  have hψ1_wt : ∀ a b, 2 * a + 1 * b < 1 → cf a b (ψ 1) = 0 := fun a b h => by
    have h0 : a = 0 ∧ b = 0 := by omega
    rcases h0 with ⟨rfl, rfl⟩; rw [cf_zero_zero]; exact hψ.2.1 1
  let A₁ : ℂ := cf 1 4 h₁.1
  let B₁ : ℂ := cf 0 6 h₁.1
  let γ : ℂ := cf 0 2 (ψ 0)
  let H₁ : P2 := xP ^ 3 + cP A₁ * (xP * yP ^ 4) + cP B₁ * yP ^ 6
  have hrem6 : ∀ a b, 2 * a + 1 * b < 7 → cf a b (h₁.1 - H₁) = 0 := fun a b hab => by
    have hm30 : cf a b (xP ^ 3) = if a = 3 ∧ b = 0 then 1 else 0 := by
      simpa using cf_monomial a b 3 0
    have hm14 : cf a b (xP * yP ^ 4) = if a = 1 ∧ b = 4 then 1 else 0 := by
      simpa using cf_monomial a b 1 4
    have hm06 : cf a b (yP ^ 6) = if a = 0 ∧ b = 6 then 1 else 0 := by
      simpa using cf_monomial a b 0 6
    by_cases hlt : 2 * a + b < 6
    · simp only [H₁, cf_sub, cf_add, cf_cP_mul, hw₁.2.2 a b hlt, hm30, hm14, hm06]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · have hcs : (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 0 ∧ b = 6) := by
        omega
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [H₁, cf_sub, cf_add, cf_cP_mul, hw₁.1, hm30, hm14, hm06]; norm_num
      · simp only [H₁, cf_sub, cf_add, cf_cP_mul, hw₁.2.1, hm30, hm14, hm06]; norm_num
      · simp only [H₁, A₁, cf_sub, cf_add, cf_cP_mul, hm30, hm14, hm06]; norm_num
      · simp only [H₁, B₁, cf_sub, cf_add, cf_cP_mul, hm30, hm14, hm06]; norm_num
  let u₀ : P2 := cP α * xP + cP γ * yP ^ 2
  let v₀ : P2 := cP σ * yP
  have hu₀_wt : ∀ a b, 2 * a + 1 * b < 2 → cf a b u₀ = 0 := fun a b h => by
    simp only [u₀, cf_add, cf_cP_mul, cf_xP,
      show cf a b (yP ^ 2) = if a = 0 ∧ b = 2 then 1 else 0 by simpa using cf_monomial a b 0 2]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  have hv₀_wt : ∀ a b, 2 * a + 1 * b < 1 → cf a b v₀ = 0 := fun a b h => by
    simp only [v₀, cf_cP_mul, cf_yP]; rw [if_neg (by omega), mul_zero]
  have hr₀_wt : ∀ a b, 2 * a + 1 * b < 3 → cf a b (ψ 0 - u₀) = 0 := fun a b h => by
    by_cases h2 : 2 * a + 1 * b < 2
    · rw [cf_sub, hψ0_wt a b h2, hu₀_wt a b h2, sub_self]
    · have hcs : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by omega
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [u₀, α, cf_sub, cf_add, cf_cP_mul, cf_xP,
          show cf 1 0 (yP ^ 2) = 0 by simpa using cf_monomial 1 0 0 2]; norm_num
      · simp only [u₀, γ, cf_sub, cf_add, cf_cP_mul, cf_xP,
          show cf 0 2 (yP ^ 2) = 1 by simpa using cf_monomial 0 2 0 2]; norm_num
  have hr₁_wt : ∀ a b, 2 * a + 1 * b < 2 → cf a b (ψ 1 - v₀) = 0 := fun a b h => by
    have hcs : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cf_sub, cf_zero_zero, hψ.2.1 1, hv₀_wt 0 0 (by omega), sub_self]
    · simp only [v₀, σ, cf_sub, cf_cP_mul, cf_yP]; norm_num
  have hmul_wt : ∀ {m₁ m₂ : ℕ} {p₁ p₂ q₁ q₂ : P2},
      (∀ x y, 2 * x + 1 * y < m₁ → cf x y p₁ = 0) →
      (∀ x y, 2 * x + 1 * y < m₁ → cf x y p₂ = 0) →
      (∀ x y, 2 * x + 1 * y < m₁ + 1 → cf x y (p₁ - p₂) = 0) →
      (∀ x y, 2 * x + 1 * y < m₂ → cf x y q₁ = 0) →
      (∀ x y, 2 * x + 1 * y < m₂ → cf x y q₂ = 0) →
      (∀ x y, 2 * x + 1 * y < m₂ + 1 → cf x y (q₁ - q₂) = 0) →
      ∀ x y, 2 * x + 1 * y < m₁ + m₂ + 1 → cf x y (p₁ * q₁ - p₂ * q₂) = 0 := by
    intro m₁ m₂ p₁ p₂ q₁ q₂ hp1 _ hpd _ hq2 hqd x y hxy
    have hsplit : p₁ * q₁ - p₂ * q₂ = p₁ * (q₁ - q₂) + (p₁ - p₂) * q₂ := by ring
    rw [hsplit, cf_add, cf_mul_eq_zero_of_wt hp1 hqd (by omega),
      cf_mul_eq_zero_of_wt hpd hq2 (by omega), add_zero]
  have hpow_wt : ∀ {m : ℕ} {p₁ p₂ : P2},
      (∀ x y, 2 * x + 1 * y < m → cf x y p₁ = 0) →
      (∀ x y, 2 * x + 1 * y < m → cf x y p₂ = 0) →
      (∀ x y, 2 * x + 1 * y < m + 1 → cf x y (p₁ - p₂) = 0) →
      ∀ k x y, 2 * x + 1 * y < k * m + 1 → cf x y (p₁ ^ k - p₂ ^ k) = 0 := by
    intro m p₁ p₂ hp1 hp2 hpd k
    induction k with
    | zero => intro x y _; simp
    | succ k ih =>
      intro x y hxy; rw [pow_succ, pow_succ]
      exact hmul_wt (m₁ := k * m) (m₂ := m)
        (fun _ _ h => cf_pow_eq_zero_of_wt (m := m) (k := k) hp1 (by linarith [Nat.mul_comm k m]))
        (fun _ _ h => cf_pow_eq_zero_of_wt (m := m) (k := k) hp2 (by linarith [Nat.mul_comm k m]))
        ih hp1 hp2 hpd x y (by linarith [Nat.succ_mul k m])
  have hwt6 : ∀ a b, 2 * a + b = 6 →
      cf a b h₂.1 = cf a b (u₀ ^ 3 + cP A₁ * (u₀ * v₀ ^ 4) + cP B₁ * v₀ ^ 6) := by
    intro a b hab
    have hd := cf_subP_eq_zero_of_wt (w₀ := 2) (w₁ := 1) (v₀ := 2) (v₁ := 1) (by omega) le_rfl
      hψ0_wt hψ1_wt hrem6 (a := a) (b := b) (by omega)
    rw [subP_sub hψ.2.1, cf_sub, sub_eq_zero] at hd
    rw [h12, hd]
    simp only [H₁, subP_add hψ.2.1, subP_mul hψ.2.1, subP_pow hψ.2.1, subP_cP hψ.2.1,
      subP_xP hψ.2.1, subP_yP hψ.2.1, cf_add, cf_cP_mul]
    have e1 : cf a b (ψ 0 ^ 3) = cf a b (u₀ ^ 3) := sub_eq_zero.mp
      (hpow_wt hψ0_wt hu₀_wt hr₀_wt 3 a b (by omega))
    have e2 : cf a b (ψ 0 * ψ 1 ^ 4) = cf a b (u₀ * v₀ ^ 4) := sub_eq_zero.mp
      (hmul_wt hψ0_wt hu₀_wt hr₀_wt
        (fun _ _ h => cf_pow_eq_zero_of_wt hψ1_wt (by omega))
        (fun _ _ h => cf_pow_eq_zero_of_wt hv₀_wt (by omega))
        (hpow_wt hψ1_wt hv₀_wt hr₁_wt 4) a b (by omega))
    have e3 : cf a b (ψ 1 ^ 6) = cf a b (v₀ ^ 6) := sub_eq_zero.mp
      (hpow_wt hψ1_wt hv₀_wt hr₁_wt 6 a b (by omega))
    rw [e1, e2, e3]
  have hexp6 : u₀ ^ 3 + cP A₁ * (u₀ * v₀ ^ 4) + cP B₁ * v₀ ^ 6 =
      cP (α ^ 3) * xP ^ 3 + cP (3 * α ^ 2 * γ) * (xP ^ 2 * yP ^ 2) +
        cP (3 * α * γ ^ 2 + A₁ * α * σ ^ 4) * (xP * yP ^ 4) +
        cP (γ ^ 3 + A₁ * γ * σ ^ 4 + B₁ * σ ^ 6) * yP ^ 6 := by
    simp only [u₀, v₀, map_add, map_mul, map_pow, map_ofNat]; ring
  have hγ0 : γ = 0 := by
    have h := hwt6 2 2 (by omega)
    rw [hw₂.2.1, hexp6] at h
    simp only [cf_add, cf_cP_mul,
      show cf 2 2 (xP ^ 3) = 0 by simpa using cf_monomial 2 2 3 0,
      show cf 2 2 (xP ^ 2 * yP ^ 2) = 1 by simpa using cf_monomial 2 2 2 2,
      show cf 2 2 (xP * yP ^ 4) = 0 by simpa using cf_monomial 2 2 1 4,
      show cf 2 2 (yP ^ 6) = 0 by simpa using cf_monomial 2 2 0 6] at h
    have hmul : 3 * α ^ 2 * γ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα_ne))
  have hA₂ : cf 1 4 h₂.1 = A₁ * α * σ ^ 4 := by
    have h := hwt6 1 4 (by omega)
    rw [h, hexp6, hγ0]
    simp only [cf_add, cf_cP_mul,
      show cf 1 4 (xP ^ 3) = 0 by simpa using cf_monomial 1 4 3 0,
      show cf 1 4 (xP ^ 2 * yP ^ 2) = 0 by simpa using cf_monomial 1 4 2 2,
      show cf 1 4 (xP * yP ^ 4) = 1 by simpa using cf_monomial 1 4 1 4,
      show cf 1 4 (yP ^ 6) = 0 by simpa using cf_monomial 1 4 0 6]
    ring
  have hB₂ : cf 0 6 h₂.1 = B₁ * σ ^ 6 := by
    have h := hwt6 0 6 (by omega)
    rw [h, hexp6, hγ0]
    simp only [cf_add, cf_cP_mul,
      show cf 0 6 (xP ^ 3) = 0 by simpa using cf_monomial 0 6 3 0,
      show cf 0 6 (xP ^ 2 * yP ^ 2) = 0 by simpa using cf_monomial 0 6 2 2,
      show cf 0 6 (xP * yP ^ 4) = 0 by simpa using cf_monomial 0 6 1 4,
      show cf 0 6 (yP ^ 6) = 1 by simpa using cf_monomial 0 6 0 6]
    ring
  refine ⟨σ, hσ_ne, ?_, ?_⟩
  · calc cf 1 4 h₂.1 ^ 3 = A₁ ^ 3 * α ^ 3 * σ ^ 12 := by rw [hA₂]; ring
      _ = σ ^ 12 * A₁ ^ 3 := by rw [hα3]; ring
  · rw [hB₂]; ring

lemma not_simple_of_isJ10Wall {f : Ah} (hwf : IsJ10Wall f) :
    ¬IsSimpleSingularity f := by
  rintro ⟨_, S, hS⟩
  classical
  let g : Fin 2 → Ah :=
    ![polyToHenselization (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4),
      polyToHenselization (MvPolynomial.X 1 ^ 6)]
  have hg : ∀ i, g i ∈ henselMaximalIdeal ^ 2 := fun i => by
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have h1 := polyToAh_monomial_mem_max_sq (a := 1) (b := 4) (by omega)
      rw [pow_one] at h1; exact h1
    · have h1 := polyToAh_monomial_mem_max_sq (a := 0) (b := 6) (by omega)
      rw [pow_zero, one_mul] at h1; exact h1
  obtain ⟨ε, hε, hdef⟩ := hS 2 g hg
  let V : Finset ℂ := S.biUnion fun s =>
    if h : ∃ w : Ah, IsJ10Wall w ∧ RightEquiv w s then
      {j10Ratio (cf 1 4 h.choose.1) (cf 0 6 h.choose.1)}
    else ∅
  let pN : MvPolynomial (Fin 2) ℂ := MvPolynomial.C 4 * MvPolynomial.X 0 ^ 3
  let pD : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C 4 * MvPolynomial.X 0 ^ 3 + MvPolynomial.C 27 * MvPolynomial.X 1 ^ 2
  let P : MvPolynomial (Fin 2) ℂ := pD * ∏ v ∈ V, (pN - MvPolynomial.C v * pD)
  have hPne : ∃ w, MvPolynomial.eval w P ≠ 0 := by
    refine mvPoly_exists_eval_mul_ne_zero
      ⟨![1, 0], by simp [pD]⟩ ?_
    refine Finset.prod_induction _ (fun Q => ∃ w, MvPolynomial.eval w Q ≠ 0)
      (fun _ _ => mvPoly_exists_eval_mul_ne_zero) ⟨0, by simp⟩ fun v _ => ?_
    by_cases hv : v = 0
    · exact ⟨![1, 0], by simp [pN, pD, hv]⟩
    · refine ⟨![0, 1], ?_⟩
      simp only [pN, pD, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h0
      apply hv
      have : (27 : ℂ) * v = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  let c : Fin 2 → ℂ := ![cf 1 4 f.1, cf 0 6 f.1]
  obtain ⟨t, ht, hne⟩ := mvPoly_exists_ball_eval_ne_zero hPne c hε
  obtain ⟨s, hsS, hre⟩ := hdef t ht
  let ft : Ah := f + ∑ i : Fin 2, t i • g i
  have hft_cf : ∀ a b, cf a b ft.1 = cf a b f.1 +
      (if a = 1 ∧ b = 4 then t 0 else 0) + (if a = 0 ∧ b = 6 then t 1 else 0) := by
    intro a b
    have hval : ft.1 = f.1 + (t 0 • (g 0).1 + t 1 • (g 1).1) := by
      simp [ft, Fin.sum_univ_two]
    have hg0 : cf a b (g 0).1 = if a = 1 ∧ b = 4 then 1 else 0 := by
      change cf a b (((MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 : Poly2) : P2)) = _
      simpa using cf_monomial a b 1 4
    have hg1 : cf a b (g 1).1 = if a = 0 ∧ b = 6 then 1 else 0 := by
      change cf a b (((MvPolynomial.X 1 ^ 6 : Poly2) : P2)) = _
      simpa using cf_monomial a b 0 6
    rw [hval, cf_add, cf_add, cf_smul, cf_smul, hg0, hg1]
    split_ifs <;> ring
  have hwft : IsJ10Wall ft := by
    refine ⟨?_, ?_, fun a b hab => ?_⟩
    · rw [hft_cf 3 0, hwf.1, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [hft_cf 2 2, hwf.2.1, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [hft_cf a b, hwf.2.2 a b hab, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  have hA : cf 1 4 ft.1 = (c + t) 0 := by
    rw [hft_cf 1 4, if_pos ⟨rfl, rfl⟩, if_neg (by omega), add_zero]; rfl
  have hB : cf 0 6 ft.1 = (c + t) 1 := by
    rw [hft_cf 0 6, if_neg (by omega), if_pos ⟨rfl, rfl⟩, add_zero]; rfl
  simp only [P, pN, pD, map_mul, map_prod, map_sub, map_add, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, ← hA, ← hB] at hne
  have hdisc_ne : j10Disc (cf 1 4 ft.1) (cf 0 6 ft.1) ≠ 0 := left_ne_zero_of_mul hne
  have hprod_ne := right_ne_zero_of_mul hne
  have hex : ∃ w : Ah, IsJ10Wall w ∧ RightEquiv w s := ⟨ft, hwft, hre⟩
  obtain ⟨hw_ch, hre_ch⟩ := hex.choose_spec
  obtain ⟨σ, hσ, hA3, hB2⟩ :=
    j10Wall_rightEquiv hwft hw_ch (rightEquiv_trans hre (rightEquiv_symm hre_ch))
  have hσ12 : σ ^ 12 ≠ 0 := pow_ne_zero 12 hσ
  have hrat_eq : j10Ratio (cf 1 4 ft.1) (cf 0 6 ft.1) =
      j10Ratio (cf 1 4 hex.choose.1) (cf 0 6 hex.choose.1) := by
    have hD : j10Disc (cf 1 4 hex.choose.1) (cf 0 6 hex.choose.1) =
        σ ^ 12 * j10Disc (cf 1 4 ft.1) (cf 0 6 ft.1) := by
      rw [j10Disc, hA3, hB2, j10Disc]; ring
    have hN : 4 * cf 1 4 hex.choose.1 ^ 3 = σ ^ 12 * (4 * cf 1 4 ft.1 ^ 3) := by
      rw [hA3]; ring
    rw [j10Ratio, j10Ratio, hN, hD, mul_div_mul_left _ _ hσ12]
  have hmemV : j10Ratio (cf 1 4 ft.1) (cf 0 6 ft.1) ∈ V := by
    rw [hrat_eq]
    exact Finset.mem_biUnion.mpr ⟨s, hsS, by simp [hex]⟩
  have hfac_ne : 4 * cf 1 4 ft.1 ^ 3 -
      j10Ratio (cf 1 4 ft.1) (cf 0 6 ft.1) * j10Disc (cf 1 4 ft.1) (cf 0 6 ft.1) ≠ 0 :=
    fun hz => hprod_ne (Finset.prod_eq_zero hmemV hz)
  apply hfac_ne
  dsimp only [j10Ratio]
  rw [div_mul_cancel₀ _ hdisc_ne, sub_self]

lemma ade_of_isSimple {f : Ah} (hs : IsSimpleSingularity f) :
    ∃ t : ADEType, RightEquiv f t.normalForm := by
  rcases master_dichotomy hs.1 with h | hf4 | ⟨g, hfg, hwg⟩
  · exact h
  · exact absurd hs (not_simple_of_mem_pow_four hf4)
  · exact absurd (isSimple_of_rightEquiv hfg hs) (not_simple_of_isJ10Wall hwg)

/-! ### Section 5: Milnor numbers of ADE normal forms, uniqueness, and lower bounds -/

def ADEType.milnor : ADEType → ℕ
  | .A n _ => n
  | .D n _ => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8

noncomputable def cfLM (a b : ℕ) : P2 →ₗ[ℂ] ℂ where
  toFun := cf a b
  map_add' := cf_add a b
  map_smul' := fun z f => by rw [cf_smul, RingHom.id_apply, smul_eq_mul]

lemma finrank_quotient_of_proj {J : Ideal P2} {μ : ℕ}
    (π : P2 →ₗ[ℂ] (Fin μ → ℂ)) (e : Fin μ → P2)
    (hker : ∀ g ∈ J, π g = 0)
    (hsec : ∀ i, π (e i) = Pi.single i 1)
    (hmod : ∀ g : P2, g - ∑ i : Fin μ, (π g i) • e i ∈ J) :
    Module.Finite ℂ (P2 ⧸ J) ∧ Module.finrank ℂ (P2 ⧸ J) = μ := by
  let Jc : Submodule ℂ P2 := J.restrictScalars ℂ
  have hle : Jc ≤ LinearMap.ker π := fun g hg => hker g hg
  let φ : (P2 ⧸ J) →ₗ[ℂ] (Fin μ → ℂ) := Submodule.liftQ Jc π hle
  let ψ : (Fin μ → ℂ) →ₗ[ℂ] (P2 ⧸ J) :=
    { toFun := fun v => Submodule.Quotient.mk (∑ i : Fin μ, v i • e i)
      map_add' := fun v w => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul (v i) (w i) (e i)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_assoc c (v i) (e i) }
  let eqv : (P2 ⧸ J) ≃ₗ[ℂ] (Fin μ → ℂ) :=
    { φ with
      invFun := ψ
      left_inv := fun x => by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective J x
        symm
        exact (Submodule.Quotient.eq J).mpr (hmod g)
      right_inv := fun v => by
        change π (∑ i : Fin μ, v i • e i) = v
        rw [map_sum]
        ext j
        simp only [Finset.sum_apply, map_smul, hsec, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] }
  exact ⟨Module.Finite.equiv eqv.symm, eqv.finrank_eq.trans (Module.finrank_fin_fun ℂ)⟩

lemma mem_jacobianIdeal_iff {f : Ah} {g : P2} :
    g ∈ jacobianIdeal f ↔ ∃ a b : P2, a * pd 0 f.1 + b * pd 1 f.1 = g := by
  change g ∈ Ideal.span {pd 0 f.1, pd 1 f.1} ↔ _
  exact Ideal.mem_span_pair

lemma div_box_mem {p q : ℕ} {J : Ideal P2} (hxp : xP ^ p ∈ J) (hyq : yP ^ q ∈ J)
    {r : P2} (hr : ∀ a b, a < p → b < q → cf a b r = 0) : r ∈ J := by
  let r₁ : P2 := show P2 from fun d => if d 0 < p then MvPowerSeries.coeff d r else 0
  let r₂ : P2 := show P2 from fun d => if d 0 < p then 0 else MvPowerSeries.coeff d r
  have hsum : r = r₁ + r₂ := P2_ext fun a b => by
    change cf a b r = (if (idx a b) 0 < p then cf a b r else 0) +
      (if (idx a b) 0 < p then 0 else cf a b r)
    split_ifs <;> ring
  have hr₁ : ∀ a b, b < q → cf a b r₁ = 0 := fun a b hb => by
    change (if (idx a b) 0 < p then cf a b r else 0) = 0
    rw [idx_apply_zero]
    split_ifs with ha
    · exact hr a b ha hb
    · rfl
  have hr₂ : ∀ a b, a < p → cf a b r₂ = 0 := fun a b ha => by
    change (if (idx a b) 0 < p then 0 else cf a b r) = 0
    rw [idx_apply_zero, if_pos ha]
  obtain ⟨u₁, hu₁, _, _⟩ := div_yP_pow hr₁
  obtain ⟨u₂, hu₂, _, _⟩ := div_xP_pow hr₂
  rw [hsum, hu₁, hu₂, mul_comm (yP ^ q), mul_comm (xP ^ p)]
  exact J.add_mem (J.mul_mem_left u₁ hyq) (J.mul_mem_left u₂ hxp)

lemma pd_xP_pow (k : ℕ) : pd 0 (xP ^ (k + 1)) = cP ((k + 1 : ℕ) : ℂ) * xP ^ k :=
  P2_ext fun a b => by
    rw [cf_pd_zero, cf_cP_mul,
      show cf (a + 1) b (xP ^ (k + 1)) = if a + 1 = k + 1 ∧ b = 0 then 1 else 0 by
        simpa using cf_monomial (a + 1) b (k + 1) 0,
      show cf a b (xP ^ k) = if a = k ∧ b = 0 then 1 else 0 by
        simpa using cf_monomial a b k 0]
    by_cases h : a = k ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg (by omega), if_neg h]; ring

lemma pd_yP_pow (k : ℕ) : pd 1 (yP ^ (k + 1)) = cP ((k + 1 : ℕ) : ℂ) * yP ^ k :=
  P2_ext fun a b => by
    rw [cf_pd_one, cf_cP_mul,
      show cf a (b + 1) (yP ^ (k + 1)) = if a = 0 ∧ b + 1 = k + 1 then 1 else 0 by
        simpa using cf_monomial a (b + 1) 0 (k + 1),
      show cf a b (yP ^ k) = if a = 0 ∧ b = k then 1 else 0 by
        simpa using cf_monomial a b 0 k]
    by_cases h : a = 0 ∧ b = k
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg (by omega), if_neg h]; ring

lemma pd0_yP_pow (k : ℕ) : pd 0 (yP ^ k) = 0 :=
  P2_ext fun a b => by
    rw [cf_pd_zero, cf_zero,
      show cf (a + 1) b (yP ^ k) = 0 by simpa using cf_monomial (a + 1) b 0 k, mul_zero]

lemma pd1_xP_pow (k : ℕ) : pd 1 (xP ^ k) = 0 :=
  P2_ext fun a b => by
    rw [cf_pd_one, cf_zero,
      show cf a (b + 1) (xP ^ k) = 0 by simpa using cf_monomial a (b + 1) k 0, mul_zero]

lemma finrank_brieskorn {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : Ah}
    (hf : f.1 = xP ^ (p + 1) + yP ^ (q + 1)) :
    Module.Finite ℂ (P2 ⧸ jacobianIdeal f) ∧
      Module.finrank ℂ (P2 ⧸ jacobianIdeal f) = p * q := by
  have hfx : pd 0 f.1 = cP ((p + 1 : ℕ) : ℂ) * xP ^ p := by
    rw [hf, pd_add, pd_xP_pow p, pd0_yP_pow, add_zero]
  have hfy : pd 1 f.1 = cP ((q + 1 : ℕ) : ℂ) * yP ^ q := by
    rw [hf, pd_add, pd1_xP_pow, pd_yP_pow q, zero_add]
  have hpC : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqC : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxp : xP ^ p ∈ jacobianIdeal f := by
    have hmem : pd 0 f.1 ∈ jacobianIdeal f := Ideal.subset_span (by simp)
    have h1 := (jacobianIdeal f).mul_mem_left (cP ((p + 1 : ℕ) : ℂ)⁻¹) hmem
    rwa [hfx, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hpC, map_one, one_mul] at h1
  have hyq : yP ^ q ∈ jacobianIdeal f := by
    have hmem : pd 1 f.1 ∈ jacobianIdeal f := Ideal.subset_span (by simp)
    have h1 := (jacobianIdeal f).mul_mem_left (cP ((q + 1 : ℕ) : ℂ)⁻¹) hmem
    rwa [hfy, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hqC, map_one, one_mul] at h1
  let π : P2 →ₗ[ℂ] (Fin (p * q) → ℂ) :=
    LinearMap.pi fun i => cfLM (i.1 / q) (i.1 % q)
  let e : Fin (p * q) → P2 := fun i => xP ^ (i.1 / q) * yP ^ (i.1 % q)
  have hlt : ∀ i : Fin (p * q), i.1 / q < p ∧ i.1 % q < q := fun i =>
    ⟨Nat.div_lt_of_lt_mul (by linarith [i.2, mul_comm p q]), Nat.mod_lt _ (by omega)⟩
  refine finrank_quotient_of_proj π e ?_ ?_ ?_
  · intro g hg
    obtain ⟨a, b, rfl⟩ := mem_jacobianIdeal_iff.mp hg
    ext i
    obtain ⟨hi1, hi2⟩ := hlt i
    change cf (i.1 / q) (i.1 % q) (a * pd 0 f.1 + b * pd 1 f.1) = 0
    rw [hfx, hfy, cf_add,
      show a * (cP ((p + 1 : ℕ) : ℂ) * xP ^ p) = xP ^ p * (cP ((p + 1 : ℕ) : ℂ) * a) by ring,
      show b * (cP ((q + 1 : ℕ) : ℂ) * yP ^ q) = yP ^ q * (cP ((q + 1 : ℕ) : ℂ) * b) by ring,
      cf_xP_pow_mul, if_neg (by omega), cf_yP_pow_mul, if_neg (by omega), add_zero]
  · intro i
    ext j
    change cf (j.1 / q) (j.1 % q) (xP ^ (i.1 / q) * yP ^ (i.1 % q)) =
      (Pi.single i (1 : ℂ) : Fin (p * q) → ℂ) j
    rw [cf_monomial, Pi.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · rw [if_neg, if_neg hij]
      rintro ⟨h1, h2⟩
      apply hij; apply Fin.ext
      rw [← Nat.div_add_mod j.1 q, ← Nat.div_add_mod i.1 q, h1, h2]
  · intro g
    refine div_box_mem hxp hyq fun a b ha hb => ?_
    let idx0 : Fin (p * q) := ⟨a * q + b, by nlinarith⟩
    have hdiv : idx0.1 / q = a := by
      change (a * q + b) / q = a
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
    have hmod' : idx0.1 % q = b := by
      change (a * q + b) % q = b
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [cf_sub, cf_sum, Finset.sum_eq_single idx0]
    · simp only [cf_smul, e, hdiv, hmod', cf_monomial, and_self, ↓reduceIte, mul_one]
      change cf a b g - cf (idx0.1 / q) (idx0.1 % q) g = 0
      rw [hdiv, hmod', sub_self]
    · intro i _ hne
      simp only [cf_smul, e, cf_monomial]
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      apply hne; apply Fin.ext
      change i.1 = a * q + b
      have ei : q * (i.1 / q) + i.1 % q = i.1 := Nat.div_add_mod i.1 q
      rw [← h1, ← h2] at ei; linarith
    · intro h; exact absurd (Finset.mem_univ idx0) h

lemma finrank_normalForm_D (n : ℕ) (hn : 4 ≤ n) :
    Module.Finite ℂ (P2 ⧸ jacobianIdeal (ADEType.D n hn).normalForm) ∧
      Module.finrank ℂ (P2 ⧸ jacobianIdeal (ADEType.D n hn).normalForm) = n := by
  let f : Ah := (ADEType.D n hn).normalForm
  let J : Ideal P2 := jacobianIdeal f
  have hfeq : f.1 = xP ^ 2 * yP + yP ^ ((n - 2) + 1) := by
    rw [normalForm_D_val n hn, show n - 2 + 1 = n - 1 by omega]
  have hfx : pd 0 f.1 = cP 2 * (xP * yP) := by
    have hy0 : pd 0 yP = 0 := by simpa only [pow_one] using pd0_yP_pow 1
    have hx2 : pd 0 (xP ^ 2) = cP 2 * xP := by simpa using pd_xP_pow 1
    rw [hfeq, pd_add, pd_mul, hx2, hy0, pd0_yP_pow]; ring
  have hfy : pd 1 f.1 = xP ^ 2 + cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 2) := by
    have hy1 : pd 1 yP = 1 := MvPowerSeries.pderiv_X_self
    rw [hfeq, pd_add, pd_mul, pd1_xP_pow, hy1, pd_yP_pow (n - 2),
      show n - 2 + 1 = n - 1 by omega]; ring
  have hn1C : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfxJ : pd 0 f.1 ∈ J := Ideal.subset_span (by simp)
  have hfyJ : pd 1 f.1 ∈ J := Ideal.subset_span (by simp)
  have hxyJ : xP * yP ∈ J := by
    have h1 := J.mul_mem_left (cP (2 : ℂ)⁻¹) hfxJ
    rwa [hfx, ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul] at h1
  have hyn1J : yP ^ (n - 1) ∈ J := by
    have h1 : yP * pd 1 f.1 - xP * (xP * yP) ∈ J :=
      J.sub_mem (J.mul_mem_left yP hfyJ) (J.mul_mem_left xP hxyJ)
    have heq : yP * pd 1 f.1 - xP * (xP * yP) = cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 1) := by
      rw [hfy, show yP ^ (n - 1) = yP * yP ^ (n - 2) by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]]
      ring
    rw [heq] at h1
    have h2 := J.mul_mem_left (cP ((n - 1 : ℕ) : ℂ)⁻¹) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn1C, map_one, one_mul] at h2
  have hx3J : xP ^ 3 ∈ J := by
    have h1 : xP * pd 1 f.1 - cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 3) * (xP * yP) ∈ J :=
      J.sub_mem (J.mul_mem_left xP hfyJ) (J.mul_mem_left _ hxyJ)
    have heq : xP * pd 1 f.1 - cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 3) * (xP * yP) = xP ^ 3 := by
      rw [hfy, show yP ^ (n - 2) = yP ^ (n - 3) * yP by
        rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]]
      ring
    rwa [heq] at h1
  let π : P2 →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    if i.1 < n - 2 then cfLM 0 i.1
    else if i.1 = n - 2 then cfLM 0 (n - 2) - ((n - 1 : ℕ) : ℂ) • cfLM 2 0
    else cfLM 1 0
  let e : Fin n → P2 := fun i => if i.1 ≤ n - 2 then yP ^ i.1 else xP
  refine finrank_quotient_of_proj π e ?_ ?_ ?_
  · intro g hg
    obtain ⟨a, b, rfl⟩ := mem_jacobianIdeal_iff.mp hg
    have h1 : ∀ i : Fin n, π (a * pd 0 f.1) i = 0 := fun i => by
      have hz0 : ∀ k, cf 0 k (a * pd 0 f.1) = 0 := fun k => by
        rw [hfx, show a * (cP 2 * (xP * yP)) = xP ^ 1 * (cP 2 * yP * a) by ring,
          cf_xP_pow_mul, if_neg (by omega)]
      have hza : ∀ k, cf k 0 (a * pd 0 f.1) = 0 := fun k => by
        rw [hfx, show a * (cP 2 * (xP * yP)) = yP ^ 1 * (cP 2 * xP * a) by ring,
          cf_yP_pow_mul, if_neg (by omega)]
      simp only [π, LinearMap.pi_apply]
      split_ifs <;> simp [cfLM, hz0, hza]
    have h2 : ∀ i : Fin n, π (b * pd 1 f.1) i = 0 := fun i => by
      have h0lt : ∀ k < n - 2, cf 0 k (b * pd 1 f.1) = 0 := fun k hk => by
        rw [hfy, mul_add, cf_add,
          show b * xP ^ 2 = xP ^ 2 * b by ring, cf_xP_pow_mul, if_neg (by omega),
          show b * (cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 2)) =
            yP ^ (n - 2) * (cP ((n - 1 : ℕ) : ℂ) * b) by ring,
          cf_yP_pow_mul, if_neg (by omega), add_zero]
      have h0eq : cf 0 (n - 2) (b * pd 1 f.1) = ((n - 1 : ℕ) : ℂ) * cf 0 0 b := by
        rw [hfy, mul_add, cf_add,
          show b * xP ^ 2 = xP ^ 2 * b by ring, cf_xP_pow_mul, if_neg (by omega),
          show b * (cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 2)) =
            yP ^ (n - 2) * (cP ((n - 1 : ℕ) : ℂ) * b) by ring,
          cf_yP_pow_mul, if_pos le_rfl, Nat.sub_self, cf_cP_mul, zero_add]
      have h20 : cf 2 0 (b * pd 1 f.1) = cf 0 0 b := by
        rw [hfy, mul_add, cf_add,
          show b * xP ^ 2 = xP ^ 2 * b by ring, cf_xP_pow_mul, if_pos le_rfl, Nat.sub_self,
          show b * (cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 2)) =
            yP ^ (n - 2) * (cP ((n - 1 : ℕ) : ℂ) * b) by ring,
          cf_yP_pow_mul, if_neg (by omega), add_zero]
      have h10 : cf 1 0 (b * pd 1 f.1) = 0 := by
        rw [hfy, mul_add, cf_add,
          show b * xP ^ 2 = xP ^ 2 * b by ring, cf_xP_pow_mul, if_neg (by omega),
          show b * (cP ((n - 1 : ℕ) : ℂ) * yP ^ (n - 2)) =
            yP ^ (n - 2) * (cP ((n - 1 : ℕ) : ℂ) * b) by ring,
          cf_yP_pow_mul, if_neg (by omega), add_zero]
      simp only [π, LinearMap.pi_apply]
      split_ifs with hlt heq
      · exact h0lt i.1 hlt
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, cfLM, LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul, h0eq, h20, sub_self]
      · exact h10
    ext i; rw [map_add, Pi.add_apply, h1 i, h2 i, add_zero, Pi.zero_apply]
  · intro i
    ext j
    have hyc : ∀ a b k, cf a b (yP ^ k) = if a = 0 ∧ b = k then 1 else 0 := fun a b k => by
      simpa using cf_monomial a b 0 k
    have hps : (Pi.single i (1 : ℂ) : Fin n → ℂ) j = if j.1 = i.1 then 1 else 0 := by
      rw [Pi.single_apply]; by_cases h : j = i
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
    change π (e i) j = (Pi.single i (1 : ℂ) : Fin n → ℂ) j
    rw [hps]; simp only [π, e, LinearMap.pi_apply]
    by_cases hi : i.1 ≤ n - 2
    · rw [if_pos hi]
      by_cases hj1 : j.1 < n - 2
      · rw [if_pos hj1]; change cf 0 j.1 (yP ^ i.1) = _; rw [hyc]
        by_cases hji : j.1 = i.1 <;> simp [hji]
      · rw [if_neg hj1]
        by_cases hj2 : j.1 = n - 2
        · rw [if_pos hj2]
          change cf 0 (n - 2) (yP ^ i.1) - ((n - 1 : ℕ) : ℂ) * cf 2 0 (yP ^ i.1) = _
          rw [hyc 2 0, if_neg (fun h => by cases h.1), mul_zero, sub_zero, hyc 0 (n - 2), hj2]
          by_cases hji : n - 2 = i.1 <;> simp [hji]
        · rw [if_neg hj2]; change cf 1 0 (yP ^ i.1) = _
          rw [hyc, if_neg (by omega), if_neg (by omega)]
    · have hi' : i.1 = n - 1 := by omega
      rw [if_neg hi]
      by_cases hj1 : j.1 < n - 2
      · rw [if_pos hj1]; change cf 0 j.1 xP = _
        rw [cf_xP, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hj1]
        by_cases hj2 : j.1 = n - 2
        · rw [if_pos hj2]
          change cf 0 (n - 2) xP - ((n - 1 : ℕ) : ℂ) * cf 2 0 xP = _
          rw [cf_xP, cf_xP, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        · have hj' : j.1 = n - 1 := by omega
          rw [if_neg hj2]; change cf 1 0 xP = _
          rw [cf_xP, if_pos ⟨rfl, rfl⟩, if_pos (by omega)]
  · intro g
    let r : P2 := g - ∑ i : Fin n, (π g i) • e i - cP (cf 2 0 g) * pd 1 f.1
    suffices hr : r ∈ J by
      have h1 := J.add_mem hr (J.mul_mem_left (cP (cf 2 0 g)) hfyJ)
      simpa [r] using h1
    have hyc : ∀ a b k, cf a b (yP ^ k) = if a = 0 ∧ b = k then 1 else 0 := fun a b k => by
      simpa using cf_monomial a b 0 k
    have hsum_0 : ∀ (k : ℕ) (hk : k ≤ n - 2), cf 0 k (∑ i : Fin n, (π g i) • e i) = π g ⟨k, by omega⟩ := by
      intro k hk
      rw [cf_sum, Finset.sum_eq_single ⟨k, by omega⟩]
      · simp only [cf_smul, e, hk, ↓reduceIte, hyc, and_self, mul_one]
      · intro i _ hne
        simp only [cf_smul, e]
        have hne' : i.1 ≠ k := fun h => hne (Fin.ext h)
        split_ifs
        · rw [hyc, if_neg (fun h : 0 = 0 ∧ k = i.1 => hne' h.2.symm), mul_zero]
        · rw [cf_xP, if_neg (fun h => by cases h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr_0 : ∀ k < n - 1, cf 0 k r = 0 := fun k hk => by
      have hle : k ≤ n - 2 := by omega
      have hpfy : cf 0 k (pd 1 f.1) = if k = n - 2 then ((n - 1 : ℕ) : ℂ) else 0 := by
        rw [hfy, cf_add, cf_cP_mul,
          show cf 0 k (xP ^ 2) = 0 by simpa using cf_monomial 0 k 2 0, hyc]
        by_cases hk2 : k = n - 2 <;> simp [hk2]
      rw [show cf 0 k r = cf 0 k g - cf 0 k (∑ i, π g i • e i) - cf 2 0 g * cf 0 k (pd 1 f.1) by
        rw [cf_sub, cf_sub, cf_cP_mul], hsum_0 k hle, hpfy]
      by_cases hlt : k < n - 2
      · have hπ : π g ⟨k, by omega⟩ = cf 0 k g := by simp [π, hlt, cfLM]
        rw [hπ, if_neg (by omega)]; ring
      · have heq : k = n - 2 := by omega
        subst heq
        have hπ : π g ⟨n - 2, by omega⟩ = cf 0 (n - 2) g - ((n - 1 : ℕ) : ℂ) * cf 2 0 g := by
          simp [π, cfLM]
        rw [hπ, if_pos rfl]; ring
    have hr_10 : cf 1 0 r = 0 := by
      let ilast : Fin n := ⟨n - 1, by omega⟩
      have hs10 : cf 1 0 (∑ i : Fin n, (π g i) • e i) = cf 1 0 g := by
        rw [cf_sum, Finset.sum_eq_single ilast]
        · simp only [ilast, cf_smul, e, show ¬(n - 1 ≤ n - 2) by omega, ↓reduceIte, cf_xP,
            and_self, mul_one, π, LinearMap.pi_apply, show ¬(n - 1 < n - 2) by omega,
            show ¬(n - 1 = n - 2) by omega, cfLM, LinearMap.coe_mk, AddHom.coe_mk]
        · intro i _ hne
          have hle : i.1 ≤ n - 2 := by
            have : i.1 ≠ n - 1 := fun h => hne (Fin.ext h); omega
          simp only [cf_smul, e, hle, ↓reduceIte, hyc]; rw [if_neg (fun h => by cases h.1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfy10 : cf 1 0 (pd 1 f.1) = 0 := by
        rw [hfy, cf_add, cf_cP_mul,
          show cf 1 0 (xP ^ 2) = 0 by simpa using cf_monomial 1 0 2 0, hyc,
          if_neg (by omega), mul_zero, add_zero]
      rw [show cf 1 0 r = cf 1 0 g - cf 1 0 (∑ i, π g i • e i) - cf 2 0 g * cf 1 0 (pd 1 f.1) by
        rw [cf_sub, cf_sub, cf_cP_mul], hs10, hfy10]; ring
    have hr_20 : cf 2 0 r = 0 := by
      have hs20 : cf 2 0 (∑ i : Fin n, (π g i) • e i) = 0 := by
        rw [cf_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        simp only [cf_smul, e]
        split_ifs
        · rw [hyc, if_neg (by omega), mul_zero]
        · rw [cf_xP, if_neg (by omega), mul_zero]
      have hfy20 : cf 2 0 (pd 1 f.1) = 1 := by
        rw [hfy, cf_add, cf_cP_mul,
          show cf 2 0 (xP ^ 2) = 1 by simpa using cf_monomial 2 0 2 0, hyc,
          if_neg (by omega), mul_zero, add_zero]
      rw [show cf 2 0 r = cf 2 0 g - cf 2 0 (∑ i, π g i • e i) - cf 2 0 g * cf 2 0 (pd 1 f.1) by
        rw [cf_sub, cf_sub, cf_cP_mul], hs20, hfy20]; ring
    -- Decompose `r = sliceY r + sliceX (r - sliceY r) + r''` into `y^(n-1)`, `x^3`, `x y`.
    let rY : P2 := sliceY r
    let rX : P2 := sliceX (r - rY)
    let rM : P2 := r - rY - rX
    have hrY_mem : rY ∈ J := by
      obtain ⟨u, hu, _, _⟩ := div_yP_pow (f := rY) (k := n - 1) fun a b hb => by
        dsimp only [rY]; rw [cf_sliceY]
        split_ifs with ha
        · subst ha; exact hr_0 b hb
        · rfl
      rw [hu, mul_comm]; exact J.mul_mem_left u hyn1J
    have hrX_mem : rX ∈ J := by
      obtain ⟨u, hu, _, _⟩ := div_xP_pow (f := rX) (k := 3) fun a b ha => by
        dsimp only [rX, rY]; rw [cf_sliceX]
        split_ifs with hb
        · subst hb; rw [cf_sub, cf_sliceY]
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
          · simp
          · simp [hr_10]
          · simp [hr_20]
        · rfl
      rw [hu, mul_comm]; exact J.mul_mem_left u hx3J
    have hrM_mem : rM ∈ J := by
      obtain ⟨u, hu, hcfu, _⟩ := div_xP_pow (f := rM) (k := 1) fun a b ha => by
        have ha0 : a = 0 := by omega
        subst ha0; simp only [rM, rX, rY, cf_sub, cf_sliceX, cf_sliceY, ↓reduceIte, sub_self]
        split_ifs <;> ring
      obtain ⟨v, hv, _, _⟩ := div_yP_pow (f := u) (k := 1) fun a b hb => by
        have hb0 : b = 0 := by omega
        subst hb0; rw [hcfu]
        simp only [rM, rX, rY, cf_sub, cf_sliceX, ↓reduceIte, sub_self]
      have heq : rM = v * (xP * yP) := by rw [hu, hv]; ring
      rw [heq]; exact J.mul_mem_left v hxyJ
    have htot : r = rM + rX + rY := by simp [rM]
    rw [htot]; exact J.add_mem (J.add_mem hrM_mem hrX_mem) hrY_mem

lemma finrank_normalForm_E7 :
    Module.Finite ℂ (P2 ⧸ jacobianIdeal ADEType.E7.normalForm) ∧
      Module.finrank ℂ (P2 ⧸ jacobianIdeal ADEType.E7.normalForm) = 7 := by
  let f : Ah := ADEType.E7.normalForm
  let J : Ideal P2 := jacobianIdeal f
  have hfx : pd 0 f.1 = cP 3 * xP ^ 2 + yP ^ 3 := by
    have hx1 : pd 0 xP = 1 := MvPowerSeries.pderiv_X_self
    have hx3 : pd 0 (xP ^ 3) = cP 3 * xP ^ 2 := by simpa using pd_xP_pow 2
    rw [normalForm_E7_val, pd_add, hx3, pd_mul, hx1, pd0_yP_pow]; ring
  have hfy : pd 1 f.1 = cP 3 * (xP * yP ^ 2) := by
    have hx0 : pd 1 xP = 0 := by simpa only [pow_one] using pd1_xP_pow 1
    have hy3 : pd 1 (yP ^ 3) = cP 3 * yP ^ 2 := by simpa using pd_yP_pow 2
    rw [normalForm_E7_val, pd_add, pd1_xP_pow, pd_mul, hx0, hy3]; ring
  have h3C : (3 : ℂ) ≠ 0 := by norm_num
  have hfxJ : pd 0 f.1 ∈ J := Ideal.subset_span (by simp)
  have hfyJ : pd 1 f.1 ∈ J := Ideal.subset_span (by simp)
  have hxy2J : xP * yP ^ 2 ∈ J := by
    have h1 := J.mul_mem_left (cP (3 : ℂ)⁻¹) hfyJ
    rwa [hfy, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h3C, map_one, one_mul] at h1
  have hx3J : xP ^ 3 ∈ J := by
    have h1 : xP * pd 0 f.1 - yP * (xP * yP ^ 2) ∈ J :=
      J.sub_mem (J.mul_mem_left xP hfxJ) (J.mul_mem_left yP hxy2J)
    have heq : xP * pd 0 f.1 - yP * (xP * yP ^ 2) = cP 3 * xP ^ 3 := by rw [hfx]; ring
    rw [heq] at h1
    have h2 := J.mul_mem_left (cP (3 : ℂ)⁻¹) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h3C, map_one, one_mul] at h2
  have hy5J : yP ^ 5 ∈ J := by
    have h1 : yP ^ 2 * pd 0 f.1 - cP 3 * xP * (xP * yP ^ 2) ∈ J :=
      J.sub_mem (J.mul_mem_left (yP ^ 2) hfxJ) (J.mul_mem_left _ hxy2J)
    have heq : yP ^ 2 * pd 0 f.1 - cP 3 * xP * (xP * yP ^ 2) = yP ^ 5 := by rw [hfx]; ring
    rwa [heq] at h1
  let π : P2 →ₗ[ℂ] (Fin 7 → ℂ) := LinearMap.pi
    ![cfLM 0 0, cfLM 0 1, cfLM 0 2,
      cfLM 0 3 - (3 : ℂ)⁻¹ • cfLM 2 0,
      cfLM 0 4 - (3 : ℂ)⁻¹ • cfLM 2 1,
      cfLM 1 0, cfLM 1 1]
  let e : Fin 7 → P2 := ![1, yP, yP ^ 2, yP ^ 3, yP ^ 4, xP, xP * yP]
  refine finrank_quotient_of_proj π e ?_ ?_ ?_
  · intro g hg
    obtain ⟨a, b, rfl⟩ := mem_jacobianIdeal_iff.mp hg
    have h2 : ∀ i : Fin 7, π (b * pd 1 f.1) i = 0 := fun i => by
      have hz0 : ∀ k, cf 0 k (b * pd 1 f.1) = 0 := fun k => by
        rw [hfy, show b * (cP 3 * (xP * yP ^ 2)) = xP ^ 1 * (cP 3 * yP ^ 2 * b) by ring,
          cf_xP_pow_mul, if_neg (by omega)]
      have hzb : ∀ k m, m < 2 → cf k m (b * pd 1 f.1) = 0 := fun k m hm => by
        rw [hfy, show b * (cP 3 * (xP * yP ^ 2)) = yP ^ 2 * (cP 3 * xP * b) by ring,
          cf_yP_pow_mul, if_neg (by omega)]
      fin_cases i <;>
        simp [π, cfLM, hz0, hzb _ 0 (by omega), hzb _ 1 (by omega)]
    have h1 : ∀ i : Fin 7, π (a * pd 0 f.1) i = 0 := fun i => by
      have hc : ∀ u v, cf u v (a * pd 0 f.1) =
          3 * (if 2 ≤ u then cf (u - 2) v a else 0) +
            (if 3 ≤ v then cf u (v - 3) a else 0) := fun u v => by
        rw [hfx, mul_add, cf_add,
          show a * (cP 3 * xP ^ 2) = cP 3 * (xP ^ 2 * a) by ring, cf_cP_mul, cf_xP_pow_mul,
          show a * yP ^ 3 = yP ^ 3 * a by ring, cf_yP_pow_mul]
      fin_cases i <;>
        simp only [π, LinearMap.pi_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          LinearMap.sub_apply, LinearMap.smul_apply, cfLM, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, hc] <;> (norm_num; try ring)
    ext i; rw [map_add, Pi.add_apply, h1 i, h2 i, add_zero, Pi.zero_apply]
  · intro i
    have hm : ∀ u v a b, cf u v (xP ^ a * yP ^ b) = if u = a ∧ v = b then 1 else 0 := cf_monomial
    have he_cf : ∀ (k : Fin 7) u v, cf u v (e k) =
        ![if u = 0 ∧ v = 0 then (1 : ℂ) else 0,
          if u = 0 ∧ v = 1 then 1 else 0,
          if u = 0 ∧ v = 2 then 1 else 0,
          if u = 0 ∧ v = 3 then 1 else 0,
          if u = 0 ∧ v = 4 then 1 else 0,
          if u = 1 ∧ v = 0 then 1 else 0,
          if u = 1 ∧ v = 1 then 1 else 0] k := fun k u v => by
      fin_cases k
      · simpa [e] using hm u v 0 0
      · simpa [e] using hm u v 0 1
      · simpa [e] using hm u v 0 2
      · simpa [e] using hm u v 0 3
      · simpa [e] using hm u v 0 4
      · simpa [e] using hm u v 1 0
      · simpa [e] using hm u v 1 1
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [π, cfLM, he_cf]
  · intro g
    let q : P2 := cP ((3 : ℂ)⁻¹ * cf 2 0 g) + cP ((3 : ℂ)⁻¹ * cf 2 1 g) * yP
    let r : P2 := g - ∑ i : Fin 7, (π g i) • e i - q * pd 0 f.1
    suffices hr : r ∈ J by
      have h1 := J.add_mem hr (J.mul_mem_left q hfxJ)
      simpa [r] using h1
    have he_cf : ∀ (k : Fin 7) u v, cf u v (e k) =
        ![if u = 0 ∧ v = 0 then (1 : ℂ) else 0,
          if u = 0 ∧ v = 1 then 1 else 0,
          if u = 0 ∧ v = 2 then 1 else 0,
          if u = 0 ∧ v = 3 then 1 else 0,
          if u = 0 ∧ v = 4 then 1 else 0,
          if u = 1 ∧ v = 0 then 1 else 0,
          if u = 1 ∧ v = 1 then 1 else 0] k := fun k u v => by
      fin_cases k
      · simpa [e] using cf_monomial u v 0 0
      · simpa [e] using cf_monomial u v 0 1
      · simpa [e] using cf_monomial u v 0 2
      · simpa [e] using cf_monomial u v 0 3
      · simpa [e] using cf_monomial u v 0 4
      · simpa [e] using cf_monomial u v 1 0
      · simpa [e] using cf_monomial u v 1 1
    have hqp : q * pd 0 f.1 =
        cP (cf 2 0 g) * xP ^ 2 + cP (cf 2 1 g) * (xP ^ 2 * yP) +
          cP ((3 : ℂ)⁻¹ * cf 2 0 g) * yP ^ 3 + cP ((3 : ℂ)⁻¹ * cf 2 1 g) * yP ^ 4 := by
      have h31 : cP (3 : ℂ)⁻¹ * cP 3 = 1 := by rw [← map_mul]; norm_num
      have hex : q * pd 0 f.1 = (cP (3 : ℂ)⁻¹ * cP 3) * cP (cf 2 0 g) * xP ^ 2 +
          (cP (3 : ℂ)⁻¹ * cP 3) * cP (cf 2 1 g) * (xP ^ 2 * yP) +
          cP ((3 : ℂ)⁻¹ * cf 2 0 g) * yP ^ 3 + cP ((3 : ℂ)⁻¹ * cf 2 1 g) * yP ^ 4 := by
        simp only [q, hfx, map_mul]; ring
      rw [hex, h31, one_mul, one_mul]
    have hrcf : ∀ u v, (u = 0 ∧ v < 5) ∨ (u < 3 ∧ v < 2) → cf u v r = 0 := by
      intro u v huv
      have hcs : (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 0) ∨
          (u = 1 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) := by omega
      have hsum_eq : cf u v (∑ i : Fin 7, π g i • e i) =
          π g 0 * cf u v (e 0) + π g 1 * cf u v (e 1) + π g 2 * cf u v (e 2) +
            π g 3 * cf u v (e 3) + π g 4 * cf u v (e 4) + π g 5 * cf u v (e 5) +
            π g 6 * cf u v (e 6) := by
        rw [cf_sum, Fin.sum_univ_seven]; simp only [cf_smul]
      have hr' : cf u v r = cf u v g - cf u v (∑ i, π g i • e i) - cf u v (q * pd 0 f.1) := by
        simp [r, cf_sub]
      rw [hr', hsum_eq, hqp]
      simp only [he_cf, π, LinearMap.pi_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, LinearMap.sub_apply, LinearMap.smul_apply,
        cfLM, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, cf_add, cf_cP_mul,
        show cf u v (xP ^ 2) = if u = 2 ∧ v = 0 then 1 else 0 by simpa using cf_monomial u v 2 0,
        show cf u v (xP ^ 2 * yP) = if u = 2 ∧ v = 1 then 1 else 0 by
          simpa using cf_monomial u v 2 1,
        show cf u v (yP ^ 3) = if u = 0 ∧ v = 3 then 1 else 0 by simpa using cf_monomial u v 0 3,
        show cf u v (yP ^ 4) = if u = 0 ∧ v = 4 then 1 else 0 by simpa using cf_monomial u v 0 4]
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; try ring)
    let r₀ : P2 := show P2 from fun d => if d 0 = 0 then MvPowerSeries.coeff d r else 0
    let r₁ : P2 := show P2 from fun d => if d 0 ≠ 0 ∧ d 1 < 2 then MvPowerSeries.coeff d r else 0
    let r₂ : P2 := show P2 from fun d => if d 0 ≠ 0 ∧ 2 ≤ d 1 then MvPowerSeries.coeff d r else 0
    have hsplit : r = r₀ + r₁ + r₂ := P2_ext fun a b => by
      change cf a b r = (if (idx a b) 0 = 0 then cf a b r else 0) +
        (if (idx a b) 0 ≠ 0 ∧ (idx a b) 1 < 2 then cf a b r else 0) +
        (if (idx a b) 0 ≠ 0 ∧ 2 ≤ (idx a b) 1 then cf a b r else 0)
      rw [idx_apply_zero, idx_apply_one]
      by_cases ha : a = 0 <;> by_cases hb : b < 2
      · simp [ha]
      · simp [ha]
      · simp [ha, hb, show ¬(2 ≤ b) by omega]
      · simp [ha, hb, show 2 ≤ b by omega]
    have hr₀ : r₀ ∈ J := by
      obtain ⟨u, hu, _, _⟩ := div_yP_pow (f := r₀) (k := 5) fun a b hb => by
        change (if (idx a b) 0 = 0 then cf a b r else 0) = 0
        rw [idx_apply_zero]; split_ifs with ha
        · exact hrcf a b (Or.inl ⟨ha, hb⟩)
        · rfl
      rw [hu, mul_comm]; exact J.mul_mem_left u hy5J
    have hr₁ : r₁ ∈ J := by
      obtain ⟨u, hu, _, _⟩ := div_xP_pow (f := r₁) (k := 3) fun a b ha => by
        change (if (idx a b) 0 ≠ 0 ∧ (idx a b) 1 < 2 then cf a b r else 0) = 0
        rw [idx_apply_zero, idx_apply_one]; split_ifs with h
        · exact hrcf a b (Or.inr ⟨ha, h.2⟩)
        · rfl
      rw [hu, mul_comm]; exact J.mul_mem_left u hx3J
    have hr₂ : r₂ ∈ J := by
      obtain ⟨u, hu, hcfu, _⟩ := div_xP_pow (f := r₂) (k := 1) fun a b ha => by
        change (if (idx a b) 0 ≠ 0 ∧ 2 ≤ (idx a b) 1 then cf a b r else 0) = 0
        rw [idx_apply_zero, if_neg (by omega)]
      obtain ⟨v, hv, _, _⟩ := div_yP_pow (f := u) (k := 2) fun a b hb => by
        rw [hcfu]
        change (if (idx (a + 1) b) 0 ≠ 0 ∧ 2 ≤ (idx (a + 1) b) 1 then cf (a + 1) b r else 0) = 0
        rw [idx_apply_zero, idx_apply_one, if_neg (by omega)]
      rw [show r₂ = v * (xP * yP ^ 2) by rw [hu, hv]; ring]
      exact J.mul_mem_left v hxy2J
    rw [hsplit]; exact J.add_mem (J.add_mem hr₀ hr₁) hr₂

lemma normalForm_mem_max_sq (t : ADEType) : t.normalForm ∈ henselMaximalIdeal ^ 2 := by
  rw [mem_henselMaximalIdeal_pow_iff]
  intro a b hab
  cases t with
  | A n hn =>
    rw [normalForm_A_val, cf_add,
      show cf a b (xP ^ 2) = 0 by simpa [show ¬(a = 2 ∧ b = 0) by omega] using cf_monomial a b 2 0,
      show cf a b (yP ^ (n + 1)) = 0 by
        simpa [show ¬(a = 0 ∧ b = n + 1) by omega] using cf_monomial a b 0 (n + 1), add_zero]
  | D n hn =>
    rw [normalForm_D_val, cf_add,
      show cf a b (xP ^ 2 * yP) = 0 by
        simpa [show ¬(a = 2 ∧ b = 1) by omega] using cf_monomial a b 2 1,
      show cf a b (yP ^ (n - 1)) = 0 by
        simpa [show ¬(a = 0 ∧ b = n - 1) by omega] using cf_monomial a b 0 (n - 1), add_zero]
  | E6 =>
    rw [normalForm_E6_val, cf_add,
      show cf a b (xP ^ 3) = 0 by simpa [show ¬(a = 3 ∧ b = 0) by omega] using cf_monomial a b 3 0,
      show cf a b (yP ^ 4) = 0 by simpa [show ¬(a = 0 ∧ b = 4) by omega] using cf_monomial a b 0 4,
      add_zero]
  | E7 =>
    rw [normalForm_E7_val, cf_add,
      show cf a b (xP ^ 3) = 0 by simpa [show ¬(a = 3 ∧ b = 0) by omega] using cf_monomial a b 3 0,
      show cf a b (xP * yP ^ 3) = 0 by
        simpa [show ¬(a = 1 ∧ b = 3) by omega] using cf_monomial a b 1 3, add_zero]
  | E8 =>
    rw [normalForm_E8_val, cf_add,
      show cf a b (xP ^ 3) = 0 by simpa [show ¬(a = 3 ∧ b = 0) by omega] using cf_monomial a b 3 0,
      show cf a b (yP ^ 5) = 0 by simpa [show ¬(a = 0 ∧ b = 5) by omega] using cf_monomial a b 0 5,
      add_zero]

lemma isolated_and_finrank_normalForm (t : ADEType) :
    IsIsolatedSingularity t.normalForm ∧
      Module.finrank ℂ (P2 ⧸ jacobianIdeal t.normalForm) = ADEType.milnor t := by
  have hm := normalForm_mem_max_sq t
  cases t with
  | A n hn =>
    obtain ⟨hf, hr⟩ := finrank_brieskorn (p := 1) (q := n) le_rfl hn (normalForm_A_val n hn)
    exact ⟨⟨hm, hf⟩, by simpa [ADEType.milnor] using hr⟩
  | D n hn =>
    obtain ⟨hf, hr⟩ := finrank_normalForm_D n hn
    exact ⟨⟨hm, hf⟩, hr⟩
  | E6 =>
    obtain ⟨hf, hr⟩ := finrank_brieskorn (p := 2) (q := 3) (by omega) (by omega) normalForm_E6_val
    exact ⟨⟨hm, hf⟩, hr⟩
  | E7 =>
    obtain ⟨hf, hr⟩ := finrank_normalForm_E7
    exact ⟨⟨hm, hf⟩, hr⟩
  | E8 =>
    obtain ⟨hf, hr⟩ := finrank_brieskorn (p := 2) (q := 4) (by omega) (by omega) normalForm_E8_val
    exact ⟨⟨hm, hf⟩, hr⟩

lemma normalForm_A_not_mem_cube (n : ℕ) (hn : 1 ≤ n) :
    (ADEType.A n hn).normalForm ∉ henselMaximalIdeal ^ 3 := by
  rw [mem_henselMaximalIdeal_pow_iff]
  intro h
  have h20 := h 2 0 (by omega)
  rw [normalForm_A_val, cf_add,
    show cf 2 0 (xP ^ 2) = 1 by simpa using cf_monomial 2 0 2 0,
    show cf 2 0 (yP ^ (n + 1)) = 0 by simpa using cf_monomial 2 0 0 (n + 1), add_zero] at h20
  exact one_ne_zero h20

lemma normalForm_D_mem_cube (n : ℕ) (hn : 4 ≤ n) :
    (ADEType.D n hn).normalForm ∈ henselMaximalIdeal ^ 3 := by
  rw [mem_henselMaximalIdeal_pow_iff]
  intro a b hab
  rw [normalForm_D_val, cf_add,
    show cf a b (xP ^ 2 * yP) = 0 by
      simpa [show ¬(a = 2 ∧ b = 1) by omega] using cf_monomial a b 2 1,
    show cf a b (yP ^ (n - 1)) = 0 by
      simpa [show ¬(a = 0 ∧ b = n - 1) by omega] using cf_monomial a b 0 (n - 1), add_zero]

lemma normalForm_D_not_isCube3 (n : ℕ) (hn : 4 ≤ n) :
    ¬IsCube3 (ADEType.D n hn).normalForm.1 := by
  rintro ⟨α, β, h30, h21, _, _⟩
  rw [normalForm_D_val, cf_add,
    show cf 3 0 (xP ^ 2 * yP) = 0 by simpa using cf_monomial 3 0 2 1,
    show cf 3 0 (yP ^ (n - 1)) = 0 by simpa using cf_monomial 3 0 0 (n - 1), add_zero] at h30
  have hα : α = 0 := (pow_eq_zero_iff (by omega)).mp h30.symm
  rw [normalForm_D_val, cf_add,
    show cf 2 1 (xP ^ 2 * yP) = 1 by simpa using cf_monomial 2 1 2 1,
    show cf 2 1 (yP ^ (n - 1)) = 0 by simpa using cf_monomial 2 1 0 (n - 1),
    add_zero, hα] at h21
  norm_num at h21

lemma normalForm_E_mem_cube_and_isCube3 {t : ADEType}
    (ht : t = .E6 ∨ t = .E7 ∨ t = .E8) :
    t.normalForm ∈ henselMaximalIdeal ^ 3 ∧ IsCube3 t.normalForm.1 := by
  have hE : ∀ {g : Ah}, (∃ q : P2, g.1 = xP ^ 3 + q ∧ ∀ a b, a + b ≤ 3 → cf a b q = 0) →
      g ∈ henselMaximalIdeal ^ 3 ∧ IsCube3 g.1 := by
    rintro g ⟨q, hg, hq⟩
    refine ⟨(mem_henselMaximalIdeal_pow_iff 3 g).mpr fun a b hab => ?_,
      ⟨1, 0, ?_, ?_, ?_, ?_⟩⟩
    · rw [hg, cf_add,
        show cf a b (xP ^ 3) = 0 by
          simpa [show ¬(a = 3 ∧ b = 0) by omega] using cf_monomial a b 3 0,
        hq a b (by omega), add_zero]
    · rw [hg, cf_add, show cf 3 0 (xP ^ 3) = 1 by simpa using cf_monomial 3 0 3 0,
        hq 3 0 (by omega)]; norm_num
    · rw [hg, cf_add, show cf 2 1 (xP ^ 3) = 0 by simpa using cf_monomial 2 1 3 0,
        hq 2 1 (by omega)]; norm_num
    · rw [hg, cf_add, show cf 1 2 (xP ^ 3) = 0 by simpa using cf_monomial 1 2 3 0,
        hq 1 2 (by omega)]; norm_num
    · rw [hg, cf_add, show cf 0 3 (xP ^ 3) = 0 by simpa using cf_monomial 0 3 3 0,
        hq 0 3 (by omega)]; norm_num
  rcases ht with rfl | rfl | rfl
  · exact hE ⟨yP ^ 4, normalForm_E6_val, fun a b h => by
      simpa [show ¬(a = 0 ∧ b = 4) by omega] using cf_monomial a b 0 4⟩
  · exact hE ⟨xP * yP ^ 3, normalForm_E7_val, fun a b h => by
      simpa [show ¬(a = 1 ∧ b = 3) by omega] using cf_monomial a b 1 3⟩
  · exact hE ⟨yP ^ 5, normalForm_E8_val, fun a b h => by
      simpa [show ¬(a = 0 ∧ b = 5) by omega] using cf_monomial a b 0 5⟩

lemma ade_normalForm_injective (t₁ t₂ : ADEType)
    (h : RightEquiv t₁.normalForm t₂.normalForm) : t₁ = t₂ := by
  have hmil : ADEType.milnor t₁ = ADEType.milnor t₂ := by
    rw [← (isolated_and_finrank_normalForm t₁).2, ← (isolated_and_finrank_normalForm t₂).2]
    exact finrank_jacobian_eq_of_rightEquiv h
  have hmem3 : t₁.normalForm ∈ henselMaximalIdeal ^ 3 ↔
      t₂.normalForm ∈ henselMaximalIdeal ^ 3 := rightEquiv_mem_max_pow h 3
  have hnoDE : ∀ {n hn s}, s = ADEType.E6 ∨ s = ADEType.E7 ∨ s = ADEType.E8 →
      ¬RightEquiv (ADEType.D n hn).normalForm s.normalForm := fun hs hre => by
    obtain ⟨hs3, hsc⟩ := normalForm_E_mem_cube_and_isCube3 hs
    exact normalForm_D_not_isCube3 _ _ (isCube3_of_rightEquiv (rightEquiv_symm hre) hs3 hsc)
  cases t₁ with
  | A n₁ hn₁ =>
    cases t₂ with
    | A n₂ hn₂ => simp only [ADEType.milnor] at hmil; subst hmil; rfl
    | D n₂ hn₂ =>
      exact absurd (hmem3.mpr (normalForm_D_mem_cube n₂ hn₂)) (normalForm_A_not_mem_cube n₁ hn₁)
    | E6 =>
      exact absurd (hmem3.mpr (normalForm_E_mem_cube_and_isCube3 (Or.inl rfl)).1)
        (normalForm_A_not_mem_cube n₁ hn₁)
    | E7 =>
      exact absurd (hmem3.mpr (normalForm_E_mem_cube_and_isCube3 (Or.inr (Or.inl rfl))).1)
        (normalForm_A_not_mem_cube n₁ hn₁)
    | E8 =>
      exact absurd (hmem3.mpr (normalForm_E_mem_cube_and_isCube3 (Or.inr (Or.inr rfl))).1)
        (normalForm_A_not_mem_cube n₁ hn₁)
  | D n₁ hn₁ =>
    cases t₂ with
    | A n₂ hn₂ =>
      exact absurd (hmem3.mp (normalForm_D_mem_cube n₁ hn₁)) (normalForm_A_not_mem_cube n₂ hn₂)
    | D n₂ hn₂ => simp only [ADEType.milnor] at hmil; subst hmil; rfl
    | E6 => exact absurd h (hnoDE (Or.inl rfl))
    | E7 => exact absurd h (hnoDE (Or.inr (Or.inl rfl)))
    | E8 => exact absurd h (hnoDE (Or.inr (Or.inr rfl)))
  | E6 =>
    cases t₂ with
    | A n₂ hn₂ =>
      exact absurd (hmem3.mp (normalForm_E_mem_cube_and_isCube3 (Or.inl rfl)).1)
        (normalForm_A_not_mem_cube n₂ hn₂)
    | D n₂ hn₂ => exact absurd (rightEquiv_symm h) (hnoDE (Or.inl rfl))
    | E6 => rfl
    | E7 => simp [ADEType.milnor] at hmil
    | E8 => simp [ADEType.milnor] at hmil
  | E7 =>
    cases t₂ with
    | A n₂ hn₂ =>
      exact absurd (hmem3.mp (normalForm_E_mem_cube_and_isCube3 (Or.inr (Or.inl rfl))).1)
        (normalForm_A_not_mem_cube n₂ hn₂)
    | D n₂ hn₂ => exact absurd (rightEquiv_symm h) (hnoDE (Or.inr (Or.inl rfl)))
    | E6 => simp [ADEType.milnor] at hmil
    | E7 => rfl
    | E8 => simp [ADEType.milnor] at hmil
  | E8 =>
    cases t₂ with
    | A n₂ hn₂ =>
      exact absurd (hmem3.mp (normalForm_E_mem_cube_and_isCube3 (Or.inr (Or.inr rfl))).1)
        (normalForm_A_not_mem_cube n₂ hn₂)
    | D n₂ hn₂ => exact absurd (rightEquiv_symm h) (hnoDE (Or.inr (Or.inr rfl)))
    | E6 => simp [ADEType.milnor] at hmil
    | E7 => simp [ADEType.milnor] at hmil
    | E8 => rfl

lemma finrank_quotient_ge_of_coords {J : Ideal P2} {M s : ℕ}
    (coords : Fin M → ℕ × ℕ) (hinj : Function.Injective coords)
    (gen : Fin s → P2)
    (hJ : ∀ g ∈ J, (fun i => cf (coords i).1 (coords i).2 g) ∈
      Submodule.span ℂ (Set.range fun j => fun i => cf (coords i).1 (coords i).2 (gen j)))
    (hfin : Module.Finite ℂ (P2 ⧸ J)) :
    M - s ≤ Module.finrank ℂ (P2 ⧸ J) := by
  have : Module.Finite ℂ (P2 ⧸ J) := hfin
  let π : P2 →ₗ[ℂ] (Fin M → ℂ) := LinearMap.pi fun i => cfLM (coords i).1 (coords i).2
  have hsurj : Function.Surjective π := fun v => by
    refine ⟨∑ i : Fin M, v i • (xP ^ (coords i).1 * yP ^ (coords i).2), ?_⟩
    ext j
    change cf (coords j).1 (coords j).2 (∑ i, v i • (xP ^ (coords i).1 * yP ^ (coords i).2)) = v j
    rw [cf_sum, Finset.sum_eq_single j]
    · rw [cf_smul, cf_monomial, if_pos ⟨rfl, rfl⟩, mul_one]
    · intro i _ hne
      rw [cf_smul, cf_monomial, if_neg, mul_zero]
      rintro ⟨h1, h2⟩; exact hne (hinj (Prod.ext h1.symm h2.symm))
    · intro h; exact absurd (Finset.mem_univ j) h
  let W : Submodule ℂ (Fin M → ℂ) := Submodule.span ℂ (Set.range fun j => π (gen j))
  have hW_le : Module.finrank ℂ W ≤ s :=
    (finrank_span_le_card _).trans ((Set.toFinset_range (fun j => π (gen j)) ▸
      Finset.card_image_le).trans (by simp))
  let Jc : Submodule ℂ P2 := J.restrictScalars ℂ
  have hker : Jc ≤ LinearMap.ker ((Submodule.mkQ W).comp π) := fun g hg =>
    (Submodule.Quotient.mk_eq_zero W).mpr (hJ g hg)
  let Φ : (P2 ⧸ J) →ₗ[ℂ] ((Fin M → ℂ) ⧸ W) := Submodule.liftQ Jc _ hker
  have hΦ_surj : Function.Surjective Φ := fun y => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W y
    obtain ⟨g, rfl⟩ := hsurj v
    exact ⟨Submodule.Quotient.mk g, rfl⟩
  have hle : Module.finrank ℂ ((Fin M → ℂ) ⧸ W) ≤ Module.finrank ℂ (P2 ⧸ J) :=
    LinearMap.finrank_le_finrank_of_surjective hΦ_surj
  have hadd : Module.finrank ℂ ((Fin M → ℂ) ⧸ W) + Module.finrank ℂ W = M := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  omega

lemma nine_le_finrank_of_mem_pow_four {f : Ah} (hiso : IsIsolatedSingularity f)
    (hf4 : f ∈ henselMaximalIdeal ^ 4) :
    9 ≤ Module.finrank ℂ (P2 ⧸ jacobianIdeal f) := by
  have hord := (mem_henselMaximalIdeal_pow_iff 4 f).mp hf4
  let coords : Fin 15 → ℕ × ℕ :=
    ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1),
      (1, 2), (0, 3), (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]
  have hinj : Function.Injective coords := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [coords] at hij ⊢
  have hle4 : ∀ i : Fin 15, (coords i).1 + (coords i).2 ≤ 4 := fun i => by
    fin_cases i <;> simp [coords]
  let fx : P2 := pd 0 f.1
  let fy : P2 := pd 1 f.1
  have hfx_ord : ∀ a b, a + b < 3 → cf a b fx = 0 := fun a b h => by
    simp only [fx, cf_pd_zero]; rw [hord (a + 1) b (by omega), mul_zero]
  have hfy_ord : ∀ a b, a + b < 3 → cf a b fy = 0 := fun a b h => by
    simp only [fy, cf_pd_one]; rw [hord a (b + 1) (by omega), mul_zero]
  let gen : Fin 6 → P2 := ![fx, xP * fx, yP * fx, fy, xP * fy, yP * fy]
  let π : P2 →ₗ[ℂ] (Fin 15 → ℂ) := LinearMap.pi fun i => cfLM (coords i).1 (coords i).2
  have hmul3 : ∀ (a : P2) {u : P2}, (∀ x y, x + y < 3 → cf x y u = 0) →
      π (a * u) = cf 0 0 a • π u + cf 1 0 a • π (xP * u) + cf 0 1 a • π (yP * u) := by
    intro a u hu
    let r : P2 := a - (cP (cf 0 0 a) + cP (cf 1 0 a) * xP + cP (cf 0 1 a) * yP)
    have hr : ∀ x y, x + y < 2 → cf x y r = 0 := fun x y h => by
      have hcs : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
      rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [r, cf_sub, cf_add, cf_cP_mul, cf_cP, cf_xP, cf_yP] <;> norm_num
    have hsplit : a * u = cP (cf 0 0 a) * u + cP (cf 1 0 a) * (xP * u) +
        cP (cf 0 1 a) * (yP * u) + r * u := by dsimp only [r]; ring
    ext i
    have hz : cf (coords i).1 (coords i).2 (r * u) = 0 :=
      cf_mul_eq_zero_of_ord hr hu (by have := hle4 i; omega)
    change cf (coords i).1 (coords i).2 (a * u) = _
    rw [hsplit]
    simp only [cf_add, cf_cP_mul, hz, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      π, LinearMap.pi_apply, cfLM, LinearMap.coe_mk, AddHom.coe_mk]
  have hres := finrank_quotient_ge_of_coords coords hinj gen (fun g hg => by
    obtain ⟨a, b, rfl⟩ := mem_jacobianIdeal_iff.mp hg
    change π (a * fx + b * fy) ∈ Submodule.span ℂ (Set.range fun j => π (gen j))
    rw [map_add, hmul3 a hfx_ord, hmul3 b hfy_ord]
    have hm : ∀ j : Fin 6, π (gen j) ∈ Submodule.span ℂ (Set.range fun j => π (gen j)) :=
      fun j => Submodule.subset_span ⟨j, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
    · exact Submodule.smul_mem _ _ (hm 0)
    · exact Submodule.smul_mem _ _ (hm 1)
    · exact Submodule.smul_mem _ _ (hm 2)
    · exact Submodule.smul_mem _ _ (hm 3)
    · exact Submodule.smul_mem _ _ (hm 4)
    · exact Submodule.smul_mem _ _ (hm 5)) hiso.2
  omega

lemma nine_le_finrank_of_isJ10Wall {f : Ah} (hiso : IsIsolatedSingularity f)
    (hw : IsJ10Wall f) :
    9 ≤ Module.finrank ℂ (P2 ⧸ jacobianIdeal f) := by
  let coords : Fin 12 → ℕ × ℕ :=
    ![(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (0, 3),
      (2, 0), (1, 2), (0, 4), (2, 1), (1, 3), (0, 5)]
  have hinj : Function.Injective coords := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [coords] at hij ⊢
  have hle5 : ∀ i : Fin 12, 2 * (coords i).1 + 1 * (coords i).2 ≤ 5 := fun i => by
    fin_cases i <;> simp [coords]
  let fx : P2 := pd 0 f.1
  let fy : P2 := pd 1 f.1
  have hfx_wt : ∀ a b, 2 * a + 1 * b < 4 → cf a b fx = 0 := fun a b h => by
    simp only [fx, cf_pd_zero]; rw [hw.2.2 (a + 1) b (by omega), mul_zero]
  have hfy_wt : ∀ a b, 2 * a + 1 * b < 5 → cf a b fy = 0 := fun a b h => by
    simp only [fy, cf_pd_one]
    by_cases h21 : a = 2 ∧ b = 1
    · rcases h21 with ⟨rfl, rfl⟩; rw [hw.2.1, mul_zero]
    · rw [hw.2.2 a (b + 1) (by omega), mul_zero]
  let gen : Fin 3 → P2 := ![fx, yP * fx, fy]
  let π : P2 →ₗ[ℂ] (Fin 12 → ℂ) := LinearMap.pi fun i => cfLM (coords i).1 (coords i).2
  have hres := finrank_quotient_ge_of_coords coords hinj gen (fun g hg => by
    obtain ⟨a, b, rfl⟩ := mem_jacobianIdeal_iff.mp hg
    change π (a * fx + b * fy) ∈ Submodule.span ℂ (Set.range fun j => π (gen j))
    have he1 : π (a * fx) = cf 0 0 a • π fx + cf 0 1 a • π (yP * fx) := by
      let r : P2 := a - (cP (cf 0 0 a) + cP (cf 0 1 a) * yP)
      have hr : ∀ x y, 2 * x + 1 * y < 2 → cf x y r = 0 := fun x y h => by
        have hcs : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
        rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [r, cf_sub, cf_add, cf_cP_mul, cf_cP, cf_yP] <;> norm_num
      have hsp : a * fx = cP (cf 0 0 a) * fx + cP (cf 0 1 a) * (yP * fx) + r * fx := by
        dsimp only [r]; ring
      ext i
      have hz : cf (coords i).1 (coords i).2 (r * fx) = 0 :=
        cf_mul_eq_zero_of_wt hr hfx_wt (by have := hle5 i; omega)
      change cf (coords i).1 (coords i).2 (a * fx) = _
      rw [hsp, cf_add, cf_add, cf_cP_mul, cf_cP_mul, hz, add_zero]; rfl
    have he2 : π (b * fy) = cf 0 0 b • π fy := by
      let r : P2 := b - cP (cf 0 0 b)
      have hr : ∀ x y, 2 * x + 1 * y < 1 → cf x y r = 0 := fun x y h => by
        have h0 : x = 0 ∧ y = 0 := by omega
        rcases h0 with ⟨rfl, rfl⟩; simp [r, cf_sub, cf_cP]
      have hsp : b * fy = cP (cf 0 0 b) * fy + r * fy := by dsimp only [r]; ring
      ext i
      have hz : cf (coords i).1 (coords i).2 (r * fy) = 0 :=
        cf_mul_eq_zero_of_wt hr hfy_wt (by have := hle5 i; omega)
      change cf (coords i).1 (coords i).2 (b * fy) = _
      rw [hsp, cf_add, cf_cP_mul, hz, add_zero]; rfl
    rw [map_add, he1, he2]
    have hm : ∀ j : Fin 3, π (gen j) ∈ Submodule.span ℂ (Set.range fun j => π (gen j)) :=
      fun j => Submodule.subset_span ⟨j, rfl⟩
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
      (Submodule.smul_mem _ _ (hm 2))) hiso.2
  omega

/-! ### Section 6: Milnor number upper semicontinuity, simplicity of ADE, and main theorem -/

noncomputable def ordIdeal (N : ℕ) : Ideal P2 where
  carrier := { g : P2 | ∀ a b, a + b < N → cf a b g = 0 }
  add_mem' := fun {f g} hf hg a b hab => by rw [cf_add, hf a b hab, hg a b hab, add_zero]
  zero_mem' := fun _ _ _ => cf_zero _ _
  smul_mem' := fun c {f} hf a b hab =>
    cf_mul_eq_zero_of_ord (m := 0) (fun _ _ h => by omega) hf (by omega)

lemma ordIdeal_antitone {M N : ℕ} (h : M ≤ N) : ordIdeal N ≤ ordIdeal M :=
  fun _ hg a b hab => hg a b (by omega)

lemma ordIdeal_le_jacobian_of_step {f : Ah} {r : ℕ}
    (hstep : ordIdeal r ≤ jacobianIdeal f ⊔ ordIdeal (r + 1)) :
    ordIdeal r ≤ jacobianIdeal f := by
  have hdecomp : ∀ g : P2, g ∈ ordIdeal r →
      ∃ p q w : P2, w ∈ ordIdeal (r + 1) ∧ g = p * pd 0 f.1 + q * pd 1 f.1 + w := by
    intro g hg
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hstep hg)
    obtain ⟨p, q, rfl⟩ := mem_jacobianIdeal_iff.mp hu
    exact ⟨p, q, w, hw, rfl⟩
  have hhom : ∀ k (g : P2), g ∈ ordIdeal (r + k) →
      ∃ p q w : P2, p ∈ ordIdeal k ∧ q ∈ ordIdeal k ∧ w ∈ ordIdeal (r + k + 1) ∧
        g = p * pd 0 f.1 + q * pd 1 f.1 + w := by
    intro k
    induction k with
    | zero =>
      intro g hg
      obtain ⟨p, q, w, hw, hgeq⟩ := hdecomp g hg
      exact ⟨p, q, w, fun _ _ h => by omega, fun _ _ h => by omega, hw, hgeq⟩
    | succ k ih =>
      intro g hg
      let gX : P2 := show P2 from fun d => if d 0 = 0 then 0 else MvPowerSeries.coeff d g
      let gY : P2 := show P2 from fun d => if d 0 = 0 then MvPowerSeries.coeff d g else 0
      have hgs : g = gX + gY := P2_ext fun a b => by
        change cf a b g = (if (idx a b) 0 = 0 then 0 else cf a b g) +
          (if (idx a b) 0 = 0 then cf a b g else 0)
        split_ifs <;> ring
      obtain ⟨uX, huX, hcfuX, _⟩ := div_xP_pow (f := gX) (k := 1) fun a b ha => by
        change (if (idx a b) 0 = 0 then 0 else cf a b g) = 0
        rw [idx_apply_zero, if_pos (by omega)]
      have huX_ord : uX ∈ ordIdeal (r + k) := fun a b hab => by
        rw [hcfuX]
        change (if (idx (a + 1) b) 0 = 0 then 0 else cf (a + 1) b g) = 0
        rw [idx_apply_zero, if_neg (by omega)]; exact hg (a + 1) b (by omega)
      obtain ⟨p₁, q₁, w₁, hp₁, hq₁, hw₁, he₁⟩ := ih uX huX_ord
      have hgY_y : ∀ a b, b < 1 → cf a b gY = 0 := fun a b hb => by
        change (if (idx a b) 0 = 0 then cf a b g else 0) = 0
        rw [idx_apply_zero]; split_ifs with ha
        · exact hg a b (by omega)
        · rfl
      obtain ⟨uY, huY, hcfuY, _⟩ := div_yP_pow hgY_y
      have huY_ord : uY ∈ ordIdeal (r + k) := fun a b hab => by
        rw [hcfuY]
        change (if (idx a (b + 1)) 0 = 0 then cf a (b + 1) g else 0) = 0
        rw [idx_apply_zero]; split_ifs with ha
        · exact hg a (b + 1) (by omega)
        · rfl
      obtain ⟨p₂, q₂, w₂, hp₂, hq₂, hw₂, he₂⟩ := ih uY huY_ord
      have hmulX : ∀ {v : P2} {m : ℕ}, v ∈ ordIdeal m → xP * v ∈ ordIdeal (m + 1) := by
        intro v m hv a b hab
        have h := cf_xP_pow_mul 1 a b v; rw [pow_one] at h; rw [h]
        split_ifs with ha
        · exact hv (a - 1) b (by omega)
        · rfl
      have hmulY : ∀ {v : P2} {m : ℕ}, v ∈ ordIdeal m → yP * v ∈ ordIdeal (m + 1) := by
        intro v m hv a b hab
        have h := cf_yP_pow_mul 1 a b v; rw [pow_one] at h; rw [h]
        split_ifs with hb
        · exact hv a (b - 1) (by omega)
        · rfl
      refine ⟨xP * p₁ + yP * p₂, xP * q₁ + yP * q₂, xP * w₁ + yP * w₂,
        (ordIdeal (k + 1)).add_mem (hmulX hp₁) (hmulY hp₂),
        (ordIdeal (k + 1)).add_mem (hmulX hq₁) (hmulY hq₂),
        (ordIdeal (r + (k + 1) + 1)).add_mem
          (by simpa [Nat.add_assoc] using hmulX hw₁)
          (by simpa [Nat.add_assoc] using hmulY hw₂), ?_⟩
      rw [hgs, huX, huY, pow_one, pow_one, he₁, he₂]; ring
  intro g hg
  let stepFn : ∀ k, { w : P2 // w ∈ ordIdeal (r + k) } →
      P2 × P2 × { w : P2 // w ∈ ordIdeal (r + (k + 1)) } := fun k ⟨w, hw⟩ =>
    let h := hhom k w hw
    (h.choose, h.choose_spec.choose,
      ⟨h.choose_spec.choose_spec.choose,
        by simpa [Nat.add_assoc] using h.choose_spec.choose_spec.choose_spec.2.2.1⟩)
  let seq : ∀ k, { w : P2 // w ∈ ordIdeal (r + k) } :=
    Nat.rec ⟨g, hg⟩ fun k st => (stepFn k st).2.2
  let pSeq : ℕ → P2 := fun k => (stepFn k (seq k)).1
  let qSeq : ℕ → P2 := fun k => (stepFn k (seq k)).2.1
  have hp_ord : ∀ k, pSeq k ∈ ordIdeal k := fun k =>
    (hhom k (seq k).1 (seq k).2).choose_spec.choose_spec.choose_spec.1
  have hq_ord : ∀ k, qSeq k ∈ ordIdeal k := fun k =>
    (hhom k (seq k).1 (seq k).2).choose_spec.choose_spec.choose_spec.2.1
  have hrec : ∀ k, (seq k).1 = pSeq k * pd 0 f.1 + qSeq k * pd 1 f.1 + (seq (k + 1)).1 :=
    fun k => (hhom k (seq k).1 (seq k).2).choose_spec.choose_spec.choose_spec.2.2.2
  have htel : ∀ N, g = (∑ k ∈ Finset.range N, pSeq k) * pd 0 f.1 +
      (∑ k ∈ Finset.range N, qSeq k) * pd 1 f.1 + (seq N).1 := by
    intro N; induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [ih, hrec N, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  let pTot : P2 := show P2 from fun d =>
    ∑ k ∈ Finset.range (d 0 + d 1 + 1), MvPowerSeries.coeff d (pSeq k)
  let qTot : P2 := show P2 from fun d =>
    ∑ k ∈ Finset.range (d 0 + d 1 + 1), MvPowerSeries.coeff d (qSeq k)
  have hp_ag : ∀ N a b, a + b < N → cf a b (pTot - ∑ k ∈ Finset.range N, pSeq k) = 0 := by
    intro N a b hab
    rw [cf_sub, cf_sum]
    change (∑ k ∈ Finset.range ((idx a b) 0 + (idx a b) 1 + 1), cf a b (pSeq k)) -
      (∑ k ∈ Finset.range N, cf a b (pSeq k)) = 0
    rw [idx_apply_zero, idx_apply_one, sub_eq_zero]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk =>
      hp_ord k a b (by rw [Finset.mem_range] at hk; omega)
  have hq_ag : ∀ N a b, a + b < N → cf a b (qTot - ∑ k ∈ Finset.range N, qSeq k) = 0 := by
    intro N a b hab
    rw [cf_sub, cf_sum]
    change (∑ k ∈ Finset.range ((idx a b) 0 + (idx a b) 1 + 1), cf a b (qSeq k)) -
      (∑ k ∈ Finset.range N, cf a b (qSeq k)) = 0
    rw [idx_apply_zero, idx_apply_one, sub_eq_zero]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk =>
      hq_ord k a b (by rw [Finset.mem_range] at hk; omega)
  have hgeq : pTot * pd 0 f.1 + qTot * pd 1 f.1 = g := P2_ext fun a b => by
    let N := a + b + 1
    have hdiff : g - (pTot * pd 0 f.1 + qTot * pd 1 f.1) =
        (seq N).1 - (pTot - ∑ k ∈ Finset.range N, pSeq k) * pd 0 f.1 -
          (qTot - ∑ k ∈ Finset.range N, qSeq k) * pd 1 f.1 := by
      conv_lhs => rw [htel N]
      ring
    symm; rw [← sub_eq_zero, ← cf_sub, hdiff, cf_sub, cf_sub,
      (seq N).2 a b (by omega),
      cf_mul_eq_zero_of_ord (hp_ag N) (m := N) (n := 0) (fun _ _ h => by omega) (by omega),
      cf_mul_eq_zero_of_ord (hq_ag N) (m := N) (n := 0) (fun _ _ h => by omega) (by omega)]
    ring
  exact mem_jacobianIdeal_iff.mpr ⟨pTot, qTot, hgeq⟩

lemma isolated_and_finrank_le_of_trunc {f : Ah} (hf2 : f ∈ henselMaximalIdeal ^ 2)
    {μ : ℕ} (B : Fin μ → P2)
    (hspan : ∀ g : P2, ∃ c : Fin μ → ℂ,
      g - ∑ i : Fin μ, c i • B i ∈ jacobianIdeal f ⊔ ordIdeal (μ + 2)) :
    IsIsolatedSingularity f ∧ Module.finrank ℂ (P2 ⧸ jacobianIdeal f) ≤ μ := by
  let K : Ideal P2 := jacobianIdeal f ⊔ ordIdeal (μ + 2)
  let mkK : P2 →ₗ[ℂ] (P2 ⧸ K) := Submodule.mkQ K
  have htop : Submodule.span ℂ (Set.range fun i => mkK (B i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective K x
    obtain ⟨c, hc⟩ := hspan g
    have heq : Submodule.Quotient.mk (p := K) g = ∑ i : Fin μ, c i • mkK (B i) := by
      have hs : ∑ i : Fin μ, c i • mkK (B i) = mkK (∑ i : Fin μ, c i • B i) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_smul mkK _ _).symm
      rw [hs]; exact (Submodule.Quotient.eq K).mpr hc
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfinK : Module.Finite ℂ (P2 ⧸ K) :=
    ⟨⟨(Finset.univ.image fun i => mkK (B i)), by simpa using htop⟩⟩
  have hfrK : Module.finrank ℂ (P2 ⧸ K) ≤ μ := by
    rw [← finrank_top ℂ (P2 ⧸ K), ← htop]
    exact (finrank_span_le_card _).trans
      ((Set.toFinset_range (fun i => mkK (B i)) ▸ Finset.card_image_le).trans (by simp))
  -- Descending chain of `μ + 2` subspaces `W k = map mkK (ordIdeal k)` in `P2 ⧸ K`.
  let W : ℕ → Submodule ℂ (P2 ⧸ K) := fun k =>
    Submodule.map mkK ((ordIdeal k).restrictScalars ℂ)
  have hW_anti : ∀ k, W (k + 1) ≤ W k := fun k =>
    Submodule.map_mono (fun g hg => ordIdeal_antitone (Nat.le_succ k) hg)
  have hW_le : ∀ k, Module.finrank ℂ (W (k + 1)) ≤ Module.finrank ℂ (W k) := fun k =>
    Submodule.finrank_mono (hW_anti k)
  have hW0 : Module.finrank ℂ (W 0) ≤ μ := (Submodule.finrank_le (W 0)).trans hfrK
  have hW_end : W (μ + 2) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_sup_right hg)
  have hW_end0 : Module.finrank ℂ (W (μ + 2)) = 0 := by rw [hW_end, finrank_bot]
  have hex_eq : ∃ r ≤ μ, Module.finrank ℂ (W (r + 1)) = Module.finrank ℂ (W r) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ r ≤ μ, Module.finrank ℂ (W (r + 1)) < Module.finrank ℂ (W r) := fun r hr =>
      lt_of_le_of_ne (hW_le r) (hall r hr)
    have hind : ∀ k ≤ μ + 1, k + Module.finrank ℂ (W k) ≤ Module.finrank ℂ (W 0) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hlt k (by omega)
        omega
    have hfin := hind (μ + 1) le_rfl
    omega
  obtain ⟨r, hr, hreq⟩ := hex_eq
  have hWeq : W (r + 1) = W r := Submodule.eq_of_le_of_finrank_eq (hW_anti r) hreq
  have hstep : ordIdeal r ≤ jacobianIdeal f ⊔ ordIdeal (r + 1) := by
    intro g hg
    have hmem : mkK g ∈ W (r + 1) := hWeq.symm ▸ ⟨g, hg, rfl⟩
    obtain ⟨w, hw, hwg⟩ := hmem
    have hdiff : g - w ∈ K := (Submodule.Quotient.eq K).mp hwg.symm
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hdiff
    have hge : g = u + (v + w) := by linear_combination -huv
    rw [hge]
    exact Submodule.mem_sup.mpr
      ⟨u, hu, v + w, (ordIdeal (r + 1)).add_mem (ordIdeal_antitone (by omega) hv) hw, rfl⟩
  have hordJ : ordIdeal (μ + 2) ≤ jacobianIdeal f :=
    (ordIdeal_antitone (by omega)).trans (ordIdeal_le_jacobian_of_step hstep)
  have hKJ : K = jacobianIdeal f := sup_eq_left.mpr hordJ
  rw [hKJ] at hfinK hfrK
  exact ⟨⟨hf2, hfinK⟩, hfrK⟩

lemma eventually_isolated_and_finrank_le {f : Ah} (hiso : IsIsolatedSingularity f)
    {k : ℕ} (g : Fin k → Ah) (hg : ∀ j, g j ∈ henselMaximalIdeal ^ 2) :
    let μ := Module.finrank ℂ (P2 ⧸ jacobianIdeal f)
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : Fin k → ℂ, (∀ j, ‖t j‖ < ε) →
      IsIsolatedSingularity (f + ∑ j, t j • g j) ∧
        Module.finrank ℂ (P2 ⧸ jacobianIdeal (f + ∑ j, t j • g j)) ≤ μ := by
  intro μ
  have : Module.Finite ℂ (P2 ⧸ jacobianIdeal f) := hiso.2
  let bas := Module.finBasis ℂ (P2 ⧸ jacobianIdeal f)
  let B : Fin μ → P2 := fun i => (Submodule.Quotient.mk_surjective _ (bas i)).choose
  have hB : ∀ i, Submodule.Quotient.mk (p := jacobianIdeal f) (B i) = bas i := fun i =>
    (Submodule.Quotient.mk_surjective _ (bas i)).choose_spec
  let N : ℕ := μ + 2
  let Box := Fin N × Fin N
  let E := Box → ℂ
  let Dom := (Fin μ → ℂ) × E × E
  let polyOf : E → P2 := fun u => ∑ p : Box, u p • (xP ^ p.1.1 * yP ^ p.2.1)
  have hpoly_cf : ∀ (u : E) (a b : ℕ) (ha : a < N) (hb : b < N),
      cf a b (polyOf u) = u (⟨a, ha⟩, ⟨b, hb⟩) := by
    intro u a b ha hb
    dsimp only [polyOf]; rw [cf_sum, Finset.sum_eq_single (⟨a, ha⟩, ⟨b, hb⟩)]
    · rw [cf_smul, cf_monomial, if_pos ⟨rfl, rfl⟩, mul_one]
    · intro p _ hne
      rw [cf_smul, cf_monomial, if_neg, mul_zero]
      rintro ⟨rfl, rfl⟩; exact hne rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  let ft : (Fin k → ℂ) → Ah := fun t => f + ∑ j : Fin k, t j • g j
  let L : (Fin k → ℂ) → Dom → E := fun t x p =>
    cf p.1.1 p.2.1 (∑ i : Fin μ, x.1 i • B i +
      polyOf x.2.1 * pd 0 (ft t).1 + polyOf x.2.2 * pd 1 (ft t).1)
  have hpoly_add : ∀ u v : E, polyOf (u + v) = polyOf u + polyOf v := fun u v => by
    change ∑ p : Box, (u p + v p) • (xP ^ p.1.1 * yP ^ p.2.1) =
      ∑ p : Box, u p • (xP ^ p.1.1 * yP ^ p.2.1) + ∑ p : Box, v p • (xP ^ p.1.1 * yP ^ p.2.1)
    simp only [add_smul, Finset.sum_add_distrib]
  have hpoly_smul : ∀ (c : ℂ) (u : E), polyOf (c • u) = c • polyOf u := fun c u => by
    change ∑ p : Box, (c * u p) • (xP ^ p.1.1 * yP ^ p.2.1) = _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun p _ => mul_smul c (u p) _
  have hL_add : ∀ t x y, L t (x + y) = L t x + L t y := fun t x y => by
    ext p
    change cf p.1.1 p.2.1 (∑ i, (x.1 i + y.1 i) • B i +
      polyOf (x.2.1 + y.2.1) * pd 0 (ft t).1 + polyOf (x.2.2 + y.2.2) * pd 1 (ft t).1) =
      cf p.1.1 p.2.1 _ + cf p.1.1 p.2.1 _
    rw [← cf_add, hpoly_add, hpoly_add]; congr 1
    simp only [add_smul, Finset.sum_add_distrib, add_mul]; ring
  have hL_smul : ∀ t (c : ℂ) x, L t (c • x) = c • L t x := fun t c x => by
    ext p
    change cf p.1.1 p.2.1 (∑ i, (c * x.1 i) • B i +
      polyOf (c • x.2.1) * pd 0 (ft t).1 + polyOf (c • x.2.2) * pd 1 (ft t).1) = c * cf p.1.1 p.2.1 _
    rw [← cf_smul, hpoly_smul, hpoly_smul]; congr 1
    have hs : ∑ i : Fin μ, (c * x.1 i) • B i = c • ∑ i : Fin μ, x.1 i • B i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul c (x.1 i) _
    rw [hs, smul_add, smul_add, smul_mul_assoc, smul_mul_assoc]
  -- Surjectivity of `L 0`.
  have hL0_surj : Function.Surjective (L 0) := fun w => by
    have hft0 : (ft 0).1 = f.1 := by simp [ft]
    let qmk : P2 := Submodule.Quotient.mk (p := jacobianIdeal f) (polyOf w) |> fun _ => polyOf w
    let c : Fin μ → ℂ := bas.repr (Submodule.Quotient.mk (polyOf w))
    have hmem : polyOf w - ∑ i : Fin μ, c i • B i ∈ jacobianIdeal f := by
      rw [← Submodule.Quotient.eq]
      have hrepr := bas.sum_repr (Submodule.Quotient.mk (polyOf w))
      have hmk : Submodule.Quotient.mk (p := jacobianIdeal f) (∑ i, c i • B i) =
          ∑ i, c i • bas i := by
        have hqs : ∀ s : Finset (Fin μ),
            Submodule.Quotient.mk (p := jacobianIdeal f) (∑ i ∈ s, c i • B i) =
              ∑ i ∈ s, c i • bas i := fun s => by
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons i s hi ih =>
            rw [Finset.sum_cons, Finset.sum_cons, Submodule.Quotient.mk_add,
              Submodule.Quotient.mk_smul, hB, ih]
        exact hqs Finset.univ
      rw [hmk]; exact hrepr.symm
    obtain ⟨a, b, hab⟩ := mem_jacobianIdeal_iff.mp hmem
    let u : E := fun p => cf p.1.1 p.2.1 a
    let v : E := fun p => cf p.1.1 p.2.1 b
    have hbox_mul : ∀ (z : P2) (y : P2) (p : Box),
        cf p.1.1 p.2.1 ((polyOf fun q => cf q.1.1 q.2.1 z) * y) = cf p.1.1 p.2.1 (z * y) := by
      intro z y p
      rw [cf_mul, cf_mul]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_antidiagonal] at hr hs
      rw [hpoly_cf _ r.1 s.1 (by omega) (by omega)]
    refine ⟨(c, u, v), ?_⟩
    ext p
    change cf p.1.1 p.2.1 (∑ i, c i • B i + polyOf u * pd 0 (ft 0).1 +
      polyOf v * pd 1 (ft 0).1) = w p
    rw [hft0, cf_add, cf_add, hbox_mul a _ p, hbox_mul b _ p, add_assoc, ← cf_add, hab,
      ← cf_add, add_sub_cancel, hpoly_cf w p.1.1 p.2.1 p.1.2 p.2.2]
  let rVec : Box → Dom := fun q => (hL0_surj (Pi.single q 1)).choose
  have hrVec : ∀ q, L 0 (rVec q) = Pi.single q 1 := fun q =>
    (hL0_surj (Pi.single q 1)).choose_spec
  let M : (Fin k → ℂ) → Matrix Box Box ℂ := fun t p q => L t (rVec q) p
  have hM0 : M 0 = 1 := by
    ext p q; change L 0 (rVec q) p = (1 : Matrix Box Box ℂ) p q
    rw [hrVec q, Pi.single_apply, Matrix.one_apply]
  have hcont_entry : ∀ p q : Box, Continuous fun t => M t p q := fun p q => by
    let x := rVec q
    have hform : ∀ t, M t p q =
        cf p.1.1 p.2.1 (∑ i, x.1 i • B i + polyOf x.2.1 * pd 0 f.1 + polyOf x.2.2 * pd 1 f.1) +
        ∑ j : Fin k, t j * cf p.1.1 p.2.1
          (polyOf x.2.1 * pd 0 (g j).1 + polyOf x.2.2 * pd 1 (g j).1) := by
      intro t
      have hft_val : (ft t).1 = f.1 + ∑ j : Fin k, t j • (g j).1 := by
        simp [ft, AddSubmonoidClass.coe_finsetSum]
      have hpd : ∀ s : Fin 2, pd s (ft t).1 = pd s f.1 + ∑ j : Fin k, t j • pd s (g j).1 := by
        intro s
        have hps : pd s (∑ j, t j • (g j).1) = ∑ j, pd s (t j • (g j).1) :=
          map_sum (MvPowerSeries.pderiv ℂ s) _ _
        rw [hft_val, pd_add, hps]
        exact congrArg (pd s f.1 + ·) (Finset.sum_congr rfl fun j _ =>
          pd_smul s (t j) (g j).1)
      change cf p.1.1 p.2.1 (∑ i, x.1 i • B i + polyOf x.2.1 * pd 0 (ft t).1 +
        polyOf x.2.2 * pd 1 (ft t).1) = _
      rw [hpd 0, hpd 1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hrearr : ∑ i, x.1 i • B i +
          (polyOf x.2.1 * pd 0 f.1 + ∑ j, polyOf x.2.1 * (t j • pd 0 (g j).1)) +
          (polyOf x.2.2 * pd 1 f.1 + ∑ j, polyOf x.2.2 * (t j • pd 1 (g j).1)) =
          (∑ i, x.1 i • B i + polyOf x.2.1 * pd 0 f.1 + polyOf x.2.2 * pd 1 f.1) +
          ∑ j, t j • (polyOf x.2.1 * pd 0 (g j).1 + polyOf x.2.2 * pd 1 (g j).1) := by
        simp only [mul_smul_comm, smul_add, Finset.sum_add_distrib]; abel
      rw [hrearr, cf_add, cf_sum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => cf_smul _ _ _ _)
    simp only [hform]
    exact continuous_const.add
      (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hcont_det : Continuous fun t => (M t).det := by
    simp only [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ =>
      (continuous_finsetProd _ fun p _ => hcont_entry (σ p) p).const_smul _
  have hca : ContinuousAt (fun t => (M t).det) 0 := hcont_det.continuousAt
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨ε, hε, hball⟩ := hca (1 / 2 : ℝ) (by norm_num)
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hdist : dist t 0 < ε := (dist_pi_lt_iff hε).mpr fun j => by simpa using ht j
  have hdet_near : dist (M t).det 1 < 1 / 2 := by simpa [hM0] using hball hdist
  have hdet_ne : (M t).det ≠ 0 := by
    intro h0; rw [h0] at hdet_near; norm_num at hdet_near
  have hMt_adj : M t * (M t).adjugate = (M t).det • (1 : Matrix Box Box ℂ) :=
    Matrix.mul_adjugate (M t)
  have hft2 : ft t ∈ henselMaximalIdeal ^ 2 :=
    Ideal.add_mem _ hiso.1 (Ideal.sum_mem _ fun j _ => by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hg j))
  refine isolated_and_finrank_le_of_trunc hft2 B fun z => ?_
  let w : E := fun p => cf p.1.1 p.2.1 z
  let α : E := ((M t).det)⁻¹ • (M t).adjugate.mulVec w
  let x : Dom := ∑ q : Box, α q • rVec q
  have hLx : L t x = w := by
    have hlin : ∀ (s : Finset Box), L t (∑ q ∈ s, α q • rVec q) = ∑ q ∈ s, α q • L t (rVec q) := by
      intro s; induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]; simpa using hL_smul t 0 0
      | cons q s hq ih => rw [Finset.sum_cons, Finset.sum_cons, hL_add, hL_smul, ih]
    ext p
    change L t (∑ q ∈ Finset.univ, α q • rVec q) p = w p
    rw [hlin, Finset.sum_apply]
    have hmv : ((M t).mulVec α) p = w p := by
      dsimp only [α]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMt_adj, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    rw [← hmv]; simp only [Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  refine ⟨x.1, ?_⟩
  let u : P2 := polyOf x.2.1 * pd 0 (ft t).1 + polyOf x.2.2 * pd 1 (ft t).1
  let v : P2 := z - (∑ i, x.1 i • B i + u)
  have hu : u ∈ jacobianIdeal (ft t) := mem_jacobianIdeal_iff.mpr ⟨_, _, rfl⟩
  have hv : v ∈ ordIdeal (μ + 2) := fun a b hab => by
    have ha : a < N := by omega
    have hb : b < N := by omega
    have hp : cf a b (∑ i, x.1 i • B i + u) = cf a b z := by
      simpa only [L, u, w, add_assoc] using congrFun hLx (⟨a, ha⟩, ⟨b, hb⟩)
    rw [cf_sub, hp, sub_self]
  have heq : z - ∑ i, x.1 i • B i = u + v := by dsimp only [v]; abel
  rw [heq]; exact Submodule.mem_sup.mpr ⟨u, hu, v, hv, rfl⟩

noncomputable def adeBankA (n : ℕ) : Finset Ah :=
  (Finset.Icc 1 n).attach.image fun m => (ADEType.A m.1 (Finset.mem_Icc.mp m.2).1).normalForm

noncomputable def adeBankD (n : ℕ) : Finset Ah :=
  (Finset.Icc 4 n).attach.image fun m => (ADEType.D m.1 (Finset.mem_Icc.mp m.2).1).normalForm

lemma mem_adeBankA {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (ADEType.A m hm).normalForm ∈ adeBankA n :=
  Finset.mem_image.mpr ⟨⟨m, Finset.mem_Icc.mpr ⟨hm, hmn⟩⟩, Finset.mem_attach _ _, rfl⟩

lemma mem_adeBankD {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    (ADEType.D m hm).normalForm ∈ adeBankD n :=
  Finset.mem_image.mpr ⟨⟨m, Finset.mem_Icc.mpr ⟨hm, hmn⟩⟩, Finset.mem_attach _ _, rfl⟩

lemma continuous_cf_deform (a b : ℕ) (f : Ah) {k : ℕ} (g : Fin k → Ah) :
    Continuous fun t : Fin k → ℂ => cf a b (f + ∑ j, t j • g j).1 := by
  have heq : (fun t : Fin k → ℂ => cf a b (f + ∑ j, t j • g j).1) =
      fun t => cf a b f.1 + ∑ j : Fin k, t j * cf a b (g j).1 := by
    ext t
    have hv : (f + ∑ j, t j • g j).1 = f.1 + ∑ j, t j • (g j).1 := by
      simp [AddSubmonoidClass.coe_finsetSum]
    rw [hv, cf_add, cf_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => cf_smul _ _ _ _)
  rw [heq]
  exact continuous_const.add
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)

lemma eventually_ne_zero_of_cont {k : ℕ} {F : (Fin k → ℂ) → ℂ}
    (hF : Continuous F) (h0 : F 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : Fin k → ℂ, (∀ j, ‖t j‖ < ε) → F t ≠ 0 := by
  have hpos : 0 < ‖F 0‖ / 2 := half_pos (norm_pos_iff.mpr h0)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hF.continuousAt _ hpos
  refine ⟨ε, hε, fun t ht hFt => ?_⟩
  have hd : dist (F t) (F 0) < ‖F 0‖ / 2 :=
    hball ((dist_pi_lt_iff hε).mpr fun j => by simpa using ht j)
  rw [hFt, dist_zero_left] at hd
  linarith

lemma isSimple_normalForm (t : ADEType) : IsSimpleSingularity t.normalForm := by
  obtain ⟨hiso, hmil⟩ := isolated_and_finrank_normalForm t
  refine ⟨hiso, ?_⟩
  cases t with
  | A n hn =>
    refine ⟨adeBankA n, fun k g hg => ?_⟩
    obtain ⟨ε₁, hε₁, h1⟩ := eventually_isolated_and_finrank_le hiso g hg
    have h20_0 : cf 2 0 (ADEType.A n hn).normalForm.1 ≠ 0 := by
      rw [normalForm_A_val, cf_add,
        show cf 2 0 (xP ^ 2) = 1 by simpa using cf_monomial 2 0 2 0,
        show cf 2 0 (yP ^ (n + 1)) = 0 by simpa using cf_monomial 2 0 0 (n + 1), add_zero]
      exact one_ne_zero
    obtain ⟨ε₂, hε₂, h2⟩ := eventually_ne_zero_of_cont
      (continuous_cf_deform 2 0 _ g) (by simpa using h20_0)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs => ?_⟩
    obtain ⟨hs_iso, hs_le⟩ := h1 s fun j => (hs j).trans_le (min_le_left _ _)
    have hs_20 := h2 s fun j => (hs j).trans_le (min_le_right _ _)
    obtain ⟨m, hm, hre⟩ := normalForm_A hs_iso ⟨2, 0, rfl, hs_20⟩
    have hmn : m ≤ n := by
      have heq := finrank_jacobian_eq_of_rightEquiv hre
      rw [(isolated_and_finrank_normalForm (ADEType.A m hm)).2] at heq
      simp only [ADEType.milnor] at heq hmil
      omega
    exact ⟨(ADEType.A m hm).normalForm, mem_adeBankA hm hmn, hre⟩
  | D n hn =>
    refine ⟨adeBankA n ∪ adeBankD n, fun k g hg => ?_⟩
    obtain ⟨ε₁, hε₁, h1⟩ := eventually_isolated_and_finrank_le hiso g hg
    let F : (Fin k → ℂ) → ℂ := fun s =>
      let fs := (ADEType.D n hn).normalForm + ∑ j, s j • g j
      3 * cf 3 0 fs.1 * cf 1 2 fs.1 - cf 2 1 fs.1 ^ 2
    have hF_cont : Continuous F :=
      ((continuous_const.mul (continuous_cf_deform 3 0 _ g)).mul
        (continuous_cf_deform 1 2 _ g)).sub ((continuous_cf_deform 2 1 _ g).pow 2)
    have hF0 : F 0 ≠ 0 := by
      have h0 : ((ADEType.D n hn).normalForm + ∑ j : Fin k, (0 : ℂ) • g j).1 =
          (ADEType.D n hn).normalForm.1 := by simp
      change 3 * cf 3 0 ((ADEType.D n hn).normalForm + ∑ j, (0 : ℂ) • g j).1 *
        cf 1 2 ((ADEType.D n hn).normalForm + ∑ j, (0 : ℂ) • g j).1 -
        cf 2 1 ((ADEType.D n hn).normalForm + ∑ j, (0 : ℂ) • g j).1 ^ 2 ≠ 0
      rw [h0, normalForm_D_val]
      simp only [cf_add,
        show cf 3 0 (xP ^ 2 * yP) = 0 by simpa using cf_monomial 3 0 2 1,
        show cf 1 2 (xP ^ 2 * yP) = 0 by simpa using cf_monomial 1 2 2 1,
        show cf 2 1 (xP ^ 2 * yP) = 1 by simpa using cf_monomial 2 1 2 1,
        show cf 3 0 (yP ^ (n - 1)) = 0 by simpa using cf_monomial 3 0 0 (n - 1),
        show cf 1 2 (yP ^ (n - 1)) = 0 by simpa using cf_monomial 1 2 0 (n - 1),
        show cf 2 1 (yP ^ (n - 1)) = 0 by simpa using cf_monomial 2 1 0 (n - 1)]
      norm_num
    obtain ⟨ε₂, hε₂, h2⟩ := eventually_ne_zero_of_cont hF_cont hF0
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs => ?_⟩
    let fs := (ADEType.D n hn).normalForm + ∑ j, s j • g j
    obtain ⟨hs_iso, hs_le⟩ := h1 s fun j => (hs j).trans_le (min_le_left _ _)
    have hFs : F s ≠ 0 := h2 s fun j => (hs j).trans_le (min_le_right _ _)
    by_cases hq2 : ∃ a b, a + b = 2 ∧ cf a b fs.1 ≠ 0
    · obtain ⟨m, hm, hre⟩ := normalForm_A hs_iso hq2
      have hmn : m ≤ n := by
        have heq := finrank_jacobian_eq_of_rightEquiv hre
        rw [(isolated_and_finrank_normalForm (ADEType.A m hm)).2] at heq
        simp only [ADEType.milnor] at heq hmil; omega
      exact ⟨_, Finset.mem_union_left _ (mem_adeBankA hm hmn), hre⟩
    · push Not at hq2
      have hfs3 : fs ∈ henselMaximalIdeal ^ 3 :=
        (mem_henselMaximalIdeal_pow_iff 3 fs).mpr fun a b hab => by
          by_cases hlt : a + b < 2
          · exact (mem_henselMaximalIdeal_pow_iff 2 fs).mp hs_iso.1 a b hlt
          · exact hq2 a b (by omega)
      have hne3 : ∃ u v, u + v = 3 ∧ cf u v fs.1 ≠ 0 := by
        by_contra h0; push Not at h0
        apply hFs
        simp only [F, fs, h0 3 0 rfl, h0 1 2 rfl, h0 2 1 rfl]; norm_num
      have hnc : ¬IsCube3 fs.1 := by
        rintro ⟨α, β, e3, e2, e1, _⟩
        apply hFs
        change 3 * cf 3 0 fs.1 * cf 1 2 fs.1 - cf 2 1 fs.1 ^ 2 = 0
        rw [e3, e1, e2]; ring
      obtain ⟨m, hm, hre⟩ := normalForm_D hs_iso hfs3 hne3 hnc
      have hmn : m ≤ n := by
        have heq := finrank_jacobian_eq_of_rightEquiv hre
        rw [(isolated_and_finrank_normalForm (ADEType.D m hm)).2] at heq
        simp only [ADEType.milnor] at heq hmil; omega
      exact ⟨_, Finset.mem_union_right _ (mem_adeBankD hm hmn), hre⟩
  | E6 | E7 | E8 =>
    let bank : Finset Ah := adeBankA 8 ∪ adeBankD 8 ∪
      {ADEType.E6.normalForm, ADEType.E7.normalForm, ADEType.E8.normalForm}
    refine ⟨bank, fun k g hg => ?_⟩
    obtain ⟨ε, hε, h1⟩ := eventually_isolated_and_finrank_le hiso g hg
    refine ⟨ε, hε, fun s hs => ?_⟩
    obtain ⟨hs_iso, hs_le⟩ := h1 s hs
    have hle8 : Module.finrank ℂ (P2 ⧸ jacobianIdeal _) ≤ 8 := hs_le.trans (by rw [hmil]; simp [ADEType.milnor])
    rcases master_dichotomy hs_iso with ⟨u, hre⟩ | hf4 | ⟨w, hre, hww⟩
    · have hum : ADEType.milnor u ≤ 8 := by
        have heq := finrank_jacobian_eq_of_rightEquiv hre
        rw [(isolated_and_finrank_normalForm u).2] at heq; omega
      refine ⟨u.normalForm, ?_, hre⟩
      cases u with
      | A m hm =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_adeBankA hm hum))
      | D m hm =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_adeBankD hm hum))
      | E6 => exact Finset.mem_union_right _ (by simp)
      | E7 => exact Finset.mem_union_right _ (by simp)
      | E8 => exact Finset.mem_union_right _ (by simp)
    · have h9 := nine_le_finrank_of_mem_pow_four hs_iso hf4
      omega
    · have hw_iso := isIsolated_of_rightEquiv hre hs_iso
      have h9 := nine_le_finrank_of_isJ10Wall hw_iso hww
      rw [← finrank_jacobian_eq_of_rightEquiv hre] at h9
      omega

lemma isSimple_iff_ade (f : Ah) :
    IsSimpleSingularity f ↔ ∃ t : ADEType, RightEquiv f t.normalForm :=
  ⟨ade_of_isSimple, fun ⟨t, hre⟩ =>
    isSimple_of_rightEquiv (rightEquiv_symm hre) (isSimple_normalForm t)⟩

end MO277010

theorem OMA.solution : type_of% @OMA.S_mo_277010.main :=
  ⟨MO277010.isSimple_iff_ade, MO277010.ade_normalForm_injective⟩
