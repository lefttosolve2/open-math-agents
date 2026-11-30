import OMAStatements.S_mo_297390
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Rat.Defs

open OMA.S_mo_297390 Polynomial
open scoped Polynomial

namespace OMA.S_mo_297390.Proof

private noncomputable abbrev toRF : ℚ[X] →+* RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ)

private lemma toRF_inj : Function.Injective toRF :=
  IsFractionRing.injective ℚ[X] (RatFunc ℚ)

private lemma toRF_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : toRF p ≠ 0 :=
  fun h => hp (toRF_inj (by simpa using h))

/-- `X`-adic valuation of a nonzero rational function `f : RatFunc ℚ`. -/
private noncomputable def ratVal (f : RatFunc ℚ) : ℤ :=
  (f.num.natTrailingDegree : ℤ) - (f.denom.natTrailingDegree : ℤ)

private lemma ratVal_div {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratVal (toRF p / toRF q) = (p.natTrailingDegree : ℤ) - (q.natTrailingDegree : ℤ) := by
  set f : RatFunc ℚ := toRF p / toRF q
  have hf_ne : f ≠ 0 := div_ne_zero (toRF_ne_zero hp) (toRF_ne_zero hq)
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf_ne
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hEq : f.num * q = p * f.denom := by
    apply toRF_inj
    simp only [map_mul]
    have h1 : toRF f.num / toRF f.denom = toRF p / toRF q := RatFunc.num_div_denom f
    rw [div_eq_div_iff (toRF_ne_zero hden_ne) (toRF_ne_zero hq)] at h1
    exact h1
  have hdeg := congrArg Polynomial.natTrailingDegree hEq
  rw [natTrailingDegree_mul hnum_ne hq, natTrailingDegree_mul hp hden_ne] at hdeg
  unfold ratVal
  omega

private lemma ratVal_mul {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ratVal (f * g) = ratVal f + ratVal g := by
  have hprod : f * g = toRF (f.num * g.num) / toRF (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hprod, ratVal_div (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))
      (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))]
  rw [natTrailingDegree_mul (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg),
      natTrailingDegree_mul (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  unfold ratVal
  omega

private lemma ratVal_one : ratVal (1 : RatFunc ℚ) = 0 := by
  have h : (1 : RatFunc ℚ) = toRF 1 / toRF 1 := by simp
  rw [h, ratVal_div one_ne_zero one_ne_zero]
  simp

private lemma ratVal_X : ratVal (toRF Polynomial.X) = 1 := by
  have h : toRF Polynomial.X = toRF Polynomial.X / toRF 1 := by simp
  rw [h, ratVal_div X_ne_zero one_ne_zero, natTrailingDegree_X, natTrailingDegree_one]
  norm_num

private lemma ratVal_C {c : ℚ} (hc : c ≠ 0) : ratVal (toRF (Polynomial.C c)) = 0 := by
  have h : toRF (Polynomial.C c) = toRF (Polynomial.C c) / toRF 1 := by simp
  rw [h, ratVal_div (Polynomial.C_ne_zero.2 hc) one_ne_zero,
      natTrailingDegree_C, natTrailingDegree_one]
  norm_num

private lemma ratVal_neg {f : RatFunc ℚ} (hf : f ≠ 0) : ratVal (-f) = ratVal f := by
  have hneg : -f = toRF (Polynomial.C (-1)) * f := by simp
  rw [hneg, ratVal_mul (toRF_ne_zero (Polynomial.C_ne_zero.2 (by norm_num))) hf,
      ratVal_C (by norm_num), zero_add]

private lemma ratVal_inv {f : RatFunc ℚ} (hf : f ≠ 0) : ratVal f⁻¹ = -ratVal f := by
  have h := ratVal_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ratVal_one] at h
  omega

private lemma ratVal_div_rf {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ratVal (f / g) = ratVal f - ratVal g := by
  rw [div_eq_mul_inv, ratVal_mul hf (inv_ne_zero hg), ratVal_inv hg]
  omega

private lemma ratVal_zpow {f : RatFunc ℚ} (hf : f ≠ 0) (k : ℤ) :
    ratVal (f ^ k) = k * ratVal f := by
  induction k using Int.induction_on with
  | zero => simp [ratVal_one]
  | succ n ih =>
    rw [zpow_add_one₀ hf, ratVal_mul (zpow_ne_zero _ hf) hf, ih]
    ring
  | pred n ih =>
    rw [zpow_sub_one₀ hf, ratVal_mul (zpow_ne_zero _ hf) (inv_ne_zero hf), ih, ratVal_inv hf]
    ring

private lemma min_natTrailingDegree_le_add {p q : ℚ[X]} (hpq : p + q ≠ 0) :
    min p.natTrailingDegree q.natTrailingDegree ≤ (p + q).natTrailingDegree := by
  refine Polynomial.le_natTrailingDegree hpq fun m hm => ?_
  rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_left _ _)),
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_right _ _)),
      add_zero]

private lemma ratVal_add {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ratVal f) (ratVal g) ≤ ratVal (f + g) := by
  have hdf : toRF f.denom ≠ 0 := toRF_ne_zero (RatFunc.denom_ne_zero f)
  have hdg : toRF g.denom ≠ 0 := toRF_ne_zero (RatFunc.denom_ne_zero g)
  have hsum : f + g = toRF (f.num * g.denom + g.num * f.denom) / toRF (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hdf hdg, map_add, map_mul, map_mul, map_mul]
    ring_nf
  have hnum_ne : f.num * g.denom + g.num * f.denom ≠ 0 := by
    intro h0
    apply hfg
    rw [hsum, h0, map_zero, zero_div]
  rw [hsum, ratVal_div hnum_ne (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))]
  have hle := min_natTrailingDegree_le_add hnum_ne
  rw [natTrailingDegree_mul (RatFunc.num_ne_zero hf) (RatFunc.denom_ne_zero g),
      natTrailingDegree_mul (RatFunc.num_ne_zero hg) (RatFunc.denom_ne_zero f)] at hle
  rw [natTrailingDegree_mul (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  unfold ratVal
  omega

private lemma denom_coeff_zero_ne_zero_iff (f : RatFunc ℚ) :
    f.denom.coeff 0 ≠ 0 ↔ f = 0 ∨ ∃ _ : f ≠ 0, 0 ≤ ratVal f := by
  constructor
  · intro h0
    by_cases hf : f = 0
    · exact Or.inl hf
    · refine Or.inr ⟨hf, ?_⟩
      have hd0 : f.denom.natTrailingDegree = 0 := by
        by_contra hne
        exact h0 (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero hne))
      unfold ratVal
      omega
  · rintro (rfl | ⟨_, hnonneg⟩)
    · simp [RatFunc.denom_zero]
    · intro h0
      have hX_den : Polynomial.X ∣ f.denom := Polynomial.X_dvd_iff.2 h0
      have hden_pos : 0 < f.denom.natTrailingDegree := by
        rcases hX_den with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun hq0 => RatFunc.denom_ne_zero f (by simp [hq, hq0])
        rw [hq, natTrailingDegree_mul X_ne_zero hq_ne, natTrailingDegree_X]
        omega
      have hnum_pos : 0 < f.num.natTrailingDegree := by
        unfold ratVal at hnonneg
        omega
      have hX_num : Polynomial.X ∣ f.num :=
        Polynomial.X_dvd_iff.2 (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hnum_pos)
      have hcop := RatFunc.isCoprime_num_denom f
      have hunit : IsUnit (Polynomial.X : ℚ[X]) := hcop.isUnit_of_dvd' hX_num hX_den
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      simp at hdeg0

private noncomputable def ratValRing : Subring (RatFunc ℚ) where
  carrier := {f : RatFunc ℚ | f = 0 ∨ ∃ hf : f ≠ 0, 0 ≤ ratVal f}
  mul_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases hb0 : b = 0
      · simp [hb0]
      · refine Or.inr ⟨mul_ne_zero ha0 hb0, ?_⟩
        rw [ratVal_mul ha0 hb0]
        rcases ha with rfl | ⟨_, ha'⟩
        · exact absurd rfl ha0
        rcases hb with rfl | ⟨_, hb'⟩
        · exact absurd rfl hb0
        omega
  one_mem' := Or.inr ⟨one_ne_zero, by simp [ratVal_one]⟩
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · simpa [ha0] using hb
    · by_cases hb0 : b = 0
      · simpa [hb0] using ha
      · by_cases hab0 : a + b = 0
        · exact Or.inl hab0
        · refine Or.inr ⟨hab0, ?_⟩
          have hle := ratVal_add ha0 hb0 hab0
          rcases ha with rfl | ⟨_, ha'⟩
          · exact absurd rfl ha0
          rcases hb with rfl | ⟨_, hb'⟩
          · exact absurd rfl hb0
          omega
  zero_mem' := Or.inl rfl
  neg_mem' {a} ha := by
    rcases ha with rfl | ⟨ha0, ha'⟩
    · simp
    · exact Or.inr ⟨neg_ne_zero.2 ha0, by rw [ratVal_neg ha0]; exact ha'⟩

private lemma ratRes_div {p q : ℚ[X]} (hq0 : q.coeff 0 ≠ 0) :
    let f : RatFunc ℚ := toRF p / toRF q
    f.num.coeff 0 / f.denom.coeff 0 = p.coeff 0 / q.coeff 0 := by
  intro f
  have hq : q ≠ 0 := fun h => hq0 (by simp [h])
  have hEq : f.num * q = p * f.denom := by
    apply toRF_inj
    simp only [map_mul]
    have h1 : toRF f.num / toRF f.denom = toRF p / toRF q := RatFunc.num_div_denom f
    rw [div_eq_div_iff (toRF_ne_zero (RatFunc.denom_ne_zero f)) (toRF_ne_zero hq)] at h1
    exact h1
  have hf_mem : f ∈ ratValRing := by
    by_cases hp : p = 0
    · simp [f, hp, ratValRing]
    · refine Or.inr ⟨div_ne_zero (toRF_ne_zero hp) (toRF_ne_zero hq), ?_⟩
      rw [ratVal_div hp hq]
      have hqdeg : q.natTrailingDegree = 0 := by
        by_contra hne
        exact hq0 (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero hne))
      omega
  have hd0 : f.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff f).2 hf_mem
  have hev := congrArg (fun r : ℚ[X] => r.coeff 0) hEq
  simp only [Polynomial.mul_coeff_zero] at hev
  rw [div_eq_div_iff hd0 hq0]
  exact hev

private noncomputable def ratRes : ratValRing →+* ℚ where
  toFun f := f.1.num.coeff 0 / f.1.denom.coeff 0
  map_one' := by simp [RatFunc.num_one, RatFunc.denom_one]
  map_mul' a b := by
    have ha0 : a.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff a.1).2 a.2
    have hb0 : b.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff b.1).2 b.2
    have hprod : (a * b).1 = toRF (a.1.num * b.1.num) / toRF (a.1.denom * b.1.denom) := by
      change a.1 * b.1 = _
      conv_lhs => rw [← RatFunc.num_div_denom a.1, ← RatFunc.num_div_denom b.1]
      rw [div_mul_div_comm, map_mul, map_mul]
    have hden0 : (a.1.denom * b.1.denom).coeff 0 ≠ 0 := by
      rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero ha0 hb0
    have hres := ratRes_div (p := a.1.num * b.1.num) (q := a.1.denom * b.1.denom) hden0
    rw [← hprod] at hres
    rw [hres, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, div_mul_div_comm]
  map_zero' := by simp [RatFunc.num_zero, RatFunc.denom_zero]
  map_add' a b := by
    have ha0 : a.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff a.1).2 a.2
    have hb0 : b.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff b.1).2 b.2
    have hda : toRF a.1.denom ≠ 0 := toRF_ne_zero (RatFunc.denom_ne_zero a.1)
    have hdb : toRF b.1.denom ≠ 0 := toRF_ne_zero (RatFunc.denom_ne_zero b.1)
    have hsum : (a + b).1 =
        toRF (a.1.num * b.1.denom + b.1.num * a.1.denom) / toRF (a.1.denom * b.1.denom) := by
      change a.1 + b.1 = _
      conv_lhs => rw [← RatFunc.num_div_denom a.1, ← RatFunc.num_div_denom b.1]
      rw [div_add_div _ _ hda hdb, map_add, map_mul, map_mul, map_mul]
      ring_nf
    have hden0 : (a.1.denom * b.1.denom).coeff 0 ≠ 0 := by
      rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero ha0 hb0
    have hres := ratRes_div (p := a.1.num * b.1.denom + b.1.num * a.1.denom)
      (q := a.1.denom * b.1.denom) hden0
    rw [← hsum] at hres
    rw [hres, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
        Polynomial.mul_coeff_zero, div_add_div _ _ ha0 hb0]
    ring

private lemma ratRes_C (c : ℚ) (hmem : toRF (Polynomial.C c) ∈ ratValRing) :
    ratRes ⟨toRF (Polynomial.C c), hmem⟩ = c := by
  have h : toRF (Polynomial.C c) = toRF (Polynomial.C c) / toRF 1 := by simp
  have hres := ratRes_div (p := Polynomial.C c) (q := 1) (by simp)
  rw [← h] at hres
  change (toRF (Polynomial.C c)).num.coeff 0 / (toRF (Polynomial.C c)).denom.coeff 0 = c
  rw [hres]
  simp

private noncomputable def ratDV : DVData (RatFunc ℚ) ℚ where
  v u := ratVal (u : RatFunc ℚ)
  v_one := ratVal_one
  v_mul u v := ratVal_mul u.ne_zero v.ne_zero
  v_surj k := by
    let xU : (RatFunc ℚ)ˣ := Units.mk0 (toRF Polynomial.X) (toRF_ne_zero X_ne_zero)
    refine ⟨xU ^ k, ?_⟩
    show ratVal ((xU ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) = k
    rw [Units.val_zpow_eq_zpow_val, ratVal_zpow xU.ne_zero k,
        show ratVal (xU : RatFunc ℚ) = 1 from ratVal_X, mul_one]
  v_add a b h := ratVal_add a.ne_zero b.ne_zero h
  valRing := ratValRing
  mem_valRing _ := Iff.rfl
  res := ratRes
  res_surj c := by
    have hmem : toRF (Polynomial.C c) ∈ ratValRing := by
      by_cases hc : c = 0
      · simp [hc, ratValRing]
      · exact Or.inr ⟨toRF_ne_zero (Polynomial.C_ne_zero.2 hc), by rw [ratVal_C hc]⟩
    exact ⟨⟨toRF (Polynomial.C c), hmem⟩, ratRes_C c hmem⟩
  res_eq_zero f := by
    have hd0 : f.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff f.1).2 f.2
    have hdd : f.1.denom.natTrailingDegree = 0 := by
      by_contra hne
      exact hd0 (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero hne))
    change f.1.num.coeff 0 / f.1.denom.coeff 0 = 0 ↔ _
    rw [div_eq_zero_iff]
    constructor
    · intro h
      have hn0 : f.1.num.coeff 0 = 0 := h.resolve_right hd0
      by_cases hf : f.1 = 0
      · exact Or.inl hf
      · refine Or.inr ⟨hf, ?_⟩
        change 0 < (f.1.num.natTrailingDegree : ℤ) - (f.1.denom.natTrailingDegree : ℤ)
        have hpos : 0 < f.1.num.natTrailingDegree := by
          by_contra hle
          have h0 : f.1.num.natTrailingDegree = 0 := Nat.eq_zero_of_not_pos hle
          have htc : f.1.num.trailingCoeff ≠ 0 :=
            Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (RatFunc.num_ne_zero hf)
          rw [Polynomial.trailingCoeff, h0] at htc
          exact htc hn0
        omega
    · rintro (h0 | ⟨hf, hpos⟩)
      · left; simp [h0, RatFunc.num_zero]
      · left
        change 0 < (f.1.num.natTrailingDegree : ℤ) - (f.1.denom.natTrailingDegree : ℤ) at hpos
        have hnp : 0 < f.1.num.natTrailingDegree := by omega
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hnp

/-- The ramified embedding `φ : ℚ(X) ↪ ℚ(X)` sending `X ↦ X^2` (ramification index 2). -/
private noncomputable def sqPoly : ℚ[X] →+* ℚ[X] :=
  (Polynomial.aeval (Polynomial.X ^ 2 : ℚ[X])).toRingHom

private lemma sqPoly_eq (p : ℚ[X]) : sqPoly p = p.comp (Polynomial.X ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
  | monomial n a => simp [sqPoly, Polynomial.aeval_monomial, Polynomial.monomial_comp]

private lemma sqPoly_coeff_zero (p : ℚ[X]) : (sqPoly p).coeff 0 = p.coeff 0 := by
  rw [sqPoly_eq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
  simp

private lemma sqPoly_inj : Function.Injective sqPoly := by
  intro p q h
  rw [sqPoly_eq, sqPoly_eq] at h
  have hsub : (p - q).comp (Polynomial.X ^ 2) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  by_contra hne
  have hpq : p - q ≠ 0 := sub_ne_zero.2 hne
  rcases Polynomial.comp_eq_zero_iff.1 hsub with h0 | ⟨_, hconst⟩
  · exact hpq h0
  · have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := by simp
    have hdeg0 : (Polynomial.X ^ 2 : ℚ[X]).natDegree = 0 := by
      rw [hconst, Polynomial.natDegree_C]
    omega

private lemma sqPoly_natTrailingDegree {p : ℚ[X]} (hp : p ≠ 0) :
    (sqPoly p).natTrailingDegree = 2 * p.natTrailingDegree := by
  set k := p.natTrailingDegree
  have hdvd : Polynomial.X ^ k ∣ p := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h => hp (by simp [hq, h])
  have hq0 : q.coeff 0 ≠ 0 := by
    have htc : p.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
    have hc := Polynomial.coeff_X_pow_mul q k 0
    rw [zero_add, ← hq] at hc
    rwa [hc] at htc
  have hsqq_ne : sqPoly q ≠ 0 := fun h => hq_ne (sqPoly_inj (by simpa using h))
  have hsqq0 : (sqPoly q).coeff 0 ≠ 0 := by rw [sqPoly_coeff_zero]; exact hq0
  have hsqq_deg : (sqPoly q).natTrailingDegree = 0 := by
    by_contra hne
    exact hsqq0 (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero hne))
  have hsqp : sqPoly p = sqPoly q * Polynomial.X ^ (2 * k) := by
    rw [hq, map_mul, map_pow, show sqPoly Polynomial.X = Polynomial.X ^ 2 from by simp [sqPoly],
        ← pow_mul, mul_comm]
  rw [hsqp, Polynomial.natTrailingDegree_mul_X_pow hsqq_ne, hsqq_deg, zero_add]

private noncomputable def sqRF : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift (g := toRF.comp sqPoly)
    (show Function.Injective (toRF.comp sqPoly) from toRF_inj.comp sqPoly_inj)

private lemma sqRF_toRF (p : ℚ[X]) : sqRF (toRF p) = toRF (sqPoly p) :=
  IsFractionRing.lift_algebraMap
    (show Function.Injective (toRF.comp sqPoly) from toRF_inj.comp sqPoly_inj) p

private lemma sqRF_apply (f : RatFunc ℚ) :
    sqRF f = toRF (sqPoly f.num) / toRF (sqPoly f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, sqRF_toRF, sqRF_toRF]

private noncomputable def sqDVHom : DVHom ratDV ratDV where
  toRingHom := sqRF
  maps_valRing f hf := by
    by_cases hf0 : f = 0
    · simp [hf0, ratDV, ratValRing]
    · have hd0 : f.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff f).2 hf
      have hsqd0 : (sqPoly f.denom).coeff 0 ≠ 0 := by rw [sqPoly_coeff_zero]; exact hd0
      have hsqd_ne : sqPoly f.denom ≠ 0 := fun h => hsqd0 (by simp [h])
      have hsqn_ne : sqPoly f.num ≠ 0 := fun h =>
        RatFunc.num_ne_zero hf0 (sqPoly_inj (by simpa using h))
      have hval : ratVal (sqRF f) = 2 * ratVal f := by
        rw [sqRF_apply, ratVal_div hsqn_ne hsqd_ne,
            sqPoly_natTrailingDegree (RatFunc.num_ne_zero hf0),
            sqPoly_natTrailingDegree (RatFunc.denom_ne_zero f)]
        unfold ratVal
        omega
      refine Or.inr ⟨by
        rw [sqRF_apply]
        exact div_ne_zero (toRF_ne_zero hsqn_ne) (toRF_ne_zero hsqd_ne), ?_⟩
      rcases hf with rfl | ⟨_, hf'⟩
      · exact absurd rfl hf0
      omega
  resRingHom := RingHom.id ℚ
  res_comm f := by
    have hd0 : f.1.denom.coeff 0 ≠ 0 := (denom_coeff_zero_ne_zero_iff f.1).2 f.2
    have hsqd0 : (sqPoly f.1.denom).coeff 0 ≠ 0 := by rw [sqPoly_coeff_zero]; exact hd0
    have hres := ratRes_div (p := sqPoly f.1.num) (q := sqPoly f.1.denom) hsqd0
    rw [← sqRF_apply] at hres
    change f.1.num.coeff 0 / f.1.denom.coeff 0 = (sqRF f.1).num.coeff 0 / (sqRF f.1).denom.coeff 0
    rw [hres, sqPoly_coeff_zero, sqPoly_coeff_zero]

/-- Functorial induced map `K_n(F₁) →+ K_n(F₂)` for any field homomorphism `φ : F₁ →+* F₂`. -/
private noncomputable def mkMilnorMap (n : ℕ) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) : MilnorK n F₁ →+ MilnorK n F₂ :=
  QuotientAddGroup.lift (MilnorRel n F₁)
    (FreeAbelianGroup.lift fun x : Fin n → F₁ˣ =>
      milnorSymbol (fun i => Units.map φ.toMonoidHom (x i)))
    (by
      change MilnorRel n F₁ ≤ (FreeAbelianGroup.lift _).ker
      rw [MilnorRel, AddSubgroup.closure_le]
      rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, hsum, rfl⟩)
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
        have hupd : ∀ c : F₁ˣ,
            (fun k => Units.map φ.toMonoidHom (Function.update x i c k)) =
              Function.update (fun k => Units.map φ.toMonoidHom (x k)) i
                (Units.map φ.toMonoidHom c) := by
          intro c; funext k; by_cases hk : k = i <;> simp [hk]
        rw [hupd (a * b), hupd a, hupd b, map_mul]
        change QuotientAddGroup.mk (FreeAbelianGroup.of _ - FreeAbelianGroup.of _ -
            FreeAbelianGroup.of _) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.subset_closure (Or.inl ⟨_, i, _, _, rfl⟩)
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of]
        change QuotientAddGroup.mk (FreeAbelianGroup.of _) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine AddSubgroup.subset_closure (Or.inr ⟨_, i, j, hij, ?_, rfl⟩)
        change φ (x i : F₁) + φ (x j : F₁) = 1
        rw [← map_add, hsum, map_one])

private lemma mkMilnorMap_symbol (n : ℕ) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) (x : Fin n → F₁ˣ) :
    mkMilnorMap n φ (milnorSymbol x) = milnorSymbol (fun i => Units.map φ.toMonoidHom (x i)) := by
  simp [mkMilnorMap, milnorSymbol, FreeAbelianGroup.lift_apply_of]

private lemma isMilnorMap_mkMilnorMap (n : ℕ) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) : IsMilnorMap φ (mkMilnorMap n φ) := mkMilnorMap_symbol n φ

/-- Raw tame symbol: `tameRaw a b = res((-1)^(v a * v b) * b^(v a) * a^(-v b))`. -/
private noncomputable def tameRaw (a b : (RatFunc ℚ)ˣ) : ℚˣ :=
  let m : ℤ := ratVal (a : RatFunc ℚ)
  let n : ℤ := ratVal (b : RatFunc ℚ)
  let w : RatFunc ℚ := (-1 : RatFunc ℚ) ^ (m * n) * (b : RatFunc ℚ) ^ m * (a : RatFunc ℚ) ^ (-n)
  have hw_ne : w ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (zpow_ne_zero _ b.ne_zero)) (zpow_ne_zero _ a.ne_zero)
    exact zpow_ne_zero _ (by norm_num)
  have hw_val : ratVal w = 0 := by
    have hm1 : ratVal (-1 : RatFunc ℚ) = 0 := by
      rw [ratVal_neg one_ne_zero, ratVal_one]
    rw [ratVal_mul (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ b.ne_zero))
        (zpow_ne_zero _ a.ne_zero),
        ratVal_mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ b.ne_zero),
        ratVal_zpow (by norm_num) (m * n), hm1, mul_zero, zero_add,
        ratVal_zpow b.ne_zero m, ratVal_zpow a.ne_zero (-n)]
    change m * n + -n * m = 0
    ring
  have hw_mem : w ∈ ratValRing := Or.inr ⟨hw_ne, by omega⟩
  have hres_ne : ratRes ⟨w, hw_mem⟩ ≠ 0 := by
    intro h0
    rcases (ratDV.res_eq_zero ⟨w, hw_mem⟩).1 h0 with h | ⟨_, hpos⟩
    · exact hw_ne h
    · change 0 < ratVal w at hpos
      omega
  Units.mk0 (ratRes ⟨w, hw_mem⟩) hres_ne

private lemma tameRaw_val (a b : (RatFunc ℚ)ˣ) :
    (tameRaw a b : ℚ) =
      ratRes ⟨(-1 : RatFunc ℚ) ^ (ratVal a * ratVal b) *
        (b : RatFunc ℚ) ^ ratVal a * (a : RatFunc ℚ) ^ (-ratVal b), by
        refine Or.inr ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
          (zpow_ne_zero _ b.ne_zero)) (zpow_ne_zero _ a.ne_zero), ?_⟩
        rw [ratVal_mul (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ b.ne_zero))
            (zpow_ne_zero _ a.ne_zero),
            ratVal_mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ b.ne_zero),
            ratVal_zpow (by norm_num), ratVal_neg one_ne_zero, ratVal_one, mul_zero, zero_add,
            ratVal_zpow b.ne_zero, ratVal_zpow a.ne_zero]
        have : ratVal a * ratVal b + -ratVal b * ratVal a = 0 := by ring
        omega⟩ := rfl

private lemma tameRaw_eq_res {a b : (RatFunc ℚ)ˣ} {w : RatFunc ℚ} (hw_mem : w ∈ ratValRing)
    (heq : (-1 : RatFunc ℚ) ^ (ratVal a * ratVal b) *
      (b : RatFunc ℚ) ^ ratVal a * (a : RatFunc ℚ) ^ (-ratVal b) = w) :
    (tameRaw a b : ℚ) = ratRes ⟨w, hw_mem⟩ := by
  rw [tameRaw_val]
  exact congrArg ratRes (Subtype.ext heq)

private lemma tameRaw_mul_left (a₁ a₂ b : (RatFunc ℚ)ˣ) :
    tameRaw (a₁ * a₂) b = tameRaw a₁ b * tameRaw a₂ b := by
  apply Units.ext
  rw [Units.val_mul, tameRaw_val, tameRaw_val, tameRaw_val, ← map_mul]
  congr 1
  apply Subtype.ext
  change (-1 : RatFunc ℚ) ^ (ratVal (a₁ * a₂ : RatFunc ℚ) * ratVal b) *
      (b : RatFunc ℚ) ^ ratVal (a₁ * a₂ : RatFunc ℚ) *
      ((a₁ : RatFunc ℚ) * (a₂ : RatFunc ℚ)) ^ (-ratVal b) =
    ((-1 : RatFunc ℚ) ^ (ratVal a₁ * ratVal b) * (b : RatFunc ℚ) ^ ratVal a₁ *
      (a₁ : RatFunc ℚ) ^ (-ratVal b)) *
    ((-1 : RatFunc ℚ) ^ (ratVal a₂ * ratVal b) * (b : RatFunc ℚ) ^ ratVal a₂ *
      (a₂ : RatFunc ℚ) ^ (-ratVal b))
  rw [ratVal_mul a₁.ne_zero a₂.ne_zero, add_mul, zpow_add₀ (by norm_num),
      zpow_add₀ b.ne_zero, mul_zpow]
  ring

private lemma tameRaw_mul_right (a b₁ b₂ : (RatFunc ℚ)ˣ) :
    tameRaw a (b₁ * b₂) = tameRaw a b₁ * tameRaw a b₂ := by
  apply Units.ext
  rw [Units.val_mul, tameRaw_val, tameRaw_val, tameRaw_val, ← map_mul]
  congr 1
  apply Subtype.ext
  change (-1 : RatFunc ℚ) ^ (ratVal a * ratVal (b₁ * b₂ : RatFunc ℚ)) *
      ((b₁ : RatFunc ℚ) * (b₂ : RatFunc ℚ)) ^ ratVal a *
      (a : RatFunc ℚ) ^ (-ratVal (b₁ * b₂ : RatFunc ℚ)) =
    ((-1 : RatFunc ℚ) ^ (ratVal a * ratVal b₁) * (b₁ : RatFunc ℚ) ^ ratVal a *
      (a : RatFunc ℚ) ^ (-ratVal b₁)) *
    ((-1 : RatFunc ℚ) ^ (ratVal a * ratVal b₂) * (b₂ : RatFunc ℚ) ^ ratVal a *
      (a : RatFunc ℚ) ^ (-ratVal b₂))
  rw [ratVal_mul b₁.ne_zero b₂.ne_zero, mul_add, neg_add, zpow_add₀ (by norm_num),
      mul_zpow, zpow_add₀ a.ne_zero]
  ring

private lemma ratRes_eq_one_of_sub_val_pos {u : RatFunc ℚ} (hu_mem : u ∈ ratValRing)
    (hsub : u - 1 = 0 ∨ ∃ _ : u - 1 ≠ 0, 0 < ratVal (u - 1)) :
    ratRes ⟨u, hu_mem⟩ = 1 := by
  have h1mem : (1 : RatFunc ℚ) ∈ ratValRing := ratValRing.one_mem
  have hsmem : u - 1 ∈ ratValRing := ratValRing.sub_mem hu_mem h1mem
  have hzero : ratRes ⟨u - 1, hsmem⟩ = 0 := (ratDV.res_eq_zero ⟨u - 1, hsmem⟩).2 hsub
  have hsub_eq : (⟨u - 1, hsmem⟩ : ratValRing) = ⟨u, hu_mem⟩ - 1 := rfl
  rw [hsub_eq, map_sub, map_one, sub_eq_zero] at hzero
  exact hzero

private lemma ratRes_zpow {u : RatFunc ℚ} (hu : u ≠ 0) (hval : ratVal u = 0) (k : ℤ)
    (hmem : u ^ k ∈ ratValRing) (hu_mem : u ∈ ratValRing) :
    ratRes ⟨u ^ k, hmem⟩ = (ratRes ⟨u, hu_mem⟩) ^ k := by
  have hne : ratRes ⟨u, hu_mem⟩ ≠ 0 := by
    intro h0
    rcases (ratDV.res_eq_zero ⟨u, hu_mem⟩).1 h0 with h | ⟨_, hpos⟩
    · exact hu h
    · change 0 < ratVal u at hpos; omega
  induction k using Int.induction_on with
  | zero =>
    have h1 : (⟨u ^ (0 : ℤ), hmem⟩ : ratValRing) = 1 := by ext; simp
    rw [h1, map_one, zpow_zero]
  | succ n ih =>
    have hmem_n : u ^ (n : ℤ) ∈ ratValRing :=
      Or.inr ⟨zpow_ne_zero _ hu, by rw [ratVal_zpow hu, hval, mul_zero]⟩
    have hmul : (⟨u ^ ((n : ℤ) + 1), hmem⟩ : ratValRing) = ⟨u ^ (n : ℤ), hmem_n⟩ * ⟨u, hu_mem⟩ := by
      ext; exact zpow_add_one₀ hu n
    rw [hmul, map_mul, ih hmem_n, zpow_add_one₀ hne]
  | pred n ih =>
    have hmem_n : u ^ (-(n : ℤ)) ∈ ratValRing :=
      Or.inr ⟨zpow_ne_zero _ hu, by rw [ratVal_zpow hu, hval, mul_zero]⟩
    have hinv_mem : u⁻¹ ∈ ratValRing :=
      Or.inr ⟨inv_ne_zero hu, by rw [ratVal_inv hu, hval]; omega⟩
    have hres_inv : ratRes ⟨u⁻¹, hinv_mem⟩ = (ratRes ⟨u, hu_mem⟩)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      have h1 : (⟨u⁻¹, hinv_mem⟩ : ratValRing) * ⟨u, hu_mem⟩ = 1 := by
        ext; exact inv_mul_cancel₀ hu
      rw [h1, map_one]
    have hmul : (⟨u ^ (-(n : ℤ) - 1), hmem⟩ : ratValRing) =
        ⟨u ^ (-(n : ℤ)), hmem_n⟩ * ⟨u⁻¹, hinv_mem⟩ := by
      ext; exact zpow_sub_one₀ hu (-n)
    rw [hmul, map_mul, ih hmem_n, hres_inv, zpow_sub_one₀ hne]

private lemma neg_one_zpow_sq (m : ℤ) : (-1 : RatFunc ℚ) ^ (m * m) = (-1 : RatFunc ℚ) ^ m := by
  have heven : Even (m * m - m) := by
    have h : m * m - m = m * (m - 1) := by ring
    rw [h]
    exact Int.even_mul_pred_self m
  rcases heven with ⟨k, hk⟩
  have hsq : m * m = m + (k + k) := by omega
  rw [hsq, zpow_add₀ (by norm_num), show k + k = 2 * k by ring, zpow_mul]
  norm_num

private lemma tameRaw_steinberg (a b : (RatFunc ℚ)ˣ) (h : (a : RatFunc ℚ) + (b : RatFunc ℚ) = 1) :
    tameRaw a b = 1 := by
  apply Units.ext
  rw [Units.val_one]
  set m := ratVal (a : RatFunc ℚ)
  set n := ratVal (b : RatFunc ℚ)
  rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
  · have hb_eq : (b : RatFunc ℚ) = 1 - (a : RatFunc ℚ) := eq_sub_of_add_eq' h
    have hn_le : m ≤ n := by
      have hadd := ratVal_add (neg_ne_zero.2 a.ne_zero) one_ne_zero (by
        rw [neg_add_eq_sub, ← hb_eq]; exact b.ne_zero)
      rw [neg_add_eq_sub, ← hb_eq, ratVal_neg a.ne_zero, ratVal_one] at hadd
      omega
    have hm_le : n ≤ m := by
      have ha_eq : (a : RatFunc ℚ) = 1 - (b : RatFunc ℚ) := eq_sub_of_add_eq h
      have hadd := ratVal_add (neg_ne_zero.2 b.ne_zero) one_ne_zero (by
        rw [neg_add_eq_sub, ← ha_eq]; exact a.ne_zero)
      rw [neg_add_eq_sub, ← ha_eq, ratVal_neg b.ne_zero, ratVal_one] at hadd
      omega
    have hmn : n = m := by omega
    set u : RatFunc ℚ := -(b : RatFunc ℚ) / (a : RatFunc ℚ)
    have hu_ne : u ≠ 0 := div_ne_zero (neg_ne_zero.2 b.ne_zero) a.ne_zero
    have hu_val : ratVal u = 0 := by
      rw [ratVal_div_rf (neg_ne_zero.2 b.ne_zero) a.ne_zero, ratVal_neg b.ne_zero]
      omega
    have hu_mem : u ∈ ratValRing := Or.inr ⟨hu_ne, by omega⟩
    have hu_sub : u - 1 = -(a : RatFunc ℚ)⁻¹ := by
      have ha0 : (a : RatFunc ℚ) ≠ 0 := a.ne_zero
      simp only [u, hb_eq]
      field_simp [ha0]
      ring
    have hu_res : ratRes ⟨u, hu_mem⟩ = 1 := by
      apply ratRes_eq_one_of_sub_val_pos hu_mem
      refine Or.inr ⟨by rw [hu_sub]; exact neg_ne_zero.2 (inv_ne_zero a.ne_zero), ?_⟩
      rw [hu_sub, ratVal_neg (inv_ne_zero a.ne_zero), ratVal_inv a.ne_zero]
      omega
    have hw_eq : (-1 : RatFunc ℚ) ^ (m * n) * (b : RatFunc ℚ) ^ m * (a : RatFunc ℚ) ^ (-n) = u ^ m := by
      rw [hmn, neg_one_zpow_sq, zpow_neg, ← div_eq_mul_inv, mul_div_assoc]
      rw [div_zpow, ← mul_div_assoc, ← mul_zpow]
      simp
    have hpow_mem : u ^ m ∈ ratValRing :=
      Or.inr ⟨zpow_ne_zero _ hu_ne, by rw [ratVal_zpow hu_ne, hu_val, mul_zero]⟩
    rw [tameRaw_eq_res hpow_mem hw_eq, ratRes_zpow hu_ne hu_val m hpow_mem hu_mem, hu_res, one_zpow]
  · have hb_eq : (b : RatFunc ℚ) = 1 - (a : RatFunc ℚ) := eq_sub_of_add_eq' h
    have hn_nonneg : 0 ≤ n := by
      have hadd := ratVal_add (neg_ne_zero.2 a.ne_zero) one_ne_zero (by
        rw [neg_add_eq_sub, ← hb_eq]; exact b.ne_zero)
      rw [neg_add_eq_sub, ← hb_eq, ratVal_neg a.ne_zero, ratVal_one] at hadd
      omega
    rcases eq_or_lt_of_le hn_nonneg with hn_zero | hn_pos
    · have hw1 : (-1 : RatFunc ℚ) ^ (ratVal a * ratVal b) *
          (b : RatFunc ℚ) ^ ratVal a * (a : RatFunc ℚ) ^ (-ratVal b) = 1 := by
        change (-1 : RatFunc ℚ) ^ (m * n) * (b : RatFunc ℚ) ^ m * (a : RatFunc ℚ) ^ (-n) = 1
        simp [hm_zero, ← hn_zero]
      rw [tameRaw_eq_res ratValRing.one_mem hw1]
      exact ratRes.map_one
    · have ha_mem : (a : RatFunc ℚ) ∈ ratValRing := Or.inr ⟨a.ne_zero, by omega⟩
      have ha_sub : (a : RatFunc ℚ) - 1 = -(b : RatFunc ℚ) := by rw [hb_eq]; ring
      have ha_res : ratRes ⟨a, ha_mem⟩ = 1 := by
        apply ratRes_eq_one_of_sub_val_pos ha_mem
        refine Or.inr ⟨by rw [ha_sub]; exact neg_ne_zero.2 b.ne_zero, ?_⟩
        rw [ha_sub, ratVal_neg b.ne_zero]
        exact hn_pos
      have hpow_mem : (a : RatFunc ℚ) ^ (-n) ∈ ratValRing :=
        Or.inr ⟨zpow_ne_zero _ a.ne_zero, by
          rw [ratVal_zpow a.ne_zero]; change 0 ≤ -n * m; rw [hm_zero, mul_zero]⟩
      have hwa : (-1 : RatFunc ℚ) ^ (ratVal a * ratVal b) *
          (b : RatFunc ℚ) ^ ratVal a * (a : RatFunc ℚ) ^ (-ratVal b) = (a : RatFunc ℚ) ^ (-n) := by
        change (-1 : RatFunc ℚ) ^ (m * n) * (b : RatFunc ℚ) ^ m * (a : RatFunc ℚ) ^ (-n) = _
        simp [hm_zero]
      rw [tameRaw_eq_res hpow_mem hwa,
          ratRes_zpow a.ne_zero hm_zero (-n) hpow_mem ha_mem, ha_res, one_zpow]
  · have hb_eq : (b : RatFunc ℚ) = 1 - (a : RatFunc ℚ) := eq_sub_of_add_eq' h
    have hn_nonneg : 0 ≤ n := by
      have hadd := ratVal_add (neg_ne_zero.2 a.ne_zero) one_ne_zero (by
        rw [neg_add_eq_sub, ← hb_eq]; exact b.ne_zero)
      rw [neg_add_eq_sub, ← hb_eq, ratVal_neg a.ne_zero, ratVal_one] at hadd
      omega
    have hn_le : n ≤ 0 := by
      have hadd := ratVal_add a.ne_zero b.ne_zero (by rw [h]; exact one_ne_zero)
      rw [h, ratVal_one] at hadd
      omega
    have hn_zero : n = 0 := by omega
    have hb_mem : (b : RatFunc ℚ) ∈ ratValRing := Or.inr ⟨b.ne_zero, by omega⟩
    have hb_sub : (b : RatFunc ℚ) - 1 = -(a : RatFunc ℚ) := by rw [hb_eq]; ring
    have hb_res : ratRes ⟨b, hb_mem⟩ = 1 := by
      apply ratRes_eq_one_of_sub_val_pos hb_mem
      refine Or.inr ⟨by rw [hb_sub]; exact neg_ne_zero.2 a.ne_zero, ?_⟩
      rw [hb_sub, ratVal_neg a.ne_zero]
      exact hm_pos
    have hpow_mem : (b : RatFunc ℚ) ^ m ∈ ratValRing :=
      Or.inr ⟨zpow_ne_zero _ b.ne_zero, by
        rw [ratVal_zpow b.ne_zero]; change 0 ≤ m * n; rw [hn_zero, mul_zero]⟩
    have hwb : (-1 : RatFunc ℚ) ^ (ratVal a * ratVal b) *
        (b : RatFunc ℚ) ^ ratVal a * (a : RatFunc ℚ) ^ (-ratVal b) = (b : RatFunc ℚ) ^ m := by
      change (-1 : RatFunc ℚ) ^ (m * n) * (b : RatFunc ℚ) ^ m * (a : RatFunc ℚ) ^ (-n) = _
      simp [hn_zero]
    rw [tameRaw_eq_res hpow_mem hwb,
        ratRes_zpow b.ne_zero hn_zero m hpow_mem hb_mem, hb_res, one_zpow]

private lemma milnorSymbol1_mul (u v : ℚˣ) :
    milnorSymbol (fun _ : Fin 1 => u * v) =
      milnorSymbol (fun _ : Fin 1 => u) + milnorSymbol (fun _ : Fin 1 => v) := by
  have hrel :
      FreeAbelianGroup.of (Function.update (fun _ : Fin 1 => u) 0 (u * v))
        - FreeAbelianGroup.of (Function.update (fun _ : Fin 1 => u) 0 u)
        - FreeAbelianGroup.of (Function.update (fun _ : Fin 1 => u) 0 v) ∈ MilnorRel 1 ℚ :=
    AddSubgroup.subset_closure (Or.inl ⟨fun _ => u, 0, u, v, rfl⟩)
  have h0 : QuotientAddGroup.mk (s := MilnorRel 1 ℚ)
      (FreeAbelianGroup.of (fun _ : Fin 1 => u * v)
        - FreeAbelianGroup.of (fun _ : Fin 1 => u)
        - FreeAbelianGroup.of (fun _ : Fin 1 => v)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    have hupd : ∀ c : ℚˣ, Function.update (fun _ : Fin 1 => u) 0 c = (fun _ : Fin 1 => c) := by
      intro c; funext k; fin_cases k; rfl
    simpa [hupd] using hrel
  change milnorSymbol (fun _ : Fin 1 => u * v) -
      milnorSymbol (fun _ : Fin 1 => u) - milnorSymbol (fun _ : Fin 1 => v) = 0 at h0
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h0
  rw [h0, add_comm]

private lemma milnorSymbol1_one : milnorSymbol (fun _ : Fin 1 => (1 : ℚˣ)) = 0 := by
  have h := milnorSymbol1_mul 1 1
  rw [mul_one] at h
  exact add_left_cancel (a := milnorSymbol (fun _ : Fin 1 => (1 : ℚˣ))) (by rw [add_zero]; exact h.symm)

/-- The tame symbol `∂₂ : K₂(ℚ(X)) →+ K₁(ℚ)`. -/
private noncomputable def tameBoundary : MilnorK 2 (RatFunc ℚ) →+ MilnorK 1 ℚ :=
  QuotientAddGroup.lift (MilnorRel 2 (RatFunc ℚ))
    (FreeAbelianGroup.lift fun x : Fin 2 → (RatFunc ℚ)ˣ =>
      milnorSymbol (fun _ : Fin 1 => tameRaw (x 0) (x 1)))
    (by
      change MilnorRel 2 (RatFunc ℚ) ≤ (FreeAbelianGroup.lift _).ker
      rw [MilnorRel, AddSubgroup.closure_le]
      rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, hsum, rfl⟩)
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          rw [tameRaw_mul_left, milnorSymbol1_mul]
          abel
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          rw [tameRaw_mul_right, milnorSymbol1_mul]
          abel
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of]
        have h01 : (x 0 : RatFunc ℚ) + (x 1 : RatFunc ℚ) = 1 := by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hsum
          · rw [add_comm]; exact hsum
          · exact absurd rfl hij
        rw [tameRaw_steinberg (x 0) (x 1) h01, milnorSymbol1_one])

private lemma tameBoundary_symbol (x : Fin 2 → (RatFunc ℚ)ˣ) :
    tameBoundary (milnorSymbol x) = milnorSymbol (fun _ : Fin 1 => tameRaw (x 0) (x 1)) := by
  simp [tameBoundary, milnorSymbol, FreeAbelianGroup.lift_apply_of]

private lemma isMilnorBoundary_tame : IsMilnorBoundary 1 ratDV tameBoundary := by
  constructor
  · intro π hπ u hu
    rw [tameBoundary_symbol]
    congr 1
    funext i
    fin_cases i
    apply Units.ext
    have hπ' : ratVal (π : RatFunc ℚ) = 1 := hπ
    have hu' : ratVal (u 0 : RatFunc ℚ) = 0 := hu 0
    have hmem : (u 0 : RatFunc ℚ) ∈ ratValRing := Or.inr ⟨(u 0).ne_zero, by omega⟩
    exact tameRaw_eq_res hmem (by simp [hπ', hu'])
  · intro u hu
    rw [tameBoundary_symbol]
    have h1 : tameRaw (u 0) (u 1) = 1 := by
      apply Units.ext
      have h0 : ratVal (u 0 : RatFunc ℚ) = 0 := hu 0
      have h1' : ratVal (u 1 : RatFunc ℚ) = 0 := hu 1
      rw [Units.val_one, tameRaw_eq_res ratValRing.one_mem (by simp [h0, h1'])]
      exact ratRes.map_one
    rw [h1, milnorSymbol1_one]

/-- Evaluation homomorphism `K₁(ℚ) →+ Additive ℚˣ` sending `{q} ↦ q`. -/
private noncomputable def evalK1 : MilnorK 1 ℚ →+ Additive ℚˣ :=
  QuotientAddGroup.lift (MilnorRel 1 ℚ)
    (FreeAbelianGroup.lift fun x : Fin 1 → ℚˣ => Additive.ofMul (x 0))
    (by
      change MilnorRel 1 ℚ ≤ (FreeAbelianGroup.lift _).ker
      rw [MilnorRel, AddSubgroup.closure_le]
      rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, _, rfl⟩)
      · fin_cases i
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
          Fin.zero_eta, Function.update_self, ofMul_mul]
        abel
      · fin_cases i; fin_cases j; exact absurd rfl hij)

private lemma evalK1_symbol (x : Fin 1 → ℚˣ) :
    evalK1 (milnorSymbol x) = Additive.ofMul (x 0) := by
  simp [evalK1, milnorSymbol, FreeAbelianGroup.lift_apply_of]

private lemma not_natural :
    ¬ ∀ (n : ℕ) (F₁ k₁ : Type) [Field F₁] [Field k₁] (D₁ : DVData F₁ k₁)
        (F₂ k₂ : Type) [Field F₂] [Field k₂] (D₂ : DVData F₂ k₂)
        (φ : DVHom D₁ D₂)
        (mapHi : MilnorK (n + 1) F₁ →+ MilnorK (n + 1) F₂)
        (mapLo : MilnorK n k₁ →+ MilnorK n k₂)
        (bd₁ : MilnorK (n + 1) F₁ →+ MilnorK n k₁)
        (bd₂ : MilnorK (n + 1) F₂ →+ MilnorK n k₂),
        IsMilnorMap φ.toRingHom mapHi →
        IsMilnorMap φ.resRingHom mapLo →
        IsMilnorBoundary n D₁ bd₁ →
        IsMilnorBoundary n D₂ bd₂ →
        bd₂.comp mapHi = mapLo.comp bd₁ := by
  intro hall
  have hcomm := hall 1 (RatFunc ℚ) ℚ ratDV (RatFunc ℚ) ℚ ratDV sqDVHom
    (mkMilnorMap 2 sqRF) (mkMilnorMap 1 (RingHom.id ℚ)) tameBoundary tameBoundary
    (isMilnorMap_mkMilnorMap 2 sqRF) (isMilnorMap_mkMilnorMap 1 (RingHom.id ℚ))
    isMilnorBoundary_tame isMilnorBoundary_tame
  let xU : (RatFunc ℚ)ˣ := Units.mk0 (toRF Polynomial.X) (toRF_ne_zero X_ne_zero)
  let twoU : (RatFunc ℚ)ˣ :=
    Units.mk0 (toRF (Polynomial.C 2)) (toRF_ne_zero (Polynomial.C_ne_zero.2 (by norm_num)))
  let sym : MilnorK 2 (RatFunc ℚ) := milnorSymbol ![xU, twoU]
  have heq := congrArg (fun f : MilnorK 2 (RatFunc ℚ) →+ MilnorK 1 ℚ => evalK1 (f sym)) hcomm
  have hXsq : (Units.map sqRF.toMonoidHom xU : RatFunc ℚ) = (toRF Polynomial.X) ^ 2 := by
    change sqRF (toRF Polynomial.X) = (toRF Polynomial.X) ^ 2
    rw [sqRF_toRF, show sqPoly Polynomial.X = Polynomial.X ^ 2 from by simp [sqPoly], map_pow]
  have hTwo : (Units.map sqRF.toMonoidHom twoU : RatFunc ℚ) = toRF (Polynomial.C 2) := by
    change sqRF (toRF (Polynomial.C 2)) = toRF (Polynomial.C 2)
    rw [sqRF_toRF, show sqPoly (Polynomial.C 2) = Polynomial.C 2 from by simp [sqPoly]]
  have hLHS :
      ((Additive.toMul (evalK1 ((tameBoundary.comp (mkMilnorMap 2 sqRF)) sym)) : ℚˣ) : ℚ) = 4 := by
    simp only [AddMonoidHom.comp_apply, sym, mkMilnorMap_symbol, tameBoundary_symbol,
      evalK1_symbol, toMul_ofMul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv1 : ratVal (Units.map sqRF.toMonoidHom xU : RatFunc ℚ) = 2 := by
      rw [hXsq, show (toRF Polynomial.X) ^ 2 = (toRF Polynomial.X) ^ (2 : ℤ) by rfl,
          ratVal_zpow (toRF_ne_zero X_ne_zero) 2, ratVal_X]
      norm_num
    have hv2 : ratVal (Units.map sqRF.toMonoidHom twoU : RatFunc ℚ) = 0 := by
      rw [hTwo]; exact ratVal_C (by norm_num)
    have h4mem : toRF (Polynomial.C 4) ∈ ratValRing :=
      Or.inr ⟨toRF_ne_zero (Polynomial.C_ne_zero.2 (by norm_num)), by rw [ratVal_C (by norm_num)]⟩
    have h4eq : (-1 : RatFunc ℚ) ^ (ratVal (Units.map sqRF.toMonoidHom xU : RatFunc ℚ) *
        ratVal (Units.map sqRF.toMonoidHom twoU : RatFunc ℚ)) *
        (Units.map sqRF.toMonoidHom twoU : RatFunc ℚ) ^
          ratVal (Units.map sqRF.toMonoidHom xU : RatFunc ℚ) *
        (Units.map sqRF.toMonoidHom xU : RatFunc ℚ) ^
          (-ratVal (Units.map sqRF.toMonoidHom twoU : RatFunc ℚ)) =
        toRF (Polynomial.C 4) := by
      rw [hv1, hv2, hTwo]
      simp only [mul_zero, neg_zero, zpow_zero, one_mul, mul_one]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← map_pow, ← map_pow]
      norm_num
    rw [tameRaw_eq_res h4mem h4eq, ratRes_C 4 h4mem]
  have hRHS :
      ((Additive.toMul (evalK1 (((mkMilnorMap 1 (RingHom.id ℚ)).comp tameBoundary) sym)) : ℚˣ) : ℚ) = 2 := by
    simp only [AddMonoidHom.comp_apply, sym, mkMilnorMap_symbol, tameBoundary_symbol,
      evalK1_symbol, toMul_ofMul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.coe_map, RingHom.toMonoidHom_eq_coe]
    change (tameRaw xU twoU : ℚ) = 2
    have hv1 : ratVal (xU : RatFunc ℚ) = 1 := ratVal_X
    have hv2 : ratVal (twoU : RatFunc ℚ) = 0 := ratVal_C (by norm_num)
    have h2mem : toRF (Polynomial.C 2) ∈ ratValRing :=
      Or.inr ⟨toRF_ne_zero (Polynomial.C_ne_zero.2 (by norm_num)), by rw [ratVal_C (by norm_num)]⟩
    have h2eq : (-1 : RatFunc ℚ) ^ (ratVal (xU : RatFunc ℚ) * ratVal (twoU : RatFunc ℚ)) *
        (twoU : RatFunc ℚ) ^ ratVal (xU : RatFunc ℚ) *
        (xU : RatFunc ℚ) ^ (-ratVal (twoU : RatFunc ℚ)) = toRF (Polynomial.C 2) := by
      rw [hv1, hv2]
      simp only [mul_zero, neg_zero, zpow_zero, zpow_one, one_mul, mul_one]
      rfl
    rw [tameRaw_eq_res h2mem h2eq, ratRes_C 2 h2mem]
  have h42 : (4 : ℚ) = 2 := by
    rw [← hLHS, ← hRHS]
    exact congrArg (fun a : Additive ℚˣ => ((Additive.toMul a : ℚˣ) : ℚ)) heq
  norm_num at h42

end OMA.S_mo_297390.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297390.main) :=
  OMA.S_mo_297390.Proof.not_natural
