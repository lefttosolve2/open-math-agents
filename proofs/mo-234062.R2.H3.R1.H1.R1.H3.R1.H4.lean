import OMAReductions.R_mo_234062_R2_H3_R1_H1_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OMA_MO234062_H3R1H4

open Finset Real MeasureTheory

/-! ### Part 1: Fixed-point integer interval arithmetic (scale S = 2^20) -/

def S : ℕ := 1048576
def SI : ℤ := 1048576
abbrev SR : ℝ := (1048576 : ℝ)

lemma SR_pos : (0 : ℝ) < SR := by norm_num
lemma SI_cast : ((SI : ℤ) : ℝ) = SR := by norm_num [SI]
lemma S_cast : ((S : ℕ) : ℝ) = SR := by norm_num [S]

def fdiv (a b : ℤ) : ℤ := Int.ediv a b
def cdiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : Int.ediv a b * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  have h2 : ((Int.ediv a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (le_div_iff₀ hbR).mpr h2

lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have h1 : Int.ediv (-a) b * b ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have h2 : (a : ℝ) ≤ ((-(Int.ediv (-a) b) : ℤ) : ℝ) * (b : ℝ) := by
    have h1' : ((Int.ediv (-a) b : ℤ) : ℝ) * (b : ℝ) ≤ ((-a : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1' ⊢
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (div_le_iff₀ hbR).mpr h2

lemma div_lt_fdiv_add_one {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) < ((fdiv a b : ℤ) : ℝ) + 1 := by
  have h1 : a < (Int.ediv a b + 1) * b := by
    have hr := Int.emod_lt_of_pos a hb
    have hd := Int.mul_ediv_add_emod a b
    change b * Int.ediv a b + a % b = a at hd
    nlinarith
  have h2 : (a : ℝ) < (((Int.ediv a b : ℤ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (div_lt_iff₀ hbR).mpr h2

structure Iv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Inhabited

def Iv.mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) / SR ≤ x ∧ x ≤ (I.hi : ℝ) / SR

def Iv.ofInt (n : ℤ) : Iv := ⟨n * SI, n * SI⟩
def Iv.ofRat (p q : ℤ) : Iv := ⟨fdiv (p * SI) q, cdiv (p * SI) q⟩
def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩

def Iv.mul (I J : Iv) : Iv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) SI, cdiv (max (max p1 p2) (max p3 p4)) SI⟩

def Iv.scaleInt (q : ℤ) (I : Iv) : Iv :=
  if 0 ≤ q then ⟨q * I.lo, q * I.hi⟩ else ⟨q * I.hi, q * I.lo⟩

def Iv.inv (I : Iv) : Option Iv :=
  if 0 < I.lo then some ⟨fdiv (SI * SI) I.hi, cdiv (SI * SI) I.lo⟩ else none

def bsearchSqrt (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then bsearchSqrt n mid hi fuel
      else bsearchSqrt n lo mid fuel
    else lo

def isqrtOpt (n : ℕ) : Option ℕ :=
  let hi := if n + 1 < 67108864 then n + 1 else 67108864
  let s := bsearchSqrt n 0 hi 27
  if s * s ≤ n ∧ n < (s + 1) * (s + 1) then some s else none

lemma isqrtOpt_sound {n s : ℕ} (h : isqrtOpt n = some s) : s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  unfold isqrtOpt at h
  dsimp only at h
  set hi := if n + 1 < 67108864 then n + 1 else 67108864
  set s0 := bsearchSqrt n 0 hi 27
  change (if s0 * s0 ≤ n ∧ n < (s0 + 1) * (s0 + 1) then some s0 else none) = some s at h
  split_ifs at h with hs
  · have heq : s0 = s := Option.some.inj h
    rwa [← heq]

def Iv.sqrt (I : Iv) : Option Iv :=
  if 0 ≤ I.lo then
    match isqrtOpt (I.lo.toNat * S), isqrtOpt (I.hi.toNat * S) with
    | some slo, some shi => some ⟨(slo : ℤ), ((shi + 1 : ℕ) : ℤ)⟩
    | _, _ => none
  else none

def Iv.absMax (I : Iv) : ℤ := max (max (-I.lo) I.lo) (max (-I.hi) I.hi)

lemma Iv.abs_le_absMax {x : ℝ} {I : Iv} (hx : Iv.mem x I) : |x| ≤ (I.absMax : ℝ) / SR := by
  have h1Z : -I.lo ≤ I.absMax := (le_max_left _ _).trans (le_max_left _ _)
  have h2Z : I.hi ≤ I.absMax := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : (-(I.lo : ℝ)) ≤ (I.absMax : ℝ) := by exact_mod_cast h1Z
  have h2 : (I.hi : ℝ) ≤ (I.absMax : ℝ) := by exact_mod_cast h2Z
  rw [abs_le]
  constructor
  · have h3 : -((I.absMax : ℝ)) / SR ≤ (I.lo : ℝ) / SR :=
      div_le_div_of_nonneg_right (by linarith) SR_pos.le
    rw [neg_div] at h3
    linarith [hx.1]
  · exact hx.2.trans (div_le_div_of_nonneg_right h2 SR_pos.le)

lemma iv_mem_ofInt (n : ℤ) : Iv.mem (n : ℝ) (Iv.ofInt n) := by
  simp only [Iv.mem, Iv.ofInt]
  push_cast
  rw [SI_cast, mul_div_cancel_right₀ _ SR_pos.ne']
  exact ⟨le_rfl, le_rfl⟩

lemma iv_mem_ofRat {p q : ℤ} (hq : 0 < q) : Iv.mem ((p : ℝ) / (q : ℝ)) (Iv.ofRat p q) := by
  simp only [Iv.mem, Iv.ofRat]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 := fdiv_le_div (a := p * SI) hq
  have h2 := div_le_cdiv (a := p * SI) hq
  push_cast at h1 h2
  rw [SI_cast] at h1 h2
  constructor
  · rw [div_le_div_iff₀ SR_pos hqR]
    have := (le_div_iff₀ hqR).mp h1
    linarith
  · rw [div_le_div_iff₀ hqR SR_pos]
    have := (div_le_iff₀ hqR).mp h2
    linarith

lemma iv_mem_ofRat_range {x : ℝ} {p1 q1 p2 q2 : ℤ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hlo : (p1 : ℝ) / (q1 : ℝ) ≤ x) (hhi : x ≤ (p2 : ℝ) / (q2 : ℝ)) :
    Iv.mem x ⟨fdiv (p1 * SI) q1, cdiv (p2 * SI) q2⟩ := by
  have m1 := iv_mem_ofRat (p := p1) hq1
  have m2 := iv_mem_ofRat (p := p2) hq2
  exact ⟨m1.1.trans hlo, hhi.trans m2.2⟩

lemma iv_mem_add {x y : ℝ} {I J : Iv} (hx : Iv.mem x I) (hy : Iv.mem y J) : Iv.mem (x + y) (I.add J) := by
  simp only [Iv.mem, Iv.add] at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, add_div (I.lo : ℝ) (J.lo : ℝ) SR, add_div (I.hi : ℝ) (J.hi : ℝ) SR]

lemma iv_mem_neg {x : ℝ} {I : Iv} (hx : Iv.mem x I) : Iv.mem (-x) I.neg := by
  simp only [Iv.mem, Iv.neg] at *
  push_cast
  rw [neg_div, neg_div]
  constructor <;> linarith [hx.1, hx.2]

lemma iv_mem_sub {x y : ℝ} {I J : Iv} (hx : Iv.mem x I) (hy : Iv.mem y J) : Iv.mem (x - y) (I.sub J) := by
  have h := iv_mem_add hx (iv_mem_neg hy)
  simp only [Iv.mem, Iv.add, Iv.neg, Iv.sub] at h ⊢
  simpa [sub_eq_add_neg] using h

lemma mul_lo_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 a with ha | ha
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans ((mul_le_mul_of_nonneg_left hy1 ha).trans h1)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans ((mul_le_mul_of_nonpos_left hy2 ha).trans h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 b with hb | hb
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((mul_le_mul_of_nonneg_left hy1 hb).trans h1)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((mul_le_mul_of_nonpos_left hy2 hb).trans h1)

lemma le_mul_hi {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 b with hb | hb
    · exact (h1.trans (mul_le_mul_of_nonneg_left hy2 hb)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (h1.trans (mul_le_mul_of_nonpos_left hy1 hb)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 a with ha | ha
    · exact (h1.trans (mul_le_mul_of_nonneg_left hy2 ha)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (h1.trans (mul_le_mul_of_nonpos_left hy1 ha)).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma iv_mem_mul {x y : ℝ} {I J : Iv} (hx : Iv.mem x I) (hy : Iv.mem y J) : Iv.mem (x * y) (I.mul J) := by
  simp only [Iv.mem, Iv.mul] at *
  have hSI : (0 : ℤ) < SI := by decide
  have hlo := fdiv_le_div (a := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) hSI
  have hhi := div_le_cdiv (a := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) hSI
  rw [SI_cast] at hlo hhi
  have hml := mul_lo_le hx.1 hx.2 hy.1 hy.2
  have hmh := le_mul_hi hx.1 hx.2 hy.1 hy.2
  have hS : (0 : ℝ) < SR := SR_pos
  constructor
  · have h1 : ((fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) SI : ℤ) : ℝ) / SR ≤
        ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) / (SR * SR) := by
      have := div_le_div_of_nonneg_right hlo hS.le
      rwa [div_div] at this
    refine h1.trans (le_trans ?_ hml)
    push_cast
    simp only [div_mul_div_comm]
    rw [min_div_div_right (by positivity), min_div_div_right (by positivity), min_div_div_right (by positivity)]
  · refine hmh.trans (le_trans ?_ (div_le_div_of_nonneg_right hhi hS.le))
    rw [div_div]
    push_cast
    simp only [div_mul_div_comm]
    rw [max_div_div_right (by positivity), max_div_div_right (by positivity), max_div_div_right (by positivity)]

lemma iv_mem_scaleInt (q : ℤ) {x : ℝ} {I : Iv} (hx : Iv.mem x I) : Iv.mem ((q : ℝ) * x) (I.scaleInt q) := by
  simp only [Iv.mem, Iv.scaleInt] at *
  split_ifs with hq
  · have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hqR, mul_le_mul_of_nonneg_left hx.2 hqR⟩
  · have hqR : (q : ℝ) ≤ 0 := by
      have : q ≤ 0 := by omega
      exact_mod_cast this
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hqR, mul_le_mul_of_nonpos_left hx.1 hqR⟩

lemma iv_mem_inv {x : ℝ} {I J : Iv} (hx : Iv.mem x I) (h : I.inv = some J) : Iv.mem x⁻¹ J := by
  unfold Iv.inv at h
  split_ifs at h with hpos
  · cases h
    simp only [Iv.mem] at *
    have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
    have hloS : (0 : ℝ) < (I.lo : ℝ) / SR := div_pos hloR SR_pos
    have hxpos : 0 < x := lt_of_lt_of_le hloS hx.1
    have hhiS : (0 : ℝ) < (I.hi : ℝ) / SR := lt_of_lt_of_le hxpos hx.2
    have hhi : (0 : ℤ) < I.hi := by
      have : (0 : ℝ) < (I.hi : ℝ) := by
        have := mul_pos hhiS SR_pos
        rwa [div_mul_cancel₀ _ SR_pos.ne'] at this
      exact_mod_cast this
    have h1 := fdiv_le_div (a := SI * SI) hhi
    have h2 := div_le_cdiv (a := SI * SI) hpos
    push_cast at h1 h2
    rw [SI_cast] at h1 h2
    have hhiR : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhi
    constructor
    · calc ((fdiv (SI * SI) I.hi : ℤ) : ℝ) / SR
          ≤ (SR * SR / (I.hi : ℝ)) / SR := div_le_div_of_nonneg_right h1 SR_pos.le
        _ = ((I.hi : ℝ) / SR)⁻¹ := by field_simp [SR_pos.ne', hhiR.ne']
        _ ≤ x⁻¹ := inv_anti₀ hxpos hx.2
    · calc x⁻¹
          ≤ ((I.lo : ℝ) / SR)⁻¹ := inv_anti₀ hloS hx.1
        _ = (SR * SR / (I.lo : ℝ)) / SR := by field_simp [SR_pos.ne', hloR.ne']
        _ ≤ ((cdiv (SI * SI) I.lo : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right h2 SR_pos.le

lemma iv_mem_sqrt {x : ℝ} {I J : Iv} (hx : Iv.mem x I) (h : I.sqrt = some J) : Iv.mem (Real.sqrt x) J := by
  unfold Iv.sqrt at h
  split_ifs at h with hnn
  · cases hslo : isqrtOpt (I.lo.toNat * S) with
    | none => simp [hslo] at h
    | some slo =>
      cases hshi : isqrtOpt (I.hi.toNat * S) with
      | none => simp [hslo, hshi] at h
      | some shi =>
        simp [hslo, hshi] at h
        subst h
        simp only [Iv.mem] at *
        have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hnn
        have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by
          have := le_trans hx.1 hx.2
          have h1 := mul_le_mul_of_nonneg_right this SR_pos.le
          rw [div_mul_cancel₀ _ SR_pos.ne', div_mul_cancel₀ _ SR_pos.ne'] at h1
          linarith
        have hhi : (0 : ℤ) ≤ I.hi := by exact_mod_cast hhiR
        have hlo_eq : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
        have hhi_eq : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi
        constructor
        · have hsq : slo * slo ≤ I.lo.toNat * S := (isqrtOpt_sound hslo).1
          have hsqR : (slo : ℝ) ^ 2 ≤ (I.lo : ℝ) * SR := by
            have h' : (slo : ℝ) * (slo : ℝ) ≤ ((I.lo.toNat : ℕ) : ℝ) * (S : ℝ) := by exact_mod_cast hsq
            rw [hlo_eq, S_cast] at h'
            nlinarith
          have hdiv : ((slo : ℝ) / SR) ^ 2 ≤ x := by
            refine le_trans ?_ hx.1
            rw [div_pow, div_le_div_iff₀ (by positivity) SR_pos]
            nlinarith [SR_pos]
          have hnonneg : (0 : ℝ) ≤ (slo : ℝ) / SR := by positivity
          simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hdiv
        · have hsq : I.hi.toNat * S < (shi + 1) * (shi + 1) := (isqrtOpt_sound hshi).2
          have hsqR : (I.hi : ℝ) * SR ≤ (((shi + 1 : ℕ) : ℝ)) ^ 2 := by
            have h' : ((I.hi.toNat : ℕ) : ℝ) * (S : ℝ) < (((shi + 1 : ℕ) : ℝ)) * (((shi + 1 : ℕ) : ℝ)) := by
              exact_mod_cast hsq
            rw [hhi_eq, S_cast] at h'
            nlinarith
          have hdiv : x ≤ ((((shi + 1 : ℕ) : ℝ)) / SR) ^ 2 := by
            refine hx.2.trans ?_
            rw [div_pow, div_le_div_iff₀ SR_pos (by positivity)]
            nlinarith [SR_pos]
          have hnonneg : (0 : ℝ) ≤ (((shi + 1 : ℕ) : ℝ)) / SR := by positivity
          have hle := Real.sqrt_le_sqrt hdiv
          rw [Real.sqrt_sq hnonneg] at hle
          simpa using hle

/-! ### Part 2: C^3 automatic differentiation jets & interval jets -/

structure C3Fun where
  f0 : ℝ → ℝ
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  f3 : ℝ → ℝ
  d1 : ∀ t, HasDerivAt f0 (f1 t) t
  d2 : ∀ t, HasDerivAt f1 (f2 t) t
  d3 : ∀ t, HasDerivAt f2 (f3 t) t
  c3 : Continuous f3

lemma C3Fun.c2 (A : C3Fun) : Continuous A.f2 :=
  continuous_iff_continuousAt.mpr fun t => (A.d3 t).continuousAt
lemma C3Fun.c1 (A : C3Fun) : Continuous A.f1 :=
  continuous_iff_continuousAt.mpr fun t => (A.d2 t).continuousAt
lemma C3Fun.c0 (A : C3Fun) : Continuous A.f0 :=
  continuous_iff_continuousAt.mpr fun t => (A.d1 t).continuousAt

def C3Fun.const (c : ℝ) : C3Fun where
  f0 := fun _ => c
  f1 := fun _ => 0
  f2 := fun _ => 0
  f3 := fun _ => 0
  d1 := fun t => hasDerivAt_const t c
  d2 := fun t => hasDerivAt_const t 0
  d3 := fun t => hasDerivAt_const t 0
  c3 := continuous_const

def C3Fun.id : C3Fun where
  f0 := fun t => t
  f1 := fun _ => 1
  f2 := fun _ => 0
  f3 := fun _ => 0
  d1 := fun t => hasDerivAt_id t
  d2 := fun t => hasDerivAt_const t 1
  d3 := fun t => hasDerivAt_const t 0
  c3 := continuous_const

def C3Fun.add (A B : C3Fun) : C3Fun where
  f0 := fun t => A.f0 t + B.f0 t
  f1 := fun t => A.f1 t + B.f1 t
  f2 := fun t => A.f2 t + B.f2 t
  f3 := fun t => A.f3 t + B.f3 t
  d1 := fun t => (A.d1 t).add (B.d1 t)
  d2 := fun t => (A.d2 t).add (B.d2 t)
  d3 := fun t => (A.d3 t).add (B.d3 t)
  c3 := A.c3.add B.c3

def C3Fun.sub (A B : C3Fun) : C3Fun where
  f0 := fun t => A.f0 t - B.f0 t
  f1 := fun t => A.f1 t - B.f1 t
  f2 := fun t => A.f2 t - B.f2 t
  f3 := fun t => A.f3 t - B.f3 t
  d1 := fun t => (A.d1 t).sub (B.d1 t)
  d2 := fun t => (A.d2 t).sub (B.d2 t)
  d3 := fun t => (A.d3 t).sub (B.d3 t)
  c3 := A.c3.sub B.c3

def C3Fun.mul (A B : C3Fun) : C3Fun where
  f0 := fun t => A.f0 t * B.f0 t
  f1 := fun t => A.f1 t * B.f0 t + A.f0 t * B.f1 t
  f2 := fun t => A.f2 t * B.f0 t + 2 * (A.f1 t * B.f1 t) + A.f0 t * B.f2 t
  f3 := fun t => A.f3 t * B.f0 t + 3 * (A.f2 t * B.f1 t) + (3 * (A.f1 t * B.f2 t) + A.f0 t * B.f3 t)
  d1 := fun t => (A.d1 t).mul (B.d1 t)
  d2 := fun t => by
    have h := ((A.d2 t).mul (B.d1 t)).add ((A.d1 t).mul (B.d2 t))
    exact h.congr_deriv (by ring)
  d3 := fun t => by
    have h1 := (A.d3 t).mul (B.d1 t)
    have h2 := ((A.d2 t).mul (B.d2 t)).const_mul 2
    have h3 := (A.d1 t).mul (B.d3 t)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  c3 := ((A.c3.mul B.c0).add (continuous_const.mul (A.c2.mul B.c1))).add
        ((continuous_const.mul (A.c1.mul B.c2)).add (A.c0.mul B.c3))

noncomputable def C3Fun.inv (A : C3Fun) (hne : ∀ t, A.f0 t ≠ 0) : C3Fun :=
  let a0 := fun t => (A.f0 t)⁻¹
  let a1 := fun t => -A.f1 t * (a0 t * a0 t)
  let a2 := fun t => -(A.f2 t * a0 t + 2 * (A.f1 t * a1 t)) * a0 t
  let a3 := fun t => -((A.f3 t * a0 t + 3 * (A.f2 t * a1 t)) + 3 * (A.f1 t * a2 t)) * a0 t
  have hd1 : ∀ t, HasDerivAt a0 (a1 t) t := fun t => by
    have h := (A.d1 t).inv (hne t)
    refine h.congr_deriv ?_
    simp only [a0, a1]
    field_simp [hne t]
  have hd2 : ∀ t, HasDerivAt a1 (a2 t) t := fun t => by
    have h := (A.d2 t).neg.mul ((hd1 t).mul (hd1 t))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply, a0, a1, a2]
    field_simp [hne t]
    ring
  have hd3 : ∀ t, HasDerivAt a2 (a3 t) t := fun t => by
    have ha1 : HasDerivAt a1 (a2 t) t := hd2 t
    have h_inner := ((A.d3 t).mul (hd1 t)).add (((A.d2 t).mul ha1).const_mul 2)
    have h := h_inner.neg.mul (hd1 t)
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, a0, a1, a2, a3]
    field_simp [hne t]
    ring
  have hc0 : Continuous a0 := A.c0.inv₀ hne
  have hc1 : Continuous a1 := A.c1.neg.mul (hc0.mul hc0)
  have hc2 : Continuous a2 := ((A.c2.mul hc0).add (continuous_const.mul (A.c1.mul hc1))).neg.mul hc0
  have hc3 : Continuous a3 :=
    (((A.c3.mul hc0).add (continuous_const.mul (A.c2.mul hc1))).add
      (continuous_const.mul (A.c1.mul hc2))).neg.mul hc0
  ⟨a0, a1, a2, a3, hd1, hd2, hd3, hc3⟩

noncomputable def C3Fun.sqrt (A : C3Fun) (hpos : ∀ t, 0 < A.f0 t) : C3Fun :=
  let s0 := fun t => Real.sqrt (A.f0 t)
  let inv2s0 := fun t => (2 * s0 t)⁻¹
  let s1 := fun t => A.f1 t * inv2s0 t
  let s2 := fun t => (A.f2 t - 2 * (s1 t * s1 t)) * inv2s0 t
  let s3 := fun t => (A.f3 t - 6 * (s1 t * s2 t)) * inv2s0 t
  have hs0_pos : ∀ t, 0 < s0 t := fun t => Real.sqrt_pos.mpr (hpos t)
  have hs0_ne : ∀ t, s0 t ≠ 0 := fun t => (hs0_pos t).ne'
  have h2s0_ne : ∀ t, 2 * s0 t ≠ 0 := fun t => mul_ne_zero two_ne_zero (hs0_ne t)
  have hd1 : ∀ t, HasDerivAt s0 (s1 t) t := fun t => by
    have h := (A.d1 t).sqrt (hpos t).ne'
    refine h.congr_deriv ?_
    simp only [s0, inv2s0, s1]
    ring
  have hd_inv : ∀ t, HasDerivAt inv2s0 (-(2 * s1 t) / (2 * s0 t) ^ 2) t := fun t =>
    ((hd1 t).const_mul 2).inv (h2s0_ne t)
  have hd2 : ∀ t, HasDerivAt s1 (s2 t) t := fun t => by
    have h := (A.d2 t).mul (hd_inv t)
    refine h.congr_deriv ?_
    have hne : Real.sqrt (A.f0 t) ≠ 0 := hs0_ne t
    simp only [s0, inv2s0, s1, s2]
    field_simp [hne]
    ring
  have hd3 : ∀ t, HasDerivAt s2 (s3 t) t := fun t => by
    have h := ((A.d3 t).sub (((hd2 t).mul (hd2 t)).const_mul 2)).mul (hd_inv t)
    refine h.congr_deriv ?_
    have hne : Real.sqrt (A.f0 t) ≠ 0 := hs0_ne t
    simp only [Pi.mul_apply, Pi.sub_apply, s0, inv2s0, s1, s2, s3]
    field_simp [hne]
    ring
  have hc0 : Continuous s0 := A.c0.sqrt
  have hc_inv : Continuous inv2s0 := (continuous_const.mul hc0).inv₀ h2s0_ne
  have hc1 : Continuous s1 := A.c1.mul hc_inv
  have hc2 : Continuous s2 := (A.c2.sub (continuous_const.mul (hc1.mul hc1))).mul hc_inv
  have hc3 : Continuous s3 := (A.c3.sub (continuous_const.mul (hc1.mul hc2))).mul hc_inv
  ⟨s0, s1, s2, s3, hd1, hd2, hd3, hc3⟩

structure IvJet where
  v0 : Iv
  v1 : Iv
  v2 : Iv
  v3 : Iv
deriving DecidableEq

def IvJet.mem (A : C3Fun) (t : ℝ) (J : IvJet) : Prop :=
  Iv.mem (A.f0 t) J.v0 ∧ Iv.mem (A.f1 t) J.v1 ∧ Iv.mem (A.f2 t) J.v2 ∧ Iv.mem (A.f3 t) J.v3

def IvJet.const (I : Iv) : IvJet := ⟨I, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0⟩
def IvJet.id (I : Iv) : IvJet := ⟨I, Iv.ofInt 1, Iv.ofInt 0, Iv.ofInt 0⟩
def IvJet.add (X Y : IvJet) : IvJet := ⟨X.v0.add Y.v0, X.v1.add Y.v1, X.v2.add Y.v2, X.v3.add Y.v3⟩
def IvJet.sub (X Y : IvJet) : IvJet := ⟨X.v0.sub Y.v0, X.v1.sub Y.v1, X.v2.sub Y.v2, X.v3.sub Y.v3⟩

def IvJet.mul (X Y : IvJet) : IvJet :=
  let two := Iv.ofInt 2
  let three := Iv.ofInt 3
  ⟨X.v0.mul Y.v0,
   (X.v1.mul Y.v0).add (X.v0.mul Y.v1),
   ((X.v2.mul Y.v0).add (two.mul (X.v1.mul Y.v1))).add (X.v0.mul Y.v2),
   ((X.v3.mul Y.v0).add (three.mul (X.v2.mul Y.v1))).add
     ((three.mul (X.v1.mul Y.v2)).add (X.v0.mul Y.v3))⟩

def IvJet.inv (X : IvJet) : Option IvJet := do
  let a0 ← X.v0.inv
  let a1 := X.v1.neg.mul (a0.mul a0)
  let two := Iv.ofInt 2
  let three := Iv.ofInt 3
  let a2 := ((X.v2.mul a0).add (two.mul (X.v1.mul a1))).neg.mul a0
  let a3 := (((X.v3.mul a0).add (three.mul (X.v2.mul a1))).add (three.mul (X.v1.mul a2))).neg.mul a0
  pure ⟨a0, a1, a2, a3⟩

def IvJet.sqrt (X : IvJet) : Option IvJet := do
  let s0 ← X.v0.sqrt
  let inv2s0 ← ((Iv.ofInt 2).mul s0).inv
  let s1 := X.v1.mul inv2s0
  let s2 := (X.v2.sub ((Iv.ofInt 2).mul (s1.mul s1))).mul inv2s0
  let s3 := (X.v3.sub ((Iv.ofInt 6).mul (s1.mul s2))).mul inv2s0
  pure ⟨s0, s1, s2, s3⟩

lemma jet_mem_const {c t : ℝ} {I : Iv} (hc : Iv.mem c I) : IvJet.mem (C3Fun.const c) t (IvJet.const I) :=
  ⟨hc, by simpa [C3Fun.const, IvJet.const] using iv_mem_ofInt 0,
       by simpa [C3Fun.const, IvJet.const] using iv_mem_ofInt 0,
       by simpa [C3Fun.const, IvJet.const] using iv_mem_ofInt 0⟩

lemma jet_mem_id {t : ℝ} {I : Iv} (ht : Iv.mem t I) : IvJet.mem C3Fun.id t (IvJet.id I) :=
  ⟨ht, by simpa [C3Fun.id, IvJet.id] using iv_mem_ofInt 1,
       by simpa [C3Fun.id, IvJet.id] using iv_mem_ofInt 0,
       by simpa [C3Fun.id, IvJet.id] using iv_mem_ofInt 0⟩

lemma jet_mem_add {A B : C3Fun} {t : ℝ} {X Y : IvJet} (hA : IvJet.mem A t X) (hB : IvJet.mem B t Y) :
    IvJet.mem (A.add B) t (X.add Y) :=
  ⟨iv_mem_add hA.1 hB.1, iv_mem_add hA.2.1 hB.2.1, iv_mem_add hA.2.2.1 hB.2.2.1, iv_mem_add hA.2.2.2 hB.2.2.2⟩

lemma jet_mem_sub {A B : C3Fun} {t : ℝ} {X Y : IvJet} (hA : IvJet.mem A t X) (hB : IvJet.mem B t Y) :
    IvJet.mem (A.sub B) t (X.sub Y) :=
  ⟨iv_mem_sub hA.1 hB.1, iv_mem_sub hA.2.1 hB.2.1, iv_mem_sub hA.2.2.1 hB.2.2.1, iv_mem_sub hA.2.2.2 hB.2.2.2⟩

lemma jet_mem_mul {A B : C3Fun} {t : ℝ} {X Y : IvJet} (hA : IvJet.mem A t X) (hB : IvJet.mem B t Y) :
    IvJet.mem (A.mul B) t (X.mul Y) := by
  have h2 : Iv.mem (2 : ℝ) (Iv.ofInt 2) := by simpa using iv_mem_ofInt 2
  have h3 : Iv.mem (3 : ℝ) (Iv.ofInt 3) := by simpa using iv_mem_ofInt 3
  refine ⟨iv_mem_mul hA.1 hB.1, iv_mem_add (iv_mem_mul hA.2.1 hB.1) (iv_mem_mul hA.1 hB.2.1), ?_, ?_⟩
  · exact iv_mem_add (iv_mem_add (iv_mem_mul hA.2.2.1 hB.1) (iv_mem_mul h2 (iv_mem_mul hA.2.1 hB.2.1)))
      (iv_mem_mul hA.1 hB.2.2.1)
  · exact iv_mem_add (iv_mem_add (iv_mem_mul hA.2.2.2 hB.1) (iv_mem_mul h3 (iv_mem_mul hA.2.2.1 hB.2.1)))
      (iv_mem_add (iv_mem_mul h3 (iv_mem_mul hA.2.1 hB.2.2.1)) (iv_mem_mul hA.1 hB.2.2.2))

lemma jet_mem_inv {A : C3Fun} (hne : ∀ s, A.f0 s ≠ 0) {t : ℝ} {X J : IvJet}
    (hA : IvJet.mem A t X) (hJ : X.inv = some J) : IvJet.mem (A.inv hne) t J := by
  unfold IvJet.inv at hJ
  cases ha0 : X.v0.inv with
  | none => simp [ha0] at hJ
  | some a0 =>
    simp [ha0] at hJ
    subst hJ
    have h2 : Iv.mem (2 : ℝ) (Iv.ofInt 2) := by simpa using iv_mem_ofInt 2
    have h3 : Iv.mem (3 : ℝ) (Iv.ofInt 3) := by simpa using iv_mem_ofInt 3
    have m0 : Iv.mem (A.f0 t)⁻¹ a0 := iv_mem_inv hA.1 ha0
    have m1 : Iv.mem (-A.f1 t * ((A.f0 t)⁻¹ * (A.f0 t)⁻¹)) (X.v1.neg.mul (a0.mul a0)) :=
      iv_mem_mul (iv_mem_neg hA.2.1) (iv_mem_mul m0 m0)
    have m2 := iv_mem_mul (iv_mem_neg (iv_mem_add (iv_mem_mul hA.2.2.1 m0) (iv_mem_mul h2 (iv_mem_mul hA.2.1 m1)))) m0
    have m3 := iv_mem_mul (iv_mem_neg (iv_mem_add (iv_mem_add (iv_mem_mul hA.2.2.2 m0)
      (iv_mem_mul h3 (iv_mem_mul hA.2.2.1 m1))) (iv_mem_mul h3 (iv_mem_mul hA.2.1 m2)))) m0
    exact ⟨m0, m1, m2, m3⟩

lemma jet_mem_sqrt {A : C3Fun} (hpos : ∀ s, 0 < A.f0 s) {t : ℝ} {X J : IvJet}
    (hA : IvJet.mem A t X) (hJ : X.sqrt = some J) : IvJet.mem (A.sqrt hpos) t J := by
  unfold IvJet.sqrt at hJ
  cases hs0 : X.v0.sqrt with
  | none => simp [hs0] at hJ
  | some s0 =>
    cases hinv : ((Iv.ofInt 2).mul s0).inv with
    | none => simp [hs0, hinv] at hJ
    | some inv2s0 =>
      simp [hs0, hinv] at hJ
      subst hJ
      have h2 : Iv.mem (2 : ℝ) (Iv.ofInt 2) := by simpa using iv_mem_ofInt 2
      have h6 : Iv.mem (6 : ℝ) (Iv.ofInt 6) := by simpa using iv_mem_ofInt 6
      have ms0 : Iv.mem (Real.sqrt (A.f0 t)) s0 := iv_mem_sqrt hA.1 hs0
      have minv : Iv.mem (2 * Real.sqrt (A.f0 t))⁻¹ inv2s0 := iv_mem_inv (iv_mem_mul h2 ms0) hinv
      have ms1 := iv_mem_mul hA.2.1 minv
      have ms2 := iv_mem_mul (iv_mem_sub hA.2.2.1 (iv_mem_mul h2 (iv_mem_mul ms1 ms1))) minv
      have ms3 := iv_mem_mul (iv_mem_sub hA.2.2.2 (iv_mem_mul h6 (iv_mem_mul ms1 ms2))) minv
      exact ⟨ms0, ms1, ms2, ms3⟩

/-! ### Part 3: Integration by parts (2x and 3x), MVT midpoint bound, and Taylor sin bound -/

lemma hasDerivAt_sin_div (ξ t : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun x => Real.sin (ξ * x) / ξ) (Real.cos (ξ * t)) t := by
  have h1 : HasDerivAt (fun x => ξ * x) ξ t := by
    simpa using (hasDerivAt_id t).const_mul ξ
  have h2 := h1.sin.div_const ξ
  refine h2.congr_deriv ?_
  field_simp [hξ]

lemma hasDerivAt_neg_cos_div (ξ t : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun x => -Real.cos (ξ * x) / ξ) (Real.sin (ξ * t)) t := by
  have h1 : HasDerivAt (fun x => ξ * x) ξ t := by
    simpa using (hasDerivAt_id t).const_mul ξ
  have h2 := h1.cos.neg.div_const ξ
  refine h2.congr_deriv ?_
  field_simp [hξ]

lemma ibp2 (A : C3Fun) (h10 : A.f0 1 = 0) (h11 : A.f1 1 = 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, A.f0 t * Real.cos (ξ * t) =
      -A.f1 0 - ∫ t in (0 : ℝ)..1, A.f2 t * Real.cos (ξ * t) := by
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := A.f0) (u' := A.f1) (v := fun x => Real.sin (ξ * x) / ξ) (v' := fun x => Real.cos (ξ * x))
    (fun x _ => A.d1 x) (fun x _ => hasDerivAt_sin_div ξ x hξ)
    (A.c1.intervalIntegrable 0 1)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  have h_ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := A.f1) (u' := A.f2) (v := fun x => -Real.cos (ξ * x) / ξ) (v' := fun x => Real.sin (ξ * x))
    (fun x _ => A.d2 x) (fun x _ => hasDerivAt_neg_cos_div ξ x hξ)
    (A.c2.intervalIntegrable 0 1)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  simp only [h10, h11, mul_zero, zero_mul, Real.sin_zero, zero_div, sub_zero, Real.cos_zero] at h_ibp1 h_ibp2
  have hpull1 : ∫ x in (0 : ℝ)..1, A.f1 x * (Real.sin (ξ * x) / ξ) =
      (∫ x in (0 : ℝ)..1, A.f1 x * Real.sin (ξ * x)) / ξ := by
    have hrw : (fun x => A.f1 x * (Real.sin (ξ * x) / ξ)) = fun x => (A.f1 x * Real.sin (ξ * x)) / ξ := by
      ext x; ring
    rw [hrw, intervalIntegral.integral_div]
  have hpull2 : ∫ x in (0 : ℝ)..1, A.f2 x * (-Real.cos (ξ * x) / ξ) =
      -(∫ x in (0 : ℝ)..1, A.f2 x * Real.cos (ξ * x)) / ξ := by
    have hrw : (fun x => A.f2 x * (-Real.cos (ξ * x) / ξ)) = fun x => -(A.f2 x * Real.cos (ξ * x)) / ξ := by
      ext x; ring
    rw [hrw, intervalIntegral.integral_div, intervalIntegral.integral_neg]
  rw [hpull1] at h_ibp1
  rw [hpull2] at h_ibp2
  rw [h_ibp1, h_ibp2]
  field_simp [hξ]
  ring

lemma ibp3 (A : C3Fun) (h10 : A.f0 1 = 0) (h11 : A.f1 1 = 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, A.f0 t * Real.cos (ξ * t) =
      -A.f1 0 - A.f2 1 * (Real.sin ξ / ξ) + (∫ t in (0 : ℝ)..1, A.f3 t * Real.sin (ξ * t)) / ξ := by
  have h2 := ibp2 A h10 h11 hξ
  have h_ibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := A.f2) (u' := A.f3) (v := fun x => Real.sin (ξ * x) / ξ) (v' := fun x => Real.cos (ξ * x))
    (fun x _ => A.d3 x) (fun x _ => hasDerivAt_sin_div ξ x hξ)
    (A.c3.intervalIntegrable 0 1)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero] at h_ibp3
  have hpull3 : ∫ x in (0 : ℝ)..1, A.f3 x * (Real.sin (ξ * x) / ξ) =
      (∫ x in (0 : ℝ)..1, A.f3 x * Real.sin (ξ * x)) / ξ := by
    have hrw : (fun x => A.f3 x * (Real.sin (ξ * x) / ξ)) = fun x => (A.f3 x * Real.sin (ξ * x)) / ξ := by
      ext x; ring
    rw [hrw, intervalIntegral.integral_div]
  rw [hpull3] at h_ibp3
  rw [h2, h_ibp3]
  ring

lemma integral_split_N (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) (hN : 0 < N) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ j ∈ range N, ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
  have hrec : ∀ k : ℕ, ∫ t in (0 : ℝ)..((k : ℝ) / (N : ℝ)), f t =
      ∑ j ∈ range k, ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have h := hrec N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simpa [div_self hNne] using h

lemma midpoint_cell_bound (A : C3Fun) {a b w hw b3 ξ : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0)
    (hmid : |A.f2 ((a + b) / 2) - w| ≤ hw)
    (h3 : ∀ t ∈ Set.Icc a b, |A.f3 t| ≤ b3) :
    ∫ t in a..b, A.f2 t * Real.cos (ξ * t) ≤
      w * ((Real.sin (ξ * b) - Real.sin (ξ * a)) / ξ) +
        (hw * (b - a) + b3 * (b - a) ^ 2 / 4) := by
  set m := (a + b) / 2 with hm_def
  have ham : a ≤ m := by linarith [hm_def]
  have hmb : m ≤ b := by linarith [hm_def]
  have hm_mem : m ∈ Set.Icc a b := ⟨ham, hmb⟩
  have hftc : ∫ t in a..b, Real.cos (ξ * t) = (Real.sin (ξ * b) - Real.sin (ξ * a)) / ξ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.sin (ξ * x) / ξ) (f' := fun x => Real.cos (ξ * x))
      (fun x _ => hasDerivAt_sin_div ξ x hξ)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    rw [h, sub_div]
  have hsplit : ∫ t in a..b, A.f2 t * Real.cos (ξ * t) =
      w * (∫ t in a..b, Real.cos (ξ * t)) + ∫ t in a..b, (A.f2 t - w) * Real.cos (ξ * t) := by
    have hc1 : Continuous (fun t => w * Real.cos (ξ * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun t => (A.f2 t - w) * Real.cos (ξ * t)) :=
      (A.c2.sub continuous_const).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
    congr 1; ext t; ring
  rw [hsplit, hftc]
  suffices hrem : ∫ t in a..b, (A.f2 t - w) * Real.cos (ξ * t) ≤ hw * (b - a) + b3 * (b - a) ^ 2 / 4 by linarith
  have hpt : ∀ t ∈ Set.Icc a b, (A.f2 t - w) * Real.cos (ξ * t) ≤ hw + b3 * |t - m| := by
    intro t ht
    have hlip : ‖A.f2 t - A.f2 m‖ ≤ b3 * ‖t - m‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (A.d3 x).hasDerivWithinAt)
        (fun x hx => by simpa [Real.norm_eq_abs] using h3 x hx)
        (convex_Icc a b) hm_mem ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    have hdiff : |A.f2 t - w| ≤ hw + b3 * |t - m| := by
      calc |A.f2 t - w| = |(A.f2 t - A.f2 m) + (A.f2 m - w)| := by ring_nf
        _ ≤ |A.f2 t - A.f2 m| + |A.f2 m - w| := abs_add_le _ _
        _ ≤ b3 * |t - m| + hw := add_le_add hlip hmid
        _ = hw + b3 * |t - m| := add_comm _ _
    have hcos : |Real.cos (ξ * t)| ≤ 1 := Real.abs_cos_le_one _
    calc (A.f2 t - w) * Real.cos (ξ * t)
        ≤ |(A.f2 t - w) * Real.cos (ξ * t)| := le_abs_self _
      _ = |A.f2 t - w| * |Real.cos (ξ * t)| := abs_mul _ _
      _ ≤ |A.f2 t - w| * 1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |A.f2 t - w| := mul_one _
      _ ≤ hw + b3 * |t - m| := hdiff
  have hc_lhs : Continuous (fun t => (A.f2 t - w) * Real.cos (ξ * t)) :=
    (A.c2.sub continuous_const).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hc_rhs : Continuous (fun t => hw + b3 * |t - m|) :=
    continuous_const.add (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hmono : ∫ t in a..b, (A.f2 t - w) * Real.cos (ξ * t) ≤ ∫ t in a..b, (hw + b3 * |t - m|) :=
    intervalIntegral.integral_mono_on hab (hc_lhs.intervalIntegrable a b) (hc_rhs.intervalIntegrable a b) hpt
  refine hmono.trans_eq ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc_rhs.intervalIntegrable a m) (hc_rhs.intervalIntegrable m b)]
  have hleft : ∫ t in a..m, (hw + b3 * |t - m|) = ∫ t in a..m, (hw + b3 * (m - t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ham] at ht
    dsimp only
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring
  have hright : ∫ t in m..b, (hw + b3 * |t - m|) = ∫ t in m..b, (hw + b3 * (t - m)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hmb] at ht
    dsimp only
    rw [abs_of_nonneg (by linarith [ht.1])]
  rw [hleft, hright]
  have i1 : ∫ t in a..m, (hw + b3 * (m - t)) =
      (hw * m - b3 * (m - m) ^ 2 / 2) - (hw * a - b3 * (m - a) ^ 2 / 2) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => hw * t - b3 * (m - t) ^ 2 / 2) (f' := fun t => hw + b3 * (m - t))
      (fun x _ => by
        have hd1 : HasDerivAt (fun t => hw * t) hw x := by simpa using (hasDerivAt_id x).const_mul hw
        have hsub : HasDerivAt (fun t => m - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub m
        have hd2 := ((hsub.pow 2).const_mul b3).div_const 2
        exact (hd1.sub hd2).congr_deriv (by ring))
      ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a m)
  have i2 : ∫ t in m..b, (hw + b3 * (t - m)) =
      (hw * b + b3 * (b - m) ^ 2 / 2) - (hw * m + b3 * (m - m) ^ 2 / 2) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => hw * t + b3 * (t - m) ^ 2 / 2) (f' := fun t => hw + b3 * (t - m))
      (fun x _ => by
        have hd1 : HasDerivAt (fun t => hw * t) hw x := by simpa using (hasDerivAt_id x).const_mul hw
        have hsub : HasDerivAt (fun t => t - m) 1 x := (hasDerivAt_id x).sub_const m
        have hd2 := ((hsub.pow 2).const_mul b3).div_const 2
        exact (hd1.add hd2).congr_deriv (by ring))
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable m b)
  rw [i1, i2, hm_def]
  ring

lemma sum_sin_diff (N : ℕ) (hN : 0 < N) (w : ℕ → ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ j ∈ range N, w j * (g (j + 1) - g j) =
      (∑ k ∈ range (N - 1), (w k - w (k + 1)) * g (k + 1)) + w (N - 1) * g N := by
  cases N with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    clear hN
    induction n with
    | zero => simp [hg0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-! ### Part 4: Degree-13 Taylor bound for Real.sin and interval sin evaluator -/

noncomputable def sinPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, y => sinPoly n y + (-1 : ℝ) ^ n * y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

noncomputable def cosPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, y => cosPoly n y + (-1 : ℝ) ^ n * y ^ (2 * n) / ((2 * n).factorial : ℝ)

lemma sinPoly_zero (n : ℕ) : sinPoly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sinPoly, ih]

lemma cosPoly_zero_succ (n : ℕ) : cosPoly (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [cosPoly]
  | succ n ih =>
    rw [cosPoly, ih]
    have h0 : (0 : ℝ) ^ (2 * (n + 1)) = 0 := zero_pow (by omega)
    rw [h0]
    ring

lemma hasDerivAt_sinPoly (n : ℕ) (y : ℝ) : HasDerivAt (sinPoly (n + 1)) (cosPoly (n + 1) y) y := by
  induction n with
  | zero =>
    have hfun : sinPoly 1 = fun x : ℝ => x := by
      ext x; simp [sinPoly]
    have hval : cosPoly 1 y = 1 := by simp [cosPoly]
    rw [hfun, hval]
    exact hasDerivAt_id y
  | succ n ih =>
    have hterm : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 1) * y ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) y := by
      have hp := ((hasDerivAt_pow (2 * (n + 1) + 1) y).const_mul ((-1 : ℝ) ^ (n + 1))).div_const ((2 * (n + 1) + 1).factorial : ℝ)
      refine hp.congr_deriv ?_
      have hfac : ((2 * (n + 1) + 1).factorial : ℝ) = ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * (n + 1))
      have hne1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * (n + 1)).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]
      simp only [Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    have hfun : sinPoly (n + 1 + 1) = fun x => sinPoly (n + 1) x +
        (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := rfl
    rw [hfun, cosPoly]
    exact ih.add hterm

lemma hasDerivAt_cosPoly (n : ℕ) (y : ℝ) : HasDerivAt (cosPoly (n + 1)) (-sinPoly n y) y := by
  induction n with
  | zero =>
    have hfun : cosPoly 1 = fun _ : ℝ => (1 : ℝ) := by
      ext x; simp [cosPoly]
    have hval : -sinPoly 0 y = 0 := by simp [sinPoly]
    rw [hfun, hval]
    exact hasDerivAt_const y 1
  | succ n ih =>
    have hterm : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
        (-((-1 : ℝ) ^ n * y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) y := by
      have hp := ((hasDerivAt_pow (2 * (n + 1)) y).const_mul ((-1 : ℝ) ^ (n + 1))).div_const ((2 * (n + 1)).factorial : ℝ)
      refine hp.congr_deriv ?_
      have hfac : ((2 * (n + 1)).factorial : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
        have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast; ring
      have hne1 : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
      have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [hfac, hexp, pow_succ]
      field_simp [hne1, hne2]
    have hfun : cosPoly (n + 1 + 1) = fun x => cosPoly (n + 1) x +
        (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := rfl
    rw [hfun]
    have hsum := ih.add hterm
    refine hsum.congr_deriv ?_
    simp only [sinPoly]
    ring

lemma integral_abs_pow_bound {f f' : ℝ → ℝ} {k : ℕ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hb : ∀ x, |f' x| ≤ |x| ^ k / (k.factorial : ℝ)) (y : ℝ) :
    |f y| ≤ |y| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hftc : f y = ∫ t in (0 : ℝ)..y, f' t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable 0 y)
    linarith [hf0]
  rw [hftc]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rcases le_total 0 y with hy | hy
  · have h1 : |∫ t in (0 : ℝ)..y, f' t| ≤ ∫ t in (0 : ℝ)..y, t ^ k / (k.factorial : ℝ) := by
      have habs : |∫ t in (0 : ℝ)..y, f' t| ≤ ∫ t in (0 : ℝ)..y, |f' t| :=
        intervalIntegral.abs_integral_le_integral_abs hy
      refine habs.trans (intervalIntegral.integral_mono_on hy (hc.abs.intervalIntegrable 0 y)
        (((continuous_pow k).div_const _).intervalIntegrable 0 y) fun t ht => ?_)
      have := hb t
      rwa [abs_of_nonneg ht.1] at this
    have h2 : ∫ t in (0 : ℝ)..y, t ^ k / (k.factorial : ℝ) = y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
        (f := fun t => t ^ (k + 1) / ((k + 1).factorial : ℝ))
        (f' := fun t => t ^ k / (k.factorial : ℝ))
        (fun x _ => by
          have hp := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
          refine hp.congr_deriv ?_
          rw [hfac]
          have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel]
          field_simp [hne1, hne2])
        (((continuous_pow k).div_const _).intervalIntegrable 0 y)
      rw [hftc1, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
    rw [h2] at h1
    rwa [abs_of_nonneg hy]
  · have hflip : |∫ t in (0 : ℝ)..y, f' t| = |∫ t in y..0, f' t| := by
      rw [intervalIntegral.integral_symm, abs_neg]
    rw [hflip]
    have h1 : |∫ t in y..0, f' t| ≤ ∫ t in y..0, (-t) ^ k / (k.factorial : ℝ) := by
      have habs : |∫ t in y..0, f' t| ≤ ∫ t in y..0, |f' t| :=
        intervalIntegral.abs_integral_le_integral_abs hy
      refine habs.trans (intervalIntegral.integral_mono_on hy (hc.abs.intervalIntegrable y 0)
        (((continuous_neg.pow k).div_const _).intervalIntegrable y 0) fun t ht => ?_)
      have := hb t
      rwa [abs_of_nonpos ht.2] at this
    have h2 : ∫ t in y..0, (-t) ^ k / (k.factorial : ℝ) = (-y) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hc0 : Continuous (fun t : ℝ => (-t) ^ k / (k.factorial : ℝ)) := (continuous_neg.pow k).div_const _
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := 0)
        (f := fun t => -((-t) ^ (k + 1) / ((k + 1).factorial : ℝ)))
        (f' := fun t => (-t) ^ k / (k.factorial : ℝ))
        (fun x _ => by
          have hp := (((hasDerivAt_neg x).pow (k + 1)).div_const ((k + 1).factorial : ℝ)).neg
          refine hp.congr_deriv ?_
          rw [hfac]
          have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel]
          field_simp [hne1, hne2])
        (hc0.intervalIntegrable y 0)
      rw [hftc2]
      simp [zero_pow (Nat.succ_ne_zero k)]
    rw [h2] at h1
    rwa [abs_of_nonpos hy]

lemma sin_cos_taylor_bound (n : ℕ) :
    (∀ y : ℝ, |Real.cos y - cosPoly n y| ≤ |y| ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
    (∀ y : ℝ, |Real.sin y - sinPoly n y| ≤ |y| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
  induction n with
  | zero =>
    constructor
    · intro y; simp [cosPoly, Real.abs_cos_le_one]
    · intro y
      have h := integral_abs_pow_bound (f := fun x => Real.sin x - 0) (f' := fun x => Real.cos x) (k := 0)
        (by simp) (fun x => by simpa using Real.hasDerivAt_sin x) Real.continuous_cos
        (fun x => by simp [Real.abs_cos_le_one]) y
      simpa [sinPoly] using h
  | succ n ih =>
    have hcos : ∀ y : ℝ, |Real.cos y - cosPoly (n + 1) y| ≤ |y| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      intro y
      have h := integral_abs_pow_bound (f := fun x => Real.cos x - cosPoly (n + 1) x)
        (f' := fun x => -(Real.sin x - sinPoly n x)) (k := 2 * n + 1)
        (by simp [cosPoly_zero_succ])
        (fun x => by
          have hd := (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPoly n x)
          exact hd.congr_deriv (by ring))
        (by
          have : Continuous (sinPoly n) := by
            cases n with
            | zero => exact continuous_const
            | succ m => exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sinPoly m t).continuousAt
          exact (Real.continuous_sin.sub this).neg)
        (fun x => by rw [abs_neg]; exact ih.2 x) y
      simpa [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using h
    refine ⟨hcos, ?_⟩
    intro y
    have h := integral_abs_pow_bound (f := fun x => Real.sin x - sinPoly (n + 1) x)
      (f' := fun x => Real.cos x - cosPoly (n + 1) x) (k := 2 * (n + 1))
      (by simp [sinPoly_zero])
      (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPoly n x))
      (Real.continuous_cos.sub (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cosPoly n t).continuousAt))
      hcos y
    exact h

noncomputable def sinPoly7Horner (y : ℝ) : ℝ :=
  y * (1 - y * y * (1 / 6) * (1 - y * y * (1 / 20) * (1 - y * y * (1 / 42) *
    (1 - y * y * (1 / 72) * (1 - y * y * (1 / 110) * (1 - y * y * (1 / 156)))))))

lemma sinPoly7_eq_horner (y : ℝ) : sinPoly 7 y = sinPoly7Horner y := by
  simp only [sinPoly, sinPoly7Horner, Nat.factorial]
  norm_num
  ring

def piIv : Iv := ⟨fdiv (3141592 * SI) 1000000, cdiv (3141593 * SI) 1000000⟩
def twoPiIv : Iv := piIv.add piIv

lemma mem_twoPiIv : Iv.mem (2 * Real.pi) twoPiIv := by
  have hpi : Iv.mem Real.pi piIv :=
    iv_mem_ofRat_range (by decide) (by decide)
      (by have := Real.pi_gt_d6; norm_num; linarith)
      (by have := Real.pi_lt_d6; norm_num; linarith)
  have hadd := iv_mem_add hpi hpi
  simpa only [two_mul, twoPiIv] using hadd

def ivInv156 : Iv := Iv.ofRat 1 156
def ivInv110 : Iv := Iv.ofRat 1 110
def ivInv72  : Iv := Iv.ofRat 1 72
def ivInv42  : Iv := Iv.ofRat 1 42
def ivInv20  : Iv := Iv.ofRat 1 20
def ivInv6   : Iv := Iv.ofRat 1 6
def ivOne    : Iv := Iv.ofInt 1

def ivSin (X : Iv) : Iv :=
  let q : ℤ := fdiv (X.lo + X.hi + 2 * piIv.lo) (4 * piIv.lo)
  let Y := X.sub (twoPiIv.scaleInt q)
  if Y.absMax ≤ 3500000 then
    let Y2 := Y.mul Y
    let a6 := ivOne.sub (Y2.mul ivInv156)
    let a5 := ivOne.sub ((Y2.mul ivInv110).mul a6)
    let a4 := ivOne.sub ((Y2.mul ivInv72).mul a5)
    let a3 := ivOne.sub ((Y2.mul ivInv42).mul a4)
    let a2 := ivOne.sub ((Y2.mul ivInv20).mul a3)
    let a1 := ivOne.sub ((Y2.mul ivInv6).mul a2)
    let res := Y.mul a1
    ⟨max (-SI) (res.lo - 100), min SI (res.hi + 100)⟩
  else ⟨-SI, SI⟩

lemma iv_mem_sin {x : ℝ} {X : Iv} (hx : Iv.mem x X) : Iv.mem (Real.sin x) (ivSin X) := by
  unfold ivSin
  set q : ℤ := fdiv (X.lo + X.hi + 2 * piIv.lo) (4 * piIv.lo)
  set Y : Iv := X.sub (twoPiIv.scaleInt q)
  set y : ℝ := x - (q : ℝ) * (2 * Real.pi)
  have hsin_eq : Real.sin x = Real.sin y := (Real.sin_sub_int_mul_two_pi x q).symm
  have hsin_bounds := Real.abs_sin_le_one y
  rw [abs_le] at hsin_bounds
  rw [hsin_eq]
  dsimp only
  split_ifs with hbound
  · set Y2 : Iv := Y.mul Y
    set a6 : Iv := ivOne.sub (Y2.mul ivInv156)
    set a5 : Iv := ivOne.sub ((Y2.mul ivInv110).mul a6)
    set a4 : Iv := ivOne.sub ((Y2.mul ivInv72).mul a5)
    set a3 : Iv := ivOne.sub ((Y2.mul ivInv42).mul a4)
    set a2 : Iv := ivOne.sub ((Y2.mul ivInv20).mul a3)
    set a1 : Iv := ivOne.sub ((Y2.mul ivInv6).mul a2)
    set res : Iv := Y.mul a1
    have hY : Iv.mem y Y := iv_mem_sub hx (iv_mem_scaleInt q mem_twoPiIv)
    have hY2 : Iv.mem (y * y) Y2 := iv_mem_mul hY hY
    have h1 : Iv.mem (1 : ℝ) ivOne := by simpa [ivOne] using iv_mem_ofInt 1
    have hr156 : Iv.mem ((1 : ℝ) / 156) ivInv156 := by simpa [ivInv156] using iv_mem_ofRat (p := 1) (q := 156) (by decide)
    have hr110 : Iv.mem ((1 : ℝ) / 110) ivInv110 := by simpa [ivInv110] using iv_mem_ofRat (p := 1) (q := 110) (by decide)
    have hr72 : Iv.mem ((1 : ℝ) / 72) ivInv72 := by simpa [ivInv72] using iv_mem_ofRat (p := 1) (q := 72) (by decide)
    have hr42 : Iv.mem ((1 : ℝ) / 42) ivInv42 := by simpa [ivInv42] using iv_mem_ofRat (p := 1) (q := 42) (by decide)
    have hr20 : Iv.mem ((1 : ℝ) / 20) ivInv20 := by simpa [ivInv20] using iv_mem_ofRat (p := 1) (q := 20) (by decide)
    have hr6 : Iv.mem ((1 : ℝ) / 6) ivInv6 := by simpa [ivInv6] using iv_mem_ofRat (p := 1) (q := 6) (by decide)
    have ha6 := iv_mem_sub h1 (iv_mem_mul hY2 hr156)
    have ha5 := iv_mem_sub h1 (iv_mem_mul (iv_mem_mul hY2 hr110) ha6)
    have ha4 := iv_mem_sub h1 (iv_mem_mul (iv_mem_mul hY2 hr72) ha5)
    have ha3 := iv_mem_sub h1 (iv_mem_mul (iv_mem_mul hY2 hr42) ha4)
    have ha2 := iv_mem_sub h1 (iv_mem_mul (iv_mem_mul hY2 hr20) ha3)
    have ha1 := iv_mem_sub h1 (iv_mem_mul (iv_mem_mul hY2 hr6) ha2)
    have hres : Iv.mem (sinPoly 7 y) res := by
      rw [sinPoly7_eq_horner]
      exact iv_mem_mul hY ha1
    have htay : |Real.sin y - sinPoly 7 y| ≤ |y| ^ 15 / ((15 : ℕ).factorial : ℝ) := (sin_cos_taylor_bound 7).2 y
    have hm : |y| ≤ (3500000 : ℝ) / SR := by
      have h1' := Iv.abs_le_absMax hY
      have hbR : (Y.absMax : ℝ) ≤ (3500000 : ℝ) := by exact_mod_cast hbound
      exact h1'.trans (div_le_div_of_nonneg_right hbR SR_pos.le)
    have hrem_le : |y| ^ 15 / ((15 : ℕ).factorial : ℝ) ≤ (100 : ℝ) / SR := by
      have hpow : |y| ^ 15 ≤ ((3500000 : ℝ) / SR) ^ 15 := pow_le_pow_left₀ (abs_nonneg y) hm 15
      refine (div_le_div_of_nonneg_right hpow (by positivity)).trans ?_
      norm_num [Nat.factorial]
    rw [abs_le] at htay
    simp only [Iv.mem] at hres ⊢
    constructor
    · have hcast : ((max (-SI) (res.lo - 100) : ℤ) : ℝ) = max ((-SI : ℤ) : ℝ) (((res.lo - 100 : ℤ) : ℝ)) := by
        push_cast; rfl
      rw [hcast, ← max_div_div_right SR_pos.le]
      apply max_le
      · push_cast; rw [SI_cast, neg_div, div_self SR_pos.ne']; exact hsin_bounds.1
      · push_cast; rw [sub_div]; linarith [hres.1, htay.1, hrem_le]
    · have hcast : ((min SI (res.hi + 100) : ℤ) : ℝ) = min ((SI : ℤ) : ℝ) (((res.hi + 100 : ℤ) : ℝ)) := by
        push_cast; rfl
      rw [hcast, ← min_div_div_right SR_pos.le]
      apply le_min
      · rw [SI_cast, div_self SR_pos.ne']; exact hsin_bounds.2
      · push_cast; rw [add_div]; linarith [hres.2, htay.2, hrem_le]
  · simp only [Iv.mem]
    push_cast
    rw [SI_cast, neg_div, div_self SR_pos.ne']
    exact hsin_bounds

/-! ### Part 5: The rationalized target profile F(t) as a C3Fun and its interval jet evaluator -/

noncomputable def F_C3 (a u : ℝ) (ha : 0 < a) : C3Fun :=
  let a2 := a ^ 2
  let t2 := C3Fun.id.mul C3Fun.id
  let r2 := (C3Fun.const a2).add t2
  have hr2_pos : ∀ t, 0 < r2.f0 t := fun t => by
    show 0 < a ^ 2 + t * t
    nlinarith
  have hr2_ne : ∀ t, r2.f0 t ≠ 0 := fun t => (hr2_pos t).ne'
  let r := r2.sqrt hr2_pos
  let R := C3Fun.const (Real.sqrt (1 + a2))
  let Rplusr := R.add r
  have hRpr_ne : ∀ t, Rplusr.f0 t ≠ 0 := fun t => by
    show Real.sqrt (1 + a ^ 2) + Real.sqrt (a ^ 2 + t * t) ≠ 0
    have h1 : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 ≤ Real.sqrt (a ^ 2 + t * t) := Real.sqrt_nonneg _
    linarith
  let diff := ((C3Fun.const 1).sub t2).mul (Rplusr.inv hRpr_ne)
  let fac := (C3Fun.const 1).add ((C3Fun.const (u * a2 * (1 / 2))).mul (r2.inv hr2_ne))
  let g := diff.mul fac
  let g2 := g.mul g
  let beta := (1 + u)⁻¹
  let lin := (C3Fun.const 1).sub ((C3Fun.const beta).mul C3Fun.id)
  lin.mul g2

lemma F_C3_eq (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    (F_C3 a ((m : ℝ)⁻¹) ha).f0 t =
      (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
          (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [F_C3, C3Fun.mul, C3Fun.sub, C3Fun.add, C3Fun.const, C3Fun.id, C3Fun.sqrt, C3Fun.inv]
  have hb : (1 + (m : ℝ)⁻¹)⁻¹ = (m : ℝ) / ((m : ℝ) + 1) := by field_simp [hm0, hm1]
  have hfac : (m : ℝ)⁻¹ * a ^ 2 * (1 / 2) * (a ^ 2 + t * t)⁻¹ = a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)) := by
    have hr : a ^ 2 + t ^ 2 ≠ 0 := by nlinarith
    rw [show t * t = t ^ 2 by ring]
    field_simp [hm0, hr]
  have hrat : (1 - t * t) * (Real.sqrt (1 + a ^ 2) + Real.sqrt (a ^ 2 + t * t))⁻¹ =
      Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2) := by
    rw [show t * t = t ^ 2 by ring, ← div_eq_mul_inv]
    have hsum_pos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (a ^ 2 + t ^ 2) := by
      have h1 : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 ≤ Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_nonneg _
      linarith
    rw [div_eq_iff hsum_pos.ne']
    have h1 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [h1, h2]
  rw [hb, hfac, hrat]
  ring

lemma F_C3_f0_one (a u : ℝ) (ha : 0 < a) : (F_C3 a u ha).f0 1 = 0 := by
  simp only [F_C3, C3Fun.mul, C3Fun.sub, C3Fun.add, C3Fun.const, C3Fun.id, C3Fun.sqrt, C3Fun.inv]
  ring

lemma F_C3_f1_one (a u : ℝ) (ha : 0 < a) : (F_C3 a u ha).f1 1 = 0 := by
  simp only [F_C3, C3Fun.mul, C3Fun.sub, C3Fun.add, C3Fun.const, C3Fun.id, C3Fun.sqrt, C3Fun.inv]
  ring

def evalFJet (tIv aIv uIv : Iv) : Option IvJet := do
  let a2 := aIv.mul aIv
  let t2 := (IvJet.id tIv).mul (IvJet.id tIv)
  let r2 := (IvJet.const a2).add t2
  let r ← r2.sqrt
  let Rval ← ((Iv.ofInt 1).add a2).sqrt
  let R := IvJet.const Rval
  let RprInv ← (R.add r).inv
  let diff := ((IvJet.const (Iv.ofInt 1)).sub t2).mul RprInv
  let r2inv ← r2.inv
  let fac := (IvJet.const (Iv.ofInt 1)).add ((IvJet.const ((uIv.mul a2).mul (Iv.ofRat 1 2))).mul r2inv)
  let g := diff.mul fac
  let g2 := g.mul g
  let beta ← ((Iv.ofInt 1).add uIv).inv
  let lin := (IvJet.const (Iv.ofInt 1)).sub ((IvJet.const beta).mul (IvJet.id tIv))
  pure (lin.mul g2)

lemma evalFJet_sound {a u t : ℝ} (ha : 0 < a) {tIv aIv uIv : Iv} {J : IvJet}
    (ht : Iv.mem t tIv) (haIv : Iv.mem a aIv) (huIv : Iv.mem u uIv)
    (heval : evalFJet tIv aIv uIv = some J) :
    IvJet.mem (F_C3 a u ha) t J := by
  unfold evalFJet at heval
  have ha2 : Iv.mem (a ^ 2) (aIv.mul aIv) := by
    rw [sq]; exact iv_mem_mul haIv haIv
  have ht2 : IvJet.mem (C3Fun.id.mul C3Fun.id) t ((IvJet.id tIv).mul (IvJet.id tIv)) :=
    jet_mem_mul (jet_mem_id ht) (jet_mem_id ht)
  have hr2 : IvJet.mem ((C3Fun.const (a ^ 2)).add (C3Fun.id.mul C3Fun.id)) t
      ((IvJet.const (aIv.mul aIv)).add ((IvJet.id tIv).mul (IvJet.id tIv))) :=
    jet_mem_add (jet_mem_const ha2) ht2
  cases hr_eq : ((IvJet.const (aIv.mul aIv)).add ((IvJet.id tIv).mul (IvJet.id tIv))).sqrt with
  | none => simp [hr_eq] at heval
  | some rJ =>
    cases hR_eq : ((Iv.ofInt 1).add (aIv.mul aIv)).sqrt with
    | none => simp [hr_eq, hR_eq] at heval
    | some Rval =>
      cases hRpr_eq : ((IvJet.const Rval).add rJ).inv with
      | none => simp [hr_eq, hR_eq, hRpr_eq] at heval
      | some RprInvJ =>
        cases hinv_eq : ((IvJet.const (aIv.mul aIv)).add ((IvJet.id tIv).mul (IvJet.id tIv))).inv with
        | none => simp [hr_eq, hR_eq, hRpr_eq, hinv_eq] at heval
        | some r2invJ =>
          cases hbeta_eq : ((Iv.ofInt 1).add uIv).inv with
          | none => simp [hr_eq, hR_eq, hRpr_eq, hinv_eq, hbeta_eq] at heval
          | some betaIv =>
            simp [hr_eq, hR_eq, hRpr_eq, hinv_eq, hbeta_eq] at heval
            subst heval
            have h1 : Iv.mem (1 : ℝ) (Iv.ofInt 1) := by simpa using iv_mem_ofInt 1
            have hhalf : Iv.mem ((1 : ℝ) / 2) (Iv.ofRat 1 2) := by simpa using iv_mem_ofRat (p := 1) (q := 2) (by decide)
            have hr_mem := jet_mem_sqrt (fun s => by show 0 < a ^ 2 + s * s; nlinarith) hr2 hr_eq
            have hR_mem : Iv.mem (Real.sqrt (1 + a ^ 2)) Rval := iv_mem_sqrt (iv_mem_add h1 ha2) hR_eq
            have hRpr_mem := jet_mem_add (jet_mem_const hR_mem) hr_mem
            have hRprInv_mem := jet_mem_inv (fun s => by
              show Real.sqrt (1 + a ^ 2) + Real.sqrt (a ^ 2 + s * s) ≠ 0
              have h1' : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have h2' : 0 ≤ Real.sqrt (a ^ 2 + s * s) := Real.sqrt_nonneg _
              linarith) hRpr_mem hRpr_eq
            have hdiff_mem := jet_mem_mul (jet_mem_sub (jet_mem_const h1) ht2) hRprInv_mem
            have hr2inv_mem := jet_mem_inv (fun s => by show a ^ 2 + s * s ≠ 0; nlinarith) hr2 hinv_eq
            have hfac_mem := jet_mem_add (jet_mem_const h1)
              (jet_mem_mul (jet_mem_const (iv_mem_mul (iv_mem_mul huIv ha2) hhalf)) hr2inv_mem)
            have hg_mem := jet_mem_mul hdiff_mem hfac_mem
            have hg2_mem := jet_mem_mul hg_mem hg_mem
            have hbeta_mem : Iv.mem (1 + u)⁻¹ betaIv := iv_mem_inv (iv_mem_add h1 huIv) hbeta_eq
            have hlin_mem := jet_mem_sub (jet_mem_const h1) (jet_mem_mul (jet_mem_const hbeta_mem) (jet_mem_id ht))
            exact jet_mem_mul hlin_mem hg2_mem

/-! ### Part 6: Concrete certificate checker and soundness -/

def N_t : ℕ := 32
def K_xi : ℕ := 72
def aIv_H1 : Iv := ⟨fdiv (1 * SI) 5, cdiv (851 * SI) 4096⟩
def uIv_30 : Iv := ⟨0, cdiv SI 30⟩

structure CellData where
  w : ℤ
  hw : ℤ
  b3 : ℤ
deriving DecidableEq, Inhabited

def buildCell (aIv uIv : Iv) (N j : ℕ) : Option CellData := do
  let midIv := Iv.ofRat (2 * (j : ℤ) + 1) (2 * (N : ℤ))
  let cellIv : Iv := ⟨fdiv ((j : ℤ) * SI) (N : ℤ), cdiv (((j + 1 : ℕ) : ℤ) * SI) (N : ℤ)⟩
  let jm ← evalFJet midIv aIv uIv
  let jt ← evalFJet cellIv aIv uIv
  let w := fdiv (jm.v2.lo + jm.v2.hi) 2
  let hw := max (jm.v2.hi - w) (w - jm.v2.lo)
  let b3 := jt.v3.absMax
  pure ⟨w, hw, b3⟩

def buildCellsAux (aIv uIv : Iv) (N : ℕ) : ℕ → Option (List CellData)
  | 0 => some []
  | k + 1 =>
    match buildCellsAux aIv uIv N k, buildCell aIv uIv N k with
    | some rest, some c => some (rest ++ [c])
    | _, _ => none

def getCell (cells : List CellData) (j : ℕ) : CellData := cells.getD j default

def diffCoeff (cells : List CellData) (N k : ℕ) : ℤ :=
  if k + 1 < N then
    (getCell cells k).w - (getCell cells (k + 1)).w
  else
    (getCell cells (N - 1)).w

def sumNatAux (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumNatAux f k + f k

def allNatAux (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allNatAux p k && p k

def checkBand (aIv uIv : Iv) (N K : ℕ) : Bool :=
  match evalFJet (Iv.ofInt 0) aIv uIv, evalFJet (Iv.ofInt 1) aIv uIv, buildCellsAux aIv uIv N N with
  | some j0, some j1, some cells =>
    if 0 < N ∧ 0 < K then
      let c0 : ℤ := -j0.v1.hi
      let M2 : ℤ := j1.v2.absMax
      let M3 : ℤ := sumNatAux (fun j => cdiv (getCell cells j).b3 (N : ℤ)) N
      let err : ℤ := sumNatAux (fun j =>
        cdiv (getCell cells j).hw (N : ℤ) + cdiv (getCell cells j).b3 (4 * (N : ℤ) * (N : ℤ))) N
      let coef : ℤ := c0 - err
      let L : ℤ := (if 0 ≤ coef then coef else -coef) +
        sumNatAux (fun k =>
          let dk := diffCoeff cells N k
          let adk := if 0 ≤ dk then dk else -dk
          cdiv (adk * ((k + 1 : ℕ) : ℤ)) (N : ℤ)) N
      let tailOK : Bool := decide (0 < c0) && decide (50 * (M2 + M3) ≤ c0 * (157 + 25 * (K : ℤ)))
      let xiStart : ℤ := fdiv (157 * SI) 50
      let hStep : ℤ := SI / 2
      let lip : ℤ := cdiv (L * (SI / 4 + 2)) SI
      let gridOK : Bool := allNatAux (fun r =>
        let xm : ℤ := xiStart + (r : ℤ) * hStep + SI / 4
        let val0 : ℤ := fdiv (coef * xm) SI
        let sumHi : ℤ := sumNatAux (fun k =>
          let dk := diffCoeff cells N k
          let arg : Iv := ⟨fdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ), cdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ)⟩
          let sv := ivSin arg
          let prod := (Iv.mk dk dk).mul sv
          prod.hi) N
        decide (0 ≤ val0 - sumHi - lip)) K
      tailOK && gridOK
    else false
  | _, _, _ => false

def gridCheckRange (cells : List CellData) (N : ℕ) (coef lip : ℤ) (r0 len : ℕ) : Bool :=
  let xiStart : ℤ := fdiv (157 * SI) 50
  let hStep : ℤ := SI / 2
  allNatAux (fun off =>
    let r := r0 + off
    let xm : ℤ := xiStart + (r : ℤ) * hStep + SI / 4
    let val0 : ℤ := fdiv (coef * xm) SI
    let sumHi : ℤ := sumNatAux (fun k =>
      let dk := diffCoeff cells N k
      let arg : Iv := ⟨fdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ), cdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ)⟩
      let sv := ivSin arg
      let prod := (Iv.mk dk dk).mul sv
      prod.hi) N
    decide (0 ≤ val0 - sumHi - lip)) len

lemma sumNatAux_eq_sum (f : ℕ → ℤ) (n : ℕ) :
    ((sumNatAux f n : ℤ) : ℝ) = ∑ k ∈ range n, ((f k : ℤ) : ℝ) := by
  induction n with
  | zero => simp [sumNatAux]
  | succ k ih =>
    simp only [sumNatAux, Finset.sum_range_succ, Int.cast_add, ih]

lemma allNatAux_iff (p : ℕ → Bool) (n : ℕ) :
    allNatAux p n = true ↔ ∀ r < n, p r = true := by
  induction n with
  | zero => simp [allNatAux]
  | succ k ih =>
    simp only [allNatAux, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact h1 r hlt
      · exact h2
    · intro h
      exact ⟨fun r hr => h r (Nat.lt_succ_of_lt hr), h k (Nat.lt_succ_self k)⟩

lemma getCell_append_singleton (l : List CellData) (c : CellData) (j : ℕ) :
    getCell (l ++ [c]) j = if j < l.length then getCell l j else if j = l.length then c else default := by
  unfold getCell
  by_cases h1 : j < l.length
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : j = l.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · have hgt : l.length + 1 ≤ j := by omega
      have hlen : (l ++ [c]).length ≤ j := by simpa using hgt
      simp [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma buildCellsAux_spec {aIv uIv : Iv} {N k : ℕ} {cells : List CellData}
    (h : buildCellsAux aIv uIv N k = some cells) :
    cells.length = k ∧ ∀ j < k, buildCell aIv uIv N j = some (getCell cells j) := by
  induction k generalizing cells with
  | zero =>
    simp [buildCellsAux] at h
    subst h
    exact ⟨rfl, fun j hj => by omega⟩
  | succ k ih =>
    unfold buildCellsAux at h
    cases hrest : buildCellsAux aIv uIv N k with
    | none => simp [hrest] at h
    | some rest =>
      cases hc : buildCell aIv uIv N k with
      | none => simp [hrest, hc] at h
      | some c =>
        simp [hrest, hc] at h
        subst h
        obtain ⟨hlen, hspec⟩ := ih hrest
        constructor
        · simp [hlen]
        · intro j hj
          rw [getCell_append_singleton, hlen]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simp [hlt]; exact hspec j hlt
          · simp [hc]

lemma buildCell_sound {a u : ℝ} (ha : 0 < a) {aIv uIv : Iv} (haIv : Iv.mem a aIv) (huIv : Iv.mem u uIv)
    {N j : ℕ} (hN : 0 < N) {c : CellData} (hc : buildCell aIv uIv N j = some c) :
    |(F_C3 a u ha).f2 (((j : ℝ) / (N : ℝ) + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / 2) - (c.w : ℝ) / SR| ≤ (c.hw : ℝ) / SR ∧
    ∀ t ∈ Set.Icc ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)), |(F_C3 a u ha).f3 t| ≤ (c.b3 : ℝ) / SR := by
  unfold buildCell at hc
  set midIv := Iv.ofRat (2 * (j : ℤ) + 1) (2 * (N : ℤ))
  set cellIv : Iv := ⟨fdiv ((j : ℤ) * SI) (N : ℤ), cdiv (((j + 1 : ℕ) : ℤ) * SI) (N : ℤ)⟩
  cases hjm : evalFJet midIv aIv uIv with
  | none => simp [hjm] at hc
  | some jm =>
    cases hjt : evalFJet cellIv aIv uIv with
    | none => simp [hjm, hjt] at hc
    | some jt =>
      simp [hjm, hjt] at hc
      subst hc
      have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have h2NposZ : (0 : ℤ) < 2 * (N : ℤ) := by omega
      have hmid_eq : ((j : ℝ) / (N : ℝ) + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / 2 =
          ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / ((2 * (N : ℤ) : ℤ) : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hNne]
        ring
      have hmid_mem : Iv.mem (((j : ℝ) / (N : ℝ) + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / 2) midIv := by
        rw [hmid_eq]
        exact iv_mem_ofRat h2NposZ
      have hm_jet := evalFJet_sound ha hmid_mem haIv huIv hjm
      constructor
      · have hv2 := hm_jet.2.2.1
        set w := fdiv (jm.v2.lo + jm.v2.hi) 2
        have h1Z : jm.v2.hi - w ≤ max (jm.v2.hi - w) (w - jm.v2.lo) := le_max_left _ _
        have h2Z : w - jm.v2.lo ≤ max (jm.v2.hi - w) (w - jm.v2.lo) := le_max_right _ _
        have h1R : (jm.v2.hi : ℝ) - (w : ℝ) ≤ ((max (jm.v2.hi - w) (w - jm.v2.lo) : ℤ) : ℝ) := by exact_mod_cast h1Z
        have h2R : (w : ℝ) - (jm.v2.lo : ℝ) ≤ ((max (jm.v2.hi - w) (w - jm.v2.lo) : ℤ) : ℝ) := by exact_mod_cast h2Z
        rw [abs_le]
        constructor
        · have hlo : ((w : ℝ) - ((max (jm.v2.hi - w) (w - jm.v2.lo) : ℤ) : ℝ)) / SR ≤ (jm.v2.lo : ℝ) / SR :=
            div_le_div_of_nonneg_right (by linarith) SR_pos.le
          rw [sub_div] at hlo
          linarith [hv2.1]
        · have hhi : (jm.v2.hi : ℝ) / SR ≤ ((w : ℝ) + ((max (jm.v2.hi - w) (w - jm.v2.lo) : ℤ) : ℝ)) / SR :=
            div_le_div_of_nonneg_right (by linarith) SR_pos.le
          rw [add_div] at hhi
          linarith [hv2.2]
      · intro t ht
        have ht_mem : Iv.mem t cellIv := by
          apply iv_mem_ofRat_range hNposZ hNposZ
          · simpa using ht.1
          · simpa using ht.2
        have ht_jet := evalFJet_sound ha ht_mem haIv huIv hjt
        exact Iv.abs_le_absMax ht_jet.2.2.2

lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (f' := Real.cos)
    (s := Set.univ) (x := y) (y := x) (C := 1)
    (fun z _ => (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

lemma phi_lip (coef L : ℝ) (N : ℕ) (hN : 0 < N) (d : ℕ → ℝ)
    (hL : |coef| + ∑ k ∈ range N, |d k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ L) (x y : ℝ) :
    |(coef * x - ∑ k ∈ range N, d k * Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) -
     (coef * y - ∑ k ∈ range N, d k * Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ)))| ≤ L * |x - y| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrew : (coef * x - ∑ k ∈ range N, d k * Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) -
      (coef * y - ∑ k ∈ range N, d k * Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) =
      coef * (x - y) + ∑ k ∈ range N, (-d k) * (Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
    have hs : ∑ k ∈ range N, (-d k) * (Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) =
        (∑ k ∈ range N, d k * Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) -
        (∑ k ∈ range N, d k * Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    ring
  rw [hrew]
  calc |coef * (x - y) + ∑ k ∈ range N, (-d k) * (Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ)))|
      ≤ |coef * (x - y)| + |∑ k ∈ range N, (-d k) * (Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ)))| := abs_add_le _ _
    _ ≤ |coef| * |x - y| + ∑ k ∈ range N, |(-d k) * (Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ)))| := by
        rw [abs_mul]
        exact add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ |coef| * |x - y| + ∑ k ∈ range N, |d k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * |x - y| := by
        apply add_le_add (le_refl _)
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_neg]
        have hsin := abs_sin_sub_le (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))
        have harg : |x * ((k + 1 : ℕ) : ℝ) / (N : ℝ) - y * ((k + 1 : ℕ) : ℝ) / (N : ℝ)| =
            (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * |x - y| := by
          rw [show x * ((k + 1 : ℕ) : ℝ) / (N : ℝ) - y * ((k + 1 : ℕ) : ℝ) / (N : ℝ) =
              (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * (x - y) by ring, abs_mul,
              abs_of_nonneg (by positivity)]
        rw [harg] at hsin
        calc |d k| * |Real.sin (x * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) - Real.sin (y * ((k + 1 : ℕ) : ℝ) / (N : ℝ))|
            ≤ |d k| * ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) * |x - y|) := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          _ = |d k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * |x - y| := by ring
    _ = (|coef| + ∑ k ∈ range N, |d k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ))) * |x - y| := by
        rw [← Finset.sum_mul, add_mul]
    _ ≤ L * |x - y| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)

lemma checkBand_sound {aIv uIv : Iv} {N K : ℕ} (hchk : checkBand aIv uIv N K = true)
    {a u ξ : ℝ} (ha : 0 < a) (haIv : Iv.mem a aIv) (huIv : Iv.mem u uIv) (hξ : 157 / 50 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (F_C3 a u ha).f0 t * Real.cos (ξ * t) := by
  unfold checkBand at hchk
  cases hj0 : evalFJet (Iv.ofInt 0) aIv uIv with
  | none => simp [hj0] at hchk
  | some j0 =>
    cases hj1 : evalFJet (Iv.ofInt 1) aIv uIv with
    | none => simp [hj0, hj1] at hchk
    | some j1 =>
      cases hcells : buildCellsAux aIv uIv N N with
      | none => simp [hj0, hj1, hcells] at hchk
      | some cells =>
        simp only [hj0, hj1, hcells] at hchk
        by_cases hNK : 0 < N ∧ 0 < K
        swap
        · simp [hNK] at hchk
        rw [if_pos hNK] at hchk
        obtain ⟨hN, hK⟩ := hNK
        obtain ⟨_, hcell_spec⟩ := buildCellsAux_spec hcells
        set F := F_C3 a u ha
        have hF10 : F.f0 1 = 0 := F_C3_f0_one a u ha
        have hF11 : F.f1 1 = 0 := F_C3_f1_one a u ha
        have hξpos : 0 < ξ := by linarith
        have hξne : ξ ≠ 0 := hξpos.ne'
        have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h4N2Z : (0 : ℤ) < 4 * (N : ℤ) * (N : ℤ) := by nlinarith
        -- Extract jet bounds at 0 and 1
        have h0_jet := evalFJet_sound ha (by simpa using iv_mem_ofInt 0) haIv huIv hj0
        have h1_jet := evalFJet_sound ha (by simpa using iv_mem_ofInt 1) haIv huIv hj1
        set c0 : ℤ := -j0.v1.hi
        set M2 : ℤ := j1.v2.absMax
        set M3 : ℤ := sumNatAux (fun j => cdiv (getCell cells j).b3 (N : ℤ)) N
        set err : ℤ := sumNatAux (fun j =>
          cdiv (getCell cells j).hw (N : ℤ) + cdiv (getCell cells j).b3 (4 * (N : ℤ) * (N : ℤ))) N
        set coef : ℤ := c0 - err
        set L : ℤ := (if 0 ≤ coef then coef else -coef) +
          sumNatAux (fun k =>
            let dk := diffCoeff cells N k
            let adk := if 0 ≤ dk then dk else -dk
            cdiv (adk * ((k + 1 : ℕ) : ℤ)) (N : ℤ)) N
        set xiStart : ℤ := fdiv (157 * SI) 50
        set hStep : ℤ := SI / 2
        set lip : ℤ := cdiv (L * (SI / 4 + 2)) SI
        have hboth : (decide (0 < c0) && decide (50 * (M2 + M3) ≤ c0 * (157 + 25 * (K : ℤ)))) = true ∧
            allNatAux (fun r =>
              let xm : ℤ := xiStart + (r : ℤ) * hStep + SI / 4
              let val0 : ℤ := fdiv (coef * xm) SI
              let sumHi : ℤ := sumNatAux (fun k =>
                let dk := diffCoeff cells N k
                let arg : Iv := ⟨fdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ), cdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ)⟩
                let sv := ivSin arg
                let prod := (Iv.mk dk dk).mul sv
                prod.hi) N
              decide (0 ≤ val0 - sumHi - lip)) K = true := by
          simpa [Bool.and_eq_true] using hchk
        have htail := hboth.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
        obtain ⟨hc0_pos, htail_ineq⟩ := htail
        have hgrid := (allNatAux_iff _ K).mp hboth.2
        have hc0_le : (c0 : ℝ) / SR ≤ -F.f1 0 := by
          have h := h0_jet.2.1.2
          simp only [c0, Int.cast_neg, neg_div]
          linarith
        have hM2_ge : |F.f2 1| ≤ (M2 : ℝ) / SR := Iv.abs_le_absMax h1_jet.2.2.1
        have hcells_ok : ∀ j < N,
            |F.f2 (((j : ℝ) / (N : ℝ) + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / 2) - ((getCell cells j).w : ℝ) / SR| ≤
              ((getCell cells j).hw : ℝ) / SR ∧
            ∀ t ∈ Set.Icc ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)),
              |F.f3 t| ≤ ((getCell cells j).b3 : ℝ) / SR :=
          fun j hj => buildCell_sound ha haIv huIv hN (hcell_spec j hj)
        -- Case split on Xi_top = (157 + 25*K) / 50
        rcases le_total (((157 + 25 * (K : ℤ) : ℤ) : ℝ) / 50) ξ with hlarge | hsmall
        · -- Case 1: Tail xi >= (157 + 25*K) / 50 via 3x IBP
          suffices hmul : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, F.f0 t * Real.cos (ξ * t) by
            nlinarith [sq_pos_of_pos hξpos]
          rw [ibp3 F hF10 hF11 hξne]
          have hF3_int : |∫ t in (0 : ℝ)..1, F.f3 t * Real.sin (ξ * t)| ≤ (M3 : ℝ) / SR := by
            have hc_sin : Continuous (fun t => F.f3 t * Real.sin (ξ * t)) :=
              F.c3.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
            rw [integral_split_N _ hc_sin N hN]
            calc |∑ j ∈ range N, ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
                    F.f3 t * Real.sin (ξ * t)|
                ≤ ∑ j ∈ range N, |∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
                    F.f3 t * Real.sin (ξ * t)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ range N, ((cdiv (getCell cells j).b3 (N : ℤ) : ℤ) : ℝ) / SR := by
                  apply Finset.sum_le_sum
                  intro j hj
                  rw [Finset.mem_range] at hj
                  have hb3 := (hcells_ok j hj).2
                  have hle_ab : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
                    apply div_le_div_of_nonneg_right _ hNposR.le
                    push_cast; linarith
                  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := (j : ℝ) / (N : ℝ)) (b := ((j + 1 : ℕ) : ℝ) / (N : ℝ))
                    (C := ((getCell cells j).b3 : ℝ) / SR)
                    (f := fun t => F.f3 t * Real.sin (ξ * t))
                    (fun t ht => by
                      rw [Set.uIoc_of_le hle_ab] at ht
                      rw [Real.norm_eq_abs, abs_mul]
                      calc |F.f3 t| * |Real.sin (ξ * t)|
                          ≤ |F.f3 t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
                        _ = |F.f3 t| := mul_one _
                        _ ≤ ((getCell cells j).b3 : ℝ) / SR := hb3 t ⟨le_of_lt ht.1, ht.2⟩)
                  rw [Real.norm_eq_abs] at hbound
                  have hlen : |((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
                    rw [← sub_div]
                    push_cast
                    rw [show (j : ℝ) + 1 - (j : ℝ) = 1 by ring, abs_of_pos (by positivity)]
                  rw [hlen] at hbound
                  refine hbound.trans ?_
                  have hcd := div_le_cdiv (a := (getCell cells j).b3) hNposZ
                  have hdiv := div_le_div_of_nonneg_right hcd SR_pos.le
                  refine le_trans ?_ hdiv
                  apply le_of_eq
                  push_cast
                  field_simp [SR_pos.ne', hNposR.ne']
              _ = (M3 : ℝ) / SR := by
                  rw [← Finset.sum_div, sumNatAux_eq_sum]
          have hterm1 : F.f2 1 * (Real.sin ξ / ξ) ≤ ((M2 : ℝ) / SR) / ξ := by
            have h1 : |F.f2 1 * (Real.sin ξ / ξ)| ≤ ((M2 : ℝ) / SR) / ξ := by
              rw [abs_mul, abs_div, abs_of_pos hξpos]
              have hsin := Real.abs_sin_le_one ξ
              have hM2_nn : (0 : ℝ) ≤ (M2 : ℝ) / SR := (abs_nonneg _).trans hM2_ge
              calc |F.f2 1| * (|Real.sin ξ| / ξ)
                  ≤ ((M2 : ℝ) / SR) * (1 / ξ) := mul_le_mul hM2_ge (div_le_div_of_nonneg_right hsin hξpos.le) (by positivity) hM2_nn
                _ = ((M2 : ℝ) / SR) / ξ := by ring
            exact (le_abs_self _).trans h1
          have hterm2 : -(((M3 : ℝ) / SR) / ξ) ≤ (∫ t in (0 : ℝ)..1, F.f3 t * Real.sin (ξ * t)) / ξ := by
            rw [abs_le] at hF3_int
            have := div_le_div_of_nonneg_right hF3_int.1 hξpos.le
            simpa [neg_div] using this
          have htailR : (50 : ℝ) * ((M2 : ℝ) + (M3 : ℝ)) ≤ (c0 : ℝ) * ((157 + 25 * (K : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast htail_ineq
          have hc0_posR : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc0_pos
          have hkey : ((M2 : ℝ) / SR + (M3 : ℝ) / SR) / ξ ≤ (c0 : ℝ) / SR := by
            rw [div_le_iff₀ hξpos]
            have h1 : (M2 : ℝ) + (M3 : ℝ) ≤ (c0 : ℝ) * (((157 + 25 * (K : ℤ) : ℤ) : ℝ) / 50) := by linarith
            have h2 : (c0 : ℝ) * (((157 + 25 * (K : ℤ) : ℤ) : ℝ) / 50) ≤ (c0 : ℝ) * ξ :=
              mul_le_mul_of_nonneg_left hlarge hc0_posR.le
            have h3 : (M2 : ℝ) + (M3 : ℝ) ≤ (c0 : ℝ) * ξ := h1.trans h2
            rw [← add_div, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right h3 SR_pos.le
          have hsplit_div : ((M2 : ℝ) / SR) / ξ + ((M3 : ℝ) / SR) / ξ = ((M2 : ℝ) / SR + (M3 : ℝ) / SR) / ξ := by
            rw [add_div]
          linarith
        · -- Case 2: Compact band 157/50 <= xi <= (157 + 25*K) / 50 via midpoint MVT + 1D trig grid
          suffices hmul : 0 ≤ ξ ^ 3 * ∫ t in (0 : ℝ)..1, F.f0 t * Real.cos (ξ * t) by
            nlinarith [pow_pos hξpos 3]
          have hibp := ibp2 F hF10 hF11 hξne
          have hc_f2cos : Continuous (fun t => F.f2 t * Real.cos (ξ * t)) :=
            F.c2.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
          have hf2_ub : ∫ t in (0 : ℝ)..1, F.f2 t * Real.cos (ξ * t) ≤
              (∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ)) +
              (err : ℝ) / SR := by
            rw [integral_split_N _ hc_f2cos N hN]
            have hsum_le : ∑ j ∈ range N, ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
                  F.f2 t * Real.cos (ξ * t) ≤
                ∑ j ∈ range N, (((getCell cells j).w : ℝ) / SR *
                  ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ) +
                  (((cdiv (getCell cells j).hw (N : ℤ) : ℤ) : ℝ) +
                    ((cdiv (getCell cells j).b3 (4 * (N : ℤ) * (N : ℤ)) : ℤ) : ℝ)) / SR) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_range] at hj
              obtain ⟨hmid, hb3⟩ := hcells_ok j hj
              have hle_ab : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
                apply div_le_div_of_nonneg_right _ hNposR.le; push_cast; linarith
              have hcell := midpoint_cell_bound F hle_ab hξne hmid hb3
              have hdiff_ab : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                rw [← sub_div]; push_cast; ring
              rw [hdiff_ab] at hcell
              refine hcell.trans ?_
              apply add_le_add (le_refl _)
              have h1 := div_le_cdiv (a := (getCell cells j).hw) hNposZ
              have h2 := div_le_cdiv (a := (getCell cells j).b3) h4N2Z
              have h1' : ((getCell cells j).hw : ℝ) / SR * (1 / (N : ℝ)) ≤
                  ((cdiv (getCell cells j).hw (N : ℤ) : ℤ) : ℝ) / SR := by
                have := div_le_div_of_nonneg_right h1 SR_pos.le
                refine le_trans ?_ this
                apply le_of_eq; push_cast; field_simp [SR_pos.ne', hNposR.ne']
              have h2' : ((getCell cells j).b3 : ℝ) / SR * (1 / (N : ℝ)) ^ 2 / 4 ≤
                  ((cdiv (getCell cells j).b3 (4 * (N : ℤ) * (N : ℤ)) : ℤ) : ℝ) / SR := by
                have := div_le_div_of_nonneg_right h2 SR_pos.le
                refine le_trans ?_ this
                apply le_of_eq; push_cast; field_simp [SR_pos.ne', hNposR.ne']
              rw [add_div]
              linarith
            refine hsum_le.trans_eq ?_
            rw [Finset.sum_add_distrib, ← Finset.sum_div]
            congr 2
            simpa [err, Int.cast_add] using (sumNatAux_eq_sum (fun j =>
              cdiv (getCell cells j).hw (N : ℤ) + cdiv (getCell cells j).b3 (4 * (N : ℤ) * (N : ℤ))) N).symm
          -- Apply summation by parts on the sin differences
          set dR : ℕ → ℝ := fun k => ((diffCoeff cells N k : ℤ) : ℝ) / SR
          have hsbp : ξ * ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
              ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ) =
              ∑ k ∈ range N, dR k * Real.sin (ξ * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
            rw [Finset.mul_sum]
            have hsimp : ∑ j ∈ range N, ξ * (((getCell cells j).w : ℝ) / SR *
                ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ)) =
                ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                  (Real.sin (ξ * ((j + 1 : ℕ) : ℝ) / (N : ℝ)) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have h1 : ξ * (((getCell cells j).w : ℝ) / SR *
                  ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ)) =
                  ((getCell cells j).w : ℝ) / SR *
                  (Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) := by
                field_simp [hξne]
              rw [h1, mul_div_assoc]
            rw [hsimp]
            have hs := sum_sin_diff N hN (fun j => ((getCell cells j).w : ℝ) / SR)
              (fun k => Real.sin (ξ * ((k : ℝ) / (N : ℝ)))) (by simp)
            have hgoal_eq : ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                (Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) =
                (∑ k ∈ range (N - 1), (((getCell cells k).w : ℝ) / SR - ((getCell cells (k + 1)).w : ℝ) / SR) *
                  Real.sin (ξ * (((k + 1 : ℕ) : ℝ) / (N : ℝ)))) +
                ((getCell cells (N - 1)).w : ℝ) / SR * Real.sin (ξ * ((N : ℝ) / (N : ℝ))) := by
              simpa [mul_div_assoc] using hs
            have hlhs : ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                (Real.sin (ξ * ((j + 1 : ℕ) : ℝ) / (N : ℝ)) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) =
                ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                  (Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) := by
              refine Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc]
            rw [hlhs, hgoal_eq]
            cases N with
            | zero => omega
            | succ m =>
              simp only [Nat.add_sub_cancel]
              rw [Finset.sum_range_succ]
              congr 1
              · refine Finset.sum_congr rfl fun k hk => ?_
                rw [Finset.mem_range] at hk
                simp only [dR, diffCoeff, show k + 1 < m + 1 by omega, ↓reduceIte, Int.cast_sub, sub_div, mul_div_assoc]
              · simp only [dR, diffCoeff, show ¬ (m + 1 < m + 1) by omega, ↓reduceIte, Nat.add_sub_cancel, mul_div_assoc]
          -- Lower bound xi^3 * I by Phi(xi)
          have hphi_le : ((coef : ℝ) / SR) * ξ - ∑ k ∈ range N, dR k * Real.sin (ξ * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
              ξ ^ 3 * ∫ t in (0 : ℝ)..1, F.f0 t * Real.cos (ξ * t) := by
            have h3 : ξ ^ 3 * ∫ t in (0 : ℝ)..1, F.f0 t * Real.cos (ξ * t) =
                ξ * (ξ ^ 2 * ∫ t in (0 : ℝ)..1, F.f0 t * Real.cos (ξ * t)) := by ring
            rw [h3, hibp, ← hsbp]
            have hcoef_eq : (coef : ℝ) / SR = (c0 : ℝ) / SR - (err : ℝ) / SR := by
              simp only [coef, Int.cast_sub, sub_div]
            rw [hcoef_eq]
            have h1 : (c0 : ℝ) / SR - (err : ℝ) / SR -
                ∑ j ∈ range N, ((getCell cells j).w : ℝ) / SR *
                  ((Real.sin (ξ * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Real.sin (ξ * ((j : ℝ) / (N : ℝ)))) / ξ) ≤
                -F.f1 0 - ∫ t in (0 : ℝ)..1, F.f2 t * Real.cos (ξ * t) := by linarith [hc0_le, hf2_ub]
            have h2 := mul_le_mul_of_nonneg_left h1 hξpos.le
            linarith
          -- Pick grid index r < K
          set r : ℕ := min (K - 1) (Int.toNat ⌊2 * (ξ - 157 / 50)⌋)
          have hr_lt : r < K := by
            have : r ≤ K - 1 := min_le_left _ _
            omega
          set xm : ℤ := xiStart + (r : ℤ) * hStep + SI / 4
          set xmR : ℝ := (xm : ℝ) / SR
          -- Prove |xi - xmR| <= (SI/4 + 2) / SR
          have hdist : |ξ - xmR| ≤ ((SI / 4 + 2 : ℤ) : ℝ) / SR := by
            have h50 : (0 : ℤ) < 50 := by decide
            have hxiS_le := fdiv_le_div (a := 157 * SI) h50
            have hxiS_lt := div_lt_fdiv_add_one (a := 157 * SI) h50
            push_cast at hxiS_le hxiS_lt
            rw [SI_cast] at hxiS_le hxiS_lt
            have hxiS_lo : (xiStart : ℝ) / SR ≤ 157 / 50 := by
              have := div_le_div_of_nonneg_right hxiS_le SR_pos.le
              refine this.trans_eq ?_; field_simp [SR_pos.ne']
            have hxiS_hi : 157 / 50 - 1 / SR < (xiStart : ℝ) / SR := by
              have h1 : (157 * SR / 50 - 1) / SR < (xiStart : ℝ) / SR :=
                div_lt_div_of_pos_right (by linarith) SR_pos
              refine le_trans ?_ h1.le |>.lt_of_ne ?_
              · apply le_of_eq; field_simp [SR_pos.ne']
              · have : (157 * SR / 50 - 1) / SR = 157 / 50 - 1 / SR := by field_simp [SR_pos.ne']
                rw [this] at h1; exact ne_of_lt h1
            have hxm_eq : xmR = (xiStart : ℝ) / SR + (r : ℝ) / 2 + 1 / 4 := by
              simp only [xmR, xm, hStep, SI]
              norm_num
              ring
            have hfloor_nn : 0 ≤ ⌊2 * (ξ - 157 / 50)⌋ := Int.floor_nonneg.mpr (by linarith)
            have hr_lo : 157 / 50 + (r : ℝ) / 2 ≤ ξ := by
              have hr_le : (r : ℝ) ≤ (Int.toNat ⌊2 * (ξ - 157 / 50)⌋ : ℝ) := by
                exact_mod_cast min_le_right (K - 1) _
              have hfl : (Int.toNat ⌊2 * (ξ - 157 / 50)⌋ : ℝ) = (⌊2 * (ξ - 157 / 50)⌋ : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hfloor_nn
              have hfl_le : (⌊2 * (ξ - 157 / 50)⌋ : ℝ) ≤ 2 * (ξ - 157 / 50) := Int.floor_le _
              linarith
            have hr_hi : ξ ≤ 157 / 50 + ((r : ℝ) + 1) / 2 := by
              by_cases hcase : K - 1 ≤ Int.toNat ⌊2 * (ξ - 157 / 50)⌋
              · have hreq : r = K - 1 := min_eq_left hcase
                have hreqR : (r : ℝ) + 1 = (K : ℝ) := by
                  rw [hreq]; exact_mod_cast Nat.sub_add_cancel hK
                have hsmall' : ξ ≤ 157 / 50 + (K : ℝ) / 2 := by
                  push_cast at hsmall; linarith
                linarith
              · have hreq : r = Int.toNat ⌊2 * (ξ - 157 / 50)⌋ := min_eq_right (by omega)
                have hfl : (r : ℝ) = (⌊2 * (ξ - 157 / 50)⌋ : ℝ) := by
                  rw [hreq]; exact_mod_cast Int.toNat_of_nonneg hfloor_nn
                have hfl_gt : 2 * (ξ - 157 / 50) < (⌊2 * (ξ - 157 / 50)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
                linarith
            rw [abs_le, hxm_eq]
            have hbound_eq : ((SI / 4 + 2 : ℤ) : ℝ) / SR = 1 / 4 + 2 / SR := by
              simp only [SI]; norm_num
            rw [hbound_eq]
            constructor <;> linarith [SR_pos]
          -- Bound Lipschitz constant L
          have hL_ge : |(coef : ℝ) / SR| + ∑ k ∈ range N, |dR k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (L : ℝ) / SR := by
            have hcoef_abs : |(coef : ℝ) / SR| = ((if 0 ≤ coef then coef else -coef : ℤ) : ℝ) / SR := by
              rw [abs_div, abs_of_pos SR_pos]
              by_cases h : 0 ≤ coef
              · simp only [h, ↓reduceIte]; rw [abs_of_nonneg (by exact_mod_cast h)]
              · simp only [h, ↓reduceIte]; push_cast; rw [abs_of_neg (by exact_mod_cast (show coef < 0 by omega))]
            have hsum_le : ∑ k ∈ range N, |dR k| * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
                ((sumNatAux (fun k =>
                  let dk := diffCoeff cells N k
                  let adk := if 0 ≤ dk then dk else -dk
                  cdiv (adk * ((k + 1 : ℕ) : ℤ)) (N : ℤ)) N : ℤ) : ℝ) / SR := by
              rw [sumNatAux_eq_sum, Finset.sum_div]
              apply Finset.sum_le_sum
              intro k _
              set dk := diffCoeff cells N k
              set adk := if 0 ≤ dk then dk else -dk
              have hadk : |((dk : ℤ) : ℝ)| = (adk : ℝ) := by
                simp only [adk]
                by_cases h : 0 ≤ dk
                · simp only [h, ↓reduceIte]; exact abs_of_nonneg (by exact_mod_cast h)
                · simp only [h, ↓reduceIte]; push_cast; exact abs_of_neg (by exact_mod_cast (show dk < 0 by omega))
              have hcd := div_le_cdiv (a := adk * ((k + 1 : ℕ) : ℤ)) hNposZ
              have hdiv := div_le_div_of_nonneg_right hcd SR_pos.le
              refine le_trans ?_ hdiv
              have hdR_abs : |dR k| = (adk : ℝ) / SR := by
                simp only [dR, abs_div, abs_of_pos SR_pos]
                exact congrArg (· / SR) hadk
              rw [hdR_abs]
              apply le_of_eq
              push_cast
              field_simp [SR_pos.ne', hNposR.ne']
            simp only [L, Int.cast_add, add_div]
            linarith [hcoef_abs, hsum_le]
          have hL_nn : (0 : ℝ) ≤ (L : ℝ) / SR :=
            (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ => by positivity)).trans hL_ge
          have hlip_ge : (L : ℝ) / SR * |ξ - xmR| ≤ (lip : ℝ) / SR := by
            have hSI : (0 : ℤ) < SI := by decide
            have hcd := div_le_cdiv (a := L * (SI / 4 + 2)) hSI
            push_cast at hcd
            rw [SI_cast] at hcd
            have h1 : (L : ℝ) / SR * |ξ - xmR| ≤ (L : ℝ) / SR * (((SI / 4 + 2 : ℤ) : ℝ) / SR) :=
              mul_le_mul_of_nonneg_left hdist hL_nn
            refine h1.trans ?_
            have h2 := div_le_div_of_nonneg_right hcd SR_pos.le
            refine le_trans ?_ h2
            apply le_of_eq
            push_cast
            field_simp [SR_pos.ne']
          -- Evaluate grid point xmR using gridOK at r
          have hgrid_r := hgrid r hr_lt
          simp only [decide_eq_true_eq] at hgrid_r
          set val0 : ℤ := fdiv (coef * xm) SI
          set sumHi : ℤ := sumNatAux (fun k =>
            let dk := diffCoeff cells N k
            let arg : Iv := ⟨fdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ), cdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ)⟩
            let sv := ivSin arg
            let prod := (Iv.mk dk dk).mul sv
            prod.hi) N
          have hval0_le : (val0 : ℝ) / SR ≤ ((coef : ℝ) / SR) * xmR := by
            have hSI : (0 : ℤ) < SI := by decide
            have hf := fdiv_le_div (a := coef * xm) hSI
            push_cast at hf
            rw [SI_cast] at hf
            have h1 := div_le_div_of_nonneg_right hf SR_pos.le
            refine h1.trans_eq ?_
            simp only [xmR]
            field_simp [SR_pos.ne']
          have hsum_le_hi : ∑ k ∈ range N, dR k * Real.sin (xmR * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (sumHi : ℝ) / SR := by
            rw [sumNatAux_eq_sum, Finset.sum_div]
            apply Finset.sum_le_sum
            intro k _
            set dk := diffCoeff cells N k
            set arg : Iv := ⟨fdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ), cdiv (xm * ((k + 1 : ℕ) : ℤ)) (N : ℤ)⟩
            have harg_mem : Iv.mem (xmR * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) arg := by
              have h1 := fdiv_le_div (a := xm * ((k + 1 : ℕ) : ℤ)) hNposZ
              have h2 := div_le_cdiv (a := xm * ((k + 1 : ℕ) : ℤ)) hNposZ
              simp only [Iv.mem, arg, xmR]
              constructor
              · have := div_le_div_of_nonneg_right h1 SR_pos.le
                refine this.trans_eq ?_; push_cast; field_simp [SR_pos.ne', hNposR.ne']
              · have := div_le_div_of_nonneg_right h2 SR_pos.le
                refine le_trans ?_ this; apply le_of_eq; push_cast; field_simp [SR_pos.ne', hNposR.ne']
            have hsin_mem := iv_mem_sin harg_mem
            have hdk_mem : Iv.mem (dR k) (Iv.mk dk dk) := ⟨le_rfl, le_rfl⟩
            exact (iv_mem_mul hdk_mem hsin_mem).2
          have hphi_xm : (lip : ℝ) / SR ≤
              ((coef : ℝ) / SR) * xmR - ∑ k ∈ range N, dR k * Real.sin (xmR * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
            have hgR : (0 : ℝ) ≤ ((val0 - sumHi - lip : ℤ) : ℝ) := by exact_mod_cast hgrid_r
            have hgDiv : (0 : ℝ) ≤ ((val0 : ℝ) - (sumHi : ℝ) - (lip : ℝ)) / SR := by
              push_cast at hgR
              exact div_nonneg hgR SR_pos.le
            rw [sub_div, sub_div] at hgDiv
            linarith [hval0_le, hsum_le_hi]
          have hlip_phi := phi_lip ((coef : ℝ) / SR) ((L : ℝ) / SR) N hN dR hL_ge ξ xmR
          rw [abs_le] at hlip_phi
          linarith [hphi_le, hphi_xm, hlip_phi.1, hlip_ge]

def aIv_1 : Iv := ⟨fdiv (4709 * SI) 4096, cdiv (5078 * SI) 4096⟩
def aIv_2 : Iv := ⟨fdiv (5078 * SI) 4096, cdiv (5447 * SI) 4096⟩
def aIv_3 : Iv := ⟨fdiv (5447 * SI) 4096, cdiv (5816 * SI) 4096⟩
def aIv_4 : Iv := ⟨fdiv (5816 * SI) 4096, cdiv (6184 * SI) 4096⟩
def aIv_5 : Iv := ⟨fdiv (6184 * SI) 4096, cdiv (6553 * SI) 4096⟩
def aIv_6 : Iv := ⟨fdiv (6553 * SI) 4096, cdiv (6921 * SI) 4096⟩
def aIv_7 : Iv := ⟨fdiv (6921 * SI) 4096, cdiv (7290 * SI) 4096⟩
def aIv_8 : Iv := ⟨fdiv (7290 * SI) 4096, cdiv (3829 * SI) 2048⟩

set_option maxRecDepth 100000 in
theorem cert_1_ok : checkBand aIv_1 uIv_30 16 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_2_ok : checkBand aIv_2 uIv_30 16 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_3_ok : checkBand aIv_3 uIv_30 16 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_4_ok : checkBand aIv_4 uIv_30 16 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_5_ok : checkBand aIv_5 uIv_30 16 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_6_ok : checkBand aIv_6 uIv_30 16 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_7_ok : checkBand aIv_7 uIv_30 16 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_8_ok : checkBand aIv_8 uIv_30 16 29 = true := by decide +kernel

theorem H4_proved :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 4709 / 4096 ≤ a → a ≤ 3829 / 2048 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
          (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 * Real.cos (ξ * t) := by
  intro m hm a ha1 ha2 ξ hξ
  have ha : 0 < a := by linarith
  have huIv : Iv.mem ((m : ℝ)⁻¹) uIv_30 := by
    have hmR : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv_le : (m : ℝ)⁻¹ ≤ (1 : ℝ) / 30 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hmR
    have hinv_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    have h2 := iv_mem_ofRat (p := 1) (q := 30) (by decide)
    refine ⟨?_, hinv_le.trans (by simpa [uIv_30, Iv.ofRat] using h2.2)⟩
    simp only [uIv_30, Int.cast_zero, zero_div]
    exact hinv_nn
  have hcongr : (fun t => (F_C3 a ((m : ℝ)⁻¹) ha).f0 t * Real.cos (ξ * t)) =
      (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
          (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 * Real.cos (ξ * t)) := by
    ext t
    rw [F_C3_eq m hm a ha t]
  rw [← hcongr]
  rcases le_total a (5078 / 4096) with h1 | h1
  · exact checkBand_sound cert_1_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (5447 / 4096) with h2 | h2
  · exact checkBand_sound cert_2_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (5816 / 4096) with h3 | h3
  · exact checkBand_sound cert_3_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (6184 / 4096) with h4 | h4
  · exact checkBand_sound cert_4_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (6553 / 4096) with h5 | h5
  · exact checkBand_sound cert_5_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (6921 / 4096) with h6 | h6
  · exact checkBand_sound cert_6_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  rcases le_total a (7290 / 4096) with h7 | h7
  · exact checkBand_sound cert_7_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ
  · exact checkBand_sound cert_8_ok ha (iv_mem_ofRat_range (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)) huIv hξ

end OMA_MO234062_H3R1H4

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H1_R1_H3_R1.H4 := OMA_MO234062_H3R1H4.H4_proved
