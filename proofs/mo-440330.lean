import OMAStatements.S_mo_440330
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Crux
∀ (K : Type) (F : FieldData K) (d : Nat) (x₀ y₀ : K),
  (x₀ ≠ F.zero ∨ y₀ ≠ F.zero) →
  ∀ f : BinaryForm K (d + 1), evalForm F f x₀ y₀ = F.zero →
    ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x₀ y₀ q i
-/

open OMA.S_mo_440330
open scoped BigOperators

private noncomputable abbrev asField {K : Type} (F : FieldData K) : Field K := by
  classical
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  refine Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul ?_ ?_ F.left_distrib ⟨F.one, F.zero, F.one_ne_zero⟩
  · intro x hx
    change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
    rw [if_neg (show x ≠ F.zero from hx)]
    exact F.mul_inv_cancel x hx
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    exact if_pos rfl

private theorem pow_eq {K : Type} (F : FieldData K) (x : K) (n : Nat) :
    letI := asField F
    powK F x n = x ^ n := by
  let _ := asField F
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powK, ih, pow_succ']
    rfl

private theorem sum_eq {K : Type} (F : FieldData K) {n : Nat} (g : Fin n → K) :
    letI := asField F
    sumFin F g = ∑ i, g i := by
  let _ := asField F
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

private theorem eval_eq {K : Type} (F : FieldData K) {d : Nat}
    (f : BinaryForm K d) (x y : K) :
    letI := asField F
    evalForm F f x y = ∑ i : Fin (d + 1), f i * (x ^ (d - i.val) * y ^ i.val) := by
  let _ := asField F
  simp only [evalForm, sum_eq, pow_eq]
  rfl

private def mulCoeff {K : Type} [Field K] {d : Nat}
    (x y : K) (q : BinaryForm K d) (i : Fin (d + 2)) : K :=
  y * Fin.lastCases 0 q i - x * Fin.cases 0 q i

private theorem coeff_zero {K : Type} [Field K] {d : Nat}
    (x y : K) (q : BinaryForm K d) :
    mulCoeff x y q (0 : Fin (d + 1)).castSucc = y * q 0 := by
  rw [mulCoeff, Fin.lastCases_castSucc,
    show (0 : Fin (d + 1)).castSucc = 0 from rfl, Fin.cases_zero, mul_zero, sub_zero]

private theorem coeff_middle {K : Type} [Field K] {d : Nat}
    (x y : K) (q : BinaryForm K d) (i : Fin d) :
    mulCoeff x y q i.succ.castSucc = y * q i.succ - x * q i.castSucc := by
  rw [mulCoeff, Fin.lastCases_castSucc, Fin.castSucc_succ, Fin.cases_succ]

private theorem coeff_last {K : Type} [Field K] {d : Nat}
    (x y : K) (q : BinaryForm K d) :
    mulCoeff x y q (Fin.last (d + 1)) = -(x * q (Fin.last d)) := by
  rw [mulCoeff, Fin.lastCases_last, mul_zero, zero_sub,
    show Fin.last (d + 1) = (Fin.last d).succ from rfl, Fin.cases_succ]

private theorem coeff_eq {K : Type} (F : FieldData K) {d : Nat}
    (x y : K) (q : BinaryForm K d) (i : Fin (d + 2)) :
    letI := asField F
    mulLinear F x y q i = mulCoeff x y q i := by
  let _ := asField F
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coeff_last]
    simp only [mulLinear, Fin.val_last, Nat.succ_ne_zero, dite_false, dite_true]
    rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [coeff_zero]
      simp only [mulLinear, Fin.val_castSucc, Fin.val_zero]
      rfl
    · have hn : k.val + 1 ≠ d + 1 := by omega
      rw [coeff_middle]
      simp only [mulLinear, Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, dite_false, hn]
      rfl

-- The weighted sum through j has just the contribution from the current quotient coefficient.
private theorem prefix_eval {K : Type} [Field K] {d : Nat} (x y : K)
    (f : BinaryForm K (d + 1)) (q : BinaryForm K d)
    (hp : ∀ i : Fin (d + 1), f i.castSucc = mulCoeff x y q i.castSucc) (j : Fin (d + 1)) :
    (∑ i : Fin (j.val + 1), f ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩ *
      (x ^ (d + 1 - i.val) * y ^ i.val)) =
      q j * (x ^ (d + 1 - j.val) * y ^ (j.val + 1)) := by
  induction j using Fin.induction with
  | zero =>
    change (∑ i : Fin 1, f ⟨i.val, by have := i.isLt; omega⟩ *
      (x ^ (d + 1 - i.val) * y ^ i.val)) = q 0 * (x ^ (d + 1) * y ^ 1)
    rw [Fin.sum_univ_one]
    change f 0 * (x ^ (d + 1) * y ^ 0) = q 0 * (x ^ (d + 1) * y ^ 1)
    rw [show f 0 = y * q 0 from (hp 0).trans (coeff_zero x y q)]
    simp only [pow_zero, pow_one, mul_one]
    ring
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (j.castSucc.val + 1),
        f ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩ *
          (x ^ (d + 1 - i.val) * y ^ i.val)) +
        f j.succ.castSucc * (x ^ (d + 1 - (j.val + 1)) * y ^ (j.val + 1)) =
      q j.succ * (x ^ (d + 1 - (j.val + 1)) * y ^ (j.val + 1 + 1))
    rw [ih, hp, coeff_middle]
    simp only [Fin.val_castSucc]
    rw [show d + 1 - j.val = (d + 1 - (j.val + 1)) + 1 by omega, pow_succ x,
      pow_succ y (j.val + 1)]
    ring

private theorem eval_last {K : Type} [Field K] {d : Nat} (x y : K)
    (f : BinaryForm K (d + 1)) (q : BinaryForm K d)
    (hp : ∀ i : Fin (d + 1), f i.castSucc = mulCoeff x y q i.castSucc) :
    (∑ i : Fin (d + 2), f i * (x ^ (d + 1 - i.val) * y ^ i.val)) =
      (x * q (Fin.last d) + f (Fin.last (d + 1))) * y ^ (d + 1) := by
  rw [Fin.sum_univ_castSucc]
  have h := prefix_eval x y f q hp (Fin.last d)
  change (∑ i : Fin (d + 1), f i.castSucc * (x ^ (d + 1 - i.val) * y ^ i.val)) =
    q (Fin.last d) * (x ^ (d + 1 - d) * y ^ (d + 1)) at h
  simp only [Fin.val_castSucc]
  rw [h]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul,
    show d + 1 - d = 1 by omega, pow_one]
  ring

private theorem coeff_vanish {K : Type} [Field K] {d : Nat}
    (x y : K) (q : BinaryForm K d) :
    (∑ i : Fin (d + 2), mulCoeff x y q i * (x ^ (d + 1 - i.val) * y ^ i.val)) = 0 := by
  rw [eval_last x y (mulCoeff x y q) q (fun _ => rfl), coeff_last, add_neg_cancel, zero_mul]

private def synthetic {K : Type} [Field K] (f : Nat → K) (x y : K) : Nat → K
  | 0 => f 0 / y
  | i + 1 => (f (i + 1) + x * synthetic f x y i) / y

private theorem coeff_surj {K : Type} [Field K] {d : Nat} (x y : K)
    (hxy : x ≠ 0 ∨ y ≠ 0) (f : BinaryForm K (d + 1))
    (hf : (∑ i : Fin (d + 2), f i * (x ^ (d + 1 - i.val) * y ^ i.val)) = 0) :
    ∃ q : BinaryForm K d, ∀ i, f i = mulCoeff x y q i := by
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have hfirst : f 0 = 0 := by
      rw [Fin.sum_univ_succ] at hf
      simpa [Fin.val_succ, pow_succ, hx] using hf
    refine ⟨fun i => -f i.succ / x, fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simp [mulCoeff, hfirst]
    · simp only [mulCoeff, zero_mul, zero_sub, Fin.cases_succ]
      rw [mul_comm x, div_mul_cancel₀ _ hx, neg_neg]
  · let q : BinaryForm K d := fun i => synthetic (fun j => f (Fin.ofNat (d + 2) j)) x y i.val
    have hprefix (i : Fin (d + 1)) : f i.castSucc = mulCoeff x y q i.castSucc := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [coeff_zero]
        change f 0 = y * (f 0 / y)
        rw [mul_comm y, div_mul_cancel₀ _ hy]
      · rw [coeff_middle]
        change f j.castSucc.succ =
          y * ((f (Fin.ofNat (d + 2) (j.val + 1)) +
            x * synthetic (fun n => f (Fin.ofNat (d + 2) n)) x y j.val) / y) -
          x * synthetic (fun n => f (Fin.ofNat (d + 2) n)) x y j.val
        rw [← show (j.castSucc.succ : Fin (d + 2)).val = j.val + 1 from rfl,
          Fin.ofNat_val_eq_self, mul_comm y, div_mul_cancel₀ _ hy, add_sub_cancel_right]
    rw [eval_last x y f q hprefix] at hf
    have hlast : f (Fin.last (d + 1)) = mulCoeff x y q (Fin.last (d + 1)) := by
      rw [coeff_last]
      have hadd : x * q (Fin.last d) + f (Fin.last (d + 1)) = 0 :=
        (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hy)
      linear_combination hadd
    exact ⟨q, fun i => Fin.lastCases hlast hprefix i⟩

private theorem coeff_inj {K : Type} [Field K] {d : Nat} (x y : K)
    (hxy : x ≠ 0 ∨ y ≠ 0) (q₁ q₂ : BinaryForm K d)
    (h : ∀ i, mulCoeff x y q₁ i = mulCoeff x y q₂ i) (i : Fin (d + 1)) :
    q₁ i = q₂ i := by
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have hi := h i.succ
    simp only [mulCoeff, zero_mul, zero_sub, Fin.cases_succ, neg_inj] at hi
    exact mul_left_cancel₀ hx hi
  · induction i using Fin.induction with
    | zero =>
      have h0 := h (0 : Fin (d + 1)).castSucc
      simp only [coeff_zero] at h0
      exact mul_left_cancel₀ hy h0
    | succ i ih =>
      have hi := h i.succ.castSucc
      simp only [coeff_middle, ih] at hi
      apply mul_left_cancel₀ hy
      linear_combination hi

private theorem linear_factor {K : Type} (F : FieldData K) (d : Nat) (x y : K)
    (hxy : x ≠ F.zero ∨ y ≠ F.zero) :
    (∀ q : BinaryForm K d, evalForm F (mulLinear F x y q) x y = F.zero) ∧
    (∀ q₁ q₂ : BinaryForm K d,
      (∀ i, mulLinear F x y q₁ i = mulLinear F x y q₂ i) → ∀ j, q₁ j = q₂ j) ∧
    (∀ f : BinaryForm K (d + 1), evalForm F f x y = F.zero →
      ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x y q i) := by
  let _ := asField F
  refine ⟨?_, ?_, ?_⟩
  · intro q
    simp only [eval_eq, coeff_eq]
    exact coeff_vanish x y q
  · intro q₁ q₂ h
    simp only [coeff_eq] at h
    exact coeff_inj x y hxy q₁ q₂ h
  · intro f hf
    simp only [eval_eq] at hf
    simp only [coeff_eq]
    exact coeff_surj x y hxy f hf

private theorem sumNat_mul_right (n : Nat) (g : Nat → Nat) (a : Nat) :
    sumNat n (fun i => g i * a) = sumNat n g * a := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih, Nat.add_mul]

private theorem sumNat_pow_shift (q a n : Nat) :
    sumNat n (fun i => q ^ (a + i)) = q ^ a * geomSum q n := by
  induction n with
  | zero => simp [geomSum, sumNat]
  | succ n ih =>
    change sumNat n (fun i => q ^ (a + i)) + q ^ (a + n) = q ^ a * (geomSum q n + q ^ n)
    rw [ih, pow_add, Nat.mul_add]

private theorem geom_one (n : Nat) : geomSum 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat n (fun k => 1 ^ k) + 1 ^ n = n + 1
    rw [show sumNat n (fun k => 1 ^ k) = n from ih, one_pow]

private theorem weight_eq (d e q : Nat) :
    cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e := by
  have hrow (a : Nat) :
      sumNat d (fun b => sumNat e (fun c => q ^ ((1 - a) + b + c))) =
        q ^ (1 - a) * geomSum q d * geomSum q e := by
    simp_rw [sumNat_pow_shift]
    rw [sumNat_mul_right, sumNat_pow_shift]
  unfold cellWeightPoly
  simp only [sumNat]
  rw [hrow 0, hrow 1]
  norm_num
  ring

private theorem eval_line {K : Type} (F : FieldData K) (f : BinaryForm K 1) (x y : K) :
    letI := asField F
    evalForm F f x y = f 0 * x + f 1 * y := by
  let _ := asField F
  rw [eval_eq, Fin.sum_univ_two]
  norm_num [Fin.val_zero, Fin.val_one]

private theorem eval_quad {K : Type} (F : FieldData K) (f : BinaryForm K 2) (x y : K) :
    letI := asField F
    evalForm F f x y = f 0 * x ^ 2 + f 1 * (x * y) + f 2 * y ^ 2 := by
  let _ := asField F
  rw [eval_eq, Fin.sum_univ_three]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_ofNat]

private theorem minor0_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor0 F f g = f 1 * g 2 - f 2 * g 1 := rfl

private theorem minor1_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor1 F f g = f 2 * g 0 - f 0 * g 2 := rfl

private theorem minor2_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor2 F f g = f 0 * g 1 - f 1 * g 0 := rfl

private theorem resultant_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    res22 F f g = (minor1 F f g) ^ 2 - minor0 F f g * minor2 F f g := by
  let _ := asField F
  rw [pow_two]
  rfl

private theorem quadratic_coeffs {K : Type} (F : FieldData K) (x y : K)
    (u : BinaryForm K 1) :
    letI := asField F
    mulLinear F x y u 0 = y * u 0 ∧
    mulLinear F x y u 1 = y * u 1 - x * u 0 ∧
    mulLinear F x y u 2 = -(x * u 1) := by
  let _ := asField F
  exact ⟨rfl, rfl, rfl⟩

private theorem minors_mul {K : Type} (F : FieldData K) (x y : K)
    (u v : BinaryForm K 1) :
    let f := mulLinear F x y u
    let g := mulLinear F x y v
    let delta := subK F (F.mul (u 0) (v 1)) (F.mul (u 1) (v 0))
    minor0 F f g = F.mul delta (F.mul x x) ∧
    minor1 F f g = F.mul delta (F.mul x y) ∧
    minor2 F f g = F.mul delta (F.mul y y) := by
  let _ := asField F
  obtain ⟨hu₀, hu₁, hu₂⟩ := quadratic_coeffs F x y u
  obtain ⟨hv₀, hv₁, hv₂⟩ := quadratic_coeffs F x y v
  let delta : K := u 0 * v 1 - u 1 * v 0
  change minor0 F (mulLinear F x y u) (mulLinear F x y v) = delta * (x * x) ∧
    minor1 F (mulLinear F x y u) (mulLinear F x y v) = delta * (x * y) ∧
    minor2 F (mulLinear F x y u) (mulLinear F x y v) = delta * (y * y)
  simp only [minor0_eq, minor1_eq, minor2_eq, hu₀, hu₁, hu₂, hv₀, hv₁, hv₂, delta]
  exact ⟨by ring, by ring, by ring⟩

private theorem syl_resultant {K : Type} (F : FieldData K) (f g : BinaryForm K 2) (x y : K)
    (hxy : x ≠ F.zero ∨ y ≠ F.zero)
    (hf : evalForm F f x y = F.zero) (hg : evalForm F g x y = F.zero) :
    syl22Apply F f g (powK F x 3) (F.mul (powK F x 2) y)
        (F.mul x (powK F y 2)) (powK F y 3) = (F.zero, F.zero, F.zero, F.zero) ∧
      res22 F f g = F.zero := by
  let _ := asField F
  constructor
  · change evalForm F f x y = (0 : K) at hf
    change evalForm F g x y = (0 : K) at hg
    rw [eval_quad] at hf hg
    change (f 0 * powK F x 3 + f 1 * (powK F x 2 * y) + f 2 * (x * powK F y 2),
        f 0 * (powK F x 2 * y) + f 1 * (x * powK F y 2) + f 2 * powK F y 3,
        g 0 * powK F x 3 + g 1 * (powK F x 2 * y) + g 2 * (x * powK F y 2),
        g 0 * (powK F x 2 * y) + g 1 * (x * powK F y 2) + g 2 * powK F y 3) = (0, 0, 0, 0)
    simp only [pow_eq, Prod.mk.injEq]
    exact ⟨by linear_combination x * hf, by linear_combination y * hf,
      by linear_combination x * hg, by linear_combination y * hg⟩
  · obtain ⟨u, hu⟩ := (linear_factor F 1 x y hxy).2.2 f hf
    obtain ⟨v, hv⟩ := (linear_factor F 1 x y hxy).2.2 g hg
    rw [funext hu, funext hv, resultant_eq]
    obtain ⟨h₀, h₁, h₂⟩ := minors_mul F x y u v
    let delta : K := u 0 * v 1 - u 1 * v 0
    change minor0 F (mulLinear F x y u) (mulLinear F x y v) = delta * (x * x) at h₀
    change minor1 F (mulLinear F x y u) (mulLinear F x y v) = delta * (x * y) at h₁
    change minor2 F (mulLinear F x y u) (mulLinear F x y v) = delta * (y * y) at h₂
    rw [h₀, h₁, h₂]
    change (delta * (x * y)) ^ 2 - delta * (x * x) * (delta * (y * y)) = 0
    ring

private theorem gradient_iff {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hr : res22 F f g = F.zero) :
    res22GradZero F f g ↔
      (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) := by
  let _ := asField F
  let m := minor0 F f g
  let n := minor1 F f g
  let k := minor2 F f g
  have hres : n ^ 2 = m * k := sub_eq_zero.mp ((resultant_eq F f g).symm.trans hr)
  change (-((1 + 1) * n * g 2) - m * g 1 = 0 ∧ m * g 0 - k * g 2 = 0 ∧
    (1 + 1) * n * g 0 + k * g 1 = 0 ∧ (1 + 1) * n * f 2 + m * f 1 = 0 ∧
    k * f 2 - m * f 0 = 0 ∧ -((1 + 1) * n * f 0) - k * f 1 = 0) ↔
    (m = 0 ∧ n = 0 ∧ k = 0)
  constructor
  · rintro ⟨hg₂, _, hg₀, hf₂, _, hf₀⟩
    by_cases hm : m = 0
    · have hn : n = 0 := by simpa [hm] using hres
      refine ⟨hm, hn, ?_⟩
      by_contra hk
      have hg₁ : g 1 = 0 := by simpa [hn, hk] using hg₀
      have hf₁ : f 1 = 0 := by simpa [hn, hk] using hf₀
      apply hk
      change minor2 F f g = 0
      simp [minor2_eq, hf₁, hg₁]
    · exfalso
      apply hm
      -- The two derivative equations cancel the terms involving n.
      have h : m * m = 0 := calc
        m * m = m * (f 1 * g 2 - f 2 * g 1) := congrArg (m * ·) (minor0_eq F f g)
        _ = 0 := by linear_combination g 2 * hf₂ + f 2 * hg₂
      exact mul_self_eq_zero.mp h
  · rintro ⟨hm, hn, hk⟩
    simp [hm, hn, hk]

private theorem minors_projective {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hf : NonzeroForm F f) (hg : NonzeroForm F g) :
    (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) ↔
      ProjEqForm F f g := by
  let _ := asField F
  change (minor0 F f g = (0 : K) ∧ minor1 F f g = 0 ∧ minor2 F f g = 0) ↔ _
  simp only [minor0_eq, minor1_eq, minor2_eq, sub_eq_zero]
  constructor
  · rintro ⟨hm, hn, hk⟩
    have hcross (i j : Fin 3) : f i * g j = f j * g i := by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact hm | exact hm.symm | exact hn | exact hn.symm | exact hk | exact hk.symm
    obtain ⟨i, hi⟩ := hf
    let c := g i / f i
    have hcoeff (j) : g j = c * f j := by
      apply mul_left_cancel₀ (show f i ≠ (0 : K) from hi)
      calc
        f i * g j = f j * g i := hcross i j
        _ = f i * (c * f j) := by
          have hc : c * f i = g i := div_mul_cancel₀ _ hi
          rw [show f i * (c * f j) = f j * (c * f i) by ring, hc]
    refine ⟨c, ?_, hcoeff⟩
    intro hc
    change c = (0 : K) at hc
    obtain ⟨j, hj⟩ := hg
    apply hj
    change g j = (0 : K)
    rw [hcoeff, hc, zero_mul]
  · rintro ⟨c, _, hc⟩
    change ∀ i, g i = c * f i at hc
    simp only [hc]
    exact ⟨by ring, by ring, by ring⟩

private theorem minors_orthogonal {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    f 0 * minor0 F f g + f 1 * minor1 F f g + f 2 * minor2 F f g = 0 ∧
      g 0 * minor0 F f g + g 1 * minor1 F f g + g 2 * minor2 F f g = 0 := by
  let _ := asField F
  simp only [minor0_eq, minor1_eq, minor2_eq]
  exact ⟨by ring, by ring⟩

private theorem unique_root {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hr : res22 F f g = F.zero) (hgrad : ¬ res22GradZero F f g) :
    ∃ x₀ y₀ : K, (x₀ ≠ F.zero ∨ y₀ ≠ F.zero) ∧
      evalForm F f x₀ y₀ = F.zero ∧ evalForm F g x₀ y₀ = F.zero ∧
      ∀ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) →
        evalForm F f x y = F.zero → evalForm F g x y = F.zero → ProjEqP1 F x₀ y₀ x y := by
  let _ := asField F
  let m := minor0 F f g
  let n := minor1 F f g
  let k := minor2 F f g
  have hres : n ^ 2 = m * k := sub_eq_zero.mp ((resultant_eq F f g).symm.trans hr)
  have hnon : ¬ (m = 0 ∧ n = 0 ∧ k = 0) := fun h => hgrad ((gradient_iff F f g hr).mpr h)
  obtain ⟨hf, hg⟩ := minors_orthogonal F f g
  change f 0 * m + f 1 * n + f 2 * k = 0 at hf
  change g 0 * m + g 1 * n + g 2 * k = 0 at hg
  by_cases hm : m = 0
  · have hn : n = 0 := by simpa [hm] using hres
    have hk : k ≠ 0 := fun hk => hnon ⟨hm, hn, hk⟩
    have hf₂ : f 2 = 0 := by simpa [hm, hn, hk] using hf
    have hg₂ : g 2 = 0 := by simpa [hm, hn, hk] using hg
    refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · change evalForm F f (0 : K) 1 = 0
      simp [eval_quad, hf₂]
    · change evalForm F g (0 : K) 1 = 0
      simp [eval_quad, hg₂]
    · intro x y hxy hfx hgx
      change (0 : K) * y = 1 * x
      change evalForm F f x y = (0 : K) at hfx
      change evalForm F g x y = (0 : K) at hgx
      rw [eval_quad] at hfx hgx
      simp only [zero_mul, one_mul]
      symm
      by_contra hx
      by_cases hy : y = 0
      · subst y
        simp [hx] at hfx hgx
        apply hk
        change minor2 F f g = 0
        simp [minor2_eq, hfx, hgx]
      · have h : y * (k * x - n * y) = 0 := by
          dsimp only [k, n]
          rw [minor2_eq, minor1_eq]
          linear_combination f 0 * hgx - g 0 * hfx
        simp [hn, hk, hx, hy] at h
  · refine ⟨m, n, Or.inl hm, ?_, ?_, ?_⟩
    · change evalForm F f m n = 0
      rw [eval_quad, hres]
      linear_combination m * hf
    · change evalForm F g m n = 0
      rw [eval_quad, hres]
      linear_combination m * hg
    · intro x y hxy hfx hgx
      change x ≠ (0 : K) ∨ y ≠ 0 at hxy
      change evalForm F f x y = (0 : K) at hfx
      change evalForm F g x y = (0 : K) at hgx
      rw [eval_quad] at hfx hgx
      have hx : x ≠ 0 := by
        intro hx
        have hy := hxy.resolve_left (fun h => h hx)
        subst x
        simp [hy] at hfx hgx
        apply hm
        change minor0 F f g = 0
        simp [minor0_eq, hfx, hgx]
      change m * y = n * x
      apply mul_right_cancel₀ hx
      dsimp only [m, n]
      rw [minor0_eq, minor1_eq]
      linear_combination g 2 * hfx - f 2 * hgx

private theorem xy_example {K : Type} (F : FieldData K) :
    NonzeroForm F (formXY F) ∧ res22 F (formXY F) (formXY F) = F.zero ∧
    res22GradZero F (formXY F) (formXY F) ∧
    evalForm F (formXY F) F.one F.zero = F.zero ∧
    evalForm F (formXY F) F.zero F.one = F.zero ∧
    ¬ ProjEqP1 F F.one F.zero F.zero F.one := by
  let _ := asField F
  let p := formXY F
  have hp₀ : p 0 = 0 := rfl
  have hp₁ : p 1 = 1 := rfl
  have hp₂ : p 2 = 0 := rfl
  have hm : minor0 F p p = (0 : K) ∧ minor1 F p p = 0 ∧ minor2 F p p = 0 := by
    simp [minor0_eq, minor1_eq, minor2_eq, hp₀, hp₁, hp₂]
  have hr : res22 F p p = (0 : K) := by
    simp [resultant_eq, hm.1, hm.2.1]
  refine ⟨⟨1, ?_⟩, hr, (gradient_iff F p p hr).mpr hm, ?_, ?_, ?_⟩
  · change p 1 ≠ (0 : K)
    rw [hp₁]
    exact one_ne_zero
  · change evalForm F p (1 : K) 0 = 0
    simp [eval_quad, hp₀]
  · change evalForm F p (0 : K) 1 = 0
    simp [eval_quad, hp₂]
  · change ¬ ((1 : K) * 1 = 0 * 0)
    simp

private theorem line_root {K : Type} (F : FieldData K) (f : BinaryForm K 1) (x y : K) :
    evalForm F f x y = F.zero ↔ ProjEqP1 F (F.neg (f 1)) (f 0) x y := by
  let _ := asField F
  rw [eval_line]
  change (f 0 * x + f 1 * y = 0) ↔ -(f 1) * y = f 0 * x
  constructor <;> intro h <;> linear_combination -h

private theorem cross_symm {K : Type} [Field K] {a b c d : K} (h : a * d = b * c) :
    c * b = d * a := by
  simpa only [mul_comm] using h.symm

private theorem cross_trans {K : Type} [Field K] {a b x y c d : K}
    (hnz : x ≠ 0 ∨ y ≠ 0) (h₁ : a * y = b * x) (h₂ : x * d = y * c) :
    a * d = b * c := by
  rcases hnz with hx | hy
  · apply mul_left_cancel₀ hx
    linear_combination a * h₂ + c * h₁
  · apply mul_left_cancel₀ hy
    linear_combination d * h₁ + b * h₂

private theorem line_pairs {K : Type} (F : FieldData K) (r : Nat)
    (fs : Fin r → BinaryForm K 1) (hn : ∀ i, NonzeroForm F (fs i)) :
    (∃ i j : Fin r, i ≠ j ∧ ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
      evalForm F (fs i) x y = F.zero ∧ evalForm F (fs j) x y = F.zero) ↔
    (∃ i j : Fin r, i ≠ j ∧
      ProjEqP1 F (F.neg (fs i 1)) (fs i 0) (F.neg (fs j 1)) (fs j 0)) := by
  let _ := asField F
  constructor
  · rintro ⟨i, j, hij, x, y, hxy, hi, hj⟩
    have h₁ : -(fs i 1) * y = fs i 0 * x := (line_root F (fs i) x y).mp hi
    have h₂ : -(fs j 1) * y = fs j 0 * x := (line_root F (fs j) x y).mp hj
    exact ⟨i, j, hij, cross_trans hxy h₁ (cross_symm h₂)⟩
  · rintro ⟨i, j, hij, h⟩
    change -(fs i 1) * fs j 0 = fs i 0 * -(fs j 1) at h
    refine ⟨i, j, hij, -(fs i 1), fs i 0, ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hn i
      fin_cases k
      · exact Or.inr hk
      · exact Or.inl (neg_ne_zero.mpr hk)
    · exact (line_root F (fs i) (-(fs i 1)) (fs i 0)).mpr (mul_comm _ _)
    · exact (line_root F (fs j) (-(fs i 1)) (fs i 0)).mpr (cross_symm h)

theorem OMA.solution : type_of% @OMA.S_mo_440330.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K F d x y hxy
    exact linear_factor F d x y hxy
  · intro d e q
    refine ⟨weight_eq d e q, ?_⟩
    simpa [geom_one] using weight_eq d e 1
  · intro K F f g x y hxy hf hg
    exact syl_resultant F f g x y hxy hf hg
  · intro K F x y u v
    exact minors_mul F x y u v
  · intro K F f g hf hg hr
    exact ⟨gradient_iff F f g hr, minors_projective F f g hf hg⟩
  · intro K F f g _ _ hr hgrad
    exact unique_root F f g hr hgrad
  · intro K F
    exact xy_example F
  · intro K F r fs hn
    exact line_pairs F r fs hn
