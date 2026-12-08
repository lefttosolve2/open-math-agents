import OMAStatements.S_mo_283897
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

namespace MO283897

open OMA.S_mo_283897
open scoped BigOperators

universe u

/-! ### Section 1: Arithmetic of `R = PowerSeries ℂ` -/

private noncomputable def inv2 : R := PowerSeries.C (2⁻¹ : ℂ)

private lemma C_two_eq : PowerSeries.C (2 : ℂ) = (2 : R) := map_ofNat PowerSeries.C 2

private lemma two_mul_inv2 : (2 : R) * inv2 = 1 := by
  rw [← C_two_eq, inv2, ← map_mul]
  norm_num

private lemma inv2_mul_two : inv2 * (2 : R) = 1 := by
  rw [mul_comm, two_mul_inv2]

private lemma two_ne_zero_R : (2 : R) ≠ 0 := by
  intro h
  have := congrArg (fun x => x * inv2) h
  rw [two_mul_inv2, zero_mul] at this
  exact one_ne_zero this

private lemma X_ne_zero_R : (PowerSeries.X : R) ≠ 0 :=
  PowerSeries.X_ne_zero

private lemma coeff_zero_eq_const (f : R) : PowerSeries.coeff 0 f = PowerSeries.constantCoeff f :=
  PowerSeries.coeff_zero_eq_constantCoeff_apply f

private lemma isUnit_of_const_ne_zero {f : R} (hf : PowerSeries.constantCoeff f ≠ 0) :
    IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)

private lemma const_ne_zero_of_isUnit {f : R} (hf : IsUnit f) :
    PowerSeries.constantCoeff f ≠ 0 :=
  isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hf)

private lemma polar_symm {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) : Q.polarBilin x y = Q.polarBilin y x := by
  change Q (x + y) - Q x - Q y = Q (y + x) - Q y - Q x
  rw [add_comm x y]; ring

private lemma polar_self {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x : M) : Q.polarBilin x x = 2 * Q x := by
  change Q (x + x) - Q x - Q x = 2 * Q x
  have h : x + x = (2 : R) • x := (two_smul R x).symm
  rw [h, Q.map_smul]; ring

private lemma complex_exists_sq (c : ℂ) : ∃ a : ℂ, a * a = c := by
  set r : ℝ := Real.sqrt (c.re ^ 2 + c.im ^ 2)
  have hr_sq : r ^ 2 = c.re ^ 2 + c.im ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ge : |c.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c.im])
  have h1 : 0 ≤ (r + c.re) / 2 := by linarith [neg_abs_le c.re]
  have h2 : 0 ≤ (r - c.re) / 2 := by linarith [le_abs_self c.re]
  set x : ℝ := Real.sqrt ((r + c.re) / 2)
  set y : ℝ := if 0 ≤ c.im then Real.sqrt ((r - c.re) / 2) else -Real.sqrt ((r - c.re) / 2)
  refine ⟨⟨x, y⟩, ?_⟩
  have hx : x ^ 2 = (r + c.re) / 2 := Real.sq_sqrt h1
  have hy : y ^ 2 = (r - c.re) / 2 := by
    by_cases him : 0 ≤ c.im
    · simp only [y, him, ↓reduceIte]; exact Real.sq_sqrt h2
    · simp only [y, him, ↓reduceIte, neg_sq]; exact Real.sq_sqrt h2
  have hprod : Real.sqrt ((r + c.re) / 2) * Real.sqrt ((r - c.re) / 2) = |c.im| / 2 := by
    rw [← Real.sqrt_mul h1]
    have hmul : (r + c.re) / 2 * ((r - c.re) / 2) = (c.im / 2) ^ 2 := by nlinarith
    rw [hmul, Real.sqrt_sq_eq_abs, abs_div]
    norm_num
  apply Complex.ext
  · simp only [Complex.mul_re]; nlinarith
  · simp only [Complex.mul_im]
    by_cases him : 0 ≤ c.im
    · simp only [y, him, ↓reduceIte, x]
      rw [abs_of_nonneg him] at hprod; linarith
    · simp only [y, him, ↓reduceIte, x]
      rw [abs_of_neg (lt_of_not_ge him)] at hprod; linarith

private noncomputable def sqrtOneCoeff (f : R) : ℕ → ℂ :=
  Nat.strongRec fun n rec =>
    match n with
    | 0 => 1
    | m + 1 =>
      (2⁻¹ : ℂ) * (PowerSeries.coeff (m + 1) f -
        ∑ i ∈ Finset.Ioo 0 (m + 1),
          (if hi : i < m + 1 then rec i hi else 0) *
          (if hj : m + 1 - i < m + 1 then rec (m + 1 - i) hj else 0))

private lemma sqrtOneCoeff_zero (f : R) : sqrtOneCoeff f 0 = 1 := by
  unfold sqrtOneCoeff; rw [Nat.strongRec]

private lemma sqrtOneCoeff_succ (f : R) (m : ℕ) :
    sqrtOneCoeff f (m + 1) =
      (2⁻¹ : ℂ) * (PowerSeries.coeff (m + 1) f -
        ∑ i ∈ Finset.Ioo 0 (m + 1), sqrtOneCoeff f i * sqrtOneCoeff f (m + 1 - i)) := by
  unfold sqrtOneCoeff
  rw [Nat.strongRec]
  simp only
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : i < m + 1 := (Finset.mem_Ioo.mp hi).2
  have h0 : 0 < i := (Finset.mem_Ioo.mp hi).1
  have h2 : m + 1 - i < m + 1 := by omega
  simp [h1, h2]

private lemma coeff_mul_eq_sum_range (g h : R) (n : ℕ) :
    PowerSeries.coeff n (g * h) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i g * PowerSeries.coeff (n - i) h := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a g * PowerSeries.coeff b h) n]

private lemma exists_sq_of_const_eq_one {f : R} (hf : PowerSeries.constantCoeff f = 1) :
    ∃ w : R, w * w = f ∧ PowerSeries.constantCoeff w = 1 := by
  let w : R := PowerSeries.mk (sqrtOneCoeff f)
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    rw [PowerSeries.constantCoeff_mk, sqrtOneCoeff_zero]
  refine ⟨w, ?_, hw0⟩
  ext n
  rw [coeff_mul_eq_sum_range]
  cases n with
  | zero =>
    simp [w, sqrtOneCoeff_zero, coeff_zero_eq_const, hf]
  | succ m =>
    have hr : Finset.range (m + 2) =
        insert 0 (insert (m + 1) (Finset.Ioo 0 (m + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hsplit :
        ∑ i ∈ Finset.range (m + 2),
            PowerSeries.coeff i w * PowerSeries.coeff (m + 1 - i) w =
          PowerSeries.coeff 0 w * PowerSeries.coeff (m + 1) w +
          PowerSeries.coeff (m + 1) w * PowerSeries.coeff 0 w +
          ∑ i ∈ Finset.Ioo 0 (m + 1),
            PowerSeries.coeff i w * PowerSeries.coeff (m + 1 - i) w := by
      rw [hr, Finset.sum_insert, Finset.sum_insert]
      · simp only [Nat.sub_zero, Nat.sub_self]; ring
      · simp
      · simp
    rw [hsplit]
    have hc0 : PowerSeries.coeff 0 w = 1 := by simp [w, sqrtOneCoeff_zero]
    have hcs : PowerSeries.coeff (m + 1) w = sqrtOneCoeff f (m + 1) := PowerSeries.coeff_mk _ _
    have hsum :
        ∑ i ∈ Finset.Ioo 0 (m + 1),
            PowerSeries.coeff i w * PowerSeries.coeff (m + 1 - i) w =
          ∑ i ∈ Finset.Ioo 0 (m + 1),
            sqrtOneCoeff f i * sqrtOneCoeff f (m + 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp [w]
    rw [hc0, hcs, hsum, sqrtOneCoeff_succ]
    ring

private lemma exists_sq_unit {u : R} (hu : PowerSeries.constantCoeff u ≠ 0) :
    ∃ w : R, IsUnit w ∧ w * w = u := by
  obtain ⟨a, ha⟩ := complex_exists_sq (PowerSeries.constantCoeff u)
  have ha0 : a ≠ 0 := fun h => hu (by rw [← ha, h, mul_zero])
  let u1 : R := PowerSeries.C (a⁻¹ * a⁻¹) * u
  have hu1 : PowerSeries.constantCoeff u1 = 1 := by
    simp only [u1, map_mul, PowerSeries.constantCoeff_C, ← ha]
    field_simp [ha0]
  obtain ⟨w1, hw1, hw1c⟩ := exists_sq_of_const_eq_one hu1
  refine ⟨PowerSeries.C a * w1, ?_, ?_⟩
  · apply isUnit_of_const_ne_zero
    simp [hw1c, ha0]
  · calc
      PowerSeries.C a * w1 * (PowerSeries.C a * w1)
          = PowerSeries.C (a * a) * (w1 * w1) := by rw [map_mul]; ring
      _ = PowerSeries.C (a * a) * (PowerSeries.C (a⁻¹ * a⁻¹) * u) := by rw [hw1]
      _ = PowerSeries.C (a * a * (a⁻¹ * a⁻¹)) * u := by rw [← mul_assoc, ← map_mul]
      _ = u := by
        have h1 : a * a * (a⁻¹ * a⁻¹) = 1 := by field_simp [ha0]
        rw [h1, map_one, one_mul]

private noncomputable def shiftR (k : ℕ) (f : R) : R :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + k) f

private lemma X_pow_mul_shiftR {k : ℕ} {f : R} (hf : ∀ j < k, PowerSeries.coeff j f = 0) :
    PowerSeries.X ^ k * shiftR k f = f := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · simp [shiftR, Nat.sub_add_cancel h]
  · exact (hf n (Nat.lt_of_not_ge h)).symm

private lemma shiftR_X_pow_mul (k : ℕ) (g : R) : shiftR k (PowerSeries.X ^ k * g) = g := by
  ext n
  simp [shiftR, PowerSeries.coeff_X_pow_mul']

private lemma X_pow_dvd_iff_coeff {k : ℕ} {f : R} :
    PowerSeries.X ^ k ∣ f ↔ ∀ j < k, PowerSeries.coeff j f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ j hj
    rw [PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hj]
  · intro hf
    exact ⟨shiftR k f, (X_pow_mul_shiftR hf).symm⟩

private lemma shiftR_add (k : ℕ) (f g : R) : shiftR k (f + g) = shiftR k f + shiftR k g := by
  ext n; simp [shiftR]

private lemma shiftR_mul_right {k : ℕ} {f : R} (r : R) (hf : PowerSeries.X ^ k ∣ f) :
    shiftR k (r * f) = r * shiftR k f := by
  obtain ⟨g, rfl⟩ := hf
  have h1 : r * (PowerSeries.X ^ k * g) = PowerSeries.X ^ k * (r * g) := by ring
  rw [h1, shiftR_X_pow_mul, shiftR_X_pow_mul]

private lemma coeff_eq_of_lt {g₁ g₂ : R} {m : ℕ}
    (h : ∀ j < m, PowerSeries.coeff j g₁ = PowerSeries.coeff j g₂)
    {d : R} (hd : PowerSeries.constantCoeff d = 0) :
    PowerSeries.coeff m (g₁ * d) = PowerSeries.coeff m (g₂ * d) := by
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases eq_or_lt_of_le hi' with rfl | hlt
  · simp [coeff_zero_eq_const, hd]
  · rw [h i hlt]

private lemma coeff_mul_agree_lt {a₁ a₂ b₁ b₂ : R} {m : ℕ}
    (ha : ∀ j < m, PowerSeries.coeff j a₁ = PowerSeries.coeff j a₂)
    (hb : ∀ j < m, PowerSeries.coeff j b₁ = PowerSeries.coeff j b₂) :
    ∀ j < m, PowerSeries.coeff j (a₁ * b₁) = PowerSeries.coeff j (a₂ * b₂) := by
  intro j hj
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha i (lt_of_le_of_lt hi' hj), hb (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj)]

private noncomputable def henselSeq (c d : R) : ℕ → ℂ :=
  Nat.strongRec fun n rec =>
    let prev : R := PowerSeries.mk fun k => if hk : k < n then rec k hk else 0
    PowerSeries.coeff n (prev ^ 2 * d - c * (1 - 2 * prev * d) ^ 2)

private lemma henselSeq_eq (c d : R) (n : ℕ) :
    henselSeq c d n =
      PowerSeries.coeff n
        ((PowerSeries.mk fun k => if k < n then henselSeq c d k else 0) ^ 2 * d -
          c * (1 - 2 * (PowerSeries.mk fun k =>
            if k < n then henselSeq c d k else 0) * d) ^ 2) := by
  conv_lhs => unfold henselSeq; rw [Nat.strongRec]
  simp only [henselSeq, dite_eq_ite]

private lemma exists_hensel_isotropic (c d : R) (hd : PowerSeries.constantCoeff d = 0) :
    ∃ l : R, l - l ^ 2 * d + c * (1 - 2 * l * d) ^ 2 = 0 := by
  let l : R := PowerSeries.mk (henselSeq c d)
  refine ⟨l, ?_⟩
  suffices h : l = l ^ 2 * d - c * (1 - 2 * l * d) ^ 2 by
    calc
      l - l ^ 2 * d + c * (1 - 2 * l * d) ^ 2
          = (l ^ 2 * d - c * (1 - 2 * l * d) ^ 2) - l ^ 2 * d + c * (1 - 2 * l * d) ^ 2 := by
            rw [← h]
      _ = 0 := by ring
  ext n
  rw [PowerSeries.coeff_mk, henselSeq_eq]
  set prev : R := PowerSeries.mk fun k => if k < n then henselSeq c d k else 0
  have hagree : ∀ j < n, PowerSeries.coeff j prev = PowerSeries.coeff j l := by
    intro j hj; simp [prev, l, hj]
  have hsq : ∀ j < n, PowerSeries.coeff j (prev ^ 2) = PowerSeries.coeff j (l ^ 2) := by
    simpa only [sq] using coeff_mul_agree_lt hagree hagree
  have ht1 : PowerSeries.coeff n (prev ^ 2 * d) = PowerSeries.coeff n (l ^ 2 * d) :=
    coeff_eq_of_lt hsq hd
  have hpd : ∀ j < n + 1, PowerSeries.coeff j (prev * d) = PowerSeries.coeff j (l * d) := by
    intro j hj
    exact coeff_eq_of_lt (fun i hi => hagree i (lt_of_lt_of_le hi (Nat.lt_succ_iff.mp hj))) hd
  have h2pd : ∀ j < n + 1,
      PowerSeries.coeff j (1 - 2 * prev * d) = PowerSeries.coeff j (1 - 2 * l * d) := by
    intro j hj
    have hm : PowerSeries.coeff j (2 * (prev * d)) = PowerSeries.coeff j (2 * (l * d)) :=
      coeff_mul_agree_lt (fun _ _ => rfl) hpd j hj
    simpa only [map_sub, mul_assoc] using congrArg (PowerSeries.coeff j 1 - ·) hm
  have h2sq : ∀ j < n + 1,
      PowerSeries.coeff j ((1 - 2 * prev * d) ^ 2) =
        PowerSeries.coeff j ((1 - 2 * l * d) ^ 2) := by
    simpa only [sq] using coeff_mul_agree_lt h2pd h2pd
  have ht2 : PowerSeries.coeff n (c * (1 - 2 * prev * d) ^ 2) =
      PowerSeries.coeff n (c * (1 - 2 * l * d) ^ 2) :=
    coeff_mul_agree_lt (fun _ _ => rfl) h2sq n (Nat.lt_succ_self n)
  rw [map_sub, map_sub, ht1, ht2]

/-! ### Section 2: Reduction modulo `t` (`M ⧸ tMul M` as a `ℂ`-vector space) -/

private lemma mem_tMul_iff_exists {M : Type u} [AddCommGroup M] [Module R M] (x : M) :
    x ∈ tMul M ↔ ∃ y : M, x = (PowerSeries.X : R) • y := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr m _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr
      exact ⟨s • m, by rw [mul_smul]⟩
    · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, (smul_add (PowerSeries.X : R) y₁ y₂).symm⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

private lemma X_smul_mem_tMul {M : Type u} [AddCommGroup M] [Module R M] (y : M) :
    (PowerSeries.X : R) • y ∈ tMul M :=
  (mem_tMul_iff_exists ((PowerSeries.X : R) • y)).mpr ⟨y, rfl⟩

private lemma const_eq_zero_iff_X_dvd (f : R) :
    PowerSeries.constantCoeff f = 0 ↔ PowerSeries.X ∣ f := by
  constructor
  · intro hf
    have h : ∀ j < 1, PowerSeries.coeff j f = 0 := by
      intro j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      rw [hj0, coeff_zero_eq_const, hf]
    simpa only [pow_one] using X_pow_dvd_iff_coeff.mpr h
  · rintro ⟨g, rfl⟩
    simp

private lemma r_smul_mem_tMul_of_const_zero {M : Type u} [AddCommGroup M] [Module R M]
    {r : R} (hr : PowerSeries.constantCoeff r = 0) (y : M) : r • y ∈ tMul M := by
  obtain ⟨s, rfl⟩ := (const_eq_zero_iff_X_dvd r).mp hr
  rw [mul_smul]
  exact X_smul_mem_tMul _

private noncomputable def resMk {M : Type u} [AddCommGroup M] [Module R M] (x : M) :
    RestrictScalars ℂ R (M ⧸ tMul M) :=
  (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).symm ((tMul M).mkQ x)

private lemma resMk_surjective {M : Type u} [AddCommGroup M] [Module R M] :
    Function.Surjective (@resMk M _ _) :=
  (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).symm.surjective.comp (Submodule.mkQ_surjective _)

private lemma resMk_add {M : Type u} [AddCommGroup M] [Module R M] (x y : M) :
    resMk (x + y) = resMk x + resMk y := by
  simp [resMk]

private lemma resMk_sub {M : Type u} [AddCommGroup M] [Module R M] (x y : M) :
    resMk (x - y) = resMk x - resMk y := by
  simp [resMk]

private lemma resMk_zero {M : Type u} [AddCommGroup M] [Module R M] :
    resMk (0 : M) = 0 := by
  simp [resMk]

private lemma resMk_smul {M : Type u} [AddCommGroup M] [Module R M] (r : R) (x : M) :
    resMk (r • x) = (PowerSeries.constantCoeff r) • resMk x := by
  apply (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).injective
  have hL : RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk (r • x)) =
      Submodule.Quotient.mk (r • x) :=
    (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
  have hR : RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (PowerSeries.constantCoeff r • resMk x) =
      Submodule.Quotient.mk (PowerSeries.C (PowerSeries.constantCoeff r) • x) := rfl
  rw [hL, hR, Submodule.Quotient.eq, ← sub_smul]
  exact r_smul_mem_tMul_of_const_zero (by simp) x

private lemma resMk_eq_zero_iff {M : Type u} [AddCommGroup M] [Module R M] (x : M) :
    resMk x = 0 ↔ x ∈ tMul M := by
  have hL : RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk x) = Submodule.Quotient.mk x :=
    (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
  constructor
  · intro h
    have h' : (Submodule.Quotient.mk x : M ⧸ tMul M) = 0 := by
      rw [← hL, h, map_zero]
    exact (Submodule.Quotient.mk_eq_zero (tMul M)).mp h'
  · intro hx
    apply (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).injective
    rw [hL, map_zero]
    exact (Submodule.Quotient.mk_eq_zero (tMul M)).mpr hx

private lemma mem_modT_iff {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M) :
    resMk x ∈ modT N ↔ ∃ n ∈ N, x - n ∈ tMul M := by
  have hL : RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk x) = Submodule.Quotient.mk x :=
    (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
  change RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk x) ∈ N.map (tMul M).mkQ ↔ _
  rw [hL, Submodule.mem_map]
  constructor
  · rintro ⟨n, hn, hEq⟩
    exact ⟨n, hn, (Submodule.Quotient.eq (tMul M)).mp hEq.symm⟩
  · rintro ⟨n, hn, hsub⟩
    exact ⟨n, hn, ((Submodule.Quotient.eq (tMul M)).mpr hsub).symm⟩

private lemma resMk_mem_modT {M : Type u} [AddCommGroup M] [Module R M]
    {N : Submodule R M} {x : M} (hx : x ∈ N) : resMk x ∈ modT N :=
  (mem_modT_iff N x).mpr ⟨x, hx, by simp⟩

private noncomputable def resToAddHom {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) :
    M ⧸ tMul M →+ (ι → ℂ) :=
  QuotientAddGroup.lift (tMul M).toAddSubgroup
    { toFun := fun x i => PowerSeries.constantCoeff (b.repr x i)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
    (fun x hx => by
      obtain ⟨y, rfl⟩ := (mem_tMul_iff_exists x).mp hx
      ext i; simp)

private lemma resToAddHom_mk {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (x : M) (i : ι) :
    resToAddHom b (Submodule.Quotient.mk x) i = PowerSeries.constantCoeff (b.repr x i) := rfl

private noncomputable def resToLin {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) :
    RestrictScalars ℂ R (M ⧸ tMul M) →ₗ[ℂ] (ι → ℂ) where
  toFun z := resToAddHom b (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) z)
  map_add' z₁ z₂ := by
    rw [map_add, map_add]
  map_smul' c z := by
    obtain ⟨x, rfl⟩ := resMk_surjective z
    have h1 : c • resMk x = resMk (PowerSeries.C c • x) := by
      rw [resMk_smul, PowerSeries.constantCoeff_C]
    rw [h1]
    have hm : ∀ m : M,
        RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk m) = Submodule.Quotient.mk m := fun m =>
      (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
    ext i
    simp only [hm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, resToAddHom_mk, map_smul,
      Finsupp.coe_smul, map_mul, PowerSeries.constantCoeff_C]

private lemma resToLin_mk {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (x : M) (i : ι) :
    resToLin b (resMk x) i = PowerSeries.constantCoeff (b.repr x i) := by
  change resToAddHom b (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk x)) i = _
  rw [show RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk x) = Submodule.Quotient.mk x from
    (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _]
  rfl

private noncomputable def resEquivOfBasis {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) :
    RestrictScalars ℂ R (M ⧸ tMul M) ≃ₗ[ℂ] (ι → ℂ) := by
  classical
  refine LinearEquiv.ofBijective (resToLin b) ⟨?_, ?_⟩
  · intro z₁ z₂ h
    obtain ⟨x₁, rfl⟩ := resMk_surjective z₁
    obtain ⟨x₂, rfl⟩ := resMk_surjective z₂
    rw [← sub_eq_zero, ← resMk_sub, resMk_eq_zero_iff]
    have hc : ∀ i, PowerSeries.constantCoeff (b.repr (x₁ - x₂) i) = 0 := by
      intro i
      have hi : resToLin b (resMk x₁) i = resToLin b (resMk x₂) i := congrFun h i
      rw [resToLin_mk, resToLin_mk] at hi
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub, hi, sub_self]
    rw [← b.sum_repr (x₁ - x₂)]
    exact Submodule.sum_mem _ fun i _ => r_smul_mem_tMul_of_const_zero (hc i) (b i)
  · intro v
    refine ⟨resMk (∑ i, PowerSeries.C (v i) • b i), ?_⟩
    ext i
    rw [resToLin_mk, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, b.repr_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim

private lemma resEquivOfBasis_apply {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (x : M) (i : ι) :
    resEquivOfBasis b (resMk x) i = PowerSeries.constantCoeff (b.repr x i) :=
  resToLin_mk b x i

private lemma finrank_modT_span {M : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (s : Finset ι) :
    Module.finrank ℂ ↥(modT (Submodule.span R (b '' (s : Set ι)))) = s.card := by
  let e := resEquivOfBasis b
  let uvec : s → (ι → ℂ) := fun i => Pi.single (M := fun _ => ℂ) i.1 (1 : ℂ)
  let T : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range uvec)
  have hbi : ∀ i : ι, e (resMk (b i)) = Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
    intro i
    ext j
    rw [resEquivOfBasis_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h']
  have hmap : (modT (Submodule.span R (b '' (s : Set ι)))).map e.toLinearMap = T := by
    apply le_antisymm
    · rintro v ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := resMk_surjective z
      obtain ⟨n, hn, hsub⟩ := (mem_modT_iff _ x).mp hz
      have hsame : e (resMk x) = e (resMk n) := by
        rw [← sub_eq_zero, ← map_sub, ← resMk_sub, (resMk_eq_zero_iff _).mpr hsub, map_zero]
      change e (resMk x) ∈ T
      rw [hsame]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hn
      · rintro _ ⟨i, hi, rfl⟩
        rw [hbi i]
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · rw [resMk_zero, map_zero]; exact T.zero_mem
      · intro x₁ x₂ _ _ h₁ h₂
        rw [resMk_add, map_add]; exact T.add_mem h₁ h₂
      · intro r y _ hy
        rw [resMk_smul, map_smul]; exact T.smul_mem _ hy
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact ⟨resMk (b i), resMk_mem_modT (Submodule.subset_span ⟨i, hi, rfl⟩), hbi i⟩
  have h1 : Module.finrank ℂ ↥(modT (Submodule.span R (b '' (s : Set ι)))) =
      Module.finrank ℂ ↥T := by
    rw [← hmap]
    exact (e.submoduleMap _).finrank_eq
  rw [h1]
  have hli : LinearIndependent ℂ uvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, uvec, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hfin := Module.finrank_eq_card_basis (Module.Basis.span hli)
  simpa [T, Fintype.card_coe] using hfin

/-! ### Section 3: Existence and uniqueness of Jordan type -/

private lemma quadratic_polar_dvd {N : Type u} [AddCommGroup N] [Module R N]
    (Q : QuadraticForm R N) {a : ℕ} (hQ : ∀ x : N, PowerSeries.X ^ a ∣ Q x) (x y : N) :
    PowerSeries.X ^ a ∣ Q.polarBilin x y := by
  have hp : Q.polarBilin x y = Q (x + y) - Q x - Q y := rfl
  rw [hp]
  exact dvd_sub (dvd_sub (hQ (x + y)) (hQ x)) (hQ y)

private lemma exists_diag_basis_aux :
    ∀ (r : ℕ) {N : Type u} [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N],
      Module.finrank R N = r →
      ∀ (Q : QuadraticForm R N) (a₀ : ℕ),
        (∀ x : N, PowerSeries.X ^ a₀ ∣ Q x) →
        ∃ (exps : List ℕ) (z : ℕ),
          exps.Pairwise (· ≤ ·) ∧ (∀ a ∈ exps, a₀ ≤ a) ∧
          ∃ b : Module.Basis (Fin exps.length ⊕ Fin z) R N,
            (∀ i, Q (b i) = Sum.elim (fun k => PowerSeries.X ^ exps.get k) (fun _ => 0) i) ∧
            (∀ i j, i ≠ j → Q.polarBilin (b i) (b j) = 0)
  | 0, N, _, _, _, _, hr, Q, _, _ => by
    have b0 := Module.Free.chooseBasis R N
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R N) = 0 := by
      rw [← Module.finrank_eq_card_basis b0, hr]
    let e : Module.Free.ChooseBasisIndex R N ≃ Fin 0 ⊕ Fin 0 :=
      (Fintype.equivFinOfCardEq hcard).trans (Equiv.emptySum (Fin 0) (Fin 0)).symm
    refine ⟨[], 0, List.Pairwise.nil, (fun _ h => nomatch h), b0.reindex e, ?_, ?_⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact (Nat.not_lt_zero _ h).elim
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact (Nat.not_lt_zero _ h).elim
  | r + 1, N, _, _, _, _, hr, Q, a₀, hQa₀ => by
    classical
    by_cases hall : ∀ x : N, Q x = 0
    · let b0 := Module.Free.chooseBasis R N
      have hcard : Fintype.card (Module.Free.ChooseBasisIndex R N) = r + 1 := by
        rw [← Module.finrank_eq_card_basis b0, hr]
      let e : Module.Free.ChooseBasisIndex R N ≃ Fin 0 ⊕ Fin (r + 1) :=
        (Fintype.equivFinOfCardEq hcard).trans (Equiv.emptySum (Fin 0) (Fin (r + 1))).symm
      refine ⟨[], r + 1, List.Pairwise.nil, (fun _ h => nomatch h), b0.reindex e, ?_, ?_⟩
      · rintro (⟨_, h⟩ | j)
        · exact (Nat.not_lt_zero _ h).elim
        · exact hall _
      · intro i j _
        change Q (_ + _) - Q _ - Q _ = 0
        rw [hall, hall, hall]; ring
    · push Not at hall
      obtain ⟨xne, hxne⟩ := hall
      have hex : ∃ k : ℕ, ∃ x : N, PowerSeries.coeff k (Q x) ≠ 0 := by
        obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k (Q xne) ≠ 0 := by
          by_contra h
          push Not at h
          exact hxne (PowerSeries.ext h)
        exact ⟨k, xne, hk⟩
      let a := Nat.find hex
      have ha_spec : ∃ x : N, PowerSeries.coeff a (Q x) ≠ 0 := Nat.find_spec hex
      have ha_min : ∀ j < a, ∀ x : N, PowerSeries.coeff j (Q x) = 0 := by
        intro j hj x
        by_contra h
        exact Nat.find_min hex hj ⟨x, h⟩
      have hQa : ∀ x : N, PowerSeries.X ^ a ∣ Q x :=
        fun x => X_pow_dvd_iff_coeff.mpr (fun j hj => ha_min j hj x)
      obtain ⟨x₀, hx₀⟩ := ha_spec
      have ha0_le : a₀ ≤ a := by
        by_contra hlt
        push Not at hlt
        exact hx₀ (X_pow_dvd_iff_coeff.mp (hQa₀ x₀) a hlt)
      let u : R := shiftR a (Q x₀)
      have hu_const : PowerSeries.constantCoeff u ≠ 0 := by
        simpa [u, shiftR, PowerSeries.constantCoeff_mk] using hx₀
      have hQx₀ : Q x₀ = PowerSeries.X ^ a * u :=
        (X_pow_mul_shiftR (fun j hj => ha_min j hj x₀)).symm
      obtain ⟨w, hw_unit, hww⟩ := exists_sq_unit hu_const
      obtain ⟨wu, rfl⟩ := hw_unit
      let wi : R := (wu⁻¹ : Rˣ)
      let v : N := wi • x₀
      have hQv : Q v = PowerSeries.X ^ a := by
        rw [show Q v = wi * wi * Q x₀ from Q.map_smul wi x₀, hQx₀, ← hww]
        have hwi : wi * (wu : R) = 1 := wu.inv_mul
        calc
          wi * wi * (PowerSeries.X ^ a * ((wu : R) * (wu : R)))
              = PowerSeries.X ^ a * (wi * (wu : R)) * (wi * (wu : R)) := by ring
          _ = PowerSeries.X ^ a := by rw [hwi, mul_one, mul_one]
      let φ : N →ₗ[R] R :=
        { toFun := fun y => inv2 * shiftR a (Q.polarBilin v y)
          map_add' := fun y₁ y₂ => by rw [map_add, shiftR_add, mul_add]
          map_smul' := fun s y => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            rw [shiftR_mul_right s (quadratic_polar_dvd Q hQa v y)]
            ring }
      have hφ_mul : ∀ y : N, 2 * PowerSeries.X ^ a * φ y = Q.polarBilin v y := by
        intro y
        change 2 * PowerSeries.X ^ a * (inv2 * shiftR a (Q.polarBilin v y)) = Q.polarBilin v y
        calc
          2 * PowerSeries.X ^ a * (inv2 * shiftR a (Q.polarBilin v y))
              = (2 * inv2) * (PowerSeries.X ^ a * shiftR a (Q.polarBilin v y)) := by ring
          _ = Q.polarBilin v y := by
            rw [two_mul_inv2, one_mul,
              X_pow_mul_shiftR (X_pow_dvd_iff_coeff.mp (quadratic_polar_dvd Q hQa v y))]
      have hφv : φ v = 1 := by
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero_R (pow_ne_zero a X_ne_zero_R))
        rw [hφ_mul v, mul_one, polar_self, hQv]
      let K : Submodule R N := LinearMap.ker φ
      have hK_ortho : ∀ y : K, Q.polarBilin v y.1 = 0 := by
        intro y
        rw [← hφ_mul y.1, LinearMap.mem_ker.mp y.2, mul_zero]
      let eqNK : N ≃ₗ[R] R × K :=
        { toFun := fun y => (φ y, ⟨y - φ y • v, by
            rw [LinearMap.mem_ker, map_sub, map_smul, hφv, smul_eq_mul, mul_one, sub_self]⟩)
          invFun := fun p => p.1 • v + p.2.1
          map_add' := fun y₁ y₂ => by
            ext
            · simp
            · simp [add_smul]; abel
          map_smul' := fun s y => by
            ext
            · simp
            · simp [mul_smul, smul_sub]
          left_inv := fun y => by simp
          right_inv := fun p => by
            ext
            · simp [hφv, LinearMap.mem_ker.mp p.2.2]
            · simp [hφv, LinearMap.mem_ker.mp p.2.2] }
      have hK_rank : Module.finrank R K = r := by
        have h := eqNK.finrank_eq
        rw [hr, Module.finrank_prod, Module.finrank_self] at h
        omega
      obtain ⟨exps, z, hpw, hge, bK, hbKQ, hbKorth⟩ :=
        exists_diag_basis_aux r (N := K) hK_rank (Q.comp K.subtype) a (fun k => hQa k.1)
      let eIdx : (Unit ⊕ (Fin exps.length ⊕ Fin z)) ≃ (Fin (a :: exps).length ⊕ Fin z) :=
        { toFun := fun
            | Sum.inl () => Sum.inl 0
            | Sum.inr (Sum.inl k) => Sum.inl k.succ
            | Sum.inr (Sum.inr j) => Sum.inr j
          invFun := fun
            | Sum.inl k => Fin.cases (Sum.inl ()) (fun k' => Sum.inr (Sum.inl k')) k
            | Sum.inr j => Sum.inr (Sum.inr j)
          left_inv := fun
            | Sum.inl () => rfl
            | Sum.inr (Sum.inl _) => rfl
            | Sum.inr (Sum.inr _) => rfl
          right_inv := fun
            | Sum.inl k => by refine Fin.cases rfl (fun _ => rfl) k
            | Sum.inr _ => rfl }
      let bR : Module.Basis Unit R R := Module.Basis.singleton Unit R
      let bProd : Module.Basis (Unit ⊕ (Fin exps.length ⊕ Fin z)) R (R × K) := bR.prod bK
      let bN : Module.Basis (Fin (a :: exps).length ⊕ Fin z) R N :=
        (bProd.map eqNK.symm).reindex eIdx
      have hbN_zero : bN (Sum.inl 0) = v := by
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        change eqNK.symm (bProd (Sum.inl ())) = v
        simp [bProd, bR, eqNK]
      have hbN_succ : ∀ k : Fin exps.length, bN (Sum.inl k.succ) = (bK (Sum.inl k)).1 := by
        intro k
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        change eqNK.symm (bProd (Sum.inr (Sum.inl k))) = (bK (Sum.inl k)).1
        simp [bProd, eqNK]
      have hbN_inr : ∀ j : Fin z, bN (Sum.inr j) = (bK (Sum.inr j)).1 := by
        intro j
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        change eqNK.symm (bProd (Sum.inr (Sum.inr j))) = (bK (Sum.inr j)).1
        simp [bProd, eqNK]
      refine ⟨a :: exps, z, List.pairwise_cons.mpr ⟨hge, hpw⟩, ?_, bN, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha0_le
        · exact le_trans ha0_le (hge x hx')
      · rintro (k | j)
        · refine Fin.cases ?_ ?_ k
          · simp [hbN_zero, hQv]
          · intro k'
            simpa [hbN_succ] using hbKQ (Sum.inl k')
        · simpa [hbN_inr] using hbKQ (Sum.inr j)
      · intro i j hij
        rcases i with ki | ji <;> rcases j with kj | jj
        · revert hij
          refine Fin.cases ?_ ?_ ki
          · refine Fin.cases (fun h => (h rfl).elim) (fun kj' _ => ?_) kj
            rw [hbN_zero, hbN_succ]
            exact hK_ortho (bK (Sum.inl kj'))
          · intro ki'
            refine Fin.cases (fun _ => ?_) (fun kj' h => ?_) kj
            · rw [hbN_succ, hbN_zero, polar_symm]
              exact hK_ortho (bK (Sum.inl ki'))
            · rw [hbN_succ, hbN_succ]
              exact hbKorth _ _ (fun he => h (by cases he; rfl))
        · refine Fin.cases ?_ ?_ ki
          · rw [hbN_zero, hbN_inr]
            exact hK_ortho (bK (Sum.inr jj))
          · intro ki'
            rw [hbN_succ, hbN_inr]
            exact hbKorth _ _ (by simp)
        · refine Fin.cases ?_ ?_ kj
          · rw [hbN_inr, hbN_zero, polar_symm]
            exact hK_ortho (bK (Sum.inr ji))
          · intro kj'
            rw [hbN_inr, hbN_succ]
            exact hbKorth _ _ (by simp)
        · rw [hbN_inr, hbN_inr]
          exact hbKorth _ _ (fun he => hij (by cases he; rfl))

private lemma split_zeros_pairwise : ∀ (exps : List ℕ), exps.Pairwise (· ≤ ·) →
    ∃ (m₀ : ℕ) (pos : List ℕ),
      exps = List.replicate m₀ 0 ++ pos ∧ pos.Pairwise (· ≤ ·) ∧ ∀ a ∈ pos, 1 ≤ a
  | [], _ => ⟨0, [], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
  | a :: rest, hpw => by
    have hpw_r : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hle_r : ∀ x ∈ rest, a ≤ x := (List.pairwise_cons.mp hpw).1
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · obtain ⟨m₀, pos, heq, hp, ha⟩ := split_zeros_pairwise rest hpw_r
      exact ⟨m₀ + 1, pos, by simp [List.replicate_succ, heq], hp, ha⟩
    · exact ⟨0, a :: rest, rfl, hpw, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpos
        · exact le_trans hpos (hle_r x hx')⟩

private lemma exists_jordanType {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (Q : QuadraticForm R M) (N : Submodule R M) :
    ∃ m₀ exps z, HasJordanType Q N m₀ exps z := by
  classical
  obtain ⟨exps, z, hpw, _, b, hbQ, hbO⟩ :=
    exists_diag_basis_aux (Module.finrank R N) (N := N) rfl
      (Q.comp N.subtype) 0 (fun _ => one_dvd _)
  obtain ⟨m₀, pos, heq, hp, hpos⟩ := split_zeros_pairwise exps hpw
  subst heq
  have hlen : (List.replicate m₀ 0 ++ pos).length = m₀ + pos.length := by simp
  let e : (Fin (List.replicate m₀ 0 ++ pos).length ⊕ Fin z) ≃ JordanIndex m₀ pos.length z :=
    (Equiv.sumCongr ((finCongr hlen).trans finSumFinEquiv.symm) (Equiv.refl (Fin z))).trans
      (Equiv.sumAssoc (Fin m₀) (Fin pos.length) (Fin z))
  refine ⟨m₀, pos, z, hp, hpos, b.reindex e, ?_, ?_⟩
  · rintro (i | j | k)
    · rw [Module.Basis.reindex_apply]
      have hidx : e.symm (Sum.inl i) =
          Sum.inl ((finCongr hlen).symm (finSumFinEquiv (Sum.inl i))) := rfl
      rw [hidx]
      have h1 : Q (b (Sum.inl ((finCongr hlen).symm (finSumFinEquiv (Sum.inl i)))) : M) =
          PowerSeries.X ^
            (List.replicate m₀ 0 ++ pos).get ((finCongr hlen).symm (finSumFinEquiv (Sum.inl i))) :=
        hbQ (Sum.inl _)
      have hget :
          (List.replicate m₀ 0 ++ pos).get ((finCongr hlen).symm (finSumFinEquiv (Sum.inl i))) =
            0 := by
        simp only [List.get_eq_getElem]
        change (List.replicate m₀ 0 ++ pos)[i.val] = 0
        rw [List.getElem_append_left (by simp)]
        simp
      rw [h1, hget, pow_zero]; rfl
    · rw [Module.Basis.reindex_apply]
      have hidx : e.symm (Sum.inr (Sum.inl j)) =
          Sum.inl ((finCongr hlen).symm (finSumFinEquiv (Sum.inr j))) := rfl
      rw [hidx]
      have h1 : Q (b (Sum.inl ((finCongr hlen).symm (finSumFinEquiv (Sum.inr j)))) : M) =
          PowerSeries.X ^
            (List.replicate m₀ 0 ++ pos).get ((finCongr hlen).symm (finSumFinEquiv (Sum.inr j))) :=
        hbQ (Sum.inl _)
      have hget :
          (List.replicate m₀ 0 ++ pos).get ((finCongr hlen).symm (finSumFinEquiv (Sum.inr j))) =
            pos.get j := by
        simp only [List.get_eq_getElem]
        change (List.replicate m₀ 0 ++ pos)[m₀ + j.val] = pos[j.val]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [h1, hget]; rfl
    · rw [Module.Basis.reindex_apply]
      have hidx : e.symm (Sum.inr (Sum.inr k)) = Sum.inr k := rfl
      rw [hidx]
      exact hbQ (Sum.inr k)
  · intro i j hij
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hbO _ _ (e.symm.injective.ne hij)

private lemma polar_ortho_sum {M : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (v : ι → M)
    (horth : ∀ i j, i ≠ j → Q.polarBilin (v i) (v j) = 0) (c : ι → R) (j : ι) :
    Q.polarBilin (∑ i, c i • v i) (v j) = 2 * c j * Q (v j) := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, polar_self]; ring
  · intro i _ hij; simp [horth i j hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma quad_ortho_sum {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (v : ι → M)
    (horth : ∀ i j, i ≠ j → Q.polarBilin (v i) (v j) = 0) (c : ι → R) :
    Q (∑ i, c i • v i) = ∑ i, c i * c i * Q (v i) := by
  classical
  have hgen : ∀ s : Finset ι, Q (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * c i * Q (v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : Q (c a • v a + ∑ i ∈ s, c i • v i) =
          Q (c a • v a) + Q (∑ i ∈ s, c i • v i) +
            Q.polarBilin (c a • v a) (∑ i ∈ s, c i • v i) := by
        change Q _ = Q _ + Q _ + (Q (_ + _) - Q _ - Q _); ring
      have hz0 : Q.polarBilin (c a • v a) (∑ i ∈ s, c i • v i) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun i hi => by
          simp [horth a i (fun h => ha (h ▸ hi))]
      rw [hadd, ih, Q.map_smul, smul_eq_mul, hz0, add_zero]
  exact hgen Finset.univ

private lemma basis_val_sum {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] {N : Submodule R M}
    (b : Module.Basis ι R N) (x : N) :
    (x : M) = ∑ i : ι, b.repr x i • (b i : M) := by
  have h := congrArg N.subtype (b.sum_repr x).symm
  rw [map_sum] at h
  exact h

private lemma list_filter_ge_eq_card (d : ℕ) (es : List ℕ) :
    (es.filter (d ≤ ·)).length =
      (Finset.univ.filter fun i : Fin es.length => d ≤ es.get i).card := by
  induction es with
  | nil => simp
  | cons a rest ih =>
    rw [Finset.card_filter]
    have hfs : (∑ i : Fin (a :: rest).length, if d ≤ (a :: rest).get i then 1 else 0) =
        (if d ≤ a then 1 else 0) + ∑ i : Fin rest.length, if d ≤ rest.get i then 1 else 0 :=
      Fin.sum_univ_succ (n := rest.length) (fun i => if d ≤ (a :: rest).get i then 1 else 0)
    rw [hfs, ← Finset.card_filter, ← ih]
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases hda : d ≤ a
    · simp [hda]; omega
    · simp [hda]

private lemma pairwise_eq_of_count_ge {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hc : ∀ d : ℕ, (l₁.filter (d ≤ ·)).length = (l₂.filter (d ≤ ·)).length) :
    l₁ = l₂ := by
  have hcount : ∀ a : ℕ, l₁.count a = l₂.count a := by
    intro a
    have hstep : ∀ l : List ℕ,
        (l.filter (a ≤ ·)).length = l.count a + (l.filter (a + 1 ≤ ·)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.count_cons, decide_eq_true_eq]
        by_cases hxa : x = a
        · subst hxa; simp [ih]; omega
        · by_cases hlt : a + 1 ≤ x
          · have h1 : a ≤ x := by omega
            simp [h1, hlt, hxa, ih]; omega
          · have h1 : ¬ a ≤ x := by omega
            simp [h1, hlt, hxa, ih]
    have e1 := hstep l₁
    have e2 := hstep l₂
    have ha := hc a
    have ha1 := hc (a + 1)
    omega
  exact (List.perm_iff_count.mpr hcount).eq_of_pairwise' h₁ h₂

private lemma unique_jordanType {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (N : Submodule R M)
    {m₀ m₀' : ℕ} {exps exps' : List ℕ} {z z' : ℕ}
    (h₁ : HasJordanType Q N m₀ exps z) (h₂ : HasJordanType Q N m₀' exps' z') :
    m₀ = m₀' ∧ exps = exps' ∧ z = z' := by
  classical
  obtain ⟨hp₁, hpos₁, b₁, hbQ₁, hbO₁⟩ := h₁
  obtain ⟨hp₂, hpos₂, b₂, hbQ₂, hbO₂⟩ := h₂
  let W : ℕ → Submodule R N := fun d =>
    { carrier := {x : N | ∀ y : N, PowerSeries.X ^ d ∣ Q.polarBilin (x : M) (y : M)}
      add_mem' := fun hx hy y => by
        rw [Submodule.coe_add, map_add, LinearMap.add_apply]; exact dvd_add (hx y) (hy y)
      zero_mem' := fun y => by simp
      smul_mem' := fun r x hx y => by
        rw [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_right (hx y) r }
  have hW : ∀ {m : ℕ} {es : List ℕ} {zz : ℕ}
      (b : Module.Basis (JordanIndex m es.length zz) R N)
      (hbQ : ∀ i, Q (b i : M) = jordanDiag m es zz i)
      (hbO : ∀ i j, i ≠ j → Q.polarBilin (b i : M) (b j : M) = 0)
      (d : ℕ) (hd : 1 ≤ d),
      Module.finrank ℂ ↥(modT (M := N) (W d)) = (es.filter (d ≤ ·)).length + zz := by
    intro m es zz b hbQ hbO d hd
    let S : Finset (JordanIndex m es.length zz) :=
      Finset.univ.filter fun x =>
        match x with
        | Sum.inl _ => False
        | Sum.inr (Sum.inl i) => d ≤ es.get i
        | Sum.inr (Sum.inr _) => True
    have hmod_eq : modT (M := N) (W d) = modT (Submodule.span R (b '' (S : Set _))) := by
      ext z0
      obtain ⟨x, rfl⟩ := resMk_surjective z0
      rw [mem_modT_iff, mem_modT_iff]
      constructor
      · rintro ⟨w, hw, hsub⟩
        refine ⟨∑ i ∈ S, b.repr w i • b i,
          Submodule.sum_mem _ fun i hi =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩), ?_⟩
        have hdiff : x - ∑ i ∈ S, b.repr w i • b i =
            (x - w) + ∑ i ∈ Sᶜ, b.repr w i • b i := by
          have hs : w = ∑ i ∈ S, b.repr w i • b i + ∑ i ∈ Sᶜ, b.repr w i • b i := by
            rw [Finset.sum_add_sum_compl, b.sum_repr]
          nth_rw 2 [hs]; abel
        rw [hdiff]
        refine Submodule.add_mem _ hsub (Submodule.sum_mem _ fun i hi => ?_)
        have hi_not : i ∉ S := Finset.mem_compl.mp hi
        have hdvd := hw (b i)
        rw [basis_val_sum b w, polar_ortho_sum Q (fun j => (b j : M)) hbO, hbQ] at hdvd
        have hdvd' : PowerSeries.X ^ d ∣ b.repr w i * jordanDiag m es zz i := by
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨inv2 * q, ?_⟩
          calc
            b.repr w i * jordanDiag m es zz i
                = inv2 * (2 * b.repr w i * jordanDiag m es zz i) := by
                  rw [← mul_assoc, ← mul_assoc, inv2_mul_two, one_mul]
            _ = inv2 * (PowerSeries.X ^ d * q) := by rw [hq]
            _ = PowerSeries.X ^ d * (inv2 * q) := by ring
        have hX : PowerSeries.X ∣ b.repr w i := by
          rcases i with i0 | i1 | i2
          · simp only [jordanDiag, mul_one] at hdvd'
            exact dvd_trans (dvd_pow_self (PowerSeries.X : R) (by omega)) hdvd'
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_not
            simp only [jordanDiag] at hdvd'
            have hdecomp : (PowerSeries.X : R) ^ d =
                (PowerSeries.X : R) ^ es.get i1 * (PowerSeries.X : R) ^ (d - es.get i1) := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi_not)]
            rw [hdecomp] at hdvd'
            have hd2 : PowerSeries.X ^ (d - es.get i1) ∣ b.repr w (Sum.inr (Sum.inl i1)) := by
              obtain ⟨q, hq⟩ := hdvd'
              refine ⟨q, mul_left_cancel₀ (pow_ne_zero (es.get i1) X_ne_zero_R) ?_⟩
              calc
                PowerSeries.X ^ es.get i1 * b.repr w (Sum.inr (Sum.inl i1))
                    = b.repr w (Sum.inr (Sum.inl i1)) * PowerSeries.X ^ es.get i1 := mul_comm _ _
                _ = PowerSeries.X ^ es.get i1 * PowerSeries.X ^ (d - es.get i1) * q := hq
                _ = PowerSeries.X ^ es.get i1 * (PowerSeries.X ^ (d - es.get i1) * q) := by ring
            exact dvd_trans (dvd_pow_self PowerSeries.X (by omega)) hd2
          · simp [S] at hi_not
        exact r_smul_mem_tMul_of_const_zero ((const_eq_zero_iff_X_dvd _).mpr hX) (b i)
      · rintro ⟨n, hn, hsub⟩
        refine ⟨n, ?_, hsub⟩
        refine Submodule.span_induction ?_ (W d).zero_mem (fun _ _ _ _ => (W d).add_mem)
          (fun r _ _ => (W d).smul_mem r) hn
        rintro _ ⟨i, hi, rfl⟩ y
        rw [basis_val_sum b y, polar_symm, polar_ortho_sum Q (fun j => (b j : M)) hbO, hbQ]
        rcases i with i0 | i1 | i2
        · simp [S] at hi
        · have hle : d ≤ es.get i1 := by
            have hi' : Sum.inr (Sum.inl i1) ∈ S := hi
            simpa [S] using hi'
          simp only [jordanDiag]
          exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hle) _
        · simp [jordanDiag]
    rw [hmod_eq, finrank_modT_span b S, list_filter_ge_eq_card]
    let f1 : Fin es.length ↪ JordanIndex m es.length zz :=
      ⟨fun i => Sum.inr (Sum.inl i), fun _ _ h => by cases h; rfl⟩
    let f2 : Fin zz ↪ JordanIndex m es.length zz :=
      ⟨fun j => Sum.inr (Sum.inr j), fun _ _ h => by cases h; rfl⟩
    have hS : S = (Finset.univ.filter fun i : Fin es.length => d ≤ es.get i).map f1 ∪
        Finset.univ.map f2 := by
      ext x
      rcases x with i | j | k
      · simp [S, f1, f2]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, f1, f2]
        constructor
        · intro h; exact Or.inl ⟨j, h, rfl⟩
        · rintro (⟨j', h, he⟩ | ⟨_, h⟩)
          · cases he; exact h
          · cases h
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, f1, f2]
        exact ⟨fun _ => Or.inr ⟨k, rfl⟩, fun _ => trivial⟩
    rw [hS, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩
      cases h
  have hdim_eq : ∀ d ≥ 1,
      (exps.filter (d ≤ ·)).length + z = (exps'.filter (d ≤ ·)).length + z' := by
    intro d hd
    rw [← hW b₁ hbQ₁ hbO₁ d hd, ← hW b₂ hbQ₂ hbO₂ d hd]
  let D : ℕ := (exps.foldr max 0) + (exps'.foldr max 0) + 1
  have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (ih x hx') (le_max_right _ _)
  have hf1 : exps.filter (D ≤ ·) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      simp only [decide_eq_true_eq, not_le]
      have := hfold exps x hx
      dsimp only [D]; omega
  have hf2 : exps'.filter (D ≤ ·) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      simp only [decide_eq_true_eq, not_le]
      have := hfold exps' x hx
      dsimp only [D]; omega
  have hz : z = z' := by
    have := hdim_eq D (by omega)
    rw [hf1, hf2] at this
    simpa using this
  have hexps : exps = exps' := by
    apply pairwise_eq_of_count_ge hp₁ hp₂
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have e1 : exps.filter (0 ≤ ·) = exps := List.filter_eq_self.mpr fun _ _ => by simp
      have e2 : exps'.filter (0 ≤ ·) = exps' := List.filter_eq_self.mpr fun _ _ => by simp
      have g1 : exps.filter (1 ≤ ·) = exps :=
        List.filter_eq_self.mpr fun a ha => by simp [hpos₁ a ha]
      have g2 : exps'.filter (1 ≤ ·) = exps' :=
        List.filter_eq_self.mpr fun a ha => by simp [hpos₂ a ha]
      have h1 := hdim_eq 1 le_rfl
      rw [g1, g2, hz] at h1
      rw [e1, e2]; omega
    · have := hdim_eq d hd; omega
  have hrank : Fintype.card (JordanIndex m₀ exps.length z) =
      Fintype.card (JordanIndex m₀' exps'.length z') := by
    rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂]
  simp only [JordanIndex, Fintype.card_sum, Fintype.card_fin] at hrank
  rw [hexps, hz] at hrank
  exact ⟨by omega, hexps, hz⟩

private lemma exists_orthonormal_of_regular {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (Q : QuadraticForm R M) (hreg : IsRegular Q) :
    ∃ b : Module.Basis (Fin (Module.finrank R M)) R M,
      (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → Q.polarBilin (b i) (b j) = 0) := by
  obtain ⟨m₀, exps, z, _, hpos, b, hbQ, hbO⟩ := exists_jordanType Q ⊤
  have hunit : ∀ i, IsUnit (jordanDiag m₀ exps z i) := by
    intro i
    let f : Module.Dual R M :=
      (b.coord i).comp (LinearEquiv.ofTop (⊤ : Submodule R M) rfl).symm.toLinearMap
    obtain ⟨x, hx⟩ := hreg.2 f
    have h1 : Q.polarBilin x (b i : M) = 1 := by
      rw [hx]; change b.coord i (b i) = 1; simp
    have hxsum : x = ∑ j, b.repr ⟨x, trivial⟩ j • (b j : M) :=
      basis_val_sum b ⟨x, trivial⟩
    rw [hxsum, polar_ortho_sum Q (fun j => (b j : M)) hbO, hbQ] at h1
    exact isUnit_iff_exists_inv'.mpr ⟨2 * b.repr ⟨x, trivial⟩ i, h1⟩
  have hexps : exps = [] := by
    cases exps with
    | nil => rfl
    | cons a rest =>
      have hu := hunit (Sum.inr (Sum.inl 0))
      simp only [jordanDiag, List.get_eq_getElem] at hu
      have hc := const_ne_zero_of_isUnit hu
      have ha : 1 ≤ a := hpos a (by simp)
      have h0 : PowerSeries.constantCoeff (PowerSeries.X ^ a : R) = 0 := by
        rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
      exact (hc h0).elim
  have hz : z = 0 := by
    by_contra h
    have hu := hunit (Sum.inr (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))
    simp only [jordanDiag] at hu
    exact not_isUnit_zero hu
  subst hexps; subst hz
  let bM : Module.Basis (JordanIndex m₀ 0 0) R M :=
    b.map (LinearEquiv.ofTop (⊤ : Submodule R M) rfl)
  have hm : m₀ = Module.finrank R M := by
    have := Module.finrank_eq_card_basis bM
    simpa [JordanIndex] using this.symm
  let e : JordanIndex m₀ 0 0 ≃ Fin (Module.finrank R M) :=
    { toFun := fun
        | Sum.inl i => finCongr hm i
        | Sum.inr (Sum.inl i) => i.elim0
        | Sum.inr (Sum.inr i) => i.elim0
      invFun := fun i => Sum.inl ((finCongr hm).symm i)
      left_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl i) => i.elim0
        | Sum.inr (Sum.inr i) => i.elim0
      right_inv := fun _ => by simp }
  refine ⟨bM.reindex e, fun i => ?_, fun i j hij => ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change Q (b (Sum.inl ((finCongr hm).symm i)) : M) = 1
    rw [hbQ]; rfl
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      Module.Basis.map_apply, Module.Basis.map_apply]
    exact hbO _ _ (e.symm.injective.ne hij)

/-! ### Section 4: Canonical extension of saturated submodules -/

private lemma saturated_is_summand_aux {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (N : Submodule R M)
    [Module.IsTorsionFree R (M ⧸ N)] :
    ∃ s : M →ₗ[R] N, s.comp N.subtype = LinearMap.id := by
  let bq := Module.Free.chooseBasis R (M ⧸ N)
  let lift : Module.Free.ChooseBasisIndex R (M ⧸ N) → M :=
    fun i => Classical.choose (Submodule.mkQ_surjective N (bq i))
  have hlift : ∀ i, N.mkQ (lift i) = bq i :=
    fun i => Classical.choose_spec (Submodule.mkQ_surjective N (bq i))
  let sec : (M ⧸ N) →ₗ[R] M := bq.constr R lift
  have hsec : N.mkQ.comp sec = LinearMap.id := by
    apply bq.ext
    intro i
    simp [sec, hlift]
  let s : M →ₗ[R] N :=
    { toFun := fun x => ⟨x - sec (N.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        have : N.mkQ (sec (N.mkQ x)) = N.mkQ x := LinearMap.congr_fun hsec (N.mkQ x)
        rw [this, sub_self]⟩
      map_add' := fun x y => by ext; simp [sub_add_sub_comm]
      map_smul' := fun r x => by ext; simp [smul_sub] }
  refine ⟨s, LinearMap.ext fun ⟨n, hn⟩ => Subtype.ext ?_⟩
  have hq : N.mkQ n = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hn
  change n - sec (N.mkQ n) = n
  rw [hq, map_zero, sub_zero]

private lemma saturated_is_summand {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {N : Submodule R M} (hsat : IsSaturated N) :
    ∃ s : M →ₗ[R] N, s.comp N.subtype = LinearMap.id :=
  @saturated_is_summand_aux M _ _ _ _ N hsat

private lemma quad_add {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) : Q (x + y) = Q x + Q y + Q.polarBilin x y := by
  change Q (x + y) = Q x + Q y + (Q (x + y) - Q x - Q y); ring

private lemma quad_sub {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) : Q (x - y) = Q x + Q y - Q.polarBilin x y := by
  have h1 : x - y = x + (-1 : R) • y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, quad_add, Q.map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma polar_smul_l {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (c : R) (x y : M) :
    Q.polarBilin (c • x) y = c * Q.polarBilin x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma polar_smul_r {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (c : R) (x y : M) :
    Q.polarBilin x (c • y) = c * Q.polarBilin x y := by
  rw [map_smul, smul_eq_mul]

private lemma polar_add_l {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x₁ x₂ y : M) :
    Q.polarBilin (x₁ + x₂) y = Q.polarBilin x₁ y + Q.polarBilin x₂ y := by
  rw [map_add, LinearMap.add_apply]

private lemma polar_add_r {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y₁ y₂ : M) :
    Q.polarBilin x (y₁ + y₂) = Q.polarBilin x y₁ + Q.polarBilin x y₂ :=
  map_add _ _ _

private lemma polar_sub_l {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x₁ x₂ y : M) :
    Q.polarBilin (x₁ - x₂) y = Q.polarBilin x₁ y - Q.polarBilin x₂ y := by
  rw [map_sub, LinearMap.sub_apply]

private lemma polar_sub_r {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y₁ y₂ : M) :
    Q.polarBilin x (y₁ - y₂) = Q.polarBilin x y₁ - Q.polarBilin x y₂ :=
  map_sub _ _ _

private lemma polar_sum_l {M : Type u} {ι : Type*} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (s : Finset ι) (f : ι → M) (y : M) :
    Q.polarBilin (∑ i ∈ s, f i) y = ∑ i ∈ s, Q.polarBilin (f i) y := by
  rw [map_sum, LinearMap.sum_apply]

private lemma polar_sum_r {M : Type u} {ι : Type*} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x : M) (s : Finset ι) (f : ι → M) :
    Q.polarBilin x (∑ i ∈ s, f i) = ∑ i ∈ s, Q.polarBilin x (f i) :=
  map_sum _ _ _

private lemma isRegular_map_subtype {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (S : Submodule R M) (T : Submodule R S)
    (hinj : ∀ x y : ↥T,
      (∀ z : ↥T, Q.polarBilin x.1.1 z.1.1 = Q.polarBilin y.1.1 z.1.1) → x = y)
    (hsurj : ∀ f : ↥T →ₗ[R] R, ∃ x : ↥T, ∀ y : ↥T, Q.polarBilin x.1.1 y.1.1 = f y) :
    IsRegular (Q.comp (T.map S.subtype).subtype) := by
  let e : ↥T ≃ₗ[R] ↥(T.map S.subtype) :=
    Submodule.equivMapOfInjective S.subtype Subtype.val_injective T
  have hev : ∀ x : ↥T, ((e x : ↥(T.map S.subtype)) : M) = x.1.1 := fun _ => rfl
  refine ⟨fun x y hxy => e.symm.injective (hinj _ _ fun z => ?_), fun f => ?_⟩
  · have h1 := LinearMap.congr_fun hxy (e z)
    change Q.polarBilin x.1 (e z).1 = Q.polarBilin y.1 (e z).1 at h1
    rw [hev z, ← e.apply_symm_apply x, ← e.apply_symm_apply y, hev, hev] at h1
    exact h1
  · obtain ⟨q, hq⟩ := hsurj (f.comp e.toLinearMap)
    refine ⟨e q, LinearMap.ext fun p => ?_⟩
    change Q.polarBilin (e q).1 p.1 = f p
    rw [hev q, ← e.apply_symm_apply p, hev]
    exact hq (e.symm p)

private lemma isOrthogonal_of_basis_agree {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)
    (b₁ b₂ : Module.Basis ι R M)
    (hQ : ∀ i, Q (b₂ i) = Q (b₁ i))
    (hB : ∀ i j, i ≠ j → Q.polarBilin (b₂ i) (b₂ j) = Q.polarBilin (b₁ i) (b₁ j)) :
    IsOrthogonal Q (b₁.equiv b₂ (Equiv.refl ι)) := by
  classical
  let g := b₁.equiv b₂ (Equiv.refl ι)
  have hB_all : ∀ i j, Q.polarBilin (b₂ i) (b₂ j) = Q.polarBilin (b₁ i) (b₁ j) := by
    intro i j
    by_cases h : i = j
    · subst h; rw [polar_self, polar_self, hQ]
    · exact hB i j h
  have hsum : ∀ (s : Finset ι) (c : ι → R),
      Q (∑ i ∈ s, c i • b₂ i) = Q (∑ i ∈ s, c i • b₁ i) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hexp : ∀ x y : M, Q (x + y) = Q x + Q y + Q.polarBilin x y := by
        intro x y; change Q _ = Q _ + Q _ + (Q (_ + _) - Q _ - Q _); ring
      rw [hexp, hexp, Q.map_smul, Q.map_smul, hQ a, ih]
      congr 1
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hB_all a i]
  intro x
  have hx1 : x = ∑ i, b₁.repr x i • b₁ i := (b₁.sum_repr x).symm
  have hgx : g x = ∑ i, b₁.repr x i • b₂ i := by
    conv_lhs => rw [hx1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g]
  rw [hgx]
  conv_rhs => rw [hx1]
  exact hsum Finset.univ (b₁.repr x)

private lemma split_unimodular {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q) {m₀ : ℕ} (e : Fin m₀ → M)
    (heQ : ∀ i, Q (e i) = 1) (heO : ∀ i j, i ≠ j → Q.polarBilin (e i) (e j) = 0) :
    let P : Submodule R M :=
      { carrier := {x : M | ∀ i, Q.polarBilin (e i) x = 0}
        add_mem' := fun hx hy i => by rw [map_add, hx i, hy i, add_zero]
        zero_mem' := fun i => by simp
        smul_mem' := fun r x hx i => by rw [map_smul, hx i, smul_zero] }
    IsRegular (Q.comp P.subtype) ∧
      ∀ x : M, ∃ (c : Fin m₀ → R) (p : P), x = (∑ i, c i • e i) + p.1 := by
  intro P
  let π : M →ₗ[R] M :=
    { toFun := fun x => x - ∑ i, (inv2 * Q.polarBilin (e i) x) • e i
      map_add' := fun x y => by
        simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]; ring_nf }
  have hπ_mem : ∀ x : M, π x ∈ P := by
    intro x j
    change Q.polarBilin (e j) (x - ∑ i, (inv2 * Q.polarBilin (e i) x) • e i) = 0
    rw [polar_sub_r, polar_symm Q (e j) (∑ i, _), polar_ortho_sum Q e heO, heQ j]
    calc
      Q.polarBilin (e j) x - 2 * (inv2 * Q.polarBilin (e j) x) * 1
          = Q.polarBilin (e j) x - (2 * inv2) * Q.polarBilin (e j) x := by ring
      _ = 0 := by rw [two_mul_inv2, one_mul, sub_self]
  have hπ_fix : ∀ p : P, π p.1 = p.1 := by
    intro p
    change p.1 - ∑ i, (inv2 * Q.polarBilin (e i) p.1) • e i = p.1
    have hz : ∑ i, (inv2 * Q.polarBilin (e i) p.1) • e i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [p.2 i, mul_zero, zero_smul]
    rw [hz, sub_zero]
  let πP : M →ₗ[R] P := π.codRestrict P hπ_mem
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply hreg.1
    refine LinearMap.ext fun z => ?_
    have hzx : z = (∑ i, (inv2 * Q.polarBilin (e i) z) • e i) + π z := by
      change z = _ + (z - _); abel
    have hox : Q.polarBilin x.1 z = Q.polarBilin x.1 (π z) := by
      conv_lhs => rw [hzx]
      rw [polar_add_r, polar_sum_r]
      have hz : ∑ i, Q.polarBilin x.1 ((inv2 * Q.polarBilin (e i) z) • e i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [polar_smul_r, polar_symm Q x.1 (e i), x.2 i, mul_zero]
      rw [hz, zero_add]
    have hoy : Q.polarBilin y.1 z = Q.polarBilin y.1 (π z) := by
      conv_lhs => rw [hzx]
      rw [polar_add_r, polar_sum_r]
      have hz : ∑ i, Q.polarBilin y.1 ((inv2 * Q.polarBilin (e i) z) • e i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [polar_smul_r, polar_symm Q y.1 (e i), y.2 i, mul_zero]
      rw [hz, zero_add]
    rw [hox, hoy]
    exact LinearMap.congr_fun hxy ⟨π z, hπ_mem z⟩
  · intro f
    obtain ⟨x, hx⟩ := hreg.2 (f.comp πP)
    refine ⟨⟨π x, hπ_mem x⟩, LinearMap.ext fun p => ?_⟩
    change Q.polarBilin (π x) p.1 = f p
    have hpx : Q.polarBilin (π x) p.1 = Q.polarBilin x p.1 := by
      change Q.polarBilin (x - ∑ i, (inv2 * Q.polarBilin (e i) x) • e i) p.1 = _
      rw [polar_sub_l, polar_sum_l]
      have hz : ∑ i, Q.polarBilin ((inv2 * Q.polarBilin (e i) x) • e i) p.1 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [polar_smul_l, p.2 i, mul_zero]
      rw [hz, sub_zero]
    rw [hpx, hx]
    change f ⟨π p.1, hπ_mem p.1⟩ = f p
    congr 1; exact Subtype.ext (hπ_fix p)
  · intro x
    exact ⟨fun i => inv2 * Q.polarBilin (e i) x, ⟨π x, hπ_mem x⟩, by
      change x = _ + (x - _); abel⟩

private lemma extend_deg_basis :
    ∀ (m : ℕ) {M : Type u} [AddCommGroup M] [Module R M]
      (Q : QuadraticForm R M), IsRegular Q →
      ∀ (d : Fin m → R) (v : Fin m → M) (s : M →ₗ[R] (Fin m → R)),
        (∀ i, PowerSeries.constantCoeff (d i) = 0) →
        (∀ i, Q (v i) = d i) →
        (∀ i j, i ≠ j → Q.polarBilin (v i) (v j) = 0) →
        (∀ i j, s (v i) j = if i = j then 1 else 0) →
        ∃ (u : Fin m → M) (P : Submodule R M),
          (∀ i, Q (u i) = 0) ∧
          (∀ i j, Q.polarBilin (u i) (u j) = 0) ∧
          (∀ i j, Q.polarBilin (v i) (u j) = if i = j then 1 else 0) ∧
          (∀ i, ∀ p ∈ P, Q.polarBilin (v i) p = 0 ∧ Q.polarBilin (u i) p = 0) ∧
          IsRegular (Q.comp P.subtype) ∧
          (∀ x : M, ∃ (cv cu : Fin m → R) (p : P),
            x = (∑ i, cv i • v i) + (∑ i, cu i • u i) + p.1)
  | 0, M, _, _, Q, hreg, _, _, _, _, _, _, _ => by
    refine ⟨Fin.elim0, ⊤, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_, fun x => ⟨Fin.elim0, Fin.elim0, ⟨x, trivial⟩, by simp⟩⟩
    refine ⟨fun x y h => Subtype.ext (hreg.1 (LinearMap.ext fun z =>
        LinearMap.congr_fun h ⟨z, trivial⟩)), fun f => ?_⟩
    obtain ⟨x, hx⟩ := hreg.2 (f.comp (LinearEquiv.ofTop (⊤ : Submodule R M) rfl).symm.toLinearMap)
    exact ⟨⟨x, trivial⟩, LinearMap.ext fun ⟨z, _⟩ => LinearMap.congr_fun hx z⟩
  | m + 1, M, _, _, Q, hreg, d, v, s, hd, hvQ, hvO, hs => by
    let ψ : Module.Dual R M := (LinearMap.proj (0 : Fin (m + 1))).comp s
    obtain ⟨u₀, hu₀⟩ := hreg.2 ψ
    have hu0_v0 : Q.polarBilin (v 0) u₀ = 1 := by
      rw [polar_symm, hu₀]; simpa [ψ] using hs 0 0
    have hu0_vs : ∀ i : Fin m, Q.polarBilin (v i.succ) u₀ = 0 := by
      intro i; rw [polar_symm, hu₀]; simpa [ψ] using hs i.succ 0
    obtain ⟨l, hl⟩ := exists_hensel_isotropic (Q u₀) (d 0) (hd 0)
    let μ : R := 1 - 2 * l * d 0
    let u0 : M := l • v 0 + μ • u₀
    have hu0_Q : Q u0 = 0 := by
      rw [show u0 = l • v 0 + μ • u₀ from rfl, quad_add, Q.map_smul, Q.map_smul,
        smul_eq_mul, smul_eq_mul, hvQ 0, polar_smul_l, polar_smul_r, hu0_v0]
      calc
        l * l * d 0 + μ * μ * Q u₀ + l * (μ * 1)
            = l - l ^ 2 * d 0 + Q u₀ * (1 - 2 * l * d 0) ^ 2 := by dsimp only [μ]; ring
        _ = 0 := hl
    have hv0_u0 : Q.polarBilin (v 0) u0 = 1 := by
      rw [show u0 = l • v 0 + μ • u₀ from rfl, polar_add_r, polar_smul_r, polar_smul_r,
        polar_self, hvQ 0, hu0_v0]
      dsimp only [μ]; ring
    have hvs_u0 : ∀ i : Fin m, Q.polarBilin (v i.succ) u0 = 0 := by
      intro i
      rw [show u0 = l • v 0 + μ • u₀ from rfl, polar_add_r, polar_smul_r, polar_smul_r,
        hvO i.succ 0 (Fin.succ_ne_zero i), hu0_vs i, mul_zero, mul_zero, add_zero]
    let M' : Submodule R M :=
      { carrier := {x : M | Q.polarBilin (v 0) x = 0 ∧ Q.polarBilin u0 x = 0}
        add_mem' := fun hx hy => ⟨by rw [polar_add_r, hx.1, hy.1, add_zero],
          by rw [polar_add_r, hx.2, hy.2, add_zero]⟩
        zero_mem' := ⟨by simp, by simp⟩
        smul_mem' := fun r x hx => ⟨by rw [polar_smul_r, hx.1, mul_zero],
          by rw [polar_smul_r, hx.2, mul_zero]⟩ }
    let cv0 : M →ₗ[R] R := Q.polarBilin u0
    let cu0 : M →ₗ[R] R := Q.polarBilin (v 0) - (2 * d 0) • Q.polarBilin u0
    let π : M →ₗ[R] M :=
      LinearMap.id - cv0.smulRight (v 0) - cu0.smulRight u0
    have hπ_mem : ∀ x : M, π x ∈ M' := by
      intro x
      have hu0_self : Q.polarBilin u0 u0 = 0 := by rw [polar_self, hu0_Q, mul_zero]
      constructor
      · change Q.polarBilin (v 0) (x - cv0 x • v 0 - cu0 x • u0) = 0
        rw [polar_sub_r, polar_sub_r, polar_smul_r, polar_smul_r, polar_self, hvQ 0, hv0_u0]
        change Q.polarBilin (v 0) x - Q.polarBilin u0 x * (2 * d 0) -
          (Q.polarBilin (v 0) x - 2 * d 0 * Q.polarBilin u0 x) * 1 = 0
        ring
      · change Q.polarBilin u0 (x - cv0 x • v 0 - cu0 x • u0) = 0
        rw [polar_sub_r, polar_sub_r, polar_smul_r, polar_smul_r, polar_symm Q u0 (v 0),
          hv0_u0, hu0_self]
        change Q.polarBilin u0 x - Q.polarBilin u0 x * 1 - cu0 x * 0 = 0
        ring
    have hπ_fix : ∀ p : M', π p.1 = p.1 := by
      intro p
      change p.1 - cv0 p.1 • v 0 - cu0 p.1 • u0 = p.1
      have h1 : cv0 p.1 = 0 := p.2.2
      have h2 : cu0 p.1 = 0 := by
        change Q.polarBilin (v 0) p.1 - 2 * d 0 * Q.polarBilin u0 p.1 = 0
        rw [p.2.1, p.2.2]; ring
      rw [h1, h2, zero_smul, zero_smul, sub_zero, sub_zero]
    let π' : M →ₗ[R] M' := π.codRestrict M' hπ_mem
    have hreg' : IsRegular (Q.comp M'.subtype) := by
      constructor
      · intro x y hxy
        apply Subtype.ext; apply hreg.1; refine LinearMap.ext fun z => ?_
        have hzx : z = cv0 z • v 0 + cu0 z • u0 + π z := by
          change z = cv0 z • v 0 + cu0 z • u0 + (z - cv0 z • v 0 - cu0 z • u0); abel
        have hox : Q.polarBilin x.1 z = Q.polarBilin x.1 (π z) := by
          conv_lhs => rw [hzx]
          rw [polar_add_r, polar_add_r, polar_smul_r, polar_smul_r,
            polar_symm Q x.1 (v 0), x.2.1, polar_symm Q x.1 u0, x.2.2]
          ring
        have hoy : Q.polarBilin y.1 z = Q.polarBilin y.1 (π z) := by
          conv_lhs => rw [hzx]
          rw [polar_add_r, polar_add_r, polar_smul_r, polar_smul_r,
            polar_symm Q y.1 (v 0), y.2.1, polar_symm Q y.1 u0, y.2.2]
          ring
        rw [hox, hoy]
        exact LinearMap.congr_fun hxy ⟨π z, hπ_mem z⟩
      · intro f
        obtain ⟨x, hx⟩ := hreg.2 (f.comp π')
        refine ⟨⟨π x, hπ_mem x⟩, LinearMap.ext fun p => ?_⟩
        change Q.polarBilin (π x) p.1 = f p
        have hpx : Q.polarBilin (π x) p.1 = Q.polarBilin x p.1 := by
          change Q.polarBilin (x - cv0 x • v 0 - cu0 x • u0) p.1 = _
          rw [polar_sub_l, polar_sub_l, polar_smul_l, polar_smul_l, p.2.1, p.2.2]
          ring
        rw [hpx, hx]
        change f ⟨π p.1, hπ_mem p.1⟩ = f p
        congr 1; exact Subtype.ext (hπ_fix p)
    let v' : Fin m → M' := fun i =>
      ⟨v i.succ, hvO 0 i.succ (Fin.succ_ne_zero i).symm, by rw [polar_symm]; exact hvs_u0 i⟩
    let s' : M' →ₗ[R] (Fin m → R) :=
      { toFun := fun p i => s p.1 i.succ
        map_add' := fun x y => by ext i; simp
        map_smul' := fun r x => by ext i; simp }
    obtain ⟨u', P', hu'Q, hu'O, hvu', hP'O, hregP', hspan'⟩ :=
      extend_deg_basis m (Q.comp M'.subtype) hreg' (fun i => d i.succ) v' s'
        (fun i => hd i.succ) (fun i => hvQ i.succ)
        (fun i j hij => hvO i.succ j.succ (Fin.succ_injective _ |>.ne hij))
        (fun i j => by simpa [s', v', Fin.succ_inj] using hs i.succ j.succ)
    let u : Fin (m + 1) → M := Fin.cons u0 (fun i => (u' i).1)
    let P : Submodule R M := P'.map M'.subtype
    refine ⟨u, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases hu0_Q hu'Q i
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · change Q.polarBilin u0 u0 = 0; rw [polar_self, hu0_Q, mul_zero]
        · intro j'; change Q.polarBilin u0 (u' j').1 = 0; exact (u' j').2.2
      · intro i'
        refine Fin.cases ?_ ?_ j
        · change Q.polarBilin (u' i').1 u0 = 0; rw [polar_symm]; exact (u' i').2.2
        · intro j'; exact hu'O i' j'
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · change Q.polarBilin (v 0) u0 = if (0 : Fin (m + 1)) = 0 then 1 else 0
          rw [if_pos rfl]; exact hv0_u0
        · intro j'
          change Q.polarBilin (v 0) (u' j').1 = if (0 : Fin (m + 1)) = j'.succ then 1 else 0
          rw [if_neg (Fin.succ_ne_zero j').symm]; exact (u' j').2.1
      · intro i'
        refine Fin.cases ?_ ?_ j
        · change Q.polarBilin (v i'.succ) u0 = if i'.succ = (0 : Fin (m + 1)) then 1 else 0
          rw [if_neg (Fin.succ_ne_zero i')]; exact hvs_u0 i'
        · intro j'
          change Q.polarBilin (v i'.succ) (u' j').1 = if i'.succ = j'.succ then 1 else 0
          simp only [Fin.succ_inj]; exact hvu' i' j'
    · intro i p hp
      rcases hp with ⟨q, hq, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact ⟨q.2.1, q.2.2⟩
      · intro i'; exact hP'O i' q hq
    · exact isRegular_map_subtype Q M' P'
        (fun x y h => hregP'.1 (LinearMap.ext fun z => h z))
        (fun f => let ⟨x, hx⟩ := hregP'.2 f; ⟨x, fun y => LinearMap.congr_fun hx y⟩)
    · intro x
      obtain ⟨cv', cu', q, hq⟩ := hspan' ⟨π x, hπ_mem x⟩
      have hq' : π x =
          (∑ i : Fin m, cv' i • v i.succ) + (∑ i : Fin m, cu' i • (u' i).1) + q.1.1 := by
        have := congrArg M'.subtype hq
        simpa [map_add, map_sum, v'] using this
      refine ⟨Fin.cons (cv0 x) cv', Fin.cons (cu0 x) cu', ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, u]
      have hzx : x = cv0 x • v 0 + cu0 x • u0 + π x := by
        change x = cv0 x • v 0 + cu0 x • u0 + (x - cv0 x • v 0 - cu0 x • u0); abel
      conv_lhs => rw [hzx, hq']
      abel

private abbrev ExtIndex (m₀ r l : ℕ) : Type :=
  Fin m₀ ⊕ Fin r ⊕ Fin r ⊕ Fin l

private lemma canonical_extension {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    (N : Submodule R M) (hsat : IsSaturated N)
    {m₀ : ℕ} {exps : List ℕ} {z : ℕ} (hjt : HasJordanType Q N m₀ exps z) :
    let r := exps.length + z
    let d : Fin r → R := fun j =>
      Sum.elim (fun k : Fin exps.length => PowerSeries.X ^ exps.get k) (fun _ : Fin z => (0 : R))
        (finSumFinEquiv.symm j)
    ∃ (l : ℕ) (B : Module.Basis (ExtIndex m₀ r l) R M),
      m₀ + 2 * r + l = Module.finrank R M ∧
      (∀ i : Fin m₀, Q (B (Sum.inl i)) = 1) ∧
      (∀ j : Fin r, Q (B (Sum.inr (Sum.inl j))) = d j) ∧
      (∀ j : Fin r, Q (B (Sum.inr (Sum.inr (Sum.inl j)))) = 0) ∧
      (∀ p : Fin l, Q (B (Sum.inr (Sum.inr (Sum.inr p)))) = 1) ∧
      (∀ a b : ExtIndex m₀ r l, a ≠ b →
        Q.polarBilin (B a) (B b) =
          match a, b with
          | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
          | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => if i = j then 1 else 0
          | _, _ => 0) ∧
      N = Submodule.span R (Set.range (fun i : Fin m₀ => B (Sum.inl i)) ∪
            Set.range (fun j : Fin r => B (Sum.inr (Sum.inl j)))) := by
  classical
  intro r d
  obtain ⟨_, hpos, bN, hbNQ, hbNO⟩ := hjt
  obtain ⟨sN, hsN⟩ := saturated_is_summand hsat
  let e0 : Fin m₀ → M := fun i => (bN (Sum.inl i) : M)
  have he0Q : ∀ i, Q (e0 i) = 1 := fun i => by simpa [e0, jordanDiag] using hbNQ (Sum.inl i)
  have he0O : ∀ i j, i ≠ j → Q.polarBilin (e0 i) (e0 j) = 0 :=
    fun i j hij => hbNO _ _ (fun h => hij (by cases h; rfl))
  obtain ⟨hreg1, hspan1⟩ := split_unimodular Q hreg e0 he0Q he0O
  let P1 : Submodule R M :=
    { carrier := {x : M | ∀ i, Q.polarBilin (e0 i) x = 0}
      add_mem' := fun hx hy i => by rw [map_add, hx i, hy i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun r x hx i => by rw [map_smul, hx i, smul_zero] }
  let v1 : Fin r → P1 := fun j =>
    ⟨(bN (Sum.inr (finSumFinEquiv.symm j)) : M), fun i => hbNO _ _ (by simp)⟩
  have hd_const : ∀ j, PowerSeries.constantCoeff (d j) = 0 := by
    intro j
    cases h : finSumFinEquiv.symm j with
    | inl k =>
      simp only [d, h, Sum.elim_inl, map_pow, PowerSeries.constantCoeff_X]
      have hk : 1 ≤ exps.get k := hpos _ (List.get_mem _ _)
      exact zero_pow (by omega)
    | inr k => simp [d, h]
  have hv1Q : ∀ j, (Q.comp P1.subtype) (v1 j) = d j := by
    intro j
    change Q (bN (Sum.inr (finSumFinEquiv.symm j)) : M) = d j
    rw [hbNQ]
    cases h : finSumFinEquiv.symm j with
    | inl k => simp [d, h, jordanDiag]
    | inr k => simp [d, h, jordanDiag]
  have hv1O : ∀ i j, i ≠ j → (Q.comp P1.subtype).polarBilin (v1 i) (v1 j) = 0 :=
    fun i j hij => hbNO _ _ (fun h => hij (finSumFinEquiv.symm.injective (Sum.inr.inj h)))
  let s1 : P1 →ₗ[R] (Fin r → R) :=
    { toFun := fun x j => bN.repr (sN x.1) (Sum.inr (finSumFinEquiv.symm j))
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hs1 : ∀ i j, s1 (v1 i) j = if i = j then 1 else 0 := by
    intro i j
    have hfix : sN (v1 i).1 = bN (Sum.inr (finSumFinEquiv.symm i)) :=
      LinearMap.congr_fun hsN (bN (Sum.inr (finSumFinEquiv.symm i)))
    change bN.repr (sN (v1 i).1) (Sum.inr (finSumFinEquiv.symm j)) = _
    rw [hfix, bN.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : (Sum.inr (finSumFinEquiv.symm i) : JordanIndex m₀ exps.length z) ≠
          Sum.inr (finSumFinEquiv.symm j) :=
        fun he => h (finSumFinEquiv.symm.injective (Sum.inr.inj he))
      simp [h, hne]
  obtain ⟨u1, P2, hu1Q, hu1O, hvu1, hP2O, hreg2, hspan2⟩ :=
    extend_deg_basis r (Q.comp P1.subtype) hreg1 d v1 s1 hd_const hv1Q hv1O hs1
  let P2M : Submodule R M := P2.map P1.subtype
  let eP2 : P2 ≃ₗ[R] P2M := Submodule.equivMapOfInjective P1.subtype Subtype.val_injective P2
  have hreg2M : IsRegular (Q.comp P2M.subtype) :=
    isRegular_map_subtype Q P1 P2
      (fun x y h => hreg2.1 (LinearMap.ext fun z => h z))
      (fun f => let ⟨x, hx⟩ := hreg2.2 f; ⟨x, fun y => LinearMap.congr_fun hx y⟩)
  obtain ⟨bf, hbfQ, hbfO⟩ := exists_orthonormal_of_regular (Q.comp P2M.subtype) hreg2M
  let l := Module.finrank R P2M
  let vec : ExtIndex m₀ r l → M
    | Sum.inl i => e0 i
    | Sum.inr (Sum.inl j) => (v1 j).1
    | Sum.inr (Sum.inr (Sum.inl j)) => (u1 j).1
    | Sum.inr (Sum.inr (Sum.inr p)) => (bf p).1
  have hvec_pol : ∀ a b : ExtIndex m₀ r l, a ≠ b →
      Q.polarBilin (vec a) (vec b) =
        match a, b with
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => if i = j then 1 else 0
        | _, _ => 0 := by
    rintro (i | i | i | i) (j | j | j | j) hab
    · exact he0O i j (fun h => hab (by rw [h]))
    · exact (v1 j).2 i
    · exact (u1 j).2 i
    · dsimp only [vec]; rcases (bf j).2 with ⟨q, _, hq⟩; rw [← hq]; exact q.2 i
    · rw [polar_symm]; exact (v1 i).2 j
    · exact hv1O i j (fun h => hab (by rw [h]))
    · exact hvu1 i j
    · dsimp only [vec]; rcases (bf j).2 with ⟨q, hq, hqm⟩; rw [← hqm]; exact (hP2O i q hq).1
    · rw [polar_symm]; exact (u1 i).2 j
    · rw [polar_symm]
      change (Q.comp P1.subtype).polarBilin (v1 j) (u1 i) = if i = j then 1 else 0
      rw [hvu1 j i]; exact if_congr eq_comm rfl rfl
    · exact hu1O i j
    · dsimp only [vec]; rcases (bf j).2 with ⟨q, hq, hqm⟩; rw [← hqm]; exact (hP2O i q hq).2
    · dsimp only [vec]; rcases (bf i).2 with ⟨q, _, hqm⟩; rw [← hqm, polar_symm]; exact q.2 j
    · dsimp only [vec]; rcases (bf i).2 with ⟨q, hq, hqm⟩; rw [← hqm, polar_symm]
      exact (hP2O j q hq).1
    · dsimp only [vec]; rcases (bf i).2 with ⟨q, hq, hqm⟩; rw [← hqm, polar_symm]
      exact (hP2O j q hq).2
    · exact hbfO i j (fun h => hab (by rw [h]))
  have hvec_Q : ∀ a : ExtIndex m₀ r l, Q (vec a) =
      match a with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl j) => d j
      | Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => 1 := by
    rintro (i | j | j | p)
    · exact he0Q i
    · exact hv1Q j
    · exact hu1Q j
    · exact hbfQ p
  have hli : LinearIndependent R vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hpa : ∀ b : ExtIndex m₀ r l, Q.polarBilin (∑ k, c k • vec k) (vec b) = 0 := by
      intro b; rw [hc, map_zero, LinearMap.zero_apply]
    have hcoeff_u : ∀ j : Fin r, c (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 := hpa (Sum.inr (Sum.inr (Sum.inl j)))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inl j))] at h0
      · rw [polar_smul_l,
          hvec_pol (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp)] at h0
        simpa using h0
      · rintro (k | k | k | k) _ hne <;> rw [polar_smul_l]
        · rw [hvec_pol (Sum.inl k) (Sum.inr (Sum.inr (Sum.inl j))) (by simp), mul_zero]
        · have hkj : k ≠ j := fun h => hne (by rw [h])
          rw [hvec_pol (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp)]
          simp [hkj]
        · by_cases hkj : k = j
          · subst hkj; rw [polar_self, hvec_Q (Sum.inr (Sum.inr (Sum.inl k))), mul_zero, mul_zero]
          · have hne' : (Sum.inr (Sum.inr (Sum.inl k)) : ExtIndex m₀ r l) ≠
                Sum.inr (Sum.inr (Sum.inl j)) := fun h => hkj (by cases h; rfl)
            rw [hvec_pol _ _ hne', mul_zero]
        · rw [hvec_pol (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inr (Sum.inl j))) (by simp),
            mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rcases a with i | j | j | p
    · have h0 := hpa (Sum.inl i)
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inl i)] at h0
      · rw [polar_smul_l, polar_self, hvec_Q (Sum.inl i), mul_one] at h0
        exact mul_left_cancel₀ two_ne_zero_R (by rw [mul_comm, mul_zero]; exact h0)
      · rintro (k | k | k | k) _ hne <;> rw [polar_smul_l, hvec_pol _ (Sum.inl i) hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · exact hcoeff_u j
    · have h0 := hpa (Sum.inr (Sum.inl j))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inl j)))] at h0
      · rw [polar_smul_l,
          hvec_pol (Sum.inr (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inl j)) (by simp)] at h0
        simpa using h0
      · rintro (k | k | k | k) _ hne
        · rw [polar_smul_l, hvec_pol (Sum.inl k) (Sum.inr (Sum.inl j)) (by simp), mul_zero]
        · rw [hcoeff_u k, zero_smul, map_zero, LinearMap.zero_apply]
        · have hkj : k ≠ j := fun h => hne (by rw [h])
          rw [polar_smul_l,
            hvec_pol (Sum.inr (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl j)) (by simp)]
          simp [hkj]
        · rw [polar_smul_l,
            hvec_pol (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inl j)) (by simp), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h0 := hpa (Sum.inr (Sum.inr (Sum.inr p)))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr p)))] at h0
      · rw [polar_smul_l, polar_self, hvec_Q (Sum.inr (Sum.inr (Sum.inr p))), mul_one] at h0
        exact mul_left_cancel₀ two_ne_zero_R (by rw [mul_comm, mul_zero]; exact h0)
      · rintro (k | k | k | k) _ hne <;>
          rw [polar_smul_l, hvec_pol _ (Sum.inr (Sum.inr (Sum.inr p))) hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsp : ⊤ ≤ Submodule.span R (Set.range vec) := by
    intro x _
    obtain ⟨ce, p1, hx1⟩ := hspan1 x
    obtain ⟨cv, cu, p2, hp1⟩ := hspan2 p1
    have hp1' : p1.1 = (∑ j, cv j • (v1 j).1) + (∑ j, cu j • (u1 j).1) + p2.1.1 := by
      have := congrArg P1.subtype hp1
      simpa [map_add, map_sum] using this
    have hp2' : p2.1.1 = ∑ p, bf.repr (eP2 p2) p • (bf p).1 :=
      basis_val_sum bf (eP2 p2)
    rw [hx1, hp1', hp2']
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) ?_
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩))
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩)))
      (Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr p)), rfl⟩))
  let B : Module.Basis (ExtIndex m₀ r l) R M := Module.Basis.mk hli hsp
  have hB : ∀ a, B a = vec a := fun a => Module.Basis.mk_apply hli hsp a
  have hcard : m₀ + 2 * r + l = Module.finrank R M := by
    have h := Module.finrank_eq_card_basis B
    simp only [ExtIndex, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hN_eq : N = Submodule.span R (Set.range (fun i : Fin m₀ => B (Sum.inl i)) ∪
      Set.range (fun j : Fin r => B (Sum.inr (Sum.inl j)))) := by
    apply le_antisymm
    · intro x hx
      have hxs := basis_val_sum bN ⟨x, hx⟩
      change x = _ at hxs
      rw [hxs]
      refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rcases idx with i | k | k
      · exact Or.inl ⟨i, by dsimp only; rw [hB]⟩
      · refine Or.inr ⟨finSumFinEquiv (Sum.inl k), ?_⟩
        dsimp only; rw [hB]; simp [vec, v1]
      · refine Or.inr ⟨finSumFinEquiv (Sum.inr k), ?_⟩
        dsimp only; rw [hB]; simp [vec, v1]
    · refine Submodule.span_le.mpr ?_
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · dsimp only; rw [hB]; exact (bN (Sum.inl i)).2
      · dsimp only; rw [hB]; exact (bN (Sum.inr (finSumFinEquiv.symm j))).2
  refine ⟨l, B, hcard, ?_, ?_, ?_, ?_, ?_, hN_eq⟩
  · intro i; rw [hB]; exact he0Q i
  · intro j; rw [hB]; exact hv1Q j
  · intro j; rw [hB]; exact hu1Q j
  · intro p; rw [hB]; exact hbfQ p
  · intro a b hab; rw [hB, hB]; exact hvec_pol a b hab

/-! ### Section 5: Realizability, `O(Q)`-orbits, `SO(Q)`-splitting, and mod-`t` parity -/

private lemma det_eq_one_or_neg_one {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    (g : M ≃ₗ[R] M) (hg : IsOrthogonal Q g) :
    LinearMap.det g.toLinearMap = 1 ∨ LinearMap.det g.toLinearMap = -1 := by
  obtain ⟨b, hbQ, hbO⟩ := exists_orthonormal_of_regular Q hreg
  let A : Matrix (Fin (Module.finrank R M)) (Fin (Module.finrank R M)) R :=
    LinearMap.toMatrix b b g.toLinearMap
  have hpol : ∀ x y : M, Q.polarBilin (g x) (g y) = Q.polarBilin x y := by
    intro x y
    change Q (g x + g y) - Q (g x) - Q (g y) = Q (x + y) - Q x - Q y
    rw [← map_add, hg, hg, hg]
  have hATA : A.transpose * A = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hpol (b i) (b j)
    have hgi : g (b i) = ∑ k, A k i • b k := by
      simp [A, LinearMap.toMatrix_apply, b.sum_repr]
    have hgj : g (b j) = ∑ l, A l j • b l := by
      simp [A, LinearMap.toMatrix_apply, b.sum_repr]
    rw [hgi, hgj, polar_sum_l] at h1
    have hsum : ∑ k, Q.polarBilin (A k i • b k) (∑ l, A l j • b l) =
        2 * ∑ k, A k i * A k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [polar_smul_l, polar_symm, polar_ortho_sum Q b hbO, hbQ k]
      ring
    rw [hsum] at h1
    have hrhs : Q.polarBilin (b i) (b j) = 2 * (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst h; rw [polar_self, hbQ i]; simp
      · simp [hbO i j h, h]
    rw [hrhs] at h1
    have hcancel := mul_left_cancel₀ two_ne_zero_R h1
    simpa [Matrix.transpose_apply] using hcancel
  have hdet_sq : A.det * A.det = 1 := by
    have := congrArg Matrix.det hATA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact this
  have hfac : (A.det - 1) * (A.det + 1) = 0 := by linear_combination hdet_sq
  have hdet_eq : LinearMap.det g.toLinearMap = A.det :=
    (LinearMap.det_toMatrix b g.toLinearMap).symm
  rw [hdet_eq]
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private lemma exists_saturated_of_valid {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {m₀ : ℕ} {exps : List ℕ} {z : ℕ}
    (hv : ValidJordanType (Module.finrank R M) m₀ exps z) :
    ∃ N : Submodule R M, IsSaturated N ∧ HasJordanType Q N m₀ exps z := by
  classical
  obtain ⟨hpw, hpos, hle⟩ := hv
  obtain ⟨be, hbeQ, hbeO⟩ := exists_orthonormal_of_regular Q hreg
  let r := exps.length + z
  let l := Module.finrank R M - (m₀ + 2 * r)
  have hsum_dim : m₀ + 2 * r + l = Module.finrank R M := by omega
  let eIdx : ExtIndex m₀ r l ≃ Fin (Module.finrank R M) :=
    (Fintype.equivFinOfCardEq (by
      simp only [ExtIndex, Fintype.card_sum, Fintype.card_fin]; omega))
  let b := be.reindex eIdx.symm
  have hbQ : ∀ a, Q (b a) = 1 := fun a => by simpa [b] using hbeQ (eIdx a)
  have hbO : ∀ a c, a ≠ c → Q.polarBilin (b a) (b c) = 0 :=
    fun a c hac => by simpa [b] using hbeO _ _ (eIdx.injective.ne hac)
  let cI : R := PowerSeries.C Complex.I
  have hcI2 : cI * cI = -1 := by
    simp only [cI, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  let d : Fin r → R := fun j =>
    Sum.elim (fun k : Fin exps.length => PowerSeries.X ^ exps.get k) (fun _ : Fin z => (0 : R))
      (finSumFinEquiv.symm j)
  let pV : Fin r → M := fun j =>
    inv2 • (b (Sum.inr (Sum.inl j)) + cI • b (Sum.inr (Sum.inr (Sum.inl j))))
  let qV : Fin r → M := fun j =>
    inv2 • (b (Sum.inr (Sum.inl j)) - cI • b (Sum.inr (Sum.inr (Sum.inl j))))
  have hpQ : ∀ j, Q (pV j) = 0 := by
    intro j
    dsimp only [pV]
    rw [Q.map_smul, smul_eq_mul, quad_add, hbQ, Q.map_smul, smul_eq_mul, hbQ,
      polar_smul_r, hbO _ _ (by simp), mul_zero, add_zero, hcI2]
    ring
  have hqQ : ∀ j, Q (qV j) = 0 := by
    intro j
    dsimp only [qV]
    rw [Q.map_smul, smul_eq_mul, quad_sub, hbQ, Q.map_smul, smul_eq_mul, hbQ,
      polar_smul_r, hbO _ _ (by simp), mul_zero, sub_zero, hcI2]
    ring
  have hpq : ∀ i j, Q.polarBilin (pV i) (qV j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [pV, qV]
    rw [polar_smul_l, polar_smul_r, polar_add_l, polar_sub_r, polar_sub_r,
      polar_smul_l, polar_smul_l, polar_smul_r, polar_smul_r,
      hbO (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp),
      hbO (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j)) (by simp)]
    by_cases h : i = j
    · subst h
      rw [polar_self, polar_self, hbQ, hbQ, if_pos rfl]
      calc
        inv2 * (inv2 * (2 * 1 - cI * 0 + (cI * 0 - cI * (cI * (2 * 1)))))
            = inv2 * inv2 * (2 * (1 - cI * cI)) := by ring
        _ = (2 * inv2) * (2 * inv2) := by rw [hcI2]; ring
        _ = 1 := by rw [two_mul_inv2, mul_one]
    · have h1 : (Sum.inr (Sum.inl i) : ExtIndex m₀ r l) ≠ Sum.inr (Sum.inl j) :=
        fun he => h (by cases he; rfl)
      have h2 : (Sum.inr (Sum.inr (Sum.inl i)) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inr (Sum.inl j)) := fun he => h (by cases he; rfl)
      rw [hbO _ _ h1, hbO _ _ h2, if_neg h]; ring
  have hpp : ∀ i j, Q.polarBilin (pV i) (pV j) = 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [polar_self, hpQ, mul_zero]
    · have h1 : (Sum.inr (Sum.inl i) : ExtIndex m₀ r l) ≠ Sum.inr (Sum.inl j) :=
        fun he => h (by cases he; rfl)
      have h2 : (Sum.inr (Sum.inr (Sum.inl i)) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inr (Sum.inl j)) := fun he => h (by cases he; rfl)
      dsimp only [pV]
      rw [polar_smul_l, polar_smul_r, polar_add_l, polar_add_r, polar_add_r,
        polar_smul_l, polar_smul_l, polar_smul_r, polar_smul_r,
        hbO _ _ h1, hbO _ _ h2, hbO _ _ (by simp), hbO _ _ (by simp)]
      ring
  have hqq : ∀ i j, Q.polarBilin (qV i) (qV j) = 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [polar_self, hqQ, mul_zero]
    · have h1 : (Sum.inr (Sum.inl i) : ExtIndex m₀ r l) ≠ Sum.inr (Sum.inl j) :=
        fun he => h (by cases he; rfl)
      have h2 : (Sum.inr (Sum.inr (Sum.inl i)) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inr (Sum.inl j)) := fun he => h (by cases he; rfl)
      dsimp only [qV]
      rw [polar_smul_l, polar_smul_r, polar_sub_l, polar_sub_r, polar_sub_r,
        polar_smul_l, polar_smul_l, polar_smul_r, polar_smul_r,
        hbO _ _ h1, hbO _ _ h2, hbO _ _ (by simp), hbO _ _ (by simp)]
      ring
  let vV : Fin r → M := fun j => pV j + d j • qV j
  let wVec : ExtIndex m₀ r l → M
    | Sum.inl i => b (Sum.inl i)
    | Sum.inr (Sum.inl j) => vV j
    | Sum.inr (Sum.inr (Sum.inl j)) => qV j
    | Sum.inr (Sum.inr (Sum.inr p)) => b (Sum.inr (Sum.inr (Sum.inr p)))
  have hw_Q_v : ∀ j, Q (vV j) = d j := by
    intro j
    dsimp only [vV]
    rw [quad_add, hpQ, Q.map_smul, hqQ, smul_zero, polar_smul_r, hpq, if_pos rfl]
    ring
  have hw_sp : ⊤ ≤ Submodule.span R (Set.range wVec) := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    rcases a with i | j | j | p
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · have hp_mem : pV j ∈ Submodule.span R (Set.range wVec) := by
        have h : pV j = vV j - d j • qV j := by dsimp only [vV]; abel
        rw [h]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩))
      have hq_mem : qV j ∈ Submodule.span R (Set.range wVec) :=
        Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩
      have heq : b (Sum.inr (Sum.inl j)) = pV j + qV j := by
        simp only [pV, qV, ← smul_add]
        have : b (Sum.inr (Sum.inl j)) + cI • b (Sum.inr (Sum.inr (Sum.inl j))) +
            (b (Sum.inr (Sum.inl j)) - cI • b (Sum.inr (Sum.inr (Sum.inl j)))) =
            (2 : R) • b (Sum.inr (Sum.inl j)) := by rw [two_smul]; abel
        rw [this, smul_smul, inv2_mul_two, one_smul]
      rw [heq]; exact Submodule.add_mem _ hp_mem hq_mem
    · have hp_mem : pV j ∈ Submodule.span R (Set.range wVec) := by
        have h : pV j = vV j - d j • qV j := by dsimp only [vV]; abel
        rw [h]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩))
      have hq_mem : qV j ∈ Submodule.span R (Set.range wVec) :=
        Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩
      have heq : b (Sum.inr (Sum.inr (Sum.inl j))) = (-cI) • (pV j - qV j) := by
        simp only [pV, qV, ← smul_sub]
        have : b (Sum.inr (Sum.inl j)) + cI • b (Sum.inr (Sum.inr (Sum.inl j))) -
            (b (Sum.inr (Sum.inl j)) - cI • b (Sum.inr (Sum.inr (Sum.inl j)))) =
            ((2 : R) * cI) • b (Sum.inr (Sum.inr (Sum.inl j))) := by
          rw [mul_smul, two_smul]; abel
        rw [this, smul_smul, smul_smul]
        have h1 : -cI * inv2 * (2 * cI) = 1 := by
          calc -cI * inv2 * (2 * cI) = -(inv2 * 2) * (cI * cI) := by ring
            _ = 1 := by rw [inv2_mul_two, hcI2]; ring
        rw [h1, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hp_mem hq_mem)
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr p)), rfl⟩
  have hB_pol : ∀ a c : ExtIndex m₀ r l, a ≠ c →
      Q.polarBilin (wVec a) (wVec c) =
        match a, c with
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => if i = j then 1 else 0
        | _, _ => 0 := by
    have he_p : ∀ i j, Q.polarBilin (b (Sum.inl i)) (pV j) = 0 := fun i j => by
      dsimp only [pV]
      rw [polar_smul_r, polar_add_r, polar_smul_r, hbO _ _ (by simp), hbO _ _ (by simp)]; ring
    have he_q : ∀ i j, Q.polarBilin (b (Sum.inl i)) (qV j) = 0 := fun i j => by
      dsimp only [qV]
      rw [polar_smul_r, polar_sub_r, polar_smul_r, hbO _ _ (by simp), hbO _ _ (by simp)]; ring
    have hf_p : ∀ p j, Q.polarBilin (b (Sum.inr (Sum.inr (Sum.inr p)))) (pV j) = 0 := fun p j => by
      dsimp only [pV]
      rw [polar_smul_r, polar_add_r, polar_smul_r, hbO _ _ (by simp), hbO _ _ (by simp)]; ring
    have hf_q : ∀ p j, Q.polarBilin (b (Sum.inr (Sum.inr (Sum.inr p)))) (qV j) = 0 := fun p j => by
      dsimp only [qV]
      rw [polar_smul_r, polar_sub_r, polar_smul_r, hbO _ _ (by simp), hbO _ _ (by simp)]; ring
    have hv_def : ∀ j, vV j = pV j + d j • qV j := fun _ => rfl
    rintro (i | i | i | i) (j | j | j | j) hac
    · exact hbO _ _ hac
    · change Q.polarBilin (b (Sum.inl i)) (vV j) = 0
      rw [hv_def, polar_add_r, he_p, polar_smul_r, he_q, mul_zero, add_zero]
    · exact he_q i j
    · exact hbO _ _ hac
    · change Q.polarBilin (vV i) (b (Sum.inl j)) = 0
      rw [polar_symm, hv_def, polar_add_r, he_p, polar_smul_r, he_q, mul_zero, add_zero]
    · have hij : i ≠ j := fun h => hac (by rw [h])
      change Q.polarBilin (vV i) (vV j) = 0
      rw [hv_def i, hv_def j, polar_add_l, polar_add_r, polar_add_r, hpp,
        polar_smul_r, hpq, polar_smul_l, polar_symm Q (qV i) (pV j), hpq,
        polar_smul_l, polar_smul_r, hqq, if_neg hij, if_neg hij.symm]
      ring
    · change Q.polarBilin (vV i) (qV j) = _
      rw [hv_def, polar_add_l, hpq, polar_smul_l, hqq, mul_zero, add_zero]
    · change Q.polarBilin (vV i) (b (Sum.inr (Sum.inr (Sum.inr j)))) = 0
      rw [polar_symm, hv_def, polar_add_r, hf_p, polar_smul_r, hf_q, mul_zero, add_zero]
    · rw [polar_symm]; exact he_q j i
    · change Q.polarBilin (qV i) (vV j) = _
      rw [polar_symm, hv_def, polar_add_l, hpq, polar_smul_l, hqq, mul_zero, add_zero]
      exact if_congr eq_comm rfl rfl
    · exact hqq i j
    · rw [polar_symm]; exact hf_q j i
    · exact hbO _ _ hac
    · change Q.polarBilin (b (Sum.inr (Sum.inr (Sum.inr i)))) (vV j) = 0
      rw [hv_def, polar_add_r, hf_p, polar_smul_r, hf_q, mul_zero, add_zero]
    · exact hf_q i j
    · exact hbO _ _ hac
  have hw_li : LinearIndependent R wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hpa : ∀ x : ExtIndex m₀ r l, Q.polarBilin (∑ k, c k • wVec k) (wVec x) = 0 := by
      intro x; rw [hc, map_zero, LinearMap.zero_apply]
    have hcu : ∀ j : Fin r, c (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 := hpa (Sum.inr (Sum.inr (Sum.inl j)))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inl j))] at h0
      · rw [polar_smul_l,
          hB_pol (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp)] at h0
        simpa using h0
      · rintro (k | k | k | k) _ hne <;> rw [polar_smul_l]
        · rw [hB_pol (Sum.inl k) (Sum.inr (Sum.inr (Sum.inl j))) (by simp), mul_zero]
        · have hkj : k ≠ j := fun h => hne (by rw [h])
          rw [hB_pol (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp)]
          simp [hkj]
        · by_cases hkj : k = j
          · subst hkj; change c _ * Q.polarBilin (qV k) (qV k) = 0
            rw [polar_self, hqQ, mul_zero, mul_zero]
          · have hne' : (Sum.inr (Sum.inr (Sum.inl k)) : ExtIndex m₀ r l) ≠
                Sum.inr (Sum.inr (Sum.inl j)) := fun h => hkj (by cases h; rfl)
            rw [hB_pol _ _ hne', mul_zero]
        · rw [hB_pol (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inr (Sum.inl j))) (by simp),
            mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rcases a with i | j | j | p
    · have h0 := hpa (Sum.inl i)
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inl i)] at h0
      · rw [polar_smul_l, polar_self] at h0
        change c (Sum.inl i) * (2 * Q (b (Sum.inl i))) = 0 at h0
        rw [hbQ, mul_one] at h0
        exact mul_left_cancel₀ two_ne_zero_R (by rw [mul_comm, mul_zero]; exact h0)
      · rintro (k | k | k | k) _ hne <;> rw [polar_smul_l, hB_pol _ (Sum.inl i) hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · exact hcu j
    · have h0 := hpa (Sum.inr (Sum.inl j))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inl j)))] at h0
      · rw [polar_smul_l,
          hB_pol (Sum.inr (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inl j)) (by simp)] at h0
        simpa using h0
      · rintro (k | k | k | k) _ hne
        · rw [polar_smul_l, hB_pol (Sum.inl k) (Sum.inr (Sum.inl j)) (by simp), mul_zero]
        · rw [hcu k, zero_smul, map_zero, LinearMap.zero_apply]
        · have hkj : k ≠ j := fun h => hne (by rw [h])
          rw [polar_smul_l, hB_pol (Sum.inr (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl j)) (by simp)]
          simp [hkj]
        · rw [polar_smul_l, hB_pol (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inl j)) (by simp),
            mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h0 := hpa (Sum.inr (Sum.inr (Sum.inr p)))
      rw [polar_sum_l, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr p)))] at h0
      · rw [polar_smul_l, polar_self] at h0
        change c _ * (2 * Q (b (Sum.inr (Sum.inr (Sum.inr p))))) = 0 at h0
        rw [hbQ, mul_one] at h0
        exact mul_left_cancel₀ two_ne_zero_R (by rw [mul_comm, mul_zero]; exact h0)
      · rintro (k | k | k | k) _ hne <;>
          rw [polar_smul_l, hB_pol _ (Sum.inr (Sum.inr (Sum.inr p))) hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  let bw : Module.Basis (ExtIndex m₀ r l) R M := Module.Basis.mk hw_li hw_sp
  have hbw : ∀ a, bw a = wVec a := fun a => Module.Basis.mk_apply hw_li hw_sp a
  let N : Submodule R M := Submodule.span R
    (Set.range (fun i : Fin m₀ => bw (Sum.inl i)) ∪
      Set.range (fun j : Fin r => bw (Sum.inr (Sum.inl j))))
  let eJ : JordanIndex m₀ exps.length z ≃ Fin m₀ ⊕ Fin r :=
    Equiv.sumCongr (Equiv.refl _) finSumFinEquiv
  let qMap : M →ₗ[R] (Fin r ⊕ Fin l → R) :=
    { toFun := fun x idx =>
        match idx with
        | Sum.inl j => bw.repr x (Sum.inr (Sum.inr (Sum.inl j)))
        | Sum.inr p => bw.repr x (Sum.inr (Sum.inr (Sum.inr p)))
      map_add' := fun x y => funext fun
        | Sum.inl j => by simp
        | Sum.inr p => by simp
      map_smul' := fun c x => funext fun
        | Sum.inl j => by simp
        | Sum.inr p => by simp }
  have hN_ker : N = LinearMap.ker qMap := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact funext fun | Sum.inl _ => by simp [qMap] | Sum.inr _ => by simp [qMap]
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact funext fun | Sum.inl _ => by simp [qMap] | Sum.inr _ => by simp [qMap]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [← bw.sum_repr x]
      refine Submodule.sum_mem _ fun a _ => ?_
      rcases a with i | j | j | p
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      · have h0 : bw.repr x (Sum.inr (Sum.inr (Sum.inl j))) = 0 := congrFun hx (Sum.inl j)
        rw [h0, zero_smul]; exact N.zero_mem
      · have h0 : bw.repr x (Sum.inr (Sum.inr (Sum.inr p))) = 0 := congrFun hx (Sum.inr p)
        rw [h0, zero_smul]; exact N.zero_mem
  have hsat : IsSaturated N := by
    rw [IsSaturated, hN_ker]
    refine Module.IsTorsionFree.mk fun r_s hr_s q₁ q₂ hcq => ?_
    have hsub : (r_s : R) • (q₁ - q₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hcq
    rw [← sub_eq_zero]
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LinearMap.ker qMap) (q₁ - q₂)
    rw [← hx] at hsub ⊢
    have hr0 : (r_s : R) ≠ 0 := fun h =>
      one_ne_zero (hr_s.left (by rw [h, zero_mul, zero_mul] : r_s * (1 : R) = r_s * 0))
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_ker, map_smul] at hsub
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact funext fun idx => (mul_eq_zero.mp (congrFun hsub idx)).resolve_left hr0
  let vecN : JordanIndex m₀ exps.length z → N
    | Sum.inl i => ⟨bw (Sum.inl i), Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
    | Sum.inr (Sum.inl k) => ⟨bw (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl k)))),
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)⟩
    | Sum.inr (Sum.inr k) => ⟨bw (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr k)))),
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)⟩
  have hliN : LinearIndependent R vecN := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    let cM : ExtIndex m₀ r l → R
      | Sum.inl i => c (Sum.inl i)
      | Sum.inr (Sum.inl j) => c (Sum.inr (finSumFinEquiv.symm j))
      | Sum.inr (Sum.inr _) => 0
    have hM : ∑ a, cM a • bw a = 0 := by
      have hv := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hv
      rw [← hv, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [cM, zero_smul, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_sum_type (f := fun a : JordanIndex m₀ exps.length z => c a • (vecN a).1)]
      congr 1
      rw [Fintype.sum_sum_type]
      refine (Equiv.sum_comp finSumFinEquiv (fun j : Fin r =>
        c (Sum.inr (finSumFinEquiv.symm j)) • bw (Sum.inr (Sum.inl j)))).symm.trans ?_
      rw [Fintype.sum_sum_type]
      simp [vecN]
    have hall := Fintype.linearIndependent_iff.mp bw.linearIndependent cM hM
    rcases idx with i | k | k
    · exact hall (Sum.inl i)
    · simpa [cM] using hall (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl k))))
    · simpa [cM] using hall (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr k))))
  have hspN : ⊤ ≤ Submodule.span R (Set.range vecN) := by
    rintro ⟨x, hx⟩ _
    have hsub : ∀ y ∈ N, ∀ hy : y ∈ N, (⟨y, hy⟩ : N) ∈ Submodule.span R (Set.range vecN) := by
      intro y hy
      refine Submodule.span_induction ?_ (fun _ => Submodule.zero_mem _)
        (fun a b ha hb hia hib _ => Submodule.add_mem _ (hia ha) (hib hb))
        (fun s a ha hia _ => Submodule.smul_mem _ s (hia ha)) hy
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) _
      · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
      · cases hj : finSumFinEquiv.symm j with
        | inl k =>
          have hj' : j = finSumFinEquiv (Sum.inl k) := by rw [← hj, Equiv.apply_symm_apply]
          subst hj'
          exact Submodule.subset_span ⟨Sum.inr (Sum.inl k), rfl⟩
        | inr k =>
          have hj' : j = finSumFinEquiv (Sum.inr k) := by rw [← hj, Equiv.apply_symm_apply]
          subst hj'
          exact Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩
    exact hsub x hx hx
  let bN : Module.Basis (JordanIndex m₀ exps.length z) R N := Module.Basis.mk hliN hspN
  have hbN_val : ∀ a, (bN a : M) = (vecN a).1 := fun a =>
    congrArg Subtype.val (Module.Basis.mk_apply hliN hspN a)
  refine ⟨N, hsat, hpw, hpos, bN, ?_, ?_⟩
  · rintro (i | k | k)
    · rw [hbN_val]; change Q (bw (Sum.inl i)) = 1; rw [hbw]; exact hbQ _
    · rw [hbN_val]
      change Q (bw (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl k))))) = PowerSeries.X ^ exps.get k
      rw [hbw]; change Q (vV _) = _; rw [hw_Q_v]; simp [d]
    · rw [hbN_val]
      change Q (bw (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr k))))) = 0
      rw [hbw]; change Q (vV _) = _; rw [hw_Q_v]; simp [d]
  · rintro (i | i | i) (j | j | j) hij <;> rw [hbN_val, hbN_val]
    · change Q.polarBilin (bw (Sum.inl i)) (bw (Sum.inl j)) = 0
      have hne : (Sum.inl i : ExtIndex m₀ r l) ≠ Sum.inl j :=
        fun h => hij (by rw [Sum.inl.inj h])
      rw [hbw, hbw, hB_pol (Sum.inl i) (Sum.inl j) hne]
    · change Q.polarBilin (bw (Sum.inl i)) (bw (Sum.inr (Sum.inl _))) = 0
      rw [hbw, hbw, hB_pol (Sum.inl i) (Sum.inr (Sum.inl _)) (by simp)]
    · change Q.polarBilin (bw (Sum.inl i)) (bw (Sum.inr (Sum.inl _))) = 0
      rw [hbw, hbw, hB_pol (Sum.inl i) (Sum.inr (Sum.inl _)) (by simp)]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inl j)) = 0
      rw [hbw, hbw, hB_pol (Sum.inr (Sum.inl _)) (Sum.inl j) (by simp)]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inr (Sum.inl _))) = 0
      have hne : (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl i))) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl j))) := fun h => hij (by
        have := Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj h)))
        rw [this])
      rw [hbw, hbw, hB_pol _ _ hne]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inr (Sum.inl _))) = 0
      have hne : (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl i))) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr j))) := fun h => by
        have := finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj h)); cases this
      rw [hbw, hbw, hB_pol _ _ hne]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inl j)) = 0
      rw [hbw, hbw, hB_pol (Sum.inr (Sum.inl _)) (Sum.inl j) (by simp)]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inr (Sum.inl _))) = 0
      have hne : (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr i))) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl j))) := fun h => by
        have := finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj h)); cases this
      rw [hbw, hbw, hB_pol _ _ hne]
    · change Q.polarBilin (bw (Sum.inr (Sum.inl _))) (bw (Sum.inr (Sum.inl _))) = 0
      have hne : (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr i))) : ExtIndex m₀ r l) ≠
          Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr j))) := fun h => hij (by
        have := Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj h)))
        rw [this])
      rw [hbw, hbw, hB_pol _ _ hne]

/-! ### Section 5b: Residue quadratic form, stabilizer det=1, and intersection-parity swap -/

private noncomputable def resBilinAdd {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : M ⧸ tMul M →+ (M ⧸ tMul M →+ ℂ) :=
  QuotientAddGroup.lift (tMul M).toAddSubgroup
    { toFun := fun x =>
        QuotientAddGroup.lift (tMul M).toAddSubgroup
          { toFun := fun y => PowerSeries.constantCoeff (Q.polarBilin x y)
            map_zero' := by simp
            map_add' := fun y₁ y₂ => by simp }
          (fun y hy => by
            obtain ⟨z, rfl⟩ := (mem_tMul_iff_exists y).mp hy
            simp)
      map_zero' := by
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
        change PowerSeries.constantCoeff (Q.polarBilin 0 y) = 0; simp
      map_add' := fun x₁ x₂ => by
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
        change PowerSeries.constantCoeff (Q.polarBilin (x₁ + x₂) y) =
          PowerSeries.constantCoeff (Q.polarBilin x₁ y) +
            PowerSeries.constantCoeff (Q.polarBilin x₂ y)
        simp }
    (fun x hx => by
      obtain ⟨z, rfl⟩ := (mem_tMul_iff_exists x).mp hx
      refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
      change PowerSeries.constantCoeff (Q.polarBilin ((PowerSeries.X : R) • z) y) = 0
      simp)

private noncomputable def resBilin {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) :
    LinearMap.BilinForm ℂ (RestrictScalars ℂ R (M ⧸ tMul M)) where
  toFun z₁ :=
    { toFun := fun z₂ =>
        resBilinAdd Q (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) z₁)
          (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) z₂)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        obtain ⟨x, rfl⟩ := resMk_surjective z₁
        obtain ⟨y, rfl⟩ := resMk_surjective a
        have hc : c • resMk y = resMk (PowerSeries.C c • y) := by
          rw [resMk_smul, PowerSeries.constantCoeff_C]
        rw [hc]
        have hm : ∀ m : M,
            RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk m) = Submodule.Quotient.mk m :=
          fun m => (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
        rw [hm x, hm (PowerSeries.C c • y), hm y]
        change PowerSeries.constantCoeff (Q.polarBilin x (PowerSeries.C c • y)) =
          c * PowerSeries.constantCoeff (Q.polarBilin x y)
        simp }
  map_add' a b := by
    refine LinearMap.ext fun z₂ => ?_
    change resBilinAdd Q (RestrictScalars.addEquiv ℂ R _ (a + b)) _ = _
    rw [map_add, map_add, AddMonoidHom.add_apply]; rfl
  map_smul' c a := by
    refine LinearMap.ext fun z₂ => ?_
    obtain ⟨x, rfl⟩ := resMk_surjective a
    obtain ⟨y, rfl⟩ := resMk_surjective z₂
    have hc : c • resMk x = resMk (PowerSeries.C c • x) := by
      rw [resMk_smul, PowerSeries.constantCoeff_C]
    rw [hc]
    have hm : ∀ m : M,
        RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk m) = Submodule.Quotient.mk m :=
      fun m => (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
    change resBilinAdd Q (RestrictScalars.addEquiv ℂ R _ (resMk (PowerSeries.C c • x)))
        (RestrictScalars.addEquiv ℂ R _ (resMk y)) =
      c * resBilinAdd Q (RestrictScalars.addEquiv ℂ R _ (resMk x))
        (RestrictScalars.addEquiv ℂ R _ (resMk y))
    rw [hm, hm, hm]
    change PowerSeries.constantCoeff (Q.polarBilin (PowerSeries.C c • x) y) =
      c * PowerSeries.constantCoeff (Q.polarBilin x y)
    simp

private lemma resBilin_mk {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) :
    resBilin Q (resMk x) (resMk y) = PowerSeries.constantCoeff (Q.polarBilin x y) := by
  have hm : ∀ m : M,
      RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk m) = Submodule.Quotient.mk m :=
    fun m => (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
  change resBilinAdd Q (RestrictScalars.addEquiv ℂ R _ (resMk x))
    (RestrictScalars.addEquiv ℂ R _ (resMk y)) = _
  rw [hm x, hm y]; rfl

private noncomputable def resMap {M : Type u} [AddCommGroup M] [Module R M]
    (g : M ≃ₗ[R] M) :
    RestrictScalars ℂ R (M ⧸ tMul M) ≃ₗ[ℂ] RestrictScalars ℂ R (M ⧸ tMul M) :=
  let qg : M ⧸ tMul M →ₗ[R] M ⧸ tMul M :=
    Submodule.mapQ (tMul M) (tMul M) g.toLinearMap (fun x hx => by
      obtain ⟨y, rfl⟩ := (mem_tMul_iff_exists x).mp hx
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, map_smul]; exact X_smul_mem_tMul (g y))
  let qgi : M ⧸ tMul M →ₗ[R] M ⧸ tMul M :=
    Submodule.mapQ (tMul M) (tMul M) g.symm.toLinearMap (fun x hx => by
      obtain ⟨y, rfl⟩ := (mem_tMul_iff_exists x).mp hx
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, map_smul]; exact X_smul_mem_tMul (g.symm y))
  let eqv := RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)
  { toFun := fun z => eqv.symm (qg (eqv z))
    invFun := fun z => eqv.symm (qgi (eqv z))
    map_add' := fun a b => by simp only [map_add]
    map_smul' := fun c z => by
      obtain ⟨x, rfl⟩ := resMk_surjective z
      apply eqv.injective
      change qg (eqv (c • resMk x)) = PowerSeries.C c • qg (eqv (resMk x))
      have hc : c • resMk x = resMk (PowerSeries.C c • x) := by
        rw [resMk_smul, PowerSeries.constantCoeff_C]
      rw [hc]
      rw [show eqv (resMk (PowerSeries.C c • x)) = Submodule.Quotient.mk (PowerSeries.C c • x)
          from eqv.apply_symm_apply _,
        show eqv (resMk x) = Submodule.Quotient.mk x from eqv.apply_symm_apply _]
      change Submodule.Quotient.mk (g (PowerSeries.C c • x)) =
        PowerSeries.C c • Submodule.Quotient.mk (g x)
      rw [map_smul]; rfl
    left_inv := fun z => by
      obtain ⟨x, rfl⟩ := resMk_surjective z
      apply eqv.injective
      have hm : eqv (resMk x) = Submodule.Quotient.mk x := eqv.apply_symm_apply _
      change qgi (eqv (eqv.symm (qg (eqv (resMk x))))) = eqv (resMk x)
      rw [eqv.apply_symm_apply, hm]
      change Submodule.Quotient.mk (g.symm (g x)) = Submodule.Quotient.mk x
      rw [g.symm_apply_apply]
    right_inv := fun z => by
      obtain ⟨x, rfl⟩ := resMk_surjective z
      apply eqv.injective
      have hm : eqv (resMk x) = Submodule.Quotient.mk x := eqv.apply_symm_apply _
      change qg (eqv (eqv.symm (qgi (eqv (resMk x))))) = eqv (resMk x)
      rw [eqv.apply_symm_apply, hm]
      change Submodule.Quotient.mk (g (g.symm x)) = Submodule.Quotient.mk x
      rw [g.apply_symm_apply] }

private lemma resMap_mk {M : Type u} [AddCommGroup M] [Module R M]
    (g : M ≃ₗ[R] M) (x : M) : resMap g (resMk x) = resMk (g x) := by
  apply (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).injective
  have hm : ∀ m : M,
      RestrictScalars.addEquiv ℂ R (M ⧸ tMul M) (resMk m) = Submodule.Quotient.mk m :=
    fun m => (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)).apply_symm_apply _
  simp only [resMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    AddEquiv.apply_symm_apply, hm, Submodule.mapQ_apply]
  rfl

private lemma resMap_conj_det {M : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (g : M ≃ₗ[R] M) :
    LinearMap.det
      ((resEquivOfBasis b).symm.trans ((resMap g).trans (resEquivOfBasis b))).toLinearMap =
      PowerSeries.constantCoeff (LinearMap.det g.toLinearMap) := by
  let e := resEquivOfBasis b
  let bC : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  have he_symm : ∀ i, e.symm (bC i) = resMk (b i) := by
    intro i; apply e.injective; funext j
    rw [e.apply_symm_apply, resEquivOfBasis_apply, b.repr_self, Finsupp.single_apply]
    dsimp only [bC]; rw [Pi.basisFun_apply, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let gC : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := e.symm.trans ((resMap g).trans e)
  let A := LinearMap.toMatrix b b g.toLinearMap
  let AC := LinearMap.toMatrix bC bC gC.toLinearMap
  have hmat : AC = A.map PowerSeries.constantCoeff := by
    refine Matrix.ext fun j i => ?_
    simp only [AC, A, Matrix.map_apply, LinearMap.toMatrix_apply]
    change gC (bC i) j = PowerSeries.constantCoeff (b.repr (g (b i)) j)
    change e (resMap g (e.symm (bC i))) j = _
    rw [he_symm, resMap_mk, resEquivOfBasis_apply]
  rw [← LinearMap.det_toMatrix bC, ← LinearMap.det_toMatrix b]
  change AC.det = PowerSeries.constantCoeff A.det
  rw [hmat, RingHom.map_det]; rfl

private lemma resMap_modT {M : Type u} [AddCommGroup M] [Module R M]
    (g : M ≃ₗ[R] M) (N : Submodule R M) :
    (modT N).map (resMap g).toLinearMap = modT (N.map g.toLinearMap) := by
  ext z
  obtain ⟨y, rfl⟩ := resMk_surjective z
  constructor
  · rintro ⟨w, hw, hEq⟩
    obtain ⟨x, rfl⟩ := resMk_surjective w
    change resMap g (resMk x) = resMk y at hEq
    rw [resMap_mk] at hEq
    obtain ⟨n, hn, hsub⟩ := (mem_modT_iff N x).mp hw
    rw [mem_modT_iff]
    refine ⟨g n, Submodule.mem_map_of_mem hn, ?_⟩
    have h1 : y - g x ∈ tMul M := (resMk_eq_zero_iff _).mp (by rw [resMk_sub, hEq, sub_self])
    have h2 : g x - g n ∈ tMul M := by
      rw [← map_sub]
      obtain ⟨u, hu⟩ := (mem_tMul_iff_exists _).mp hsub
      rw [hu, map_smul]; exact X_smul_mem_tMul _
    have : y - g n = (y - g x) + (g x - g n) := by abel
    rw [this]; exact Submodule.add_mem _ h1 h2
  · intro hy
    obtain ⟨_, ⟨n, hn, rfl⟩, hsub⟩ := (mem_modT_iff _ y).mp hy
    refine ⟨resMk n, resMk_mem_modT hn, ?_⟩
    change resMap g (resMk n) = resMk y
    rw [resMap_mk, eq_comm, ← sub_eq_zero, ← resMk_sub, resMk_eq_zero_iff]
    exact hsub

private lemma stab_iso_det_one {V : Type*} {r : ℕ} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V)
    (b : Module.Basis (Fin r ⊕ Fin r) ℂ V)
    (hB_ll : ∀ i j, B (b (Sum.inl i)) (b (Sum.inl j)) = 0)
    (hB_lr : ∀ i j, B (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then 1 else 0)
    (h : V ≃ₗ[ℂ] V)
    (hB : ∀ x y, B (h x) (h y) = B x y)
    (hstab : ∀ i : Fin r, h (b (Sum.inl i)) ∈
      Submodule.span ℂ (Set.range (fun k : Fin r => b (Sum.inl k)))) :
    LinearMap.det h.toLinearMap = 1 := by
  classical
  let Mh : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
    LinearMap.toMatrix b b h.toLinearMap
  have h21 : Matrix.toBlocks₂₁ Mh = 0 := by
    refine Matrix.ext fun j i => ?_
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, Mh,
      LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun c _ _ ha => by simp [ha]) (hstab i)
    rintro _ ⟨k, rfl⟩
    simp
  have hAD : (Matrix.toBlocks₁₁ Mh).transpose * Matrix.toBlocks₂₂ Mh = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := hB (b (Sum.inl i)) (b (Sum.inr j))
    rw [hB_lr i j] at hij
    have hhi : h (b (Sum.inl i)) = ∑ k : Fin r, Mh (Sum.inl k) (Sum.inl i) • b (Sum.inl k) := by
      have hs := (b.sum_repr (h (b (Sum.inl i)))).symm
      rw [Fintype.sum_sum_type] at hs
      have hz : ∑ k : Fin r, b.repr (h (b (Sum.inl i))) (Sum.inr k) • b (Sum.inr k) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hk : Mh.toBlocks₂₁ k i = 0 := congrFun (congrFun h21 k) i
          simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Mh, LinearMap.toMatrix_apply,
            LinearEquiv.coe_coe] at hk
          rw [hk, zero_smul]
      rw [hz, add_zero] at hs
      simpa [Mh, LinearMap.toMatrix_apply] using hs
    have hhj : h (b (Sum.inr j)) =
        (∑ l : Fin r, Mh (Sum.inl l) (Sum.inr j) • b (Sum.inl l)) +
        (∑ l : Fin r, Mh (Sum.inr l) (Sum.inr j) • b (Sum.inr l)) := by
      have hs := (b.sum_repr (h (b (Sum.inr j)))).symm
      rw [Fintype.sum_sum_type] at hs
      simpa [Mh, LinearMap.toMatrix_apply] using hs
    rw [hhi, hhj, map_sum, LinearMap.sum_apply] at hij
    have hcalc : ∑ k : Fin r,
        B (Mh (Sum.inl k) (Sum.inl i) • b (Sum.inl k))
          ((∑ l, Mh (Sum.inl l) (Sum.inr j) • b (Sum.inl l)) +
           ∑ l, Mh (Sum.inr l) (Sum.inr j) • b (Sum.inr l)) =
        ∑ k : Fin r, Mh (Sum.inl k) (Sum.inl i) * Mh (Sum.inr k) (Sum.inr j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_add, map_sum, map_sum, smul_eq_mul]
      have hz1 : ∑ l : Fin r, B (b (Sum.inl k)) (Mh (Sum.inl l) (Sum.inr j) • b (Sum.inl l)) = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [hB_ll k l]
      rw [hz1, zero_add, Finset.sum_eq_single k]
      · simp [hB_lr k k]
      · intro l _ hlk; simp [hB_lr k l, hlk.symm]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
    rw [hcalc] at hij
    exact hij
  rw [← LinearMap.det_toMatrix b h.toLinearMap]
  change Mh.det = 1
  rw [← Matrix.fromBlocks_toBlocks Mh, h21, Matrix.det_fromBlocks_zero₂₁]
  have hd := congrArg Matrix.det hAD
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  exact hd

private lemma swap_iso_parity {V : Type*} {r : ℕ} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V)
    (hB_sym : ∀ x y, B x y = B y x)
    (hB_bij : Function.Bijective B)
    (hdimV : Module.finrank ℂ V = 2 * r)
    (L₁ L₂ : Submodule ℂ V)
    (hiso1 : ∀ x ∈ L₁, ∀ y ∈ L₁, B x y = 0)
    (hiso2 : ∀ x ∈ L₂, ∀ y ∈ L₂, B x y = 0)
    (hd1 : Module.finrank ℂ L₁ = r) (hd2 : Module.finrank ℂ L₂ = r) :
    ∃ h : V ≃ₗ[ℂ] V,
      (∀ x y, B (h x) (h y) = B x y) ∧
      L₁.map h.toLinearMap = L₂ ∧
      LinearMap.det h.toLinearMap = (-1 : ℂ) ^ (r - Module.finrank ℂ ↥(L₁ ⊓ L₂)) := by
  classical
  let I : Submodule ℂ V := L₁ ⊓ L₂
  let s := Module.finrank ℂ I
  let d := r - s
  have hs_le : s ≤ r := by
    rw [← hd1]; exact Submodule.finrank_mono inf_le_left
  let I1 : Submodule ℂ L₁ := I.comap L₁.subtype
  let I2 : Submodule ℂ L₂ := I.comap L₂.subtype
  obtain ⟨A1, hA1⟩ := Submodule.exists_isCompl I1
  obtain ⟨B2, hB2⟩ := Submodule.exists_isCompl I2
  let A : Submodule ℂ V := A1.map L₁.subtype
  let Bs : Submodule ℂ V := B2.map L₂.subtype
  have hI_A_sup : I ⊔ A = L₁ := by
    apply le_antisymm
    · refine sup_le inf_le_left ?_; rintro _ ⟨x, _, rfl⟩; exact x.2
    · intro x hx
      have hm : (⟨x, hx⟩ : L₁) ∈ I1 ⊔ A1 := by rw [hA1.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
      have heq : x = a.1 + b.1 := (congrArg L₁.subtype hab).symm
      rw [heq]; exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hI_A_inf : I ⊓ A = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxI, ⟨a, ha, rfl⟩⟩
    have : a ∈ I1 ⊓ A1 := ⟨hxI, ha⟩
    rw [hA1.inf_eq_bot] at this
    exact congrArg Subtype.val this
  have hI_B_sup : I ⊔ Bs = L₂ := by
    apply le_antisymm
    · refine sup_le inf_le_right ?_; rintro _ ⟨x, _, rfl⟩; exact x.2
    · intro x hx
      have hm : (⟨x, hx⟩ : L₂) ∈ I2 ⊔ B2 := by rw [hB2.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
      have heq : x = a.1 + b.1 := (congrArg L₂.subtype hab).symm
      rw [heq]; exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hI_B_inf : I ⊓ Bs = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxI, ⟨b, hb, rfl⟩⟩
    have : b ∈ I2 ⊓ B2 := ⟨hxI, hb⟩
    rw [hB2.inf_eq_bot] at this
    exact congrArg Subtype.val this
  have hdimA : Module.finrank ℂ A = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq I A
    rw [hI_A_sup, hI_A_inf, finrank_bot, add_zero, hd1] at h
    omega
  have hdimBs : Module.finrank ℂ Bs = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq I Bs
    rw [hI_B_sup, hI_B_inf, finrank_bot, add_zero, hd2] at h
    omega
  have hL2_orth : ∀ x : V, (∀ y ∈ L₂, B x y = 0) → x ∈ L₂ := by
    let resL2 : V →ₗ[ℂ] Module.Dual ℂ L₂ :=
      (LinearMap.lcomp ℂ ℂ L₂.subtype).comp B
    have hsurj : Function.Surjective resL2 := by
      intro f
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl L₂
      let F : Module.Dual ℂ V := f.comp (Submodule.projectionOnto L₂ C hC)
      obtain ⟨x, hx⟩ := hB_bij.2 F
      refine ⟨x, LinearMap.ext fun y => ?_⟩
      change B x y.1 = f y
      rw [hx]
      change f (Submodule.projectionOnto L₂ C hC y.1) = f y
      rw [Submodule.projectionOnto_apply_left hC y]
    have hker_dim : Module.finrank ℂ (LinearMap.ker resL2) = r := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resL2
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        Subspace.dual_finrank_eq, hd2, hdimV] at hrn
      omega
    have hle : L₂ ≤ LinearMap.ker resL2 := fun x hx =>
      LinearMap.ext fun y => hiso2 x hx y.1 y.2
    have heq : L₂ = LinearMap.ker resL2 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hd2, hker_dim])
    intro x hx
    rw [heq]; exact LinearMap.ext fun y => hx y.1 y.2
  let pair : A →ₗ[ℂ] Module.Dual ℂ Bs :=
    { toFun := fun a =>
        { toFun := fun b => B a.1 b.1
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      map_add' := fun x y => by ext b; simp
      map_smul' := fun c x => by ext b; simp }
  have hpair_inj : Function.Injective pair := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have haL1 : a.1 ∈ L₁ := by
      rcases a.2 with ⟨x, _, hx⟩; rw [← hx]; exact x.2
    have haL2 : a.1 ∈ L₂ := by
      apply hL2_orth
      intro y hy
      rw [← hI_B_sup] at hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
      rw [map_add, hiso1 a.1 haL1 u hu.1, zero_add]
      exact LinearMap.congr_fun ha ⟨w, hw⟩
    have haI : a.1 ∈ I ⊓ A := ⟨⟨haL1, haL2⟩, a.2⟩
    rw [hI_A_inf] at haI
    exact Subtype.ext haI
  have hpair_bij : Function.Bijective pair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdimA, hdimBs])).mp hpair_inj |>
      fun hs => ⟨hpair_inj, hs⟩
  let ba0 := Module.Free.chooseBasis ℂ A
  let ba : Module.Basis (Fin d) ℂ A :=
    ba0.reindex (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis ba0, hdimA]))
  let bb0 := Module.Free.chooseBasis ℂ Bs
  let bb : Module.Basis (Fin d) ℂ Bs :=
    bb0.reindex (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis bb0, hdimBs]))
  let pEqv : A ≃ₗ[ℂ] Module.Dual ℂ Bs := LinearEquiv.ofBijective pair hpair_bij
  let ea : Fin d → V := fun i => (pEqv.symm (bb.dualBasis i)).1
  let eb : Fin d → V := fun i => (bb i).1
  have hea_mem : ∀ i, ea i ∈ A := fun i => (pEqv.symm (bb.dualBasis i)).2
  have heb_mem : ∀ i, eb i ∈ Bs := fun i => (bb i).2
  have hea_L1 : ∀ i, ea i ∈ L₁ := fun i => by
    rcases hea_mem i with ⟨x, _, hx⟩; rw [← hx]; exact x.2
  have heb_L2 : ∀ i, eb i ∈ L₂ := fun i => by
    rcases heb_mem i with ⟨x, _, hx⟩; rw [← hx]; exact x.2
  have hBab : ∀ i j, B (ea i) (eb j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : pair (pEqv.symm (bb.dualBasis i)) (bb j) = bb.dualBasis i (bb j) :=
      LinearMap.congr_fun (pEqv.apply_symm_apply (bb.dualBasis i)) (bb j)
    change pair (pEqv.symm (bb.dualBasis i)) (bb j) = _
    rw [h1, Module.Basis.dualBasis_apply_self]
    exact if_congr eq_comm rfl rfl
  have hBaa : ∀ i j, B (ea i) (ea j) = 0 := fun i j => hiso1 _ (hea_L1 i) _ (hea_L1 j)
  have hBbb : ∀ i j, B (eb i) (eb j) = 0 := fun i j => hiso2 _ (heb_L2 i) _ (heb_L2 j)
  have hA_span : A = Submodule.span ℂ (Set.range ea) := by
    apply le_antisymm
    · intro x hx
      let y : A := ⟨x, hx⟩
      have hy2 : y = ∑ i, (bb.dualBasis.repr (pEqv y) i) • pEqv.symm (bb.dualBasis i) := by
        apply pEqv.injective; rw [map_sum]; simp [map_smul]
      have hx2 : x = ∑ i, (bb.dualBasis.repr (pEqv y) i) • ea i := by
        have := congrArg Subtype.val hy2; simpa [map_sum, ea] using this
      rw [hx2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; exact hea_mem i
  have hBs_span : Bs = Submodule.span ℂ (Set.range eb) := by
    apply le_antisymm
    · intro x hx
      have hx2 : x = ∑ i, bb.repr ⟨x, hx⟩ i • eb i := by
        have h1 := congrArg Subtype.val (bb.sum_repr ⟨x, hx⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hx2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; exact heb_mem i
  let W : Submodule ℂ V :=
    { carrier := {x : V | ∀ i, B (ea i) x = 0 ∧ B (eb i) x = 0}
      add_mem' := fun hx hy i => ⟨by rw [map_add, (hx i).1, (hy i).1, add_zero],
        by rw [map_add, (hx i).2, (hy i).2, add_zero]⟩
      zero_mem' := fun _ => ⟨by simp, by simp⟩
      smul_mem' := fun c x hx i => ⟨by rw [map_smul, (hx i).1, smul_zero],
        by rw [map_smul, (hx i).2, smul_zero]⟩ }
  have hI_le_W : I ≤ W := fun x hx i =>
    ⟨hiso1 _ (hea_L1 i) x hx.1, hiso2 _ (heb_L2 i) x hx.2⟩
  let hLin : V →ₗ[ℂ] V :=
    { toFun := fun x => x + ∑ i : Fin d, (B (ea i) x - B (eb i) x) • (ea i - eb i)
      map_add' := fun x y => by
        simp only [map_add]
        have : ∀ i : Fin d, (B (ea i) x + B (ea i) y - (B (eb i) x + B (eb i) y)) •
            (ea i - eb i) =
            (B (ea i) x - B (eb i) x) • (ea i - eb i) +
            (B (ea i) y - B (eb i) y) • (ea i - eb i) := fun i => by rw [← add_smul]; congr 1; ring
        simp_rw [this, Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]; congr 1; ring }
  have hh_ea : ∀ j, hLin (ea j) = eb j := by
    intro j
    change ea j + ∑ i : Fin d, (B (ea i) (ea j) - B (eb i) (ea j)) • (ea i - eb i) = eb j
    rw [Finset.sum_eq_single j]
    · rw [hBaa j j, hB_sym (eb j) (ea j), hBab j j, if_pos rfl]
      simp only [zero_sub, neg_one_smul]; abel
    · intro i _ hij
      rw [hBaa i j, hB_sym (eb i) (ea j), hBab j i, if_neg hij.symm]; simp
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hh_eb : ∀ j, hLin (eb j) = ea j := by
    intro j
    change eb j + ∑ i : Fin d, (B (ea i) (eb j) - B (eb i) (eb j)) • (ea i - eb i) = ea j
    rw [Finset.sum_eq_single j]
    · rw [hBab j j, if_pos rfl, hBbb j j]; simp
    · intro i _ hij
      rw [hBab i j, if_neg hij, hBbb i j]; simp
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hh_W : ∀ w ∈ W, hLin w = w := by
    intro w hw
    change w + ∑ i : Fin d, (B (ea i) w - B (eb i) w) • (ea i - eb i) = w
    have hz : ∑ i : Fin d, (B (ea i) w - B (eb i) w) • (ea i - eb i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(hw i).1, (hw i).2, sub_self, zero_smul]
    rw [hz, add_zero]
  have hdecomp : ∀ x : V, ∃ w ∈ W,
      x = (∑ i, B (eb i) x • ea i) + (∑ i, B (ea i) x • eb i) + w := by
    intro x
    let w := x - (∑ i, B (eb i) x • ea i) - ∑ i, B (ea i) x • eb i
    refine ⟨w, fun j => ⟨?_, ?_⟩, by dsimp only [w]; abel⟩
    · simp only [w, map_sub, map_sum, map_smul, smul_eq_mul, hBaa, mul_zero, Finset.sum_const_zero,
        sub_zero]
      rw [Finset.sum_eq_single j]
      · simp [hBab j j]
      · intro i _ hij; simp [hBab j i, hij.symm]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · simp only [w, map_sub, map_sum, map_smul, smul_eq_mul, hBbb, mul_zero, Finset.sum_const_zero,
        sub_zero]
      rw [Finset.sum_eq_single j]
      · rw [hB_sym (eb j) (ea j), hBab j j, if_pos rfl, mul_one, sub_self]
      · intro i _ hij; rw [hB_sym (eb j) (ea i), hBab i j, if_neg hij, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hh_inv : ∀ x : V, hLin (hLin x) = x := by
    intro x
    obtain ⟨w, hw, hx⟩ := hdecomp x
    conv_lhs => rw [hx]
    simp only [map_add, map_sum, map_smul, hh_ea, hh_eb, hh_W w hw]
    conv_rhs => rw [hx]
  let h : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap hLin hLin
    (LinearMap.ext hh_inv) (LinearMap.ext hh_inv)
  have hh_B : ∀ x y, B (h x) (h y) = B x y := by
    intro x y
    obtain ⟨wx, hwx, hx⟩ := hdecomp x
    obtain ⟨wy, hwy, hy⟩ := hdecomp y
    have hcalc : ∀ (ca cb ca' cb' : Fin d → ℂ) (u v : V),
        u ∈ W → v ∈ W →
        B ((∑ i, ca i • ea i) + (∑ i, cb i • eb i) + u)
          ((∑ i, ca' i • ea i) + (∑ i, cb' i • eb i) + v) =
        (∑ i, ca i * cb' i) + (∑ i, cb i * ca' i) + B u v := by
      intro ca cb ca' cb' u v hu hv
      have h_ab : ∀ (p q : Fin d → ℂ),
          B (∑ i, p i • ea i) (∑ j, q j • eb j) = ∑ i, p i * q i := by
        intro p q
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBab j j, if_pos rfl, mul_one, mul_comm]
        · intro i _ hij
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBab i j, if_neg hij, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      have h_aa : ∀ (p q : Fin d → ℂ), B (∑ i, p i • ea i) (∑ j, q j • ea j) = 0 := by
        intro p q; rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply]
          rw [Finset.sum_eq_zero fun i _ => by simp [hBaa i j], mul_zero]
      have h_bb : ∀ (p q : Fin d → ℂ), B (∑ i, p i • eb i) (∑ j, q j • eb j) = 0 := by
        intro p q; rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply]
          rw [Finset.sum_eq_zero fun i _ => by simp [hBbb i j], mul_zero]
      have h_au : ∀ (p : Fin d → ℂ) (z : V), z ∈ W → B (∑ i, p i • ea i) z = 0 := fun p z hz => by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by simp [(hz i).1]
      have h_bu : ∀ (p : Fin d → ℂ) (z : V), z ∈ W → B (∑ i, p i • eb i) z = 0 := fun p z hz => by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by simp [(hz i).2]
      have h_ba : ∀ (p q : Fin d → ℂ),
          B (∑ i, p i • eb i) (∑ j, q j • ea j) = ∑ i, p i * q i := by
        intro p q; rw [hB_sym, h_ab]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [map_add, LinearMap.add_apply, h_aa, h_bb, h_ab, h_ba, h_au _ _ hv, h_bu _ _ hv,
        hB_sym u, h_au _ _ hu, h_bu _ _ hu]
      ring
    have hx_im : h ((∑ i, B (eb i) x • ea i) + (∑ i, B (ea i) x • eb i) + wx) =
        (∑ i, B (ea i) x • ea i) + (∑ i, B (eb i) x • eb i) + wx := by
      change hLin _ = _
      simp only [map_add, map_sum, map_smul, hh_ea, hh_eb, hh_W wx hwx]; abel
    have hy_im : h ((∑ i, B (eb i) y • ea i) + (∑ i, B (ea i) y • eb i) + wy) =
        (∑ i, B (ea i) y • ea i) + (∑ i, B (eb i) y • eb i) + wy := by
      change hLin _ = _
      simp only [map_add, map_sum, map_smul, hh_ea, hh_eb, hh_W wy hwy]; abel
    rw [hx, hy]
    change B (h _) (h _) = _
    rw [hx_im, hy_im, hcalc _ _ _ _ wx wy hwx hwy, hcalc _ _ _ _ wx wy hwx hwy]
    ring
  have hh_map : L₁.map h.toLinearMap = L₂ := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hI_A_sup, hA_span] at hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, a, ha, rfl⟩
      rw [map_add, show h.toLinearMap u = u from hh_W u (hI_le_W hu), ← hI_B_sup, hBs_span]
      refine Submodule.add_mem_sup hu ?_
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by
          rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) ha
      rintro _ ⟨i, rfl⟩
      change hLin (ea i) ∈ _
      rw [hh_ea i]; exact Submodule.subset_span ⟨i, rfl⟩
    · intro y hy
      refine ⟨h y, ?_, hh_inv y⟩
      rw [← hI_B_sup, hBs_span] at hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, b, hb, rfl⟩
      rw [map_add, show h u = u from hh_W u (hI_le_W hu), ← hI_A_sup, hA_span]
      refine Submodule.add_mem_sup hu ?_
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by
          rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hb
      rintro _ ⟨i, rfl⟩
      change hLin (eb i) ∈ _
      rw [hh_eb i]; exact Submodule.subset_span ⟨i, rfl⟩
  let bw := Module.Free.chooseBasis ℂ W
  let diagVec : (Fin d ⊕ Fin d ⊕ Module.Free.ChooseBasisIndex ℂ W) → V
    | Sum.inl i => ea i + eb i
    | Sum.inr (Sum.inl i) => ea i - eb i
    | Sum.inr (Sum.inr k) => (bw k).1
  have hdiag_li : LinearIndependent ℂ diagVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have heq : (∑ i, (c (Sum.inl i) + c (Sum.inr (Sum.inl i))) • ea i) +
        (∑ i, (c (Sum.inl i) - c (Sum.inr (Sum.inl i))) • eb i) +
        (∑ k, c (Sum.inr (Sum.inr k)) • (bw k).1) = 0 := by
      have h1 := hc
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
      simp only [diagVec, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        add_smul, sub_smul] at h1 ⊢
      rw [← h1]; abel
    have hw_mem : ∑ k, c (Sum.inr (Sum.inr k)) • (bw k).1 ∈ W :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bw k).2
    have hcp : ∀ j, c (Sum.inl j) + c (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 := congrArg (B (eb j)) heq
      rw [map_zero] at h0
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hBbb, mul_zero, Finset.sum_const_zero,
        add_zero, (hw_mem j).2] at h0
      rw [Finset.sum_eq_single j] at h0
      · rwa [hB_sym (eb j) (ea j), hBab j j, if_pos rfl, mul_one] at h0
      · intro i _ hij; rw [hB_sym (eb j) (ea i), hBab i j, if_neg hij, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have hcm : ∀ j, c (Sum.inl j) - c (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 := congrArg (B (ea j)) heq
      rw [map_zero] at h0
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hBaa, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, (hw_mem j).1] at h0
      rw [Finset.sum_eq_single j] at h0
      · rwa [hBab j j, if_pos rfl, mul_one] at h0
      · intro i _ hij; rw [hBab j i, if_neg hij.symm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rcases idx with j | j | k
    · have hp := hcp j; have hm := hcm j
      have : (2 : ℂ) * c (Sum.inl j) = 0 := by linear_combination hp + hm
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · have hp := hcp j; have hm := hcm j
      have : (2 : ℂ) * c (Sum.inr (Sum.inl j)) = 0 := by linear_combination hp - hm
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · have hsum_w : (∑ k', c (Sum.inr (Sum.inr k')) • bw k' : W) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        have hz1 : ∑ i, (c (Sum.inl i) + c (Sum.inr (Sum.inl i))) • ea i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hcp i, zero_smul]
        have hz2 : ∑ i, (c (Sum.inl i) - c (Sum.inr (Sum.inl i))) • eb i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hcm i, zero_smul]
        rw [hz1, hz2, add_zero, zero_add] at heq
        exact heq
      exact Fintype.linearIndependent_iff.mp bw.linearIndependent _ hsum_w k
  have hdiag_sp : ⊤ ≤ Submodule.span ℂ (Set.range diagVec) := by
    intro x _
    obtain ⟨w, hw, hx⟩ := hdecomp x
    rw [hx]
    have hea_in : ∀ i, ea i ∈ Submodule.span ℂ (Set.range diagVec) := fun i => by
      have : ea i = (2⁻¹ : ℂ) • ((ea i + eb i) + (ea i - eb i)) := by
        rw [show (ea i + eb i) + (ea i - eb i) = (2 : ℂ) • ea i by rw [two_smul]; abel,
          smul_smul]; norm_num
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩))
    have heb_in : ∀ i, eb i ∈ Submodule.span ℂ (Set.range diagVec) := fun i => by
      have : eb i = (2⁻¹ : ℂ) • ((ea i + eb i) - (ea i - eb i)) := by
        rw [show (ea i + eb i) - (ea i - eb i) = (2 : ℂ) • eb i by rw [two_smul]; abel,
          smul_smul]; norm_num
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩))
    have hw_in : w ∈ Submodule.span ℂ (Set.range diagVec) := by
      have : w = ∑ k, bw.repr ⟨w, hw⟩ k • (bw k).1 := by
        have h1 := congrArg Subtype.val (bw.sum_repr ⟨w, hw⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [this]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩)
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hea_in i))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heb_in i))) hw_in
  let bD : Module.Basis (Fin d ⊕ Fin d ⊕ Module.Free.ChooseBasisIndex ℂ W) ℂ V :=
    Module.Basis.mk hdiag_li hdiag_sp
  let eig : (Fin d ⊕ Fin d ⊕ Module.Free.ChooseBasisIndex ℂ W) → ℂ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr _) => 1
  have hmatD : LinearMap.toMatrix bD bD h.toLinearMap = Matrix.diagonal eig := by
    ext a b
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hhb : h.toLinearMap (bD b) = eig b • bD b := by
      rw [Module.Basis.mk_apply]
      rcases b with i | i | k
      · change hLin (ea i + eb i) = (1 : ℂ) • (ea i + eb i)
        rw [map_add, hh_ea, hh_eb, one_smul, add_comm]
      · change hLin (ea i - eb i) = (-1 : ℂ) • (ea i - eb i)
        rw [map_sub, hh_ea, hh_eb, neg_one_smul]; abel
      · change hLin (bw k).1 = (1 : ℂ) • (bw k).1
        rw [hh_W _ (bw k).2, one_smul]
    rw [hhb, map_smul, bD.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases he : b = a
    · subst he; simp
    · simp [he, Ne.symm he]
  have hdet : LinearMap.det h.toLinearMap = (-1 : ℂ) ^ d := by
    rw [← LinearMap.det_toMatrix bD, hmatD, Matrix.det_diagonal]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [eig]
  exact ⟨h, hh_B, hh_map, hdet⟩

private lemma sameO_of_sameJT {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {N₁ N₂ : Submodule R M} {m₀ : ℕ} {exps : List ℕ} {z : ℕ}
    (hs1 : IsSaturated N₁) (hs2 : IsSaturated N₂)
    (h1 : HasJordanType Q N₁ m₀ exps z) (h2 : HasJordanType Q N₂ m₀ exps z) :
    SameOOrbit Q N₁ N₂ := by
  classical
  obtain ⟨l1, B1, hc1, hQ1e, hQ1v, hQ1u, hQ1f, hP1, hN1⟩ := canonical_extension Q hreg N₁ hs1 h1
  obtain ⟨l2, B2, hc2, hQ2e, hQ2v, hQ2u, hQ2f, hP2, hN2⟩ := canonical_extension Q hreg N₂ hs2 h2
  have hl : l1 = l2 := by omega
  subst hl
  let g : M ≃ₗ[R] M := B1.equiv B2 (Equiv.refl _)
  have hgO : IsOrthogonal Q g := by
    apply isOrthogonal_of_basis_agree Q B1 B2
    · rintro (i | j | j | p)
      · rw [hQ1e, hQ2e]
      · rw [hQ1v, hQ2v]
      · rw [hQ1u, hQ2u]
      · rw [hQ1f, hQ2f]
    · intro a b hab; rw [hP1 a b hab, hP2 a b hab]
  have hgN : N₁.map g.toLinearMap = N₂ := by
    rw [hN1, hN2, Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    have hr1 : (g.toLinearMap ∘ fun i : Fin m₀ => B1 (Sum.inl i)) =
        (fun i : Fin m₀ => B2 (Sum.inl i)) := funext fun i => by simp [g]
    have hr2 : (g.toLinearMap ∘ fun j : Fin (exps.length + z) => B1 (Sum.inr (Sum.inl j))) =
        (fun j : Fin (exps.length + z) => B2 (Sum.inr (Sum.inl j))) := funext fun j => by simp [g]
    rw [hr1, hr2]
  exact ⟨g, hgO, hgN⟩

private lemma jt_map_orth {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M)
    {N₁ N₂ : Submodule R M} {m₀ : ℕ} {exps : List ℕ} {z : ℕ}
    (g : M ≃ₗ[R] M) (hg : IsOrthogonal Q g) (hmap : N₁.map g.toLinearMap = N₂)
    (h1 : HasJordanType Q N₁ m₀ exps z) : HasJordanType Q N₂ m₀ exps z := by
  obtain ⟨hpw, hpos, b, hbQ, hbO⟩ := h1
  let eg : N₁ ≃ₗ[R] N₂ := (g.submoduleMap N₁).trans (LinearEquiv.ofEq _ _ hmap)
  refine ⟨hpw, hpos, b.map eg, fun i => ?_, fun i j hij => ?_⟩
  · change Q (g (b i : M)) = _; rw [hg, hbQ]
  · change Q.polarBilin (g (b i : M)) (g (b j : M)) = 0
    change Q (g (b i : M) + g (b j : M)) - Q (g (b i : M)) - Q (g (b j : M)) = 0
    rw [← map_add, hg, hg, hg]; exact hbO i j hij

private lemma res_hyperbolic_of_split {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {exps : List ℕ} {z : ℕ} (heq_dim : 2 * (exps.length + z) = Module.finrank R M)
    {N : Submodule R M} (hsN : IsSaturated N) (hN : HasJordanType Q N 0 exps z) :
    ∃ (BH : Module.Basis (Fin (exps.length + z) ⊕ Fin (exps.length + z)) R M),
      let r := exps.length + z
      let eRes := resEquivOfBasis BH
      let bV := Pi.basisFun ℂ (Fin r ⊕ Fin r)
      (∀ i j, resBilin Q (eRes.symm (bV (Sum.inl i))) (eRes.symm (bV (Sum.inl j))) = 0) ∧
      (∀ i j, resBilin Q (eRes.symm (bV (Sum.inr i))) (eRes.symm (bV (Sum.inr j))) = 0) ∧
      (∀ i j, resBilin Q (eRes.symm (bV (Sum.inl i))) (eRes.symm (bV (Sum.inr j))) =
        if i = j then 1 else 0) ∧
      (modT N).map eRes.toLinearMap =
        Submodule.span ℂ (Set.range (fun i => bV (Sum.inl i))) := by
  classical
  set r := exps.length + z
  obtain ⟨l, B, hc, _, hQv, hQu, _, hP, hN_sp⟩ := canonical_extension Q hreg N hsN hN
  have hl : l = 0 := by omega
  subst hl
  let eH : (Fin r ⊕ Fin r) ≃ ExtIndex 0 r 0 :=
    { toFun := fun
        | Sum.inl i => Sum.inr (Sum.inl i)
        | Sum.inr j => Sum.inr (Sum.inr (Sum.inl j))
      invFun := fun
        | Sum.inl i => i.elim0
        | Sum.inr (Sum.inl i) => Sum.inl i
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr j
        | Sum.inr (Sum.inr (Sum.inr p)) => p.elim0
      left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
      right_inv := fun
        | Sum.inl i => i.elim0
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => rfl
        | Sum.inr (Sum.inr (Sum.inr p)) => p.elim0 }
  let BH : Module.Basis (Fin r ⊕ Fin r) R M := B.reindex eH.symm
  have hBH_l : ∀ i : Fin r, BH (Sum.inl i) = B (Sum.inr (Sum.inl i)) := fun i => by
    dsimp only [BH]; rw [Module.Basis.reindex_apply]; rfl
  have hBH_r : ∀ j : Fin r, BH (Sum.inr j) = B (Sum.inr (Sum.inr (Sum.inl j))) := fun j => by
    dsimp only [BH]; rw [Module.Basis.reindex_apply]; rfl
  let eRes := resEquivOfBasis BH
  let bV := Pi.basisFun ℂ (Fin r ⊕ Fin r)
  have hbV : ∀ a, eRes.symm (bV a) = resMk (BH a) := by
    intro a; apply eRes.injective; funext c
    rw [eRes.apply_symm_apply, resEquivOfBasis_apply, BH.repr_self, Finsupp.single_apply]
    dsimp only [bV]; rw [Pi.basisFun_apply, Pi.single_apply]
    by_cases h : a = c
    · subst h; simp
    · simp [h, Ne.symm h]
  have hd_c : ∀ j : Fin r, PowerSeries.constantCoeff (Q (B (Sum.inr (Sum.inl j)))) = 0 := by
    intro j; rw [hQv j]; dsimp only
    cases h : finSumFinEquiv.symm j with
    | inl k =>
      have hk : 1 ≤ exps.get k := hN.2.1 _ (List.get_mem _ _)
      have hne : exps.get k ≠ 0 := by omega
      simp only [Sum.elim_inl, map_pow, PowerSeries.constantCoeff_X]
      exact zero_pow hne
    | inr k => simp
  refine ⟨BH, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hbV, hbV, hBH_l, hBH_l, resBilin_mk]
    by_cases h : i = j
    · subst h; rw [polar_self, map_mul, hd_c i, mul_zero]
    · have hne : (Sum.inr (Sum.inl i) : ExtIndex 0 r 0) ≠ Sum.inr (Sum.inl j) :=
        fun he => h (by cases he; rfl)
      rw [hP _ _ hne, map_zero]
  · intro i j
    rw [hbV, hbV, hBH_r, hBH_r, resBilin_mk]
    by_cases h : i = j
    · subst h; rw [polar_self, hQu i, mul_zero, map_zero]
    · have hne : (Sum.inr (Sum.inr (Sum.inl i)) : ExtIndex 0 r 0) ≠
          Sum.inr (Sum.inr (Sum.inl j)) := fun he => h (by cases he; rfl)
      rw [hP _ _ hne, map_zero]
  · intro i j
    rw [hbV, hbV, hBH_l, hBH_r, resBilin_mk]
    rw [hP (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (Sum.inl j))) (by simp)]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := resMk_surjective z
      obtain ⟨n, hn, hsub⟩ := (mem_modT_iff N x).mp hz
      have hsame : resMk x = resMk n := by
        rw [← sub_eq_zero, ← resMk_sub, resMk_eq_zero_iff]; exact hsub
      change eRes (resMk x) ∈ _
      rw [hsame]; rw [hN_sp] at hn
      refine Submodule.span_induction ?_
        (by rw [resMk_zero, map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [resMk_add, map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha => by rw [resMk_smul, map_smul]; exact Submodule.smul_mem _ _ ha) hn
      rintro _ (⟨i, _⟩ | ⟨j, rfl⟩)
      · exact i.elim0
      · refine Submodule.subset_span ⟨j, ?_⟩
        dsimp only; rw [← hBH_l, ← hbV, eRes.apply_symm_apply]
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨resMk (BH (Sum.inl j)), ?_, ?_⟩
      · rw [hBH_l]
        exact resMk_mem_modT (by rw [hN_sp]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      · change eRes (resMk (BH (Sum.inl j))) = bV (Sum.inl j)
        rw [← hbV, eRes.apply_symm_apply]

private noncomputable def transportBilin {M : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) :
    LinearMap.BilinForm ℂ (ι → ℂ) where
  toFun x :=
    { toFun := fun y => resBilin Q ((resEquivOfBasis b).symm x) ((resEquivOfBasis b).symm y)
      map_add' := fun a b' => by rw [map_add, map_add]
      map_smul' := fun c a => by rw [map_smul, map_smul, smul_eq_mul]; rfl }
  map_add' x y := LinearMap.ext fun z => by
    change resBilin Q ((resEquivOfBasis b).symm (x + y)) _ = _
    rw [map_add, map_add, LinearMap.add_apply]; rfl
  map_smul' c x := LinearMap.ext fun z => by
    change resBilin Q ((resEquivOfBasis b).symm (c • x)) _ = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

private lemma resMap_preserves_resBilin {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (g : M ≃ₗ[R] M) (hgO : IsOrthogonal Q g)
    (x y : RestrictScalars ℂ R (M ⧸ tMul M)) :
    resBilin Q (resMap g x) (resMap g y) = resBilin Q x y := by
  obtain ⟨mx, rfl⟩ := resMk_surjective x
  obtain ⟨my, rfl⟩ := resMk_surjective y
  rw [resMap_mk, resMap_mk, resBilin_mk, resBilin_mk]
  congr 1
  change Q (g mx + g my) - Q (g mx) - Q (g my) = Q (mx + my) - Q mx - Q my
  rw [← map_add, hgO, hgO, hgO]

private lemma split_stab_det_one {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {exps : List ℕ} {z : ℕ} (heq_dim : 2 * (exps.length + z) = Module.finrank R M)
    {N : Submodule R M} (hsN : IsSaturated N) (hN : HasJordanType Q N 0 exps z)
    (g : M ≃ₗ[R] M) (hgO : IsOrthogonal Q g) (hgN : N.map g.toLinearMap = N) :
    PowerSeries.constantCoeff (LinearMap.det g.toLinearMap) = 1 := by
  classical
  obtain ⟨BH, hBV_ll, _, hBV_lr, hmodN⟩ := res_hyperbolic_of_split Q hreg heq_dim hsN hN
  let eRes := resEquivOfBasis BH
  let bV := Pi.basisFun ℂ (Fin (exps.length + z) ⊕ Fin (exps.length + z))
  let BV := transportBilin Q BH
  let gV := eRes.symm.trans ((resMap g).trans eRes)
  have h1 := stab_iso_det_one BV bV hBV_ll hBV_lr gV
    (fun x y => by
      change resBilin Q (eRes.symm (eRes (resMap g (eRes.symm x))))
        (eRes.symm (eRes (resMap g (eRes.symm y)))) = _
      rw [eRes.symm_apply_apply, eRes.symm_apply_apply]
      exact resMap_preserves_resBilin Q g hgO _ _)
    (fun i => by
      rw [← hmodN]
      have hm : bV (Sum.inl i) ∈ (modT N).map eRes.toLinearMap := by
        rw [hmodN]; exact Submodule.subset_span ⟨i, rfl⟩
      rcases hm with ⟨u, hu, huEq⟩
      refine ⟨resMap g u, ?_, ?_⟩
      · rw [← hgN, ← resMap_modT]; exact Submodule.mem_map_of_mem hu
      · change eRes (resMap g u) = eRes (resMap g (eRes.symm (bV (Sum.inl i))))
        congr 2; exact eRes.injective (by rw [eRes.apply_symm_apply]; exact huEq))
  rwa [resMap_conj_det BH g] at h1

private lemma split_case_parity {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {exps : List ℕ} {z : ℕ} (heq_dim : 2 * (exps.length + z) = Module.finrank R M)
    {N₁ N₂ : Submodule R M} (hs1 : IsSaturated N₁) (hs2 : IsSaturated N₂)
    (h1 : HasJordanType Q N₁ 0 exps z) (h2 : HasJordanType Q N₂ 0 exps z) :
    SameSOOrbit Q N₁ N₂ ↔
      Even (exps.length + z - Module.finrank ℂ ↥(modT N₁ ⊓ modT N₂)) := by
  classical
  set r := exps.length + z
  let V := Fin r ⊕ Fin r → ℂ
  obtain ⟨BH, hBV_ll, hBV_rr, hBV_lr, hmodN1⟩ := res_hyperbolic_of_split Q hreg heq_dim hs1 h1
  let eRes := resEquivOfBasis BH
  let bV : Module.Basis (Fin r ⊕ Fin r) ℂ V := Pi.basisFun ℂ (Fin r ⊕ Fin r)
  let BV : LinearMap.BilinForm ℂ V := transportBilin Q BH
  let L₁ : Submodule ℂ V := (modT N₁).map eRes.toLinearMap
  let L₂ : Submodule ℂ V := (modT N₂).map eRes.toLinearMap
  have hV_dim : Module.finrank ℂ V = 2 * r := by
    rw [Module.finrank_eq_card_basis bV, Fintype.card_sum, Fintype.card_fin]; omega
  have hBV_sym : ∀ x y : V, BV x y = BV y x := by
    intro x y
    change resBilin Q (eRes.symm x) (eRes.symm y) = resBilin Q (eRes.symm y) (eRes.symm x)
    obtain ⟨mx, hmx⟩ := resMk_surjective (eRes.symm x)
    obtain ⟨my, hmy⟩ := resMk_surjective (eRes.symm y)
    rw [← hmx, ← hmy, resBilin_mk, resBilin_mk, polar_symm]
  have hBV_ll' : ∀ i j, BV (bV (Sum.inl i)) (bV (Sum.inl j)) = 0 := hBV_ll
  have hBV_rr' : ∀ i j, BV (bV (Sum.inr i)) (bV (Sum.inr j)) = 0 := hBV_rr
  have hBV_lr' : ∀ i j, BV (bV (Sum.inl i)) (bV (Sum.inr j)) = if i = j then 1 else 0 := hBV_lr
  have hBV_inj : Function.Injective BV := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← bV.sum_repr x]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases a with i | j
    · have h0 : BV x (bV (Sum.inr i)) = 0 := LinearMap.congr_fun hx _
      rw [← bV.sum_repr x, map_sum, LinearMap.sum_apply, Finset.sum_eq_single (Sum.inl i)] at h0
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_lr' i i, if_pos rfl, mul_one] at h0
        rw [h0, zero_smul]
      · rintro (k | k) _ hne
        · have hki : k ≠ i := fun h => hne (by rw [h])
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_lr' k i, if_neg hki, mul_zero]
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_rr' k i, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h0 : BV x (bV (Sum.inl j)) = 0 := LinearMap.congr_fun hx _
      rw [← bV.sum_repr x, map_sum, LinearMap.sum_apply, Finset.sum_eq_single (Sum.inr j)] at h0
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_sym, hBV_lr' j j, if_pos rfl,
          mul_one] at h0
        rw [h0, zero_smul]
      · rintro (k | k) _ hne
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_ll' k j, mul_zero]
        · have hkj : k ≠ j := fun h => hne (by rw [h])
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBV_sym, hBV_lr' j k,
            if_neg hkj.symm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hBV_bij : Function.Bijective BV :=
    ⟨hBV_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hBV_inj⟩
  have hdimL1 : Module.finrank ℂ ↥L₁ = r := by
    change Module.finrank ℂ ↥((modT N₁).map eRes.toLinearMap) = r
    rw [hmodN1]
    have hli : LinearIndependent ℂ (fun i : Fin r => bV (Sum.inl i)) :=
      bV.linearIndependent.comp Sum.inl Sum.inl_injective
    simpa using Module.finrank_eq_card_basis (Module.Basis.span hli)
  have hisoL1 : ∀ x ∈ L₁, ∀ y ∈ L₁, BV x y = 0 := by
    intro x hx y hy
    change x ∈ (modT N₁).map eRes.toLinearMap at hx
    change y ∈ (modT N₁).map eRes.toLinearMap at hy
    rw [hmodN1] at hx hy
    refine Submodule.span_induction ?_
      (by rw [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ ha hb => by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun c _ _ ha => by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hx
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_
      (by rw [map_zero])
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hy
    rintro _ ⟨j, rfl⟩
    exact hBV_ll' i j
  have hconj_map : ∀ (g : M ≃ₗ[R] M),
      L₁.map (eRes.symm.trans ((resMap g).trans eRes)).toLinearMap =
        (modT (N₁.map g.toLinearMap)).map eRes.toLinearMap := by
    intro g; rw [← resMap_modT]
    ext v; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨resMap g u, Submodule.mem_map_of_mem hu, ?_⟩
      change eRes (resMap g u) = eRes (resMap g (eRes.symm (eRes u)))
      rw [eRes.symm_apply_apply]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨eRes u, Submodule.mem_map_of_mem hu, ?_⟩
      change eRes (resMap g (eRes.symm (eRes u))) = eRes (resMap g u)
      rw [eRes.symm_apply_apply]
  have hconj_B : ∀ (g : M ≃ₗ[R] M), IsOrthogonal Q g →
      ∀ x y : V, BV (eRes (resMap g (eRes.symm x))) (eRes (resMap g (eRes.symm y))) = BV x y := by
    intro g hgO x y
    change resBilin Q (eRes.symm (eRes (resMap g (eRes.symm x))))
      (eRes.symm (eRes (resMap g (eRes.symm y)))) = _
    rw [eRes.symm_apply_apply, eRes.symm_apply_apply]
    exact resMap_preserves_resBilin Q g hgO _ _
  obtain ⟨g0, hg0O, hg0N⟩ := sameO_of_sameJT Q hreg hs1 hs2 h1 h2
  let g0V : V ≃ₗ[ℂ] V := eRes.symm.trans ((resMap g0).trans eRes)
  have hL2_eq : L₁.map g0V.toLinearMap = L₂ := by
    have := hconj_map g0; rwa [hg0N] at this
  have hdimL2 : Module.finrank ℂ ↥L₂ = r := by
    rw [← hL2_eq]; exact (g0V.submoduleMap L₁).symm.finrank_eq.trans hdimL1
  have hisoL2 : ∀ x ∈ L₂, ∀ y ∈ L₂, BV x y = 0 := by
    rw [← hL2_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hconj_B g0 hg0O x y).trans (hisoL1 x hx y hy)
  obtain ⟨hs, hhsB, hhsMap, hhsDet⟩ :=
    swap_iso_parity BV hBV_sym hBV_bij hV_dim L₁ L₂ hisoL1 hisoL2 hdimL1 hdimL2
  have hinf_eq : Module.finrank ℂ ↥(L₁ ⊓ L₂) = Module.finrank ℂ ↥(modT N₁ ⊓ modT N₂) := by
    have hm : (modT N₁ ⊓ modT N₂).map eRes.toLinearMap = L₁ ⊓ L₂ :=
      Submodule.map_inf eRes.toLinearMap eRes.injective
    rw [← hm]
    exact (eRes.submoduleMap (modT N₁ ⊓ modT N₂)).symm.finrank_eq
  rw [← hinf_eq]
  have hdet_any : ∀ (g : M ≃ₗ[R] M), IsOrthogonal Q g → N₁.map g.toLinearMap = N₂ →
      PowerSeries.constantCoeff (LinearMap.det g.toLinearMap) =
        (-1 : ℂ) ^ (r - Module.finrank ℂ ↥(L₁ ⊓ L₂)) := by
    intro g hgO hgN
    let gV : V ≃ₗ[ℂ] V := eRes.symm.trans ((resMap g).trans eRes)
    let hst : V ≃ₗ[ℂ] V := gV.trans hs.symm
    have hhst_B : ∀ x y, BV (hst x) (hst y) = BV x y := by
      intro x y
      change BV (hs.symm (gV x)) (hs.symm (gV y)) = _
      rw [← hhsB (hs.symm (gV x)) (hs.symm (gV y)), hs.apply_symm_apply, hs.apply_symm_apply]
      exact hconj_B g hgO x y
    have hhst_stab : ∀ i : Fin r, hst (bV (Sum.inl i)) ∈
        Submodule.span ℂ (Set.range (fun k : Fin r => bV (Sum.inl k))) := by
      intro i
      rw [← hmodN1]
      have hm1 : bV (Sum.inl i) ∈ L₁ := by
        change _ ∈ (modT N₁).map eRes.toLinearMap
        rw [hmodN1]; exact Submodule.subset_span ⟨i, rfl⟩
      have hm2 : gV (bV (Sum.inl i)) ∈ L₂ := by
        have hgm := hconj_map g; rw [hgN] at hgm
        dsimp only [L₂]; rw [← hgm]; exact Submodule.mem_map_of_mem hm1
      rw [← hhsMap] at hm2
      rcases hm2 with ⟨u, hu, huEq⟩
      change hs.symm (gV (bV (Sum.inl i))) ∈ L₁
      rw [show gV (bV (Sum.inl i)) = hs u from huEq.symm, hs.symm_apply_apply]
      exact hu
    have h1 := stab_iso_det_one BV bV hBV_ll hBV_lr hst hhst_B hhst_stab
    have hmul : LinearMap.det hs.symm.toLinearMap * LinearMap.det gV.toLinearMap = 1 := by
      change LinearMap.det (hs.symm.toLinearMap.comp gV.toLinearMap) = 1 at h1
      rw [LinearMap.det_comp] at h1
      exact h1
    have hinv_d : LinearMap.det hs.toLinearMap * LinearMap.det hs.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp,
        show hs.toLinearMap.comp hs.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun x => by simp,
        LinearMap.det_id]
    rw [← resMap_conj_det BH g]
    change LinearMap.det gV.toLinearMap = _
    calc
      LinearMap.det gV.toLinearMap
          = (LinearMap.det hs.toLinearMap * LinearMap.det hs.symm.toLinearMap) *
              LinearMap.det gV.toLinearMap := by rw [hinv_d, one_mul]
      _ = LinearMap.det hs.toLinearMap *
            (LinearMap.det hs.symm.toLinearMap * LinearMap.det gV.toLinearMap) := by ring
      _ = LinearMap.det hs.toLinearMap := by rw [hmul, mul_one]
      _ = (-1 : ℂ) ^ (r - Module.finrank ℂ ↥(L₁ ⊓ L₂)) := hhsDet
  constructor
  · rintro ⟨g, ⟨hgO, hgdet⟩, hgN⟩
    have hc := hdet_any g hgO hgN
    rw [hgdet, map_one] at hc
    rcases Nat.even_or_odd (r - Module.finrank ℂ ↥(L₁ ⊓ L₂)) with he | ho
    · exact he
    · rw [Odd.neg_one_pow ho] at hc
      exfalso
      have : (2 : ℂ) = 0 := by linear_combination hc
      norm_num at this
  · intro he
    have hc := hdet_any g0 hg0O hg0N
    rw [Even.neg_one_pow he] at hc
    rcases det_eq_one_or_neg_one Q hreg g0 hg0O with h1 | hm1
    · exact ⟨g0, ⟨hg0O, h1⟩, hg0N⟩
    · rw [hm1, map_neg, map_one] at hc
      exfalso
      have : (2 : ℂ) = 0 := by linear_combination -hc
      norm_num at this

private lemma non_split_same_so {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {m₀ : ℕ} {exps : List ℕ} {z : ℕ}
    (hnot : ¬ (m₀ = 0 ∧ 2 * (exps.length + z) = Module.finrank R M ∧ 0 < Module.finrank R M))
    {N₁ N₂ : Submodule R M} (hs1 : IsSaturated N₁) (hs2 : IsSaturated N₂)
    (h1 : HasJordanType Q N₁ m₀ exps z) (h2 : HasJordanType Q N₂ m₀ exps z) :
    SameSOOrbit Q N₁ N₂ := by
  classical
  obtain ⟨g, hgO, hgN⟩ := sameO_of_sameJT Q hreg hs1 hs2 h1 h2
  rcases det_eq_one_or_neg_one Q hreg g hgO with hd1 | hdm1
  · exact ⟨g, ⟨hgO, hd1⟩, hgN⟩
  · obtain ⟨l, B, hcard, hQe, hQv, hQu, hQf, hP, hN1⟩ := canonical_extension Q hreg N₁ hs1 h1
    have hcase : 0 < m₀ ∨ 0 < l := by
      by_contra hc
      push Not at hc
      have hm0 : m₀ = 0 := Nat.eq_zero_of_le_zero hc.1
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hc.2
      have hn0 : 0 < Module.finrank R M := by
        by_contra hnz
        push Not at hnz
        have hrank0 : Module.finrank R M = 0 := Nat.eq_zero_of_le_zero hnz
        have hcard0 : Fintype.card (ExtIndex m₀ (exps.length + z) l) = 0 := by
          rw [← Module.finrank_eq_card_basis B, hrank0]
        have hdet1 : LinearMap.det g.toLinearMap = 1 := by
          rw [← LinearMap.det_toMatrix B]
          exact @Matrix.det_isEmpty _ _ _ _ _ (Fintype.card_eq_zero_iff.mp hcard0) _
        rw [hdet1] at hdm1
        exact two_ne_zero_R (by linear_combination hdm1)
      exact hnot ⟨hm0, by omega, hn0⟩
    have mk_refl : ∀ (p0 : ExtIndex m₀ (exps.length + z) l),
        (∀ b, p0 ≠ b → Q.polarBilin (B p0) (B b) = 0) →
        ∃ s : M ≃ₗ[R] M,
          IsOrthogonal Q s ∧ LinearMap.det s.toLinearMap = -1 ∧ N₁.map s.toLinearMap = N₁ := by
      intro p0 hp0_orth
      let sign : ExtIndex m₀ (exps.length + z) l → R := fun a => if a = p0 then -1 else 1
      let s : M ≃ₗ[R] M :=
        B.equiv (B.unitsSMul fun a => if a = p0 then (-1 : Rˣ) else 1) (Equiv.refl _)
      have hs_apply : ∀ a, s (B a) = sign a • B a := by
        intro a; dsimp only [s, sign]
        rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
        split_ifs
        · rw [Units.smul_def, Units.val_neg, Units.val_one]
        · rw [Units.smul_def, Units.val_one]
      have hsO : IsOrthogonal Q s := by
        apply isOrthogonal_of_basis_agree Q B
        · intro a; simp only [Module.Basis.unitsSMul_apply]; split_ifs
          · rw [Units.smul_def, Q.map_smul]; simp
          · simp
        · intro a b hab
          simp only [Module.Basis.unitsSMul_apply]
          split_ifs with ha hb hb
          · rw [ha, hb] at hab; exact (hab rfl).elim
          · subst ha
            rw [Units.smul_def, Units.smul_def, Units.val_one, one_smul, polar_smul_l,
              hp0_orth b hab, mul_zero]
          · subst hb
            rw [Units.smul_def, Units.smul_def, Units.val_one, one_smul, polar_smul_r,
              polar_symm, hp0_orth a hab.symm, mul_zero]
          · rw [Units.smul_def, Units.smul_def, Units.val_one, one_smul, one_smul]
      have hsDet : LinearMap.det s.toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix B]
        have hm : LinearMap.toMatrix B B s.toLinearMap = Matrix.diagonal sign := by
          refine Matrix.ext fun a b => ?_
          rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, LinearEquiv.coe_coe, hs_apply,
            map_smul, B.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hm, Matrix.det_diagonal, Finset.prod_eq_single p0]
        · simp [sign]
        · intro a _ ha; simp [sign, ha]
        · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
      have hsN : N₁.map s.toLinearMap = N₁ := by
        rw [hN1]
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
          rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · change s (B (Sum.inl i)) ∈ _; rw [hs_apply]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
          · change s (B (Sum.inr (Sum.inl j))) ∈ _; rw [hs_apply]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
        · refine Submodule.span_le.mpr ?_
          rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · refine ⟨sign (Sum.inl i) • B (Sum.inl i),
              Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)), ?_⟩
            change s _ = _; rw [map_smul, hs_apply, smul_smul]
            dsimp only [sign]; split_ifs <;> simp
          · refine ⟨sign (Sum.inr (Sum.inl j)) • B (Sum.inr (Sum.inl j)),
              Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩)), ?_⟩
            change s _ = _; rw [map_smul, hs_apply, smul_smul]
            dsimp only [sign]; split_ifs <;> simp
      exact ⟨s, hsO, hsDet, hsN⟩
    have hrefl : ∃ s : M ≃ₗ[R] M,
        IsOrthogonal Q s ∧ LinearMap.det s.toLinearMap = -1 ∧ N₁.map s.toLinearMap = N₁ := by
      rcases hcase with hm_pos | hl_pos
      · exact mk_refl (Sum.inl ⟨0, hm_pos⟩) fun b hb => by rw [hP _ b hb]
      · exact mk_refl (Sum.inr (Sum.inr (Sum.inr ⟨0, hl_pos⟩))) fun b hb => by rw [hP _ b hb]
    obtain ⟨s, hsO, hsDet, hsN⟩ := hrefl
    refine ⟨s.trans g, ⟨fun x => ?_, ?_⟩, ?_⟩
    · change Q (g (s x)) = Q x; rw [hgO, hsO]
    · change LinearMap.det (g.toLinearMap.comp s.toLinearMap) = 1
      rw [LinearMap.det_comp, hdm1, hsDet]; ring
    · change N₁.map (g.toLinearMap.comp s.toLinearMap) = N₂
      rw [Submodule.map_comp, hsN, hgN]

private lemma isSaturated_map_equiv_aux {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) [Module.IsTorsionFree R (M ⧸ N)] (g : M ≃ₗ[R] M) :
    Module.IsTorsionFree R (M ⧸ N.map g.toLinearMap) := by
  let N₂ := N.map g.toLinearMap
  refine Module.IsTorsionFree.mk fun r_s hr_s q₁ q₂ hcq => ?_
  have hsub : (r_s : R) • (q₁ - q₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hcq
  rw [← sub_eq_zero]
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N₂ (q₁ - q₂)
  rw [← hx] at hsub ⊢
  have hr0 : (r_s : R) ≠ 0 := fun h =>
    one_ne_zero (hr_s.left (by rw [h, zero_mul, zero_mul] : r_s * (1 : R) = r_s * 0))
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
  obtain ⟨y, hy, hye⟩ := hsub
  have hsx : (r_s : R) • g.symm x ∈ N := by
    rw [← map_smul, show g.symm ((r_s : R) • x) = y from by
      rw [← hye]; exact g.symm_apply_apply y]
    exact hy
  have hq1 : (r_s : R) • N.mkQ (g.symm x) = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hsx
  have hx1 : N.mkQ (g.symm x) = 0 := (smul_eq_zero.mp hq1).resolve_left hr0
  have hmem : g.symm x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hx1
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨g.symm x, hmem, g.apply_symm_apply x⟩

private lemma split_case_two_orbits {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (hreg : IsRegular Q)
    {exps : List ℕ} {z : ℕ}
    (hvalid : ValidJordanType (Module.finrank R M) 0 exps z)
    (heq_dim : 2 * (exps.length + z) = Module.finrank R M)
    (hpos_dim : 0 < Module.finrank R M) :
    ∃ N₁ N₂ : Submodule R M,
      IsSaturated N₁ ∧ HasJordanType Q N₁ 0 exps z ∧
      IsSaturated N₂ ∧ HasJordanType Q N₂ 0 exps z ∧
      ¬ SameSOOrbit Q N₁ N₂ ∧
      ∀ N : Submodule R M, IsSaturated N → HasJordanType Q N 0 exps z →
        SameSOOrbit Q N N₁ ∨ SameSOOrbit Q N N₂ := by
  classical
  obtain ⟨N₁, hs1, h1⟩ := exists_saturated_of_valid Q hreg hvalid
  set r := exps.length + z
  have hr_pos : 0 < r := by omega
  obtain ⟨l, B, hcard, _, hQv, hQu, _, hP, hN1⟩ := canonical_extension Q hreg N₁ hs1 h1
  have hl0 : l = 0 := by omega
  subst hl0
  let i0 : ExtIndex 0 r 0 := Sum.inr (Sum.inl ⟨0, hr_pos⟩)
  let j0 : ExtIndex 0 r 0 := Sum.inr (Sum.inr (Sum.inl ⟨0, hr_pos⟩))
  let d0 : R := Q (B i0)
  let p0 : M := B i0 - d0 • B j0
  let q0 : M := B j0
  let sw : M →ₗ[R] M :=
    LinearMap.id + (Q.polarBilin p0 - Q.polarBilin q0).smulRight (p0 - q0)
  have hij0 : i0 ≠ j0 := by simp [i0, j0]
  have hP_ij0 : Q.polarBilin (B i0) (B j0) = 1 := by
    rw [hP i0 j0 hij0]; simp [i0, j0]
  have hp0Q : Q p0 = 0 := by
    dsimp only [p0]
    rw [quad_sub, Q.map_smul, hQu, smul_zero, polar_smul_r, hP_ij0]
    dsimp only [d0]; ring
  have hq0Q : Q q0 = 0 := hQu ⟨0, hr_pos⟩
  have hpq0 : Q.polarBilin p0 q0 = 1 := by
    dsimp only [p0, q0]
    rw [polar_sub_l, polar_smul_l, polar_self, hQu, mul_zero, mul_zero, sub_zero, hP_ij0]
  have hsw_p0 : sw p0 = q0 := by
    change p0 + (Q.polarBilin p0 p0 - Q.polarBilin q0 p0) • (p0 - q0) = q0
    rw [polar_self, hp0Q, mul_zero, polar_symm, hpq0, zero_sub, neg_one_smul]; abel
  have hsw_q0 : sw q0 = p0 := by
    change q0 + (Q.polarBilin p0 q0 - Q.polarBilin q0 q0) • (p0 - q0) = p0
    rw [hpq0, polar_self, hq0Q, mul_zero, sub_zero, one_smul]; abel
  have hsw_other : ∀ a : ExtIndex 0 r 0, a ≠ i0 → a ≠ j0 → sw (B a) = B a := by
    intro a ha1 ha2
    change B a + (Q.polarBilin p0 (B a) - Q.polarBilin q0 (B a)) • (p0 - q0) = B a
    have hpa : Q.polarBilin p0 (B a) = 0 := by
      dsimp only [p0]
      rw [polar_sub_l, polar_smul_l, hP i0 a ha1.symm, hP j0 a ha2.symm]
      rcases a with i | j | j | p
      · exact i.elim0
      · have hne : (⟨0, hr_pos⟩ : Fin r) ≠ j := fun h => ha1 (by simp [i0, h])
        simp [i0, j0, hne]
      · have hne : (⟨0, hr_pos⟩ : Fin r) ≠ j := fun h => ha2 (by simp [j0, h])
        simp [i0, j0, hne]
      · exact p.elim0
    have hqa : Q.polarBilin q0 (B a) = 0 := by
      dsimp only [q0]
      rw [hP j0 a ha2.symm]
      rcases a with i | j | j | p
      · exact i.elim0
      · have hne : (⟨0, hr_pos⟩ : Fin r) ≠ j := fun h => ha1 (by simp [i0, h])
        simp [j0, hne]
      · simp [j0]
      · exact p.elim0
    rw [hpa, hqa, sub_self, zero_smul, add_zero]
  have hsw_inv : ∀ x, sw (sw x) = x := by
    intro x
    change (sw.comp sw) x = (LinearMap.id : M →ₗ[R] M) x
    refine LinearMap.congr_fun (B.ext fun a => ?_) x
    by_cases ha1 : a = i0
    · subst ha1
      have hv0 : B i0 = p0 + d0 • q0 := by dsimp only [p0, q0]; abel
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hv0, map_add, map_smul, hsw_p0, hsw_q0, map_add, map_smul, hsw_q0, hsw_p0]
    · by_cases ha2 : a = j0
      · subst ha2
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        change sw (sw q0) = q0; rw [hsw_q0, hsw_p0]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, hsw_other a ha1 ha2]
  let sEq : M ≃ₗ[R] M := LinearEquiv.ofLinearMap sw sw
    (LinearMap.ext hsw_inv) (LinearMap.ext hsw_inv)
  have hsEqO : IsOrthogonal Q sEq := by
    intro x
    let c : R := Q.polarBilin p0 x - Q.polarBilin q0 x
    have hdiffQ : Q (p0 - q0) = -1 := by
      rw [quad_sub, hp0Q, hq0Q, hpq0]; ring
    change Q (x + c • (p0 - q0)) = Q x
    rw [quad_add, Q.map_smul, hdiffQ, polar_smul_r, polar_symm, polar_sub_l]
    dsimp only [c]; rw [smul_eq_mul]; ring
  have hsEqDet : LinearMap.det sEq.toLinearMap = -1 := by
    have hsw_i0 : sEq (B i0) = d0 • B i0 + (1 - d0 * d0) • B j0 := by
      have hv0 : B i0 = p0 + d0 • q0 := by dsimp only [p0, q0]; abel
      change sw (B i0) = _
      rw [hv0, map_add, map_smul, hsw_p0, hsw_q0]
      dsimp only [p0, q0]
      rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
    have hsw_j0 : sEq (B j0) = B i0 - d0 • B j0 := by
      change sw q0 = _; rw [hsw_q0]
    let e2 : ExtIndex 0 r 0 ≃ Fin 2 ⊕ {a : ExtIndex 0 r 0 // a ≠ i0 ∧ a ≠ j0} :=
      { toFun := fun a =>
          if h1 : a = i0 then Sum.inl 0
          else if h2 : a = j0 then Sum.inl 1
          else Sum.inr ⟨a, h1, h2⟩
        invFun := fun
          | Sum.inl 0 => i0
          | Sum.inl 1 => j0
          | Sum.inr ⟨a, _, _⟩ => a
        left_inv := fun a => by
          by_cases h1 : a = i0
          · simp [h1]
          · by_cases h2 : a = j0
            · subst h2; simp [hij0.symm]
            · simp [h1, h2]
        right_inv := fun
          | Sum.inl ⟨0, _⟩ => by simp
          | Sum.inl ⟨1, _⟩ => by simp [hij0.symm]
          | Sum.inl ⟨n + 2, h⟩ => by omega
          | Sum.inr ⟨a, h1, h2⟩ => by simp [h1, h2] }
    let B2 := B.reindex e2
    rw [← LinearMap.det_toMatrix B2]
    let M2 := LinearMap.toMatrix B2 B2 sEq.toLinearMap
    have hb2_0 : B2 (Sum.inl 0) = B i0 := by
      dsimp only [B2]; rw [Module.Basis.reindex_apply]; rfl
    have hb2_1 : B2 (Sum.inl 1) = B j0 := by
      dsimp only [B2]; rw [Module.Basis.reindex_apply]; rfl
    have hb2_r : ∀ k : {a : ExtIndex 0 r 0 // a ≠ i0 ∧ a ≠ j0}, B2 (Sum.inr k) = B k.1 := by
      rintro ⟨a, h1, h2⟩; dsimp only [B2]; rw [Module.Basis.reindex_apply]; rfl
    have hM2_21 : Matrix.toBlocks₂₁ M2 = 0 := by
      refine Matrix.ext fun k c => ?_
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, M2,
        LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
      match c with
      | 0 => rw [hb2_0, hsw_i0, ← hb2_0, ← hb2_1]; simp
      | 1 => rw [hb2_1, hsw_j0, ← hb2_0, ← hb2_1]; simp
    have hM2_22 : Matrix.toBlocks₂₂ M2 = 1 := by
      refine Matrix.ext fun k₁ k₂ => ?_
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.one_apply, M2,
        LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
      rw [hb2_r, show sEq (B k₂.1) = sw (B k₂.1) from rfl,
        hsw_other k₂.1 k₂.2.1 k₂.2.2, ← hb2_r, B2.repr_self, Finsupp.single_apply]
      by_cases h : k₂ = k₁
      · subst h; simp
      · simp [h, Ne.symm h]
    have hM2_11 : Matrix.toBlocks₁₁ M2 = !![d0, 1; 1 - d0 * d0, -d0] := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, M2,
        LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
      match a, b with
      | 0, 0 => rw [hb2_0, hsw_i0, ← hb2_0, ← hb2_1]; simp
      | 0, 1 => rw [hb2_1, hsw_j0, ← hb2_0, ← hb2_1]; simp
      | 1, 0 => rw [hb2_0, hsw_i0, ← hb2_0, ← hb2_1]; simp
      | 1, 1 => rw [hb2_1, hsw_j0, ← hb2_0, ← hb2_1]; simp
    change M2.det = -1
    rw [← Matrix.fromBlocks_toBlocks M2, hM2_21, Matrix.det_fromBlocks_zero₂₁, hM2_22,
      Matrix.det_one, mul_one, hM2_11, Matrix.det_fin_two]
    simp; ring
  let N₂ : Submodule R M := N₁.map sEq.toLinearMap
  have hs2 : IsSaturated N₂ := @isSaturated_map_equiv_aux M _ _ N₁ hs1 sEq
  have h2 : HasJordanType Q N₂ 0 exps z := jt_map_orth Q sEq hsEqO rfl h1
  have hnotSO : ¬ SameSOOrbit Q N₁ N₂ := by
    rintro ⟨g, ⟨hgO, hgdet⟩, hgN⟩
    let hcMap : M ≃ₗ[R] M := g.trans sEq.symm
    have hhcO : IsOrthogonal Q hcMap := fun x => by
      change Q (sEq.symm (g x)) = Q x
      rw [← hsEqO (sEq.symm (g x)), sEq.apply_symm_apply, hgO]
    have hhcN : N₁.map hcMap.toLinearMap = N₁ := by
      change N₁.map (sEq.symm.toLinearMap.comp g.toLinearMap) = N₁
      rw [Submodule.map_comp, hgN]
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      · intro hx; exact ⟨sEq x, Submodule.mem_map_of_mem hx, by simp⟩
    have hdet_s_inv : LinearMap.det sEq.symm.toLinearMap = -1 := by
      have := LinearMap.det_comp sEq.toLinearMap sEq.symm.toLinearMap
      rw [show sEq.toLinearMap.comp sEq.symm.toLinearMap = LinearMap.id from
            LinearMap.ext fun x => by simp,
        LinearMap.det_id, hsEqDet] at this
      linear_combination this
    have hdet_c : LinearMap.det hcMap.toLinearMap = -1 := by
      change LinearMap.det (sEq.symm.toLinearMap.comp g.toLinearMap) = -1
      rw [LinearMap.det_comp, hdet_s_inv, hgdet]; ring
    have hdet1 := split_stab_det_one Q hreg heq_dim hs1 h1 hcMap hhcO hhcN
    rw [hdet_c, map_neg, map_one] at hdet1
    have : (2 : ℂ) = 0 := by linear_combination -hdet1
    norm_num at this
  refine ⟨N₁, N₂, hs1, h1, hs2, h2, hnotSO, ?_⟩
  intro N hsN hN
  obtain ⟨g, hgO, hgN⟩ := sameO_of_sameJT Q hreg hsN hs1 hN h1
  rcases det_eq_one_or_neg_one Q hreg g hgO with hd1 | hdm1
  · exact Or.inl ⟨g, ⟨hgO, hd1⟩, hgN⟩
  · refine Or.inr ⟨g.trans sEq, ⟨fun x => ?_, ?_⟩, ?_⟩
    · change Q (sEq (g x)) = Q x; rw [hsEqO, hgO]
    · change LinearMap.det (sEq.toLinearMap.comp g.toLinearMap) = 1
      rw [LinearMap.det_comp, hsEqDet, hdm1]; ring
    · change N.map (sEq.toLinearMap.comp g.toLinearMap) = N₂
      rw [Submodule.map_comp, hgN]

private lemma main_proof :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
      (Q : QuadraticForm R M), IsRegular Q →
      (∀ N : Submodule R M, IsSaturated N →
        ∃! t : ℕ × List ℕ × ℕ, HasJordanType Q N t.1 t.2.1 t.2.2) ∧
      (∀ (m₀ : ℕ) (exps : List ℕ) (z : ℕ),
        (∃ N : Submodule R M, IsSaturated N ∧ HasJordanType Q N m₀ exps z) ↔
          ValidJordanType (Module.finrank R M) m₀ exps z) ∧
      (∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
        (SameOOrbit Q N₁ N₂ ↔
          ∃ m₀ exps z, HasJordanType Q N₁ m₀ exps z ∧ HasJordanType Q N₂ m₀ exps z)) ∧
      (∀ (m₀ : ℕ) (exps : List ℕ) (z : ℕ),
        ValidJordanType (Module.finrank R M) m₀ exps z →
        (¬ (m₀ = 0 ∧ 2 * (exps.length + z) = Module.finrank R M ∧ 0 < Module.finrank R M) →
          ∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
            HasJordanType Q N₁ m₀ exps z → HasJordanType Q N₂ m₀ exps z →
              SameSOOrbit Q N₁ N₂) ∧
        ((m₀ = 0 ∧ 2 * (exps.length + z) = Module.finrank R M ∧ 0 < Module.finrank R M) →
          (∃ N₁ N₂ : Submodule R M,
            IsSaturated N₁ ∧ HasJordanType Q N₁ m₀ exps z ∧
            IsSaturated N₂ ∧ HasJordanType Q N₂ m₀ exps z ∧
            ¬ SameSOOrbit Q N₁ N₂ ∧
            ∀ N : Submodule R M, IsSaturated N → HasJordanType Q N m₀ exps z →
              SameSOOrbit Q N N₁ ∨ SameSOOrbit Q N N₂) ∧
          (∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
            HasJordanType Q N₁ m₀ exps z → HasJordanType Q N₂ m₀ exps z →
              (SameSOOrbit Q N₁ N₂ ↔
                Even (exps.length + z - Module.finrank ℂ ↥(modT N₁ ⊓ modT N₂)))))) := by
  intro M _ _ _ _ Q hreg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N _
    obtain ⟨m₀, exps, z, hjt⟩ := exists_jordanType Q N
    refine ⟨(m₀, exps, z), hjt, ?_⟩
    rintro ⟨m₀', exps', z'⟩ hjt'
    obtain ⟨rfl, rfl, rfl⟩ := unique_jordanType Q N hjt' hjt
    rfl
  · intro m₀ exps z
    constructor
    · rintro ⟨N, hsat, hjt⟩
      obtain ⟨l, _, hcard, _, _, _, _, _, _⟩ := canonical_extension Q hreg N hsat hjt
      exact ⟨hjt.1, hjt.2.1, by omega⟩
    · exact exists_saturated_of_valid Q hreg
  · intro N₁ N₂ hs1 hs2
    constructor
    · rintro ⟨g, hgO, hgN⟩
      obtain ⟨m₀, exps, z, h1⟩ := exists_jordanType Q N₁
      exact ⟨m₀, exps, z, h1, jt_map_orth Q g hgO hgN h1⟩
    · rintro ⟨m₀, exps, z, h1, h2⟩
      exact sameO_of_sameJT Q hreg hs1 hs2 h1 h2
  · intro m₀ exps z hvalid
    constructor
    · exact fun hnot _ _ hs1 hs2 h1 h2 => non_split_same_so Q hreg hnot hs1 hs2 h1 h2
    · rintro ⟨rfl, heq_dim, hpos_dim⟩
      exact ⟨split_case_two_orbits Q hreg hvalid heq_dim hpos_dim,
        fun _ _ hs1 hs2 h1 h2 => split_case_parity Q hreg heq_dim hs1 hs2 h1 h2⟩

end MO283897

theorem OMA.solution : type_of% @OMA.S_mo_283897.main :=
  MO283897.main_proof
