import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1
import Mathlib

namespace FourBasePrefix

theorem natPrefixBounds {q k j e t : ℕ} (hk : 2 ≤ k) (hq : 6*k*(k+1) ≤ q)
    (hj : 1 ≤ j) (he : e ≤ 2) (ht : t ≤ 2*k) :
    let x := (q*j+k)/(2*k)-e
    let y := (k*x+t)%q
    let u := (k*x+t)/q
    let α : ℝ := x - (j:ℝ)*q/(2*k)
    let β2 : ℤ := (j:ℤ)-2*u
    let s : ℝ := k*α+t;
    -(5/2:ℝ) ≤ α ∧ α ≤ 1/2 ∧ -(5:ℝ)*k/2 ≤ s ∧ s ≤ 5*k/2 ∧
      (y:ℝ) = (β2:ℝ)/2*q+s ∧ 0 ≤ β2 ∧ β2 ≤ 2 ∧ (Odd j → β2 = 1) := by
  let d := (q*j+k)/(2*k)
  let x := d-e
  let y := (k*x+t)%q
  let u := (k*x+t)/q
  let α : ℝ := x - (j:ℝ)*q/(2*k)
  let β2 : ℤ := (j:ℤ)-2*u
  let s : ℝ := k*α+t
  change _ ≤ α ∧ α ≤ _ ∧ _ ≤ s ∧ s ≤ _ ∧ (y:ℝ) = (β2:ℝ)/2*q+s ∧
    0 ≤ β2 ∧ β2 ≤ 2 ∧ (Odd j → β2 = 1)
  have hk0 : 0 < 2*k := by omega
  have hqk : 5*k < q := by nlinarith
  have hq0 : 0 < q := by omega
  have hqj : q ≤ q*j := by simpa using Nat.mul_le_mul_left q hj
  have hd : 2 ≤ d := (Nat.le_div_iff_mul_le hk0).mpr (by omega)
  have hxd : x+e=d := Nat.sub_add_cancel (by omega : e ≤ d)
  have hrem := Nat.mod_lt (q*j+k) hk0
  have hdecomp := Nat.mod_add_div (q*j+k) (2*k)
  change (q*j+k)%(2*k) + 2*k*d = q*j+k at hdecomp
  have hroundlo : q*j+k < 2*k*d + 2*k := by omega
  have hroundhi : 2*k*d ≤ q*j+k := by omega
  have lr : (q:ℝ)*j+k < 2*k*d + 2*k := by exact_mod_cast hroundlo
  have ur : 2*(k:ℝ)*d ≤ q*j+k := by exact_mod_cast hroundhi
  have xr : (x:ℝ)+e=d := by exact_mod_cast hxd
  have er : (e:ℝ) ≤ 2 := by exact_mod_cast he
  have tr : (t:ℝ) ≤ 2*k := by exact_mod_cast ht
  have kr : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have qr : 5*(k:ℝ) < q := by exact_mod_cast hqk
  have hα : α*(2*k) = x*(2*(k:ℝ)) - j*(q:ℝ) := by
    dsimp [α]
    field_simp
  have hαlo : -(5/2:ℝ) ≤ α := by
    apply le_of_mul_le_mul_right (a := 2*(k:ℝ)) _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr er) kr.le, congrArg (fun z : ℝ => z * k) xr]
  have hαhi : α ≤ 1/2 := by
    apply le_of_mul_le_mul_right (a := 2*(k:ℝ)) _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) kr.le, congrArg (fun z : ℝ => z * k) xr]
  have hslo : -(5:ℝ)*k/2 ≤ s := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_left hαlo kr.le, Nat.cast_nonneg (α := ℝ) t]
  have hshi : s ≤ 5*k/2 := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_left hαhi kr.le]
  have hdiv : y + q*u = k*x+t := Nat.mod_add_div _ _
  have hrdiv : (y:ℝ) + q*u = k*x+t := by exact_mod_cast hdiv
  have hid : (y:ℝ) = (β2:ℝ)/2*q+s := by
    dsimp [β2,s]
    push_cast
    nlinarith
  have hyr : (y:ℝ) < q := by exact_mod_cast (Nat.mod_lt (k*x+t) hq0)
  have qpos : 0 ≤ (q:ℝ) := by positivity
  have blo : 0 ≤ β2 := by
    by_contra! h
    have hc : β2 ≤ -1 := by omega
    have hc' : (β2:ℝ) ≤ -1 := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hc' qpos, Nat.cast_nonneg (α := ℝ) y]
  have bhi : β2 ≤ 2 := by
    by_contra! h
    have hc : 3 ≤ β2 := by omega
    have hc' : 3 ≤ (β2:ℝ) := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hc' qpos]
  refine ⟨hαlo,hαhi,hslo,hshi,hid,blo,bhi,?_⟩
  rintro ⟨m, hm⟩
  dsimp [β2] at *
  omega

end FourBasePrefix

namespace FourBasePalindromes

open scoped BigOperators Nat

theorem binomialTail_eq_sum {d m : ℕ} {x : ℝ} (hm : m ≤ d + 1) :
    (1 + x)^d - (∑ i ∈ Finset.range m, (d.choose i : ℝ) * x^i) =
      ∑ i ∈ Finset.Ico m (d + 1), (d.choose i : ℝ) * x^i := by
  have expanded : (1 + x)^d = ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * x^i := by
    simpa [add_comm, mul_comm] using (add_pow x (1 : ℝ) d)
  change (1 + x)^d - (∑ i ∈ Finset.range m, (d.choose i : ℝ) * x^i) = _
  rw [expanded, ← Finset.sum_range_add_sum_Ico _ hm]
  ring

/-- Geometric majorant for a binomial tail, starting at coefficient `m`. -/
theorem binomialTail_bounds {d m : ℕ} {x : ℝ} (hm : m ≤ d + 1)
    (hx : 0 ≤ x) (small : (d : ℝ) * x < 1) :
    let tail := (1 + x)^d - (∑ i ∈ Finset.range m, (d.choose i : ℝ) * x^i)
    0 ≤ tail ∧ tail ≤ ((d : ℝ) * x)^m / ((m.factorial : ℝ) * (1 - d * x)) := by
  dsimp only
  rw [binomialTail_eq_sum hm]
  have r_nonneg : 0 ≤ (d : ℝ) * x := by positivity
  have denominator : 0 < 1 - (d : ℝ) * x := sub_pos.mpr small
  have fpos : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  refine ⟨Finset.sum_nonneg (fun i hi => by positivity), ?_⟩
  calc
    (∑ i ∈ Finset.Ico m (d + 1), (d.choose i : ℝ) * x^i) ≤
        ∑ i ∈ Finset.Ico m (d + 1), ((d : ℝ) * x)^i / (m.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have fac : (m.factorial : ℝ) ≤ i.factorial := by
        exact_mod_cast Nat.factorial_le (Finset.mem_Ico.mp hi).1
      have bound : (d.choose i : ℝ) ≤ (d : ℝ)^i / m.factorial :=
        (Nat.choose_le_pow_div i d).trans (div_le_div_of_nonneg_left (by positivity) fpos fac)
      calc
        (d.choose i : ℝ) * x^i ≤ ((d : ℝ)^i / m.factorial) * x^i :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hx i)
        _ = ((d : ℝ) * x)^i / m.factorial := by rw [mul_pow]; ring
    _ = (∑ i ∈ Finset.Ico m (d + 1), ((d : ℝ) * x)^i) / (m.factorial : ℝ) := by
      rw [Finset.sum_div]
    _ ≤ (((d : ℝ) * x)^m / (1 - d * x)) / (m.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ fpos.le
      apply (le_div_iff₀ denominator).mpr
      rw [geom_sum_Ico_mul_neg _ hm]
      exact sub_le_self _ (pow_nonneg r_nonneg _)
    _ = ((d : ℝ) * x)^m / ((m.factorial : ℝ) * (1 - d * x)) := by
      rw [div_div, mul_comm (1 - (d : ℝ) * x)]

/-- Overlapping prefix intervals force the integral leading coefficient
of the normalized difference to vanish. For `x = 1/q` the four smallness
bounds follow from `k ≥ 2` and `q ≥ 6*k*(k+1)`. -/
theorem overlap_forces_zero_coefficient {k : ℕ} {x ratio a sB sC : ℝ} {g : ℤ}
    (xpos : 0 < x) (xsmall : x ≤ 1 / 36) (ksmall : (k : ℝ) * x ≤ 1 / 18)
    (dsmall : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 5 / 36)
    (squaresmall : ((2 * k + 1 : ℕ) : ℝ)^2 * x ≤ 25 / 36)
    (ratioBound : ratio ∈ Set.Icc (0 : ℝ) 1) (aBound : a ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2))
    (sBBound : sB ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k))
    (sCBound : sC ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k))
    (window :
      let p := (1 + x)^(2 * k - 1)
      let tail := (1 + x)^(2 * k + 1) -
        (∑ i ∈ Finset.range 2, ((2 * k + 1).choose i : ℝ) * x^i)
      let gap := (g : ℝ) + ratio / x * tail +
        a * ((1 + x)^(2 * k) - 1) + x * (sC * p - sB)
      (-p) * x < gap ∧ gap < x) : g = 0 := by
  let d := ((2 * k + 1 : ℕ) : ℝ)
  let tail := (1 + x)^(2 * k + 1) -
    (∑ i ∈ Finset.range 2, ((2 * k + 1).choose i : ℝ) * x^i)
  have ud : d * x ≤ 5 / 36 := dsmall
  have dsquare : d^2 * x ≤ 25 / 36 := squaresmall
  obtain ⟨tail_nonneg, tail_upper⟩ :=
    binomialTail_bounds (d := 2 * k + 1) (m := 2) (by omega) xpos.le (by change d * x < 1; linarith)
  change 0 ≤ tail at tail_nonneg
  change tail ≤ (d * x)^2 / ((Nat.factorial 2 : ℝ) * (1 - d * x)) at tail_upper
  norm_num at tail_upper
  have factor_pos : 0 < 2 * (1 - d * x) := by linarith
  have tail_scaled : tail * (31 / 18) ≤ (25 / 36) * x := calc
    _ ≤ tail * (2 * (1 - d * x)) := mul_le_mul_of_nonneg_left (by linarith) tail_nonneg
    _ ≤ (d * x)^2 := (le_div_iff₀ factor_pos).mp tail_upper
    _ = (d^2 * x) * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right dsquare xpos.le
  have leading_lower : 0 ≤ ratio / x * tail := by
    exact mul_nonneg (div_nonneg ratioBound.1 xpos.le) tail_nonneg
  have leading_upper : ratio / x * tail ≤ 25 / 62 := calc
    _ ≤ (1 / x) * tail := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ratioBound.2 xpos.le) tail_nonneg
    _ = tail / x := by ring
    _ ≤ _ := (div_le_iff₀ xpos).mpr (by linarith)
  let r := (1 + x)^(2 * k) - 1
  let p := (1 + x)^(2 * k - 1)
  have small : ((2 * k : ℕ) : ℝ) * x ≤ 1 / 9 := by
    push_cast
    nlinarith only [ksmall]
  obtain ⟨r_nonneg, r_upper⟩ :=
    binomialTail_bounds (d := 2 * k) (m := 1) (by omega) xpos.le (by linarith)
  have rlo : 0 ≤ r := by simpa [r] using r_nonneg
  have rhi : r ≤ (9 / 8) * (((2 * k : ℕ) : ℝ) * x) := by
    have base_bound : r ≤ (((2 * k : ℕ) : ℝ) * x) / (1 - ((2 * k : ℕ) : ℝ) * x) := by
      simpa [r] using r_upper
    refine base_bound.trans ?_
    rw [div_eq_mul_inv]
    rw [mul_comm (9 / 8 : ℝ) (((2 * k : ℕ) : ℝ) * x)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ((2 * k : ℕ) : ℝ) * x)).mpr
    linarith
  have r_le_eighth : r ≤ 1 / 8 := by linarith
  have p_nonneg : 0 ≤ p := by dsimp [p]; positivity
  have p_upper : p ≤ 9 / 8 := calc
    _ ≤ (1 + x)^(2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := by linarith [r_le_eighth]
  have a_lower : -(5 / 16 : ℝ) ≤ a * r := calc
    _ ≤ -(5 / 2 : ℝ) * r := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [aBound.1]) rlo
  have a_upper : a * r ≤ 3 / 16 := calc
    _ ≤ (3 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right aBound.2 rlo
    _ ≤ _ := by linarith
  have s_lower : -(85 / 288 : ℝ) ≤ x * (sC * p - sB) := by
    have step : -(5 / 2 : ℝ) * k * (9 / 8) ≤ sC * p := calc
      _ ≤ -(5 / 2 : ℝ) * k * p := mul_le_mul_of_nonpos_left p_upper
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) k])
      _ ≤ _ := mul_le_mul_of_nonneg_right sCBound.1 p_nonneg
    have term : -(85 / 16 : ℝ) * k ≤ sC * p - sB := by linarith [sBBound.2]
    have := mul_le_mul_of_nonneg_left term xpos.le
    nlinarith only [this, ksmall]
  have s_upper : x * (sC * p - sB) ≤ 85 / 288 := by
    have step : sC * p ≤ (5 / 2 : ℝ) * k * (9 / 8) := calc
      _ ≤ (5 / 2 : ℝ) * k * p := mul_le_mul_of_nonneg_right sCBound.2 p_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left p_upper (by positivity)
    have term : sC * p - sB ≤ (85 / 16 : ℝ) * k := by linarith [sBBound.1]
    have := mul_le_mul_of_nonneg_left term xpos.le
    nlinarith only [this, ksmall]
  have px : p * x ≤ 1 / 32 := calc
    _ ≤ (9 / 8 : ℝ) * x := mul_le_mul_of_nonneg_right p_upper xpos.le
    _ ≤ _ := by linarith
  change -p * x < (g : ℝ) + ratio / x * tail + a * r + x * (sC * p - sB) ∧
    (g : ℝ) + ratio / x * tail + a * r + x * (sC * p - sB) < x at window
  rcases lt_trichotomy g 0 with negative | zero | positive
  · have bound : (g : ℝ) ≤ -1 := by exact_mod_cast (show g ≤ -1 by omega)
    exfalso
    linarith [window.1]
  · exact zero
  · have bound : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    exfalso
    linarith [window.2]

/-- The reciprocal of the shared-index threshold meets every smallness
hypothesis of `overlap_forces_zero_coefficient`. -/
theorem reciprocal_prefix_threshold {q k : ℝ} (hk : 2 ≤ k) (hq : 6 * k * (k + 1) ≤ q) :
    0 < 1 / q ∧ 1 / q ≤ 1 / 36 ∧ k * (1 / q) ≤ 1 / 18 ∧
      (2 * k + 1) * (1 / q) ≤ 5 / 36 ∧ (2 * k + 1)^2 * (1 / q) ≤ 25 / 36 := by
  have kpos : 0 ≤ k := by linarith
  have first : 0 ≤ k * (k - 2) := mul_nonneg kpos (by linarith)
  have large_k : 18 * k ≤ q := by nlinarith only [hq, first]
  have large : 36 ≤ q := by linarith
  have qpos : 0 < q := by linarith
  have second : 0 ≤ (k - 2) * (30 * k + 18) := mul_nonneg (by linarith) (by linarith)
  have third : 0 ≤ (k - 2) * (k + 3) := mul_nonneg (by linarith) (by linarith)
  have degree : 36 * (2 * k + 1) ≤ 5 * q := by nlinarith only [hq, second]
  have square : 36 * (2 * k + 1)^2 ≤ 25 * q := by nlinarith only [hq, third]
  refine ⟨one_div_pos.mpr qpos, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ qpos).mpr (by linarith)
  · rw [mul_one_div]
    exact (div_le_iff₀ qpos).mpr (by linarith)
  · rw [mul_one_div]
    exact (div_le_iff₀ qpos).mpr (by linarith)
  · rw [mul_one_div]
    exact (div_le_iff₀ qpos).mpr (by linarith)

theorem only_two_prefix_indices {j leadingDifference slopeDifference : ℤ}
    (positiveIndex : 0 < j) (leadingBound : -2 ≤ leadingDifference)
    (slopeBound : -1 ≤ slopeDifference) (oddSlope : j % 2 = 1 → slopeDifference = 0)
    (zeroCoefficient : j + leadingDifference + slopeDifference = 0) : j = 1 ∨ j = 2 := by
  have bound : j ≤ 3 := by omega
  by_cases third : j = 3
  · have : slopeDifference = 0 := oddSlope (by omega)
    omega
  · omega

private theorem normalize_prefix_window {q : ℝ} (qpos : 0 < q) {k : ℕ} (hk : 0 < k)
    (v ratio a s : ℝ) :
    (ratio * (q * v)^(2 * k + 1) + a * (q * v)^(2 * k) + s * (q * v)^(2 * k - 1)) / q^(2 * k) =
      ratio * q * v^(2 * k + 1) + a * v^(2 * k) + (s / q) * v^(2 * k - 1) := by
  have qne : q ≠ 0 := ne_of_gt qpos
  apply (div_eq_iff (pow_ne_zero _ qne)).mpr
  simp only [mul_pow, pow_succ q (2 * k)]
  have predecessor : q^(2 * k) = q^(2 * k - 1) * q := by
    calc
      _ = q^((2 * k - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ _ _
  rw [predecessor]
  field_simp

private theorem binomialTail_two (d : ℕ) (x : ℝ) :
    (1 + x)^d - (∑ i ∈ Finset.range 2, (d.choose i : ℝ) * x^i) =
      (1 + x)^d - 1 - (d : ℝ) * x := by
  simp [Finset.sum_range_succ]
  ring

/-- The scaling used by the uniform shared-index argument. `q` is the
first interior base and the neighboring base is `q+1`. -/
theorem normalized_prefix_gap {q : ℝ} (qpos : 0 < q) {k : ℕ} (hk : 0 < k)
    (ratio aB aC sB sC : ℝ) :
    ((ratio * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)) -
      (ratio * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1))) / q^(2 * k) =
      ratio * (2 * k + 1 : ℕ) + aC - aB +
      ratio / (1 / q) * ((1 + 1 / q)^(2 * k + 1) -
        (∑ i ∈ Finset.range 2, ((2 * k + 1).choose i : ℝ) * (1 / q)^i)) +
      aC * ((1 + 1 / q)^(2 * k) - 1) + (1 / q) * (sC * (1 + 1 / q)^(2 * k - 1) - sB) := by
  have qne : q ≠ 0 := ne_of_gt qpos
  have larger : q * (1 + 1 / q) = q + 1 := by field_simp
  have right := normalize_prefix_window qpos hk (1 + 1 / q) ratio aC sC
  have left := normalize_prefix_window qpos hk 1 ratio aB sB
  rw [larger] at right
  simp only [mul_one, one_pow] at left
  rw [sub_div, right, left, binomialTail_two]
  field_simp
  ring

/-- Overlap of two affine-digit prefix windows forces the leading coefficient
of their difference to vanish when that coefficient is integral. -/
theorem overlapping_affine_prefixes {q ratio aB aC sB sC : ℝ} {k : ℕ} {g : ℤ}
    (hk : 2 ≤ k) (hq : 6 * k * (k + 1) ≤ q)
    (ratioBound : ratio ∈ Set.Icc (0 : ℝ) 1) (aBound : aC ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2))
    (sBBound : sB ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k))
    (sCBound : sC ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k))
    (coefficient : (g : ℝ) = ratio * (2 * k + 1 : ℕ) + aC - aB)
    (overlap :
      let lowB := ratio * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
      let lowC := ratio * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)
      (-(q + 1)^(2 * k - 1)) < lowC - lowB ∧ lowC - lowB < q^(2 * k - 1)) : g = 0 := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨xpos, xsmall, ksmall, dsmall, squaresmall⟩ := reciprocal_prefix_threshold hk_real hq
  have qpos : 0 < q := by exact one_div_pos.mp xpos
  have denominator : 0 < q^(2 * k) := pow_pos qpos _
  have larger : q * (1 + 1 / q) = q + 1 := by field_simp
  have lowerWidth := normalize_prefix_window qpos (by omega : 0 < k) (1 + 1 / q) 0 0 1
  rw [larger] at lowerWidth
  norm_num at lowerWidth
  have upperWidth := normalize_prefix_window qpos (by omega : 0 < k) 1 0 0 1
  norm_num at upperWidth
  have low := div_lt_div_of_pos_right overlap.1 denominator
  have high := div_lt_div_of_pos_right overlap.2 denominator
  rw [neg_div, lowerWidth, normalized_prefix_gap qpos (by omega), ← coefficient] at low
  rw [upperWidth, normalized_prefix_gap qpos (by omega), ← coefficient] at high
  exact overlap_forces_zero_coefficient xpos xsmall ksmall (by push_cast; exact dsmall)
    (by push_cast; exact squaresmall) ratioBound aBound sBBound sCBound
    ⟨by simpa only [one_div, mul_comm, mul_neg, neg_mul] using low,
      by simpa only [one_div] using high⟩

end FourBasePalindromes

namespace FourBasePalindromes

private theorem prefix_window {n base exponent digits : ℕ} (base_pos : 0 < base)
    (quotient : n / base^exponent = digits) :
    digits * base^exponent ≤ n ∧ n < digits * base^exponent + base^exponent := by
  constructor
  · rw [← quotient]
    exact Nat.div_mul_le_self _ _
  · rw [← add_one_mul]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos base_pos)).mp
    omega

/-- In two overlapping prefix windows with the checked shared-index digit
formulas, the common index is one or two, at any odd length `2*k+1`. -/
theorem sharedPrefixIndex_one_or_two {b n k j e E t T : ℕ}
    (hk : 2 ≤ k) (large : 6*k*(k+1) ≤ b) (positiveIndex : 0 < j)
    (indexBound : b*j ≤ 2*k*b+k) (he : e ≤ 2) (hE : E ≤ 2) (ht : t ≤ 2*k) (hT : T ≤ 2*k)
    (topB :
      let x := (b*j+k)/(2*k)-e
      n / b^(2*k-1) = b*x + (k*x+t)%b)
    (topC :
      let c := b+1
      let x := (c*j+k)/(2*k)-E
      n / c^(2*k-1) = c*x + (k*x+T)%c) : j = 1 ∨ j = 2 := by
  let c := b + 1
  let first (q e : ℕ) := (q*j+k)/(2*k)-e
  let second (q e t : ℕ) := (k*first q e+t)%q
  let quot (q e t : ℕ) := (k*first q e+t)/q
  let ratio : ℝ := (j : ℝ)/(2*k)
  let alpha (q e : ℕ) : ℝ := (first q e : ℝ) - ratio*q
  let betaTwo (q e t : ℕ) : ℤ := (j : ℤ) - 2*quot q e t
  let s (q e t : ℕ) : ℝ := k*alpha q e + t
  let a (q e t : ℕ) : ℝ := alpha q e + (betaTwo q e t : ℝ)/2
  have largeC : 6*k*(k+1) ≤ c := by dsimp [c]; omega
  have six_k_le_b : 6*k ≤ b := by nlinarith only [large, Nat.zero_le (k*k)]
  have k_lt_b : k < b := by omega
  have jUpper : j ≤ 2*k := by
    by_contra! h
    have productBound := Nat.mul_le_mul_left b (show 2*k+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b (2*k)] at productBound
    omega
  have ratioBound : ratio ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [ratio]; positivity
    · dsimp [ratio]
      apply (div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))).mpr
      push_cast
      have : (j : ℝ) ≤ (2*k : ℕ) := by exact_mod_cast jUpper
      push_cast at this
      linarith
  have prefixBounds (q e carry : ℕ) (hq : 6*k*(k+1) ≤ q) (he' : e ≤ 2) (hc' : carry ≤ 2*k) :
      -(5/2:ℝ) ≤ alpha q e ∧ alpha q e ≤ 1/2 ∧
      -(5:ℝ)*k/2 ≤ s q e carry ∧ s q e carry ≤ 5*k/2 ∧
      (second q e carry : ℝ) = (betaTwo q e carry : ℝ)/2*q + s q e carry ∧
      0 ≤ betaTwo q e carry ∧ betaTwo q e carry ≤ 2 ∧ (Odd j → betaTwo q e carry = 1) := by
    simpa [first, second, quot, alpha, betaTwo, s, ratio, div_mul_eq_mul_div] using
      (FourBasePrefix.natPrefixBounds hk hq (by omega : 1 ≤ j) he' hc')
  obtain ⟨hαB, hαB', hsB, hsB', hyB, hβB, hβB', oddB⟩ := prefixBounds b e t large he ht
  obtain ⟨hαC, hαC', hsC, hsC', hyC, hβC, hβC', oddC⟩ := prefixBounds c E T largeC hE hT
  have aBound : a c E T ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2) := by
    change -5 / 2 ≤ a c E T ∧ a c E T ≤ 3 / 2
    have blo : (0:ℝ) ≤ (betaTwo c E T : ℝ) := by exact_mod_cast hβC
    have bhi : (betaTwo c E T : ℝ) ≤ 2 := by exact_mod_cast hβC'
    constructor <;> dsimp [a] <;> linarith
  have sBBound : s b e t ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k) := by
    exact ⟨by linarith only [hsB], by linarith only [hsB']⟩
  have sCBound : s c E T ∈ Set.Icc (-(5 / 2) * k : ℝ) ((5 / 2) * k) := by
    exact ⟨by linarith only [hsC], by linarith only [hsC']⟩
  let dx : ℤ := (first c E : ℤ) - first b e
  let db : ℤ := (quot b e t : ℤ) - quot c E T
  let g : ℤ := j + dx + db
  have beta_difference : betaTwo c E T - betaTwo b e t = 2*db := by
    dsimp [betaTwo, db]
    ring
  have slopeBound : -1 ≤ db := by omega
  have oddSlope : j % 2 = 1 → db = 0 := by
    intro odd
    have hodd : Odd j := ⟨j / 2, by omega⟩
    have left := oddB hodd
    have right := oddC hodd
    omega
  have round_enough (q e : ℕ) (qBound : 6*k ≤ q) (eBound : e ≤ 2) :
      first q e + e = (q*j+k)/(2*k) := by
    have qj : q ≤ q*j := by simpa using Nat.mul_le_mul_left q (show 1 ≤ j by omega)
    have product := Nat.mul_le_mul_right (2*k) eBound
    have enough : e ≤ (q*j+k)/(2*k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.sub_add_cancel enough
  have leadingBound : -2 ≤ dx := by
    have increasing : (b*j+k)/(2*k) ≤ (c*j+k)/(2*k) := by
      apply Nat.div_le_div_right
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      dsimp [c]; omega
    have left := round_enough b e six_k_le_b he
    have right := round_enough c E (by dsimp [c]; omega) hE
    dsimp [dx]
    omega
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have coefficient : (g : ℝ) = ratio * (2*k+1 : ℕ) + a c E T - a b e t := by
    dsimp [g, dx, db, a, alpha, betaTwo, ratio, c]
    push_cast
    field_simp <;> ring
  have prefix_eq (q e carry : ℕ)
      (identity : (second q e carry : ℝ) = (betaTwo q e carry : ℝ)/2*q + s q e carry) :
      (((q * first q e + second q e carry) * q^(2*k-1) : ℕ) : ℝ) =
        ratio * (q : ℝ)^(2*k+1) + a q e carry * (q : ℝ)^(2*k) + s q e carry * (q : ℝ)^(2*k-1) := by
    have first_eq : (first q e : ℝ) = ratio*q + alpha q e := by dsimp [alpha]; ring
    have predecessor : (q : ℝ)^(2*k) = (q : ℝ)^(2*k-1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast
    rw [first_eq, identity, pow_succ (q : ℝ) (2*k), predecessor]
    dsimp [a]
    ring
  have topB' : n / b^(2*k-1) = b * first b e + second b e t := topB
  have topC' : n / c^(2*k-1) = c * first c E + second c E T := topC
  have insideB := prefix_window (by omega : 0 < b) topB'
  have insideC := prefix_window (by dsimp [c]; omega : 0 < c) topC'
  have lowerB : (((b * first b e + second b e t) * b^(2*k-1) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast insideB.1
  have upperB : (n : ℝ) < (((b * first b e + second b e t) * b^(2*k-1) : ℕ) : ℝ) + (b : ℝ)^(2*k-1) := by
    exact_mod_cast insideB.2
  have lowerC : (((c * first c E + second c E T) * c^(2*k-1) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast insideC.1
  have upperC : (n : ℝ) < (((c * first c E + second c E T) * c^(2*k-1) : ℕ) : ℝ) + (c : ℝ)^(2*k-1) := by
    exact_mod_cast insideC.2
  rw [prefix_eq b e t hyB] at lowerB upperB
  rw [prefix_eq c E T hyC] at lowerC upperC
  have c_cast : (c : ℝ) = (b : ℝ) + 1 := by simp [c]
  rw [c_cast] at lowerC upperC
  have largeReal : 6 * (k : ℝ) * ((k : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast large
  have zero : g = 0 := overlapping_affine_prefixes hk largeReal
    ratioBound aBound sBBound sCBound coefficient ⟨by linarith only [lowerB, upperC],
      by linarith only [lowerC, upperB]⟩
  have oddSlopeInteger : (j : ℤ) % 2 = 1 → db = 0 := by
    intro odd
    exact oddSlope (by exact_mod_cast odd)
  have choice := only_two_prefix_indices (by exact_mod_cast positiveIndex)
    leadingBound slopeBound oddSlopeInteger zero
  rcases choice with one | two
  · left; exact_mod_cast one
  · right; exact_mod_cast two

end FourBasePalindromes

/-!
The common leading-digit index in the large-base case is either 1 or 2.
Each hypothesis keeps only one of those indices. The bound uses the first
two prefix intervals and applies uniformly for every odd digit length.

Credit: @sunidhiashtekar
-/

namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1

open OMA.S_mo_268590

def H1 : Prop := ∀ k b e E t T z : ℕ, 4 ≤ k → 2 ≤ b →
  let B := b+1
  let C := B+1
  let x (q e : ℕ) := (q*1+k)/(2*k)-e
  let y (q e t : ℕ) := (k*x q e+t)%q
  let low (q e t : ℕ) := x q e+q*y q e t
  let top (q e t : ℕ) := q*x q e+y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val+B^2*C^2*z
  6*k*(k+1)<B → e≤2 → E≤2 → t≤2*k → T≤2*k →
  (b+3)^(2*k)≤N → N<b^(2*k+1) →
  N/B^(2*k-1)=top B e t → N/C^(2*k-1)=top C E T →
  ¬ (∀ i<4, NontrivPalindrome (b+i) N)

def H2 : Prop := ∀ k b e E t T z : ℕ, 4 ≤ k → 2 ≤ b →
  let B := b+1
  let C := B+1
  let x (q e : ℕ) := (q*2+k)/(2*k)-e
  let y (q e t : ℕ) := (k*x q e+t)%q
  let low (q e t : ℕ) := x q e+q*y q e t
  let top (q e t : ℕ) := q*x q e+y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val+B^2*C^2*z
  6*k*(k+1)<B → e≤2 → E≤2 → t≤2*k → T≤2*k →
  (b+3)^(2*k)≤N → N<b^(2*k+1) →
  N/B^(2*k-1)=top B e t → N/C^(2*k-1)=top C E T →
  ¬ (∀ i<4, NontrivPalindrome (b+i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1.H2 := by
  intro one two k hk b j e E t T z hb
  dsimp only
  intro large positiveIndex indexB _indexC he hE ht hT lower upper topB topC
  have indices := FourBasePalindromes.sharedPrefixIndex_one_or_two (by omega : 2 ≤ k)
    large.le positiveIndex indexB he hE ht hT topB topC
  rcases indices with rfl | rfl
  · exact one k b e E t T z hk hb large he hE ht hT lower upper topB topC
  · exact two k b e E t T z hk hb large he hE ht hT lower upper topB topC

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1
