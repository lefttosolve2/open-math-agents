import OMAReductions.R_mo_468790_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# An obstruction in the dual lattice for the 5-smooth gap problem

Reduction mo-468790.R1.H1.R1 of step mo-468790.R1.H1. Credit: @vovakirdan.

A missed short interval for a linear form with nonnegative coefficients
forces a common denominator for two unusually accurate rational approximations.
We use a box centred strictly in the positive quadrant so that the third
integer also lands in the required range. The last estimate uses the tangent
bound for log at the reciprocal, without any asymptotic error terms.
-/

namespace OMA.R_mo_468790_R1_H1_R1

/-- At scale n, no single denominator of size O(n) approximates both
logarithms modulo one with error O(1/n), for all sufficiently large n.
This is the number-theoretic input, stronger than qualitative independence. -/
def H1 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ B * n → ∀ i j : ℤ,
      B < n * |q * (Real.log 2 / Real.log 5) - (i : ℝ)| ∨
      B < n * |q * (Real.log 3 / Real.log 5) - (j : ℝ)|

/-- Quantitative Kronecker transference in dimension three. The lattice
points are (a/R, b/R, M(ax+by-d)). Its dual vectors are
(R(i-qx), R(j-qy), q/M). A bound on the product of the covering radius
and the shortest dual length suffices, taking C larger than that bound.
The centre (u/R, v/R, t) is arbitrary. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x y u v t R M : ℝ, C ≤ R → 1 ≤ M →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ C * M → ∀ i j : ℤ,
      C < R * |q * x - (i : ℝ)| ∨ C < R * |q * y - (j : ℝ)|) →
    ∃ a b d : ℤ, |(a : ℝ) - u| ≤ R ∧ |(b : ℝ) - v| ≤ R ∧
      |M * (a * x + b * y - (d : ℝ)) - t| ≤ 1

lemma logGap {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hl : 0 < Real.log A - Real.log B) (hu : (D+1)*(Real.log A - Real.log B) ≤ 1) :
    B < A ∧ D*(A-B) ≤ B := by
  refine ⟨(Real.log_lt_log_iff hB hA).mp (sub_pos.mp hl), ?_⟩
  have he := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at he
  have h : 1 - (Real.log A - Real.log B) ≤ B / A := by linarith
  have hh := (le_div_iff₀ hA).mp h
  linarith only [mul_le_mul_of_nonneg_right hu hA.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ D + 1 by linarith)]

lemma box_nat {c : ℕ} {a : ℤ} {x : ℝ}
    (ha : |(a : ℝ) - c / 4| ≤ (c : ℝ) / 8) (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ a ∧ 0 ≤ (a : ℝ) * x ∧ (a : ℝ) * x ≤ (c : ℝ) / 2 := by
  have h0 : 0 ≤ (a : ℝ) := by
    linarith [(abs_le.mp ha).1, Nat.cast_nonneg (α := ℝ) c]
  refine ⟨by exact_mod_cast h0, mul_nonneg h0 hx.le, ?_⟩
  linarith [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hx' h0,
    Nat.cast_nonneg (α := ℝ) c]

lemma log_ratio_bounds (z : ℝ) (hz : 1 < z) (hz' : z ≤ 5) :
    0 < Real.log z / Real.log 5 ∧ Real.log z / Real.log 5 ≤ 1 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  exact ⟨div_pos (Real.log_pos hz) h5,
    (div_le_one h5).mpr (Real.log_le_log (by linarith) hz')⟩

lemma from_box (K c : ℕ) (a b d : ℤ)
    (ha : |(a : ℝ) - c / 4| ≤ (c : ℝ) / 8)
    (hb : |(b : ℝ) - c / 4| ≤ (c : ℝ) / 8)
    (h : |12 * ((K : ℝ) * (2 * c + 3) + 1) *
      (a * (Real.log 2 / Real.log 5) + b * (Real.log 3 / Real.log 5) - (d : ℝ)) - 2| ≤ 1) :
    ∃ a b d : ℕ, d ≤ c ∧ 5 ^ d < 2 ^ a * 3 ^ b ∧
      K * (2 * c + 3) * (2 ^ a * 3 ^ b - 5 ^ d) ≤ 5 ^ d := by
  let D := (K : ℝ) * (2 * c + 3)
  let L := a * (Real.log 2 / Real.log 5) + b * (Real.log 3 / Real.log 5) - (d : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  change |12 * (D + 1) * L - 2| ≤ 1 at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hL : 0 < L := pos_of_mul_pos_right (by linarith only [hl] : 0 < 12 * (D+1) * L)
    (by linarith)
  have hL' : L ≤ 1/4 := by nlinarith [mul_nonneg hD hL.le]
  obtain ⟨hx,hx'⟩ := log_ratio_bounds 2 (by norm_num) (by norm_num)
  obtain ⟨hy,hy'⟩ := log_ratio_bounds 3 (by norm_num) (by norm_num)
  obtain ⟨ha0,hal,hau⟩ := box_nat ha hx hx'
  obtain ⟨hb0,hbl,hbu⟩ := box_nat hb hy hy'
  have hd0 : 0 ≤ d := by
    have hh : (-1 : ℝ) < d := by unfold L at hL'; linarith only [hal,hbl,hL']
    have hh' : (-1 : ℤ) < d := by exact_mod_cast hh
    omega
  have hdc : d ≤ (c : ℤ) := by
    have hh : (d : ℝ) ≤ c := by unfold L at hL; linarith only [hau,hbu,hL]
    exact_mod_cast hh
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hEq : Real.log ((2 : ℝ)^a.toNat * 3^b.toNat) - Real.log ((5 : ℝ)^d.toNat) =
      L * Real.log 5 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    unfold L
    rw [← Int.cast_natCast a.toNat, Int.toNat_of_nonneg ha0,
      ← Int.cast_natCast b.toNat, Int.toNat_of_nonneg hb0,
      ← Int.cast_natCast d.toNat, Int.toNat_of_nonneg hd0]
    rw [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ h5.ne', mul_assoc, div_mul_cancel₀ _ h5.ne']
  have hbnd : (D + 1) * (L * Real.log 5) ≤ 1 := by
    have h5' : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith only [hu, mul_le_mul_of_nonneg_left h5' (show 0 ≤ (D+1)*L by positivity)]
  rw [← hEq] at hbnd
  obtain ⟨hgt,hle⟩ := logGap (by positivity) (by positivity) hD
    (by rw [hEq]; exact mul_pos hL h5) hbnd
  have hgt' : 5 ^ d.toNat < 2 ^ a.toNat * 3 ^ b.toNat := by exact_mod_cast hgt
  refine ⟨a.toNat,b.toNat,d.toNat,by omega,hgt',?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_sub hgt'.le]
  push_cast
  exact hle

theorem main : H1 → H2 → OMA.R_mo_468790_R1.H1 := by
  intro arith trans K
  obtain ⟨C,hC,cover⟩ := trans
  have hC0 : 0 < C := by linarith
  let B := C * (60 * ((K : ℝ) + 1))
  have hB : 0 < B := by unfold B; positivity
  have hBC : 8 * C ≤ B := by
    unfold B
    nlinarith [mul_nonneg hC0.le (Nat.cast_nonneg (α := ℝ) K)]
  obtain ⟨n₀,h₀⟩ := arith B hB
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * C)
  refine ⟨max m n₀, ?_⟩
  intro c hc
  have hR : C ≤ (c : ℝ) / 8 := by
    have hh : (m : ℝ) ≤ c := by exact_mod_cast (le_max_left m n₀).trans hc
    linarith
  have hc1 : 1 ≤ (c : ℝ) := by linarith
  let M := 12 * ((K : ℝ) * (2*c+3) + 1)
  have hM : 1 ≤ M := by
    unfold M
    linarith [show 0 ≤ (K : ℝ) * (2*c+3) by positivity]
  have hsize : C * M ≤ B * c := by
    unfold B M
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC0.le
    nlinarith [mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg (α := ℝ) K)]
  obtain ⟨a,b,d,ha,hb,hd⟩ := cover (Real.log 2 / Real.log 5) (Real.log 3 / Real.log 5)
    (c / 4) (c / 4) 2 (c / 8) M hR hM (by
      intro q hq hq' i j
      rcases h₀ c ((le_max_right m n₀).trans hc) q hq (hq'.trans hsize) i j with hi|hj
      · left; linarith only [hi,hBC]
      · right; linarith only [hj,hBC])
  exact from_box K c a b d ha hb hd

end OMA.R_mo_468790_R1_H1_R1
