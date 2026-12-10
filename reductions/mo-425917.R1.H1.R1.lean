import OMAReductions.R_mo_425917_R1
import Mathlib

/-!
The large-zero estimate of DLMF 13.9.9 yields square-summable reciprocal zeros and
absolutely summable real parts of their reciprocals. We use these estimates to
converge the raw conjugate-pair products, including their two parity subproducts.
The genus-one Kummer factorization (Byrnes–Jiu–Moll–Vignat, arXiv:1305.1892,
Theorem 2.6) then reduces the exponential prefactor to one reciprocal trace.
-/

namespace OMA.R_mo_425917_R1_H1_R1

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ComplexConjugate

/-- Ordered upper-half-plane zeros and two coarse bounds from their asymptotics. -/
def H1 : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a ≤ b → 1 < b → ∃ w : ℕ → ℂ,
    (∀ n, 0 < (w n).im) ∧ StrictMono (fun n => (w n).im) ∧
    (∀ z : ℂ, 0 < z.im →
      ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure a b) = 0 ↔ ∃ n, w n = z)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        c * ((n : ℝ) + 1) ≤ ‖w n‖ ∧ |(w n).re| ≤ C * Real.sqrt ((n : ℝ) + 1)

/-- The genus-one factorization with its exponential coefficient at the origin. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a ≤ b → 1 < b → ∀ w : ℕ → ℂ,
    (∀ n, 0 < (w n).im) → StrictMono (fun n => (w n).im) →
    (∀ z : ℂ, 0 < z.im →
      ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure a b) = 0 ↔ ∃ n, w n = z)) →
    ∀ z : ℂ, HasProd (fun n =>
      ((1 - z / w n) * Complex.exp (z / w n)) *
        ((1 - z / conj (w n)) * Complex.exp (z / conj (w n))))
      (Complex.exp (-((a / (a + b) : ℝ) : ℂ) * z) *
        ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure a b)

/-- The trace of the real parts of the reciprocals of the upper-half-plane zeros. -/
def H3 : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a ≤ b → 1 < b → ∀ w : ℕ → ℂ,
    (∀ n, 0 < (w n).im) → StrictMono (fun n => (w n).im) →
    (∀ z : ℂ, 0 < z.im →
      ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure a b) = 0 ↔ ∃ n, w n = z)) →
    (∑' n, 2 * ((w n)⁻¹).re) = 1 / 2 - a / (a + b)

lemma shiftedPSeries {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) := by
  convert (Real.summable_one_div_nat_add_rpow 1 p).2 hp using 1
  funext n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

lemma reciprocalBounds {w : ℕ → ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) + 1) ≤ ‖w n‖ ∧ |(w n).re| ≤ C * Real.sqrt ((n : ℝ) + 1)) :
    Summable (fun n => ‖(w n)⁻¹‖ ^ 2) ∧ Summable (fun n => |2 * ((w n)⁻¹).re|) := by
  have htwo := (shiftedPSeries (by norm_num : (1 : ℝ) < 2)).mul_left (1 / c ^ 2)
  have hthree := (shiftedPSeries (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (2 * C / c ^ 2)
  constructor
  · apply htwo.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    let r := (n : ℝ) + 1
    have hr : 0 < r := by dsimp [r]; positivity
    change ‖‖(w n)⁻¹‖ ^ 2‖ ≤ (1 / c ^ 2) * (1 / r ^ (2 : ℝ))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv, inv_pow, Real.rpow_two, one_div_mul_one_div, ← mul_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos (mul_pos hc hr) 2)
      (pow_le_pow_left₀ (mul_nonneg hc.le hr.le) hn.1 2)
  · apply hthree.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    let r := (n : ℝ) + 1
    have hr : 0 < r := by dsimp [r]; positivity
    change ‖|2 * ((w n)⁻¹).re|‖ ≤ (2 * C / c ^ 2) * (1 / r ^ (3 / 2 : ℝ))
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Complex.inv_re, Complex.normSq_eq_norm_sq, abs_div,
      abs_of_nonneg (sq_nonneg (‖w n‖))]
    calc
      2 * (|(w n).re| / ‖w n‖ ^ 2) ≤ 2 * (C * Real.sqrt r / (c * r) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div₀ (mul_nonneg hC (Real.sqrt_nonneg _)) hn.2 (pow_pos (mul_pos hc hr) 2)
          (pow_le_pow_left₀ (mul_nonneg hc.le hr.le) hn.1 2)
      _ = (2 * C / c ^ 2) * (Real.sqrt r / r ^ 2) := by
        rw [mul_pow]
        field_simp [hc.ne', hr.ne']
      _ = _ := by
        congr 1
        have hrp : r ^ (3 / 2 : ℝ) * Real.sqrt r = r ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
          norm_num [Real.rpow_two]
        have hs : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
        apply (div_eq_iff (pow_ne_zero 2 hr.ne')).2
        calc
          Real.sqrt r = r ^ (3 / 2 : ℝ) * Real.sqrt r / r ^ (3 / 2 : ℝ) := by field_simp
          _ = (1 / r ^ (3 / 2 : ℝ)) * r ^ 2 := by rw [hrp]; ring

lemma pairFactor_eq (z w : ℂ) :
    (1 - z / w) * (1 - z / conj w) =
      1 + (-z * (2 * (w⁻¹).re : ℝ) + z ^ 2 * (‖w⁻¹‖ ^ 2 : ℝ)) := by
  have hconj : (conj w)⁻¹ = conj (w⁻¹) := by simp
  have ha := Complex.add_conj (w⁻¹)
  have hm := Complex.mul_conj (w⁻¹)
  rw [Complex.normSq_eq_norm_sq] at hm
  rw [div_eq_mul_inv, div_eq_mul_inv, hconj]
  push_cast at ha hm ⊢
  linear_combination -z * ha + z ^ 2 * hm

lemma multipliable_pairs (z : ℂ) {w : ℕ → ℂ}
    (hr : Summable (fun n => |2 * ((w n)⁻¹).re|))
    (hs : Summable (fun n => ‖(w n)⁻¹‖ ^ 2)) :
    Multipliable (fun n => (1 - z / w n) * (1 - z / conj (w n))) := by
  let δ := fun n : ℕ => -z * (2 * ((w n)⁻¹).re : ℝ) + z ^ 2 * (‖(w n)⁻¹‖ ^ 2 : ℝ)
  have hδ : Summable (fun n => ‖δ n‖) := by
    refine ((hr.mul_left ‖z‖).add (hs.mul_left (‖z‖ ^ 2))).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    change ‖δ n‖ ≤ ‖z‖ * |2 * ((w n)⁻¹).re| + ‖z‖ ^ 2 * ‖(w n)⁻¹‖ ^ 2
    calc
      ‖δ n‖ ≤ ‖-z * (2 * ((w n)⁻¹).re : ℝ)‖ + ‖z ^ 2 * (‖(w n)⁻¹‖ ^ 2 : ℝ)‖ :=
        norm_add_le _ _
      _ = _ := by
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  exact (multipliable_one_add_of_summable hδ).congr (fun n => (pairFactor_eq z (w n)).symm)

lemma genusOnePair_eq (z w : ℂ) :
    ((1 - z / w) * Complex.exp (z / w)) * ((1 - z / conj w) * Complex.exp (z / conj w)) =
      ((1 - z / w) * (1 - z / conj w)) * Complex.exp (z * (2 * (w⁻¹).re : ℝ)) := by
  have hconj : (conj w)⁻¹ = conj (w⁻¹) := by simp
  have he : z / w + z / conj w = z * (2 * (w⁻¹).re : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hconj, ← mul_add, Complex.add_conj]
  rw [← he, Complex.exp_add]
  ring

lemma strip_genusOne {w : ℕ → ℂ} {z m : ℂ} {a S : ℝ}
    (hpair : Multipliable (fun n => (1 - z / w n) * (1 - z / conj (w n))))
    (htrace : HasSum (fun n => 2 * ((w n)⁻¹).re) S)
    (hprod : HasProd (fun n => ((1 - z / w n) * Complex.exp (z / w n)) *
      ((1 - z / conj (w n)) * Complex.exp (z / conj (w n)))) (Complex.exp (-(a : ℂ) * z) * m)) :
    m = Complex.exp (((a + S : ℝ) : ℂ) * z) * ∏' n, (1 - z / w n) * (1 - z / conj (w n)) := by
  have HC : HasSum (fun n => ((2 * ((w n)⁻¹).re : ℝ) : ℂ)) (S : ℂ) :=
    Complex.hasSum_ofReal.mpr htrace
  have HE : HasProd (fun n => Complex.exp (z * (2 * ((w n)⁻¹).re : ℝ)))
      (Complex.exp (z * (S : ℂ))) := (HC.mul_left z).cexp
  have HP := hpair.hasProd.mul HE
  have Heq := (HP.congr_fun (fun n => genusOnePair_eq z (w n))).unique hprod
  have Hinverse : Complex.exp ((a : ℂ) * z) * Complex.exp (-(a : ℂ) * z) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> ring
  calc
    m = Complex.exp ((a : ℂ) * z) * (Complex.exp (-(a : ℂ) * z) * m) := by
      rw [← mul_assoc, Hinverse, one_mul]
    _ = Complex.exp ((a : ℂ) * z) *
        ((∏' n, (1 - z / w n) * (1 - z / conj (w n))) * Complex.exp (z * (S : ℂ))) := by
      rw [Heq]
    _ = (Complex.exp ((a : ℂ) * z) * Complex.exp (z * (S : ℂ))) *
        ∏' n, (1 - z / w n) * (1 - z / conj (w n)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, Complex.ofReal_add]
      congr 2 <;> ring

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_425917_R1.H1 := by
  unfold OMA.R_mo_425917_R1.H1
  intro h1 h2 h3 a b ha hab hb
  obtain ⟨w, hpos, hmono, hzero, c, C, hc, hC, hest⟩ := h1 a b ha hab hb
  obtain ⟨hs, hr⟩ := reciprocalBounds hc hC hest
  have hp (z : ℂ) : Multipliable (fun n => (1 - z / w n) * (1 - z / conj (w n))) :=
    multipliable_pairs z hr hs
  have heven : Function.Injective (fun n : ℕ => 2 * n) := by
    intro i j hij
    dsimp only at hij
    omega
  have hodd : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro i j hij
    dsimp only at hij
    omega
  refine ⟨w, hpos, hmono, hzero, ?_, ?_, ?_⟩
  · intro z
    exact multipliable_pairs (w := fun n => w (2 * n)) z
      (hr.comp_injective heven) (hs.comp_injective heven)
  · intro z
    exact multipliable_pairs (w := fun n => w (2 * n + 1)) z
      (hr.comp_injective hodd) (hs.comp_injective hodd)
  · intro z
    have hrs : Summable (fun n => 2 * ((w n)⁻¹).re) := by
      apply summable_norm_iff.mp
      change Summable (fun n => |2 * ((w n)⁻¹).re|)
      exact hr
    have htrace := hrs.hasSum
    rw [h3 a b ha hab hb w hpos hmono hzero] at htrace
    have hnorm := strip_genusOne (hp z) htrace (h2 a b ha hab hb w hpos hmono hzero z)
    have hhalf : a / (a + b) + (1 / 2 - a / (a + b)) = (1 / 2 : ℝ) := by ring
    have hexp : (((1 / 2 : ℝ) : ℂ) * z) = z / 2 := by push_cast; ring
    rw [hhalf, hexp] at hnorm
    exact hnorm

end OMA.R_mo_425917_R1_H1_R1
