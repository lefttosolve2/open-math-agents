import OMAStatements.S_mo_402126
import Mathlib

/-!
For the projection lower bound and the cyclic idea see loopy walt at
https://puzzling.stackexchange.com/a/111346 . For sufficiency we choose
a finite sequence q given by the cube of a tent function on the integers.
A duration is the sum of two samples six places apart. The intermediate
positions satisfy an exact three-step recurrence so each passenger is
met again after three free legs. On each side of the peak polynomial
bounds suffice. A sufficiently high peak absorbs the six crossing steps.
Scaling leaves room for the initial pursuit and the first few offsets.
-/

open OMA.S_mo_402126

namespace Guardian

/-- Signed displacement in the direction of a star's own wind. -/
private def projection (i : Fin 4) (v : ℂ) : ℝ :=
  (v * star (wind i)).re

private lemma projection_add (i : Fin 4) (u v : ℂ) :
    projection i (u + v) = projection i u + projection i v := by
  simp [projection, add_mul]

private lemma projection_drift (i : Fin 4) (t : ℝ) :
    projection i ((t : ℂ) * wind i) = t := by
  fin_cases i <;> norm_num [projection, wind, Complex.star_def, pow_succ,
    Complex.mul_re, Complex.mul_im]

private lemma projection_bound (i : Fin 4) (v : ℂ) :
    -‖v‖ ≤ projection i v := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (v * star (wind i)))).1
  simpa [projection, norm_mul, wind] using h

private lemma projection_cancel (z : ℂ) : ∑ i, projection i z = 0 := by
  rw [Fin.sum_univ_four]
  norm_num [projection, wind, Complex.star_def, pow_succ, Complex.mul_re, Complex.mul_im]

/-- The three drifting stars offset the largest possible loss of the carried star. -/
private lemma projection_invariant {g : ℝ} (hg : g ≤ 3) {p : ℂ} {x : Fin 4 → ℂ}
    (h : Reach g p x) : 4 ≤ ∑ i, projection i (x i) := by
  induction h with
  | start =>
    have hw (i : Fin 4) : projection i (wind i) = 1 := by
      simpa using projection_drift i 1
    simp [hw]
  | @empty p x h t ht z hz ih =>
    refine ih.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [projection_add, projection_drift]
    exact le_add_of_nonneg_right ht
  | @carry p x h k hp t ht z hz ih =>
    calc
      4 ≤ ∑ i : Fin 4, (projection i (x i) + t - if i = k then (g+1)*t else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp
        nlinarith [mul_le_mul_of_nonneg_right hg ht]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = k
        · subst i
          simp only [ite_true, hp]
          have hsum := projection_add k (z-p) p
          rw [sub_add_cancel] at hsum
          linarith [projection_bound k (z-p)]
        · simp only [if_neg hi, projection_add, projection_drift, sub_zero, le_refl]

theorem lower (g : ℝ) {p : ℂ} {x : Fin 4 → ℂ} (h : Reach g p x)
    (same : ∀ i j, x i = x j) : 3 < g := by
  by_contra! hg
  have hsum := projection_invariant hg h
  have heq : x = fun _ => x 0 := funext fun i => same i 0
  rw [heq, projection_cancel] at hsum
  norm_num at hsum

/-- No finiteness of the schedule is needed if total times and displacements are given. -/
theorem accounting (g T : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (t : Fin 4 → ℝ)
    (ht : ∑ i, t i ≤ T) (v : Fin 4 → ℂ) (hv : ∀ i, ‖v i‖ ≤ g * t i)
    (z : ℂ) (hz : ∀ i, z = ((1 + T - t i : ℝ) : ℂ) * wind i + v i) : 3 < g := by
  by_contra! hle
  have hsum : ∑ i, (1 + T - (1 + g) * t i) ≤ ∑ i, projection i z := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hz i, projection_add, projection_drift]
    linarith [projection_bound i (v i), hv i]
  rw [projection_cancel, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp at hsum
  have htime := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 + g by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hle hT]

end Guardian

namespace Guardian

/-- Travel first along the positive real axis, then directly to the endpoint.
Varying the turning time continuously achieves the prescribed total length. -/
theorem bend (g t : ℝ) (p z : ℂ) (hg : 0 < g) (ht : 0 ≤ t) (hz : ‖z-p‖ ≤ g*t) :
    ∃ (u : ℝ) (w : ℂ), 0 ≤ u ∧ u ≤ t ∧ ‖w-p‖ = g*u ∧ ‖z-w‖ = g*(t-u) := by
  let W : ℝ → ℂ := fun u => p + ((g * u : ℝ) : ℂ)
  let F : ℝ → ℝ := fun u => g * u + ‖z - W u‖
  have hc : Continuous F := by unfold F W; fun_prop
  have h0 : F 0 ≤ g * t := by simpa [F, W] using hz
  have h1 : g * t ≤ F t := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show g * t ∈ Set.Icc (F 0) (F t) from ⟨h0, h1⟩)
  refine ⟨u, W u, hu.1, hu.2, ?_, ?_⟩
  · simp [W, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg.le, abs_of_nonneg hu.1]
  · unfold F at he
    rw [mul_sub]
    linarith

end Guardian

namespace Guardian

theorem rising (y : ℝ) (hy : 3 ≤ y) :
    (-6*y^3-30*y)^2 + (36*y^2+72)^2 ≤ (3*(2*y^3+54*y))^2 := by
  have hy2 : 9 ≤ y^2 := by nlinarith
  linarith only [hy2, sq_nonneg (y^2)]

theorem peak (g M N R I S : ℝ) (hm : 5 ≤ M) (hn : N = M+5)
    (hg : 3 < g) (hgap : 315 < 2*(g-3)*M)
    (hr : |R| ≤ 6*N^3) (hi : |I| ≤ 3*(N^3-M^3)) (hs : 2*M^3 ≤ S) :
    R^2 + I^2 ≤ (g*S)^2 := by
  have hm2 : 5*M ≤ M^2 := by nlinarith
  have hdiff : N^3-M^3 ≤ 35*M^2 := by
    rw [hn]
    linarith only [hm, hm2]
  have hsum : |R| + |I| ≤ g*S := by
    linarith only [hr, hi, hdiff, mul_le_mul_of_nonneg_left hs (show 0 ≤ g by linarith),
      mul_le_mul_of_nonneg_right hgap.le (sq_nonneg M)]
  have hh := pow_le_pow_left₀ (show 0 ≤ |R|+|I| by positivity) hsum 2
  nlinarith only [hh, sq_abs R, sq_abs I, mul_nonneg (abs_nonneg R) (abs_nonneg I)]


def dur (q : ℤ → ℝ) (j : ℕ) : ℝ := q j + q ((j : ℤ)-6)

def loc (q : ℤ → ℝ) (j : ℕ) : ℂ :=
  ⟨q ((j:ℤ)-1) + q ((j:ℤ)-2) + q ((j:ℤ)-3),
   q ((j:ℤ)-4) + q ((j:ℤ)-5) + q ((j:ℤ)-6)⟩

-- A cubed tent of length 2N-1. The schedule adds a copy shifted six steps.
def coeff (N : ℕ) (i : ℤ) : ℝ :=
  ((max 0 (min (i+1) (2*(N:ℤ)-1-i)) : ℤ) : ℝ)^3

-- Squared speed inequality in the frame rotated to the current wind direction.
def fits (g a b c d e f h : ℝ) : Prop :=
  1 ≤ a+h ∧ (-(b+c+2*d+e+f))^2 + (a+b+c-e-f-h)^2 ≤ (g*(a+h))^2

def stepFits (g : ℝ) (q : ℤ → ℝ) (j : ℤ) : Prop :=
  fits g (q j) (q (j-1)) (q (j-2)) (q (j-3)) (q (j-4)) (q (j-5)) (q (j-6))

lemma fits_reverse {g a b c d e f h : ℝ} (w : fits g a b c d e f h) :
    fits g h f e d c b a := by
  refine ⟨by linarith [w.1], ?_⟩
  convert w.2 using 1 <;> ring

lemma fits_mono {g a b c d e f h : ℝ} (hg : 3 < g) (w : fits 3 a b c d e f h) :
    fits g a b c d e f h := by
  refine ⟨w.1,w.2.trans (pow_le_pow_left₀ ?_ ?_ 2)⟩
  · linarith [w.1]
  · exact mul_le_mul_of_nonneg_right hg.le (by linarith [w.1])

lemma reflectCoeff (N : ℕ) (i : ℤ) : coeff N i = coeff N (2*N-2-i) := by
  unfold coeff
  have h : max 0 (min (i+1) (2*(N:ℤ)-1-i)) =
      max 0 (min (2*(N:ℤ)-2-i+1) (2*(N:ℤ)-1-(2*(N:ℤ)-2-i))) := by omega
  rw [h]

lemma reflectStep (N : ℕ) (g : ℝ) (j : ℤ)
    (h : stepFits g (coeff N) (2*N+4-j)) : stepFits g (coeff N) j := by
  unfold stepFits at *
  apply fits_reverse
  convert h using 1 <;>
    first | rfl | (rw [reflectCoeff N]; congr 1; ring)

lemma leftCoeff (N : ℕ) (i : ℤ) (hi : i < N) :
    coeff N i = ((max 0 (i+1) : ℤ) : ℝ)^3 := by
  unfold coeff
  rw [min_eq_left (by omega)]

lemma cubicCoeff (N : ℕ) (i : ℤ) (hi : i < N) (hn : -1 ≤ i) :
    coeff N i = ((i:ℝ)+1)^3 := by
  rw [leftCoeff N i hi, max_eq_right (by omega)]
  push_cast
  rfl

lemma smallStep (N : ℕ) (hN : 10 ≤ N) (j : ℤ)
    (hj : 0 ≤ j) (hj' : j < 5) : stepFits 3 (coeff N) j := by
  unfold stepFits fits
  simp only [leftCoeff N j (by omega), leftCoeff N (j-1) (by omega),
    leftCoeff N (j-2) (by omega), leftCoeff N (j-3) (by omega),
    leftCoeff N (j-4) (by omega), leftCoeff N (j-5) (by omega),
    leftCoeff N (j-6) (by omega)]
  interval_cases j <;> norm_num [max_def]

-- On the increasing side the squared margin factors into a positive quartic.
lemma growingStep (N : ℕ) (j : ℤ) (hj : 5 ≤ j) (hj' : j < N) :
    stepFits 3 (coeff N) j := by
  unfold stepFits fits
  rw [cubicCoeff N j hj' (by omega),
    cubicCoeff N (j-1) (by omega) (by omega),
    cubicCoeff N (j-2) (by omega) (by omega),
    cubicCoeff N (j-3) (by omega) (by omega),
    cubicCoeff N (j-4) (by omega) (by omega),
    cubicCoeff N (j-5) (by omega) (by omega),
    cubicCoeff N (j-6) (by omega) (by omega)]
  push_cast
  have hjr : (5:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ (j:ℝ)+1 by linarith) 3
    have h₂ : 0 ≤ ((j:ℝ)-6+1)^3 := by exact pow_nonneg (by linarith) 3
    linarith
  · convert rising ((j:ℝ)-2) (by linarith) using 1 <;> ring

lemma peakCoeff (N : ℕ) (hN : 10 ≤ N) (i : ℤ)
    (h₁ : (N:ℤ)-6 ≤ i) (h₂ : i ≤ (N:ℤ)+4) :
    ((N:ℝ)-5)^3 ≤ coeff N i ∧ coeff N i ≤ (N:ℝ)^3 := by
  have h₃ : (N:ℤ)-5 ≤ max 0 (min (i+1) (2*(N:ℤ)-1-i)) := by omega
  have h₄ : max 0 (min (i+1) (2*(N:ℤ)-1-i)) ≤ (N:ℤ) := by omega
  have h₅ : (10:ℝ) ≤ N := by exact_mod_cast hN
  unfold coeff
  exact ⟨pow_le_pow_left₀ (by linarith) (by exact_mod_cast h₃) 3,
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₄) 3⟩

-- At the five central indices all seven coefficients are between (N-5)^3 and N^3.
lemma peakStep (g : ℝ) (hg : 3 < g) (N : ℕ) (hN : 10 ≤ N)
    (hgap : 315 < 2*(g-3)*((N:ℝ)-5)) (j : ℤ) (hj : N ≤ j) (hj' : j ≤ (N:ℤ)+4) :
    stepFits g (coeff N) j := by
  obtain ⟨a₁,a₂⟩ := peakCoeff N hN j (by omega) (by omega)
  obtain ⟨b₁,b₂⟩ := peakCoeff N hN (j-1) (by omega) (by omega)
  obtain ⟨c₁,c₂⟩ := peakCoeff N hN (j-2) (by omega) (by omega)
  obtain ⟨d₁,d₂⟩ := peakCoeff N hN (j-3) (by omega) (by omega)
  obtain ⟨e₁,e₂⟩ := peakCoeff N hN (j-4) (by omega) (by omega)
  obtain ⟨f₁,f₂⟩ := peakCoeff N hN (j-5) (by omega) (by omega)
  obtain ⟨w₁,w₂⟩ := peakCoeff N hN (j-6) (by omega) (by omega)
  have h₅ : (10:ℝ) ≤ N := by exact_mod_cast hN
  have h₆ : (1:ℝ)^3 ≤ ((N:ℝ)-5)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  unfold stepFits fits
  constructor
  · linarith only [h₆, a₁, w₁]
  · apply peak g ((N:ℝ)-5) N _ _ _ (by linarith) (by ring) hg hgap
    · rw [abs_le]
      constructor
      · linarith only [b₂,c₂,d₂,e₂,f₂]
      · linarith only [h₆,b₁,c₁,d₁,e₁,f₁,show (0:ℝ) ≤ (N:ℝ)^3 by positivity]
    · rw [abs_le]
      constructor
      · linarith only [a₁,b₁,c₁,e₂,f₂,w₂]
      · linarith only [a₂,b₂,c₂,e₁,f₁,w₁]
    · linarith only [a₁,w₁]

lemma allSteps (g : ℝ) (hg : 3 < g) (N : ℕ) (hN : 10 ≤ N)
    (hgap : 315 < 2*(g-3)*((N:ℝ)-5)) (j : ℕ) (hj : j < 2*N+5) :
    stepFits g (coeff N) j := by
  have first : ∀ i : ℤ, 0 ≤ i → i < N → stepFits g (coeff N) i := by
    intro i hi hi'
    apply fits_mono hg
    by_cases h : i < 5
    · exact smallStep N hN i hi h
    · exact growingStep N i (by omega) hi'
  by_cases h : j < N
  · exact first j (by omega) (by omega)
  by_cases h' : j ≤ N+4
  · exact peakStep g hg N hN hgap j (by omega) (by omega)
  · apply reflectStep
    exact first _ (by omega) (by omega)

lemma speed (g : ℝ) (hg : 3 < g) (q : ℤ → ℝ) (j : ℕ) (h : stepFits g q j) :
    1 ≤ dur q j ∧ ‖Complex.I * loc q (j+1) - loc q j‖ ≤ g * dur q j := by
  have hd : 1 ≤ dur q j := h.1
  refine ⟨hd, ?_⟩
  have hsq : ‖Complex.I * loc q (j+1) - loc q j‖ ^ 2 ≤ (g * dur q j)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [loc, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Int.natCast_add,
      Int.natCast_one, add_sub_cancel_right]
    rw [show (j:ℤ)+1-2 = (j:ℤ)-1 by ring,
        show (j:ℤ)+1-3 = (j:ℤ)-2 by ring,
        show (j:ℤ)+1-4 = (j:ℤ)-3 by ring,
        show (j:ℤ)+1-5 = (j:ℤ)-4 by ring,
        show (j:ℤ)+1-6 = (j:ℤ)-5 by ring]
    unfold dur
    convert h.2 using 1
    ring
  have hnn : 0 ≤ g * dur q j := mul_nonneg (by linarith) (by linarith)
  nlinarith [norm_nonneg (Complex.I * loc q (j+1) - loc q j)]

theorem tent (g : ℝ) (hg : 3 < g) :
    ∃ (m : ℕ) (q : ℤ → ℝ), 4 ≤ m ∧ (∀ i : ℤ, i < 0 → q i = 0) ∧
    (∀ i : ℤ, (m:ℤ)-6 ≤ i → q i = 0) ∧ ∀ j : ℕ, j < m →
      1 ≤ dur q j ∧ ‖Complex.I * loc q (j+1) - loc q j‖ ≤ g * dur q j := by
  obtain ⟨N,hN⟩ := exists_nat_gt (315/(2*(g-3)) + 10)
  have hpos : 0 < 2*(g-3) := by linarith
  have hN' : 10 ≤ N := by
    have : (10:ℝ) ≤ N := by linarith [show 0 < 315/(2*(g-3)) by positivity]
    exact_mod_cast this
  have hgap : 315 < 2*(g-3)*((N:ℝ)-5) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).mp (by linarith)
  refine ⟨2*N+5, coeff N, by omega, ?_, ?_, ?_⟩
  · intro i hi
    unfold coeff
    rw [max_eq_left (by omega)]
    norm_num
  · intro i hi
    unfold coeff
    rw [max_eq_left (by omega)]
    norm_num
  · intro j hj
    exact speed g hg _ j (allSteps g hg N hN' hgap j hj)

end Guardian
namespace Guardian
open scoped Fin.CommRing

def pos (q : ℤ → ℝ) (j : ℕ) : ℂ := Complex.I ^ j * loc q j

theorem recur (q : ℤ → ℝ) (j : ℕ) :
    pos q (j+3) = pos q j + ((dur q j + dur q (j+1) + dur q (j+2) : ℝ) : ℂ) *
      wind ((j : Fin 4) + 3) := by
  have hw : wind ((j : Fin 4) + 3) = Complex.I ^ (j + 3) := by
    rw [show (j : Fin 4) + 3 = ((j + 3 : ℕ) : Fin 4) by simp]
    exact (Complex.I_pow_eq_pow_mod _).symm
  have hl : loc q (j+3) = Complex.I * loc q j +
      ((dur q j + dur q (j+1) + dur q (j+2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [loc, dur] <;> ring_nf
  have hi : Complex.I ^ (j + 3) * Complex.I = Complex.I ^ j := by
    rw [← pow_succ, show j + 3 + 1 = j + 4 by omega, pow_add, Complex.I_pow_four, mul_one]
  rw [pos, pos, hw, hl, mul_add, ← mul_assoc, hi, mul_comm (Complex.I ^ (j + 3))]

theorem jump (q : ℤ → ℝ) (j : ℕ) :
    ‖pos q (j+1) - pos q j‖ = ‖Complex.I * loc q (j+1) - loc q j‖ := by
  rw [pos, pos, pow_succ, mul_assoc, ← mul_sub, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]

theorem zero_pos (q : ℤ → ℝ) (h : ∀ i : ℤ, i < 0 → q i = 0) :
    pos q 0 = 0 ∧ pos q 1 = (dur q 0 : ℂ) * wind 1 ∧
      pos q 2 = ((dur q 0 + dur q 1 : ℝ) : ℂ) * wind 2 := by
  have h0 : loc q 0 = 0 := by
    apply Complex.ext <;> norm_num [loc, h]
  have h1 : loc q 1 = (dur q 0 : ℂ) := by
    apply Complex.ext <;> norm_num [loc, dur, h]
  have h2 : loc q 2 = ((dur q 0 + dur q 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [loc, dur, h, add_comm]
  refine ⟨by rw [pos, h0, mul_zero], ?_, ?_⟩
  · rw [pos, h1, mul_comm]
    rfl
  · rw [pos, h2, mul_comm]
    rfl

end Guardian

namespace Guardian
open scoped Fin.CommRing
def air (j : ℕ) := wind (j : Fin 4)

lemma air_unit (j : ℕ) : ‖air j‖ = 1 := by simp [air,wind,norm_pow]

def offset (j : ℕ) : ℂ := if j < 4 then 2 * air j else 0
lemma offset_le (j : ℕ) : ‖offset j‖ ≤ 2 := by
  unfold offset
  split <;> simp [air_unit]

def meetAt (p : ℕ → ℂ) (j : ℕ) : ℂ := p j + offset j

def Ready (g : ℝ) (p : ℕ → ℂ) (s : ℕ → ℝ) (j : ℕ) : Prop :=
  ∃ x : Fin 4 → ℂ, Reach g (meetAt p j) x ∧
    x j = meetAt p j ∧
    x (j+1 : ℕ) + s j * air (j+1) = meetAt p (j+1) ∧
    x (j+2 : ℕ) + ((s j + s (j+1) : ℝ) : ℂ) * air (j+2) = meetAt p (j+2) ∧
    x (j+3 : ℕ) + ((s j + s (j+1) + s (j+2) : ℝ) : ℂ) * air (j+3) = meetAt p (j+3)

theorem startRide (g : ℝ) (hg : 3 < g) (p : ℕ → ℂ) (s : ℕ → ℝ)
    (h0 : p 0 = 0) (h1 : p 1 = (s 0 : ℂ) * wind 1)
    (h2 : p 2 = ((s 0 + s 1 : ℝ) : ℂ) * wind 2)
    (h3 : p 3 = ((s 0 + s 1 + s 2 : ℝ) : ℂ) * wind 3) : Ready g p s 0 := by
  have hh : ‖meetAt p 0 - 0‖ ≤ g*1 := by
    rw [meetAt, h0, zero_add, sub_zero]
    linarith [offset_le 0]
  refine ⟨_, Reach.empty .start 1 (by norm_num) _ hh, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [meetAt,offset,air,h0,h1,h2,h3]; ring

theorem nextRide (g : ℝ) (hg : 3 < g) (p : ℕ → ℂ) (s : ℕ → ℝ)
    (j : ℕ) (h : Ready g p s j) (ht : 1 ≤ s j)
    (hlen : ‖p (j+1) - p j‖ + 3 ≤ g * (s j - 1))
    (hrec : p (j+4) = p (j+1) + ((s (j+1)+s (j+2)+s (j+3) : ℝ) : ℂ) * air j) :
    Ready g p s (j+1) := by
  obtain ⟨x, hx, h0,h1,h2,h3⟩ := h
  let z := p (j+1) - air j
  have carryBound : ‖z - meetAt p j‖ ≤ g * (s j - 1) := by
    rw [show z - meetAt p j = (p (j+1) - p j) - (air j + offset j) by unfold z meetAt; ring]
    refine (norm_sub_le ..).trans ?_
    linarith [norm_add_le (air j) (offset j), air_unit j, offset_le j]
  have gapBound : ‖meetAt p (j+1) - z‖ ≤ g*1 := by
    rw [show meetAt p (j+1) - z = offset (j+1) + air j by unfold z meetAt; ring]
    exact (norm_add_le ..).trans (by linarith [offset_le (j+1), air_unit j])
  have next := (hx.carry j h0 (s j-1) (by linarith) z carryBound).empty 1
    (by norm_num) (meetAt p (j+1)) gapBound
  have one : ((j+1:ℕ) : Fin 4) ≠ j := by push_cast; simp
  have two : ((j+2:ℕ) : Fin 4) ≠ j := by push_cast; simp
  have three : ((j+3:ℕ) : Fin 4) ≠ j := by push_cast; simp
  have four : ((j+4:ℕ) : Fin 4) = j := by push_cast; simp
  refine ⟨_, next, ?_, ?_, ?_, ?_⟩
  · rw [if_neg one, ←h1]
    unfold air
    push_cast
    ring
  · change (if ((j+2:ℕ):Fin 4) = j then _ else _) + _ + _ = meetAt p (j+2)
    rw [if_neg two, ←h2]
    unfold air
    push_cast
    ring
  · change (if ((j+3:ℕ):Fin 4) = j then _ else _) + _ + _ = meetAt p (j+3)
    rw [if_neg three, ←h3]
    unfold air
    push_cast
    ring
  · change (if ((j+4:ℕ):Fin 4) = j then _ else _) + _ + _ = meetAt p (j+4)
    rw [if_pos four, meetAt,hrec,offset,if_neg (by omega : ¬ j+4 < 4)]
    unfold z air
    simp only [four]
    push_cast
    ring

end Guardian

namespace Guardian
open scoped Fin.CommRing

theorem finalRide {g : ℝ} {p : ℕ → ℂ} {s : ℕ → ℝ} {m : ℕ}
    (hm : 4 ≤ m) (hp : ∀ j, m ≤ j → p j = 0) (hs : ∀ j, m ≤ j → s j = 0)
    (h : Ready g p s m) : Reach g 0 (fun _ => 0) := by
  obtain ⟨x,hr,h0,h1,h2,h3⟩ := h
  have e : ∀ j, m ≤ j → meetAt p j = 0 := by
    intro j hj
    rw [meetAt, hp j hj, offset, if_neg (by omega),zero_add]
  rw [e _ le_rfl] at hr h0
  have e1 := hs m le_rfl
  have e2 := hs (m+1) (by omega)
  have e3 := hs (m+2) (by omega)
  rw [e _ (by omega)] at h1 h2 h3
  simp only [e1,e2,e3,add_zero,Complex.ofReal_zero,zero_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3
  have hx : x = fun _ => 0 := by
    funext i
    obtain ⟨a,rfl⟩ : ∃ a : Fin 4, i = (m : Fin 4) + a := ⟨i-m,by abel⟩
    fin_cases a
    · change x ((m : Fin 4) + 0) = 0; rw [add_zero]; exact h0
    · exact h1
    · exact h2
    · exact h3
  rwa [hx] at hr

theorem achieve (g : ℝ) (hg : 3 < g) : Reach g 0 (fun _ => 0) := by
  let u := (g+3)/2
  have hu : 3 < u := by unfold u; linarith
  have hug : 0 < g-u := by unfold u; linarith
  let a := (g+3)/(g-u)
  have ha : 1 ≤ a := by
    unfold a; rw [le_div_iff₀ hug]
    linarith
  have he : a * (g-u) = g+3 := div_mul_cancel₀ _ hug.ne'
  obtain ⟨m,q,hm,hl,hr,hb⟩ := tent u hu
  let p := fun j => (a : ℂ) * pos q j
  let s := fun j => a * dur q j
  have st : Ready g p s 0 := by
    obtain ⟨e0,e1,e2⟩ := zero_pos q hl
    apply startRide g hg
    · simp [p,e0]
    · unfold p s; rw [e1]; push_cast; ring
    · unfold p s; rw [e2]; push_cast; ring
    · unfold p s; rw [show pos q 3 = _ from recur q 0,e0]; push_cast; ring
  have loop : ∀ j, j ≤ m → Ready g p s j := by
    intro j
    induction j with
    | zero => exact fun _ => st
    | succ j ih =>
      intro hj
      obtain ⟨hd,hw⟩ := hb j hj
      apply nextRide _ hg _ _ _ (ih (by omega))
      · exact one_le_mul_of_one_le_of_one_le ha hd
      · unfold p s
        rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a),jump]
        linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ a by linarith),
          mul_le_mul_of_nonneg_left hd (show 0 ≤ g+3 by linarith),
          congrArg (fun t => t * dur q j) he]
      · have e := recur q (j+1)
        have idx : ((j+1 : ℕ) : Fin 4) + 3 = (j:Fin 4) := by
          push_cast
          rw [add_assoc, show (1:Fin 4)+3 = 0 by decide,add_zero]
        rw [idx] at e
        unfold p s air
        rw [show pos q (j+4) = _ from e]
        push_cast
        ring
  refine finalRide hm ?_ ?_ (loop m le_rfl)
  · intro j hj
    have z : loc q j = 0 := by
      unfold loc
      rw [hr _ (by omega), hr _ (by omega), hr _ (by omega), hr _ (by omega),
          hr _ (by omega), hr _ (by omega)]
      apply Complex.ext <;> simp
    simp [p,pos,z]
  · intro j hj
    simp [s,dur,hr _ (by omega : (m : ℤ)-6 ≤ j),hr _ (by omega : (m : ℤ)-6 ≤ (j:ℤ)-6)]

end Guardian

theorem OMA.solution : type_of% @OMA.S_mo_402126.main := by
  refine ⟨?_, Guardian.bend, Guardian.accounting⟩
  intro g
  constructor
  · rintro ⟨p, z, h⟩
    exact Guardian.lower g h (fun _ _ => rfl)
  · intro hg
    exact ⟨0, 0, Guardian.achieve g hg⟩
