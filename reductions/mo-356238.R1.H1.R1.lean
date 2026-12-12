import OMAReductions.R_mo_356238_R1

/-!
# A one-sided finite Fourier test for the circle problem

The periodic quadratic B₂({t}) = {t}² − {t} + 1/6 is the minimum over
integer translates B₂(t−n). Thus changing t to t+h increases its value
by at most 2h({t}−1/2)+h². This holds even at an integer t.
Keeping only the first ⌈R⌉ frequencies costs O(1/R) per lattice row.

At h = ±1/√R, a lower bound of order −R^ε for the finite cosine
increments therefore gives an absolute bound of order R^(1/2+ε)
for the centered fractional-part sum. No majorant for a boundary
layer or estimate for an infinite Fourier tail is left to prove.
-/

namespace OMA.R_mo_356238_R1_H1_R1

open Real Finset

/-- Only the negative deviations at two shifts need to be controlled. -/
def H1 : Prop :=
  ∀ α β : ℝ, 0 < α → 0 ≤ β → β < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ h : ℝ, h^2 = 1/R →
      -(C*R^ε) ≤ ∑ j ∈ Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ),
        let t := α * √(R^2 - (j:ℝ)^2) + β*j
        ∑ n ∈ range (⌈R⌉₊+1),
          (cos (2*π*n*(t+h)) - cos (2*π*n*t)) / (n:ℝ)^2

/-- Uniform one-sided Fourier approximation, including all jump points. -/
def H2 : Prop :=
  ∀ t h : ℝ, ∀ N : ℕ, 0 < N →
    (∑ n ∈ range (N+1), (cos (2*π*n*(t+h)) - cos (2*π*n*t)) / (n:ℝ)^2) ≤
      π^2 * (2*h*(Int.fract t - 1/2) + h^2) + 2/N

section Estimate

private theorem rows_le (R : ℝ) (hr : 1 ≤ R) :
    ((Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)).card:ℝ) ≤ 3*R := by
  rw [← Int.cast_natCast,Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  linarith [Nat.floor_le (zero_le_one.trans hr)]

private theorem recover (R ε C S : ℝ) (hr : 0 < R)
    (h : ∀ t : ℝ, t^2 = 1/R → -(C * R^ε) ≤ 2*π^2*t*S) :
    |S| ≤ C/(2*π^2) * R^(1/2+ε) := by
  have hp : 0 < √R := sqrt_pos.mpr hr
  have he : (1/√R)^2 = 1/R := by rw [div_pow,one_pow,sq_sqrt hr.le]
  have hu := mul_le_mul_of_nonneg_left (h (-(1/√R)) (by rw [neg_sq,he])) hp.le
  have hl := mul_le_mul_of_nonneg_left (h (1/√R) he) hp.le
  rw [show √R*(2*π^2* (-(1/√R))*S) = -(2*π^2*S) by field_simp] at hu
  rw [show √R*(2*π^2* (1/√R)*S) = 2*π^2*S by field_simp] at hl
  rw [Real.rpow_add hr,← Real.sqrt_eq_rpow,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*π^2)).mpr
  rcases le_total 0 S with hs|hs
  · rw [abs_of_nonneg hs]
    linarith only [hu]
  · rw [abs_of_nonpos hs]
    linarith only [hl]

end Estimate

theorem main : H1 → H2 → OMA.R_mo_356238_R1.H1 := by
  intro h1 h2 α β hα hβ hβ' ε hε
  obtain ⟨C,hC,h⟩ := h1 α β hα hβ hβ' ε hε
  let K := C+3*(π^2+2)
  refine ⟨K/(2*π^2),by unfold K;positivity,fun R hr => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hc := Nat.le_ceil R
  have hn : 0 < ⌈R⌉₊ := by exact_mod_cast hr0.trans_le hc
  let rows := Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)
  let u := fun j : ℤ => α * √(R^2 - (j:ℝ)^2) + β*j
  let v := fun j : ℤ => Int.fract (u j) - 1/2
  change |∑ j ∈ rows, v j| ≤ _
  apply recover _ _ _ _ hr0
  intro t ht
  have hi (j : ℤ) :
      (∑ n ∈ range (⌈R⌉₊+1), (cos (2*π*n*(u j+t)) - cos (2*π*n*u j))/(n:ℝ)^2) ≤
        2*π^2*t*v j + (π^2+2)/R := by
    refine (h2 (u j) t _ hn).trans ?_
    rw [ht]
    unfold v
    refine (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hr0 hc) _).trans_eq ?_
    ring
  have hsum := (h R hr t ht).trans (sum_le_sum (s := rows) (fun j _ => hi j))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hcost : (rows.card:ℝ)*((π^2+2)/R) ≤ 3*(π^2+2) := by
    refine (mul_le_mul_of_nonneg_right (rows_le R hr) (by positivity : 0 ≤ (π^2+2)/R)).trans_eq ?_
    field_simp
  have he := le_mul_of_one_le_right (by positivity : 0 ≤ 3*(π^2+2))
    (Real.one_le_rpow hr hε.le)
  unfold K
  linarith only [hsum,hcost,he]

end OMA.R_mo_356238_R1_H1_R1
