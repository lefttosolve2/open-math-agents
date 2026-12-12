import FormalConjectures.OEIS.«262824»

/-!
# A finite circle method for the mixed powers of A262824
Credit: @Zihanbubu
Split rational arcs of width b/(qM) from the remaining frequencies.
H1 asks for major arc mass on the scale of at least a fourth root.
H2 asks for one-sided cancellation relative to its absolute size.
Both estimates remain conjectural. No asymptotic or numerical input.
-/
namespace OMA.R_OeisA262824_conjecture_4_R2
open Finset

def H1 : Prop :=
  ∀ n : ℕ,
    let M := 4 * (n+1)
    let b := 2 * (n.sqrt.sqrt + 1)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
    let A := (range M).filter fun t =>
      ((Icc 1 b).filter (fun q => (q*t)%M ≤ b ∨ M - (q*t)%M ≤ b)).card ≠ 0
    let F := fun t : ℕ =>
      (ζ^t)^(M-n) *
      (∑ w ∈ (range (n+1)).filter (fun w => w^2 ≤ n), (ζ^t)^(w^2)) *
      (∑ x ∈ (range (n+1)).filter (fun x => x^3 ≤ n), (ζ^t)^(x^3)) *
      (∑ y ∈ (range (n+1)).filter (fun y => 2*y^3 ≤ n), (ζ^t)^(2*y^3)) *
      (∑ z ∈ (range (n+1)).filter (fun z => 6*z^4 ≤ n), (ζ^t)^(6*z^4))
    (n.sqrt.sqrt + 1 : ℝ) * M ≤ 10 * (∑ t ∈ A, F t).re

def H2 : Prop :=
  ∀ n : ℕ,
    let M := 4 * (n+1)
    let b := 2 * (n.sqrt.sqrt + 1)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
    let A := (range M).filter fun t =>
      ((Icc 1 b).filter (fun q => (q*t)%M ≤ b ∨ M - (q*t)%M ≤ b)).card ≠ 0
    let F := fun t : ℕ =>
      (ζ^t)^(M-n) *
      (∑ w ∈ (range (n+1)).filter (fun w => w^2 ≤ n), (ζ^t)^(w^2)) *
      (∑ x ∈ (range (n+1)).filter (fun x => x^3 ≤ n), (ζ^t)^(x^3)) *
      (∑ y ∈ (range (n+1)).filter (fun y => 2*y^3 ≤ n), (ζ^t)^(2*y^3)) *
      (∑ z ∈ (range (n+1)).filter (fun z => 6*z^4 ≤ n), (ζ^t)^(6*z^4))
    (-999) * |(∑ t ∈ A, F t).re| ≤ 1000 * (∑ t ∈ range M \ A, F t).re

lemma vanish {M n v : ℕ} (hm : M = 4*(n+1)) {ζ : ℂ}
    (hr : IsPrimitiveRoot ζ M) (hv : v ≤ 4*n) (hne : n ≠ v) :
    (∑ t ∈ range M, (ζ^t)^(M-n+v)) = 0 := by
  have h : ζ^(M-n+v) ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := hr.dvd_of_pow_eq_one _ h
    rcases k with _|_|k
    · simp at hk
      omega
    · simp at hk
      omega
    · have hh := Nat.mul_le_mul_left M (show 2 ≤ k + 1 + 1 by omega)
      omega
  have hz : (ζ^(M-n+v))^M = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  simp_rw [← pow_mul, Nat.mul_comm _ (M-n+v), pow_mul]
  rw [geom_sum_eq h, hz, sub_self, zero_div]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OeisA262824.conjecture_4 := by
  intro h₁ h₂ n
  let M := 4 * (n+1)
  let b := 2 * (n.sqrt.sqrt + 1)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  let A := (range M).filter fun t =>
    ((Icc 1 b).filter (fun q => (q*t)%M ≤ b ∨ M - (q*t)%M ≤ b)).card ≠ 0
  let F := fun t : ℕ =>
    (ζ^t)^(M-n) *
    (∑ w ∈ (range (n+1)).filter (fun w => w^2 ≤ n), (ζ^t)^(w^2)) *
    (∑ x ∈ (range (n+1)).filter (fun x => x^3 ≤ n), (ζ^t)^(x^3)) *
    (∑ y ∈ (range (n+1)).filter (fun y => 2*y^3 ≤ n), (ζ^t)^(2*y^3)) *
    (∑ z ∈ (range (n+1)).filter (fun z => 6*z^4 ≤ n), (ζ^t)^(6*z^4))
  have hl : (n.sqrt.sqrt + 1 : ℝ) * M ≤ 10 * (∑ t ∈ A, F t).re := h₁ n
  have hs : (-999) * |(∑ t ∈ A, F t).re| ≤ 1000 * (∑ t ∈ range M \ A, F t).re := h₂ n
  have hp : 0 < (n.sqrt.sqrt + 1 : ℝ) * M := by unfold M; positivity
  rw [abs_of_pos (show 0 < (∑ t ∈ A, F t).re by linarith)] at hs
  have pos : 0 < (∑ t ∈ range M, F t).re := by
    have eq := sum_sdiff (f := F) (show A ⊆ range M from filter_subset _ _)
    rw [← eq, Complex.add_re]
    linarith
  by_contra! hn
  have hr : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (by unfold M; omega)
  have zero : (∑ t ∈ range M, F t) = 0 := by
    unfold F
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun z hz => ?_
    rw [sum_comm]
    refine sum_eq_zero fun y hy => ?_
    rw [sum_comm]
    refine sum_eq_zero fun x hx => ?_
    rw [sum_comm]
    refine sum_eq_zero fun w hw => ?_
    simp only [mem_filter] at hz hy hx hw
    simp only [← pow_add, add_assoc]
    apply vanish (v := w^2 + (x^3 + (2*y^3 + 6*z^4))) rfl hr
    · omega
    · simpa only [add_assoc] using hn w x y z
  rw [zero, Complex.zero_re] at pos
  exact lt_irrefl _ pos

end OMA.R_OeisA262824_conjecture_4_R2
