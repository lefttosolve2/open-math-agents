import OMAStatements.S_arxiv_2503_13191
import Mathlib

open OMA.S_arxiv_2503_13191

namespace OMA.P_arxiv_2503_13191

lemma sigmoid_sub (a b : ℝ) :
    sigmoid (a - b) * (Real.exp b + Real.exp a) = Real.exp a := by
  unfold sigmoid
  have h1 : Real.exp (-(a - b)) = Real.exp b / Real.exp a := by
    rw [neg_sub, Real.exp_sub]
  rw [h1]
  have ha : 0 < Real.exp a := Real.exp_pos a
  have hb : 0 < Real.exp b := Real.exp_pos b
  field_simp
  ring

/-- Pairing `x` with `x` with the `m`-th edge flipped kills the `m`-th summand. -/
lemma sum_term_zero {E : Type*} [Fintype E] [DecidableEq E] (θ : (E → Bool) → ℝ)
    (f : (E → Bool) → ℝ) (m : E) :
    ∑ x : E → Bool, Real.exp (θ x) *
      (sigmoid (θ (Function.update x m true) - θ (Function.update x m false)) *
          (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x) = 0 := by
  set g : (E → Bool) → ℝ := fun x => Real.exp (θ x) *
      (sigmoid (θ (Function.update x m true) - θ (Function.update x m false)) *
          (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x) with hg
  let fl : (E → Bool) → (E → Bool) := fun x => Function.update x m (!x m)
  have hinv : Function.Involutive fl := by
    intro x
    simp [fl]
  have hpair : ∀ x, g x + g (fl x) = 0 := by
    intro x
    have hu : ∀ b, Function.update (fl x) m b = Function.update x m b := by
      intro b; simp [fl]
    simp only [hg, hu]
    cases hx : x m
    · have h0 : Function.update x m false = x := by
        rw [Function.update_eq_self_iff]; exact hx.symm
      have h1 : fl x = Function.update x m true := by simp [fl, hx]
      rw [h1, h0]
      have := sigmoid_sub (θ (Function.update x m true)) (θ x)
      linear_combination (f (Function.update x m true) - f x) * this
    · have h0 : Function.update x m true = x := by
        rw [Function.update_eq_self_iff]; exact hx.symm
      have h1 : fl x = Function.update x m false := by simp [fl, hx]
      rw [h1, h0]
      have := sigmoid_sub (θ x) (θ (Function.update x m false))
      linear_combination (f x - f (Function.update x m false)) * this
  have hsum : ∑ x, g (fl x) = ∑ x, g x :=
    Equiv.sum_comp (Function.Involutive.toPerm fl hinv) g
  have h2 : ∑ x, g x + ∑ x, g (fl x) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun x _ => hpair x)
  linarith

end OMA.P_arxiv_2503_13191

open OMA.P_arxiv_2503_13191

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  have key : ∀ (x : E → Bool) (m : E),
      (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i))
      = (fun y => ∑ i, β i * s y i) (Function.update x m true) -
        (fun y => ∑ i, β i * s y i) (Function.update x m false) := by
    intro x m
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hx : ∀ x : E → Bool, ergmDensity β s x * steinOp β s f x =
      (∑ m : E, Real.exp ((fun y => ∑ i, β i * s y i) x) *
        (sigmoid ((fun y => ∑ i, β i * s y i) (Function.update x m true) -
            (fun y => ∑ i, β i * s y i) (Function.update x m false)) *
          (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x)) /
        ∑ y : E → Bool, Real.exp (∑ i, β i * s y i) := by
    intro x
    unfold ergmDensity steinOp
    simp only [key]
    rw [div_mul_eq_mul_div, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => hx x), ← Finset.sum_div, Finset.sum_comm]
  simp only [sum_term_zero, Finset.sum_const_zero, zero_div]
