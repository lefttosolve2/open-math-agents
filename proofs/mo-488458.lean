import OMAStatements.S_mo_488458
import Mathlib

open OMA.S_mo_488458

theorem OMA.S_mo_488458.key_aux (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) :
    ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
      fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    have hD : ∀ k : ℕ, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
      intro k
      have hd := (hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) t
      rw [iteratedDeriv_succ]
      exact hd.hasDerivAt
    have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
        (∑ k ∈ Finset.range (n + 1), ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
          iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k *
          iteratedDeriv (k + 1) f t)) t := by
      have h := HasDerivAt.sum (u := Finset.range (n + 1))
        (A := fun k x => (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
        (fun k _ => ((hasDerivAt_pow k t).const_mul _).mul (hD k))
      have e : (fun x => ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x) =
          ∑ k ∈ Finset.range (n + 1),
            (fun x => (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x) := by
        funext x
        simp [Finset.sum_apply]
      rw [e]
      exact h
    show t * deriv _ t = _
    rw [hsum.deriv]
    have e1 : ∀ k : ℕ, t * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
        iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv (k + 1) f t) =
        (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t +
          (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      intro k
      rcases k with _ | k
      · simp <;> ring
      · simp only [Nat.add_sub_cancel, pow_succ]
        push_cast
        ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]
    push_cast
    have e2 : ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t =
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) *
          t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ n,
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      push_cast
      simp
    simp only [add_mul, one_mul, zero_mul, Finset.sum_add_distrib, add_zero] at e2 ⊢
    linarith [e2]

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n x
  rw [OMA.S_mo_488458.key_aux f hf n]
