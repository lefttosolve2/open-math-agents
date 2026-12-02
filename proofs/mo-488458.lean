import OMAStatements.S_mo_488458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n
  have hd : ∀ m : ℕ, Differentiable ℝ (iteratedDeriv m f) := fun m =>
    hf.differentiable_iteratedDeriv m (by
      have : ((m : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
      simpa using this)
  have key : ∀ n : ℕ, ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
      fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
    intro n
    induction n with
    | zero =>
      funext x
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      have hder : HasDerivAt (fun x => ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
          (∑ k ∈ Finset.range (n + 1),
            ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * iteratedDeriv k f x +
              (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x)) x := by
        exact HasDerivAt.fun_sum (u := Finset.range (n + 1))
          (A := fun k x => (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
          (x := x) (A' := fun k => (Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) *
              iteratedDeriv k f x +
              (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x)
          (fun k _ => by
            have h1 := ((hasDerivAt_pow k x).const_mul (Nat.stirlingSecond n k : ℝ))
            have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
              rw [iteratedDeriv_succ]
              exact (hd k x).hasDerivAt
            exact h1.mul h2)
      rw [hder.deriv, Finset.mul_sum]
      have e1 : ∀ k ∈ Finset.range (n + 1),
          x * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * iteratedDeriv k f x +
              (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x)
          = (Nat.stirlingSecond n k : ℝ) * (k : ℝ) * x ^ k * iteratedDeriv k f x +
              (Nat.stirlingSecond n k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x := by
        intro k _
        rcases k with _ | k
        · simp
          ring
        · simp only [Nat.add_sub_cancel]
          ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
      have A : ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * (k : ℝ) * x ^ k * iteratedDeriv k f x =
          ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * (Nat.stirlingSecond n (k + 1) : ℝ) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => ((k + 1 : ℕ) : ℝ) *
          (Nat.stirlingSecond n (k + 1) : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x)]
        simp only [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [A, ← Finset.sum_add_distrib, Finset.sum_range_succ' (fun k =>
        (Nat.stirlingSecond (n + 1) k : ℝ) * x ^ k * iteratedDeriv k f x)]
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring
  intro x
  rw [key n]
