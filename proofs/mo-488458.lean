import OMAStatements.S_mo_488458

open Finset

theorem OMA.scherk_aux (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) :
    ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
      fun x => ∑ k ∈ range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction n with
  | zero =>
    funext x
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    have hd : ∀ k : ℕ, HasDerivAt
        (fun x => (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
        ((Nat.stirlingSecond n k : ℝ) *
          ((k : ℝ) * t ^ (k - 1) * iteratedDeriv k f t + t ^ k * iteratedDeriv (k + 1) f t)) t := by
      intro k
      have h1 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
      have hlt : ((k : ℕ) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast ENat.natCast_lt_top k
      have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact ((hf.differentiable_iteratedDeriv k hlt) t).hasDerivAt
      have h3 : HasDerivAt
          (fun x => (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x))
          ((Nat.stirlingSecond n k : ℝ) *
            ((k : ℝ) * t ^ (k - 1) * iteratedDeriv k f t + t ^ k * iteratedDeriv (k + 1) f t)) t :=
        (h1.mul h2).const_mul _
      have h4 : (fun x => (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x)
          = fun x => (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x) := by
        funext x
        ring
      rw [h4]
      exact h3
    have hsum := HasDerivAt.fun_sum (u := range (n + 1)) (fun k _ => hd k)
    rw [hsum.deriv]
    have key : ∀ k : ℕ, t * ((Nat.stirlingSecond n k : ℝ) *
          ((k : ℝ) * t ^ (k - 1) * iteratedDeriv k f t + t ^ k * iteratedDeriv (k + 1) f t))
        = (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t
          + (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      intro k
      cases k with
      | zero =>
        simp
        ring
      | succ j =>
        simp only [Nat.add_sub_cancel]
        ring
    have e1 := Finset.sum_range_succ' (fun k : ℕ =>
      (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t) (n + 1)
    have e2 := Finset.sum_range_succ (fun k : ℕ =>
      (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t) (n + 1)
    have hz : Nat.stirlingSecond n (n + 1) = 0 :=
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)
    simp only [hz, Nat.cast_zero, zero_mul, mul_zero, add_zero] at e1 e2
    have e3 := e2.symm.trans e1
    have hS0 : Nat.stirlingSecond (n + 1) 0 = 0 := rfl
    have R : ∑ k ∈ range (n + 1 + 1),
          (Nat.stirlingSecond (n + 1) k : ℝ) * t ^ k * iteratedDeriv k f t
        = ∑ k ∈ range (n + 1),
            ((k + 1 : ℕ) : ℝ) * (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1)
              * iteratedDeriv (k + 1) f t
          + ∑ k ∈ range (n + 1),
            (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
      simp only [hS0, Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring
    rw [R, Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib, e3]

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n x
  rw [OMA.scherk_aux f hf n]
