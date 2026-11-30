import OMAStatements.S_mo_488458

namespace OMA.X_mo_488458

theorem hasDerivTerm (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (c : ℝ) (k : ℕ)
    (t : ℝ) :
    HasDerivAt (fun x => c * x ^ k * iteratedDeriv k f x)
      (c * ((k : ℝ) * t ^ (k - 1)) * iteratedDeriv k f t + c * t ^ k * iteratedDeriv (k + 1) f t)
      t := by
  have hF : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    rw [iteratedDeriv_succ]
    apply DifferentiableAt.hasDerivAt
    apply (hf.differentiable_iteratedDeriv k _) t
    exact_mod_cast ENat.coe_lt_top k
  exact ((hasDerivAt_pow k t).const_mul c).mul hF

theorem key (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) :
    ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
      fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    have hd : deriv (fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x) t =
        ∑ k ∈ Finset.range (n + 1), ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
          iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv (k + 1) f t) :=
      (HasDerivAt.fun_sum (fun k _ => hasDerivTerm f hf _ k t)).deriv
    rw [hd, Finset.mul_sum]
    have e1 : ∀ k ∈ Finset.range (n + 1), t * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
          iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv (k + 1) f t) =
        (Nat.stirlingSecond n k : ℝ) * k * t ^ k * iteratedDeriv k f t +
          (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      intro k _
      rcases k with _ | j
      · simp; ring
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k => (Nat.stirlingSecond (n + 1) k : ℝ) * t ^ k *
      iteratedDeriv k f t)]
    simp only [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]
    push_cast
    have e2 : ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * k * t ^ k *
        iteratedDeriv k f t = ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) *
          (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      rw [Nat.stirlingSecond_eq_zero_of_lt (show n < n + 1 by omega)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro k _; push_cast; ring
    rw [e2, ← Finset.sum_add_distrib]
    simp only [zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro k _; ring

end OMA.X_mo_488458

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n x
  rw [OMA.X_mo_488458.key f hf n]
