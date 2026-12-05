import OMAStatements.S_arxiv_2608_11325

open OMA.S_arxiv_2608_11325 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hdd n hn
  have hle : ∀ k, LinearMap.range (d k) ≤ Z C d k := by
    intro k
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (hdd k) x
  have hZ : ∀ k, Module.finrank K (C k) = Module.finrank K (Z C d k) + r C d k := by
    intro k
    cases k with
    | zero => exact (finrank_top K (C 0)).symm
    | succ k =>
      have := LinearMap.finrank_range_add_finrank_ker (d k)
      have h : Module.finrank K (Z C d (k + 1)) = Module.finrank K (LinearMap.ker (d k)) := rfl
      rw [h]
      simp only [r]
      omega
  have hH : ∀ k, Module.finrank K (H C d k) + r C d (k + 1) = Module.finrank K (Z C d k) := by
    intro k
    have h1 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (d k)).comap (Z C d k).subtype)
    have h2 := (Submodule.comapSubtypeEquivOfLe (hle k)).finrank_eq
    simp only [r]
    unfold H
    omega
  have key : ∀ k, Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
    intro k
    have := hZ k
    have := hH k
    omega
  have hr : r C d (n + 1) = 0 := by
    have : Subsingleton (C (n + 1)) := hn _ (Nat.lt_succ_self n)
    have : Subsingleton (LinearMap.range (d n)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, hx⟩ := a.2
      obtain ⟨y, hy⟩ := b.2
      apply Subtype.ext
      rw [← hx, ← hy, Subsingleton.elim x y]
    simp only [r]
    exact Module.finrank_zero_of_subsingleton
  have poly : ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    have e1 : ∀ k, (Module.finrank K (C k) : ℤ[X]) * X ^ k =
        (Module.finrank K (H C d k) : ℤ[X]) * X ^ k + (r C d (k + 1) : ℤ[X]) * X ^ k
          + (r C d k : ℤ[X]) * X ^ k := by
      intro k
      rw [key k]; push_cast; ring
    simp_rw [e1, Finset.sum_add_distrib]
    have e2 : ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k =
        X * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [Finset.sum_range_succ' _ n, Finset.mul_sum, Finset.sum_range_succ _ n]
      have hr' : Module.finrank K (LinearMap.range (d n)) = 0 := hr
      simp only [r, hr', Nat.cast_zero, zero_mul, add_zero, mul_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e2]; ring
  refine ⟨key, poly, ?_⟩
  have := congrArg (Polynomial.eval (-1 : ℤ)) poly
  simpa [Polynomial.eval_finsetSum] using this
