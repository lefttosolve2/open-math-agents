import OMAStatements.S_mo_186445

/-!
Proof of OMA.S_mo_186445 (Positive compression tensor forces negative divergence).

Evaluating the positive-definiteness condition on the three standard basis vectors
gives `0 < -J k k` for each `k : Fin 3`. Summing over `k` yields `∑ i, J i i < 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J hJ
  have hdiag : ∀ k : Fin 3, J k k < 0 := by
    intro k
    let v : Fin 3 → ℝ := fun i => if i = k then 1 else 0
    have hne : v ≠ 0 := by
      intro heq
      have := congrFun heq k
      simp [v] at this
    have hpos := hJ v hne
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * (-(J i j + J j i) / 2) * v j = -J k k := by
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [v, hi]) (fun h => absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single k (fun j _ hj => by simp [v, hj]) (fun h => absurd (Finset.mem_univ k) h)]
      simp only [v, ↓reduceIte, one_mul, mul_one]
      ring
    linarith
  rw [Fin.sum_univ_three]
  linarith [hdiag 0, hdiag 1, hdiag 2]
