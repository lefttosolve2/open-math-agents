import OMAStatements.S_mo_350645

/-!
# A surjectivity criterion for complex polynomial maps

Source: https://mathoverflow.net/questions/350645

We prove surjectivity by induction on the number of matched output coordinates.
At each step, the slice of the next polynomial in its own coordinate is a
nonconstant complex polynomial, so the Fundamental Theorem of Algebra yields a
value matching the target coordinate while triangularity preserves all earlier
coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350645.main := by
  intro p q _ hle f htri hslice y
  have hprefix : ∀ k : ℕ, k ≤ q →
      ∃ x : Fin p → ℂ, ∀ i : Fin q, i.val < k → MvPolynomial.eval x (f i) = y i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin q := ⟨k, hk⟩
      obtain ⟨g, hg, hgeval⟩ := hslice j x
      let h : Polynomial ℂ := g - Polynomial.C (y j)
      have hnat : h.natDegree ≠ 0 := by
        simpa [h, Polynomial.natDegree_sub_C] using hg
      have hne : h ≠ 0 := by
        intro h0
        exact hnat (by simp [h0])
      have hdeg : h.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact_mod_cast hnat
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root h hdeg
      have hgz : g.eval z = y j := by
        have hsub : g.eval z - y j = 0 := by
          simpa [h, Polynomial.IsRoot] using hz
        exact sub_eq_zero.mp hsub
      refine ⟨Function.update x (j.castLE hle) z, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [htri i j hlt x z, hx i hlt]
      · have hij : i = j := Fin.ext heq
        rw [hij, hgeval z, hgz]
  obtain ⟨x, hx⟩ := hprefix q le_rfl
  exact ⟨x, funext fun i => hx i i.isLt⟩
