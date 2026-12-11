import OMAStatements.S_mo_372602

theorem OMA.solution : type_of% @OMA.S_mo_372602.main := by
  refine ⟨fun p => p.2, fun t p => (p.1 + t, p.2), fun p => (p.1 + 1, p.2),
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ext <;> simp
  · intro s t p
    apply Prod.ext
    · change (p.1 + t) + s = p.1 + (s + t)
      ring
    · rfl
  · intro t
    exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  · intro t p
    refine ⟨(1, 0), ?_, ?_⟩
    · simpa using ((hasDerivAt_id t).const_add p.1).prodMk (hasDerivAt_const t p.2)
    · intro v
      have hf : fderiv ℝ (fun q : ℝ × ℝ => q.2) (p.1 + t, p.2) =
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv
      rw [hf]
      simp
  · intro p n hn h
    have hiter : ∀ k : ℕ, ((fun q : ℝ × ℝ => (q.1 + 1, q.2))^[k]) p = (p.1 + k, p.2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        ext <;> simp [add_assoc]
    rw [hiter] at h
    have h1 : p.1 + (n : ℝ) = p.1 := congrArg Prod.fst h
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact hn0 (add_left_cancel (h1.trans (add_zero p.1).symm))
