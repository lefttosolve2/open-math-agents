import OMAStatements.S_mo_381017

open OMA.S_mo_381017 Set

private theorem uniform_pos {P : Type*} [TopologicalSpace P]
    {s : Set P} (hs : IsCompact s) (a b : P → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (hn : ∀ p ∈ s, 0 ≤ b p)
    (hz : ∀ p ∈ s, b p = 0 → 0 < a p) :
    ∃ N : ℕ, ∀ p ∈ s, 0 < a p + (N : ℝ) * b p := by
  classical
  let U : ℕ → Set P := fun N => {p | 0 < a p + (N : ℝ) * b p}
  have hU : ∀ N, IsOpen (U N) := fun N =>
    isOpen_lt continuous_const (ha.add (continuous_const.mul hb))
  have hc : s ⊆ ⋃ N, U N := by
    intro p hp
    apply mem_iUnion.mpr
    by_cases h : b p = 0
    · exact ⟨0, by change 0 < a p + ((0 : ℕ) : ℝ) * b p; simpa using hz p hp h⟩
    · have hpos : 0 < b p := lt_of_le_of_ne (hn p hp) (Ne.symm h)
      obtain ⟨N, hN⟩ := exists_nat_gt (-a p / b p)
      refine ⟨N, ?_⟩
      change 0 < a p + (N : ℝ) * b p
      have hlt := (div_lt_iff₀ hpos).mp hN
      linarith
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU hc
  refine ⟨t.sup id, ?_⟩
  intro p hp
  obtain ⟨N, hN⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨hNt, hNp⟩ := mem_iUnion.mp hN
  have hle : N ≤ t.sup id := Finset.le_sup (f := id) hNt
  have hle' : (N : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast hle
  change 0 < a p + (N : ℝ) * b p at hNp
  exact lt_of_lt_of_le hNp (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle' (hn p hp)))

theorem OMA.solution : type_of% @OMA.S_mo_381017.main := by
  classical
  intro X ι H2X H2B H02X Form11X Form11B _ _ _ _ _ _ _ _ _ _ _ _ _ D
  obtain ⟨η, hη, hηpos⟩ := D.hFiberForm
  obtain ⟨ω, hω, hωpos⟩ := D.hBaseHodge
  let ψ := D.pullbackForm ω
  have hb : ∀ i x v, 0 ≤ D.evalX ψ i x v := by
    intro i x v
    rw [D.hEvalPullback]
    by_cases h : D.dπ i x v = 0
    · rw [h, D.hEvalZeroB]
    · exact (hωpos i x _ h).le
  have hbz : ∀ i x v, D.evalX ψ i x v = 0 → D.dπ i x v = 0 := by
    intro i x v h
    by_contra hn
    rw [D.hEvalPullback] at h
    exact (hωpos i x _ hn).ne' h
  have hlocal : ∀ i, ∃ N : ℕ, ∀ (x : D.K i) (v : Fin D.n → ℝ),
      ‖v‖ = 1 → 0 < D.evalX η i x v + (N : ℝ) * D.evalX ψ i x v := by
    intro i
    letI : CompactSpace (D.K i) := isCompact_iff_compactSpace.mp (D.hK_compact i)
    have hc : IsCompact (univ ×ˢ Metric.sphere (0 : Fin D.n → ℝ) 1 : Set (D.K i × (Fin D.n → ℝ))) :=
      isCompact_univ.prod (isCompact_sphere _ _)
    obtain ⟨N, hN⟩ := uniform_pos hc
      (fun p => D.evalX η i p.1 p.2) (fun p => D.evalX ψ i p.1 p.2)
      (D.hEvalContX η i) (D.hEvalContX ψ i)
      (fun p _ => hb i p.1 p.2) (by
        intro p hp hz
        apply hηpos i p.1 p.2 _ (hbz i p.1 p.2 hz)
        have hn := mem_sphere_zero_iff_norm.mp hp.2
        intro h
        simp [h] at hn)
    exact ⟨N, fun x v hv => hN (x,v) ⟨mem_univ _, mem_sphere_zero_iff_norm.mpr hv⟩⟩
  choose k hk using hlocal
  let N := Finset.univ.sup k
  refine ⟨η + (N : ℝ) • ψ, ?_, D.hClass11 _, ?_⟩
  · rw [map_add, map_smul, D.hClassPullback, Nat.cast_smul_eq_nsmul]
    exact D.H2XQ.add_mem (D.hVQ_sub hη) (D.H2XQ.nsmul_mem (D.hPullbackQ _ hω) N)
  · intro i x v hv
    let u := ‖v‖⁻¹ • v
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, abs_of_pos (inv_pos.mpr hn), hn.ne']
    have hle : k i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hle' : (k i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hp : 0 < D.evalX (η + (N : ℝ) • ψ) i x u := by
      rw [D.hEvalAdd, D.hEvalSmul]
      exact lt_of_lt_of_le (hk i x u hu) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle' (hb i x u)))
    have he : ‖v‖ • u = v := by
      simp [u, smul_smul, hn.ne']
    rw [← he, D.hEvalHomog]
    exact mul_pos (pow_pos hn _) hp
