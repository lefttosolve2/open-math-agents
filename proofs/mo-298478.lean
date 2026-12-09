import OMAStatements.S_mo_298478

open Set

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ A f L hA hf
  rcases isEmpty_or_nonempty A with hEmpty | hNonempty
  · refine ⟨fun _ => 0, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun a => (hEmpty.false a).elim⟩
    simpa using mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let g (y : C(K, ℝ)) (k : K) (a : A) := (f a : C(K, ℝ)) k + (L : ℝ) * dist y a
  have hf' : Continuous (fun a : A => (f a : C(K, ℝ))) :=
    continuous_subtype_val.comp hf.continuous
  have hg (y : C(K, ℝ)) : Continuous (fun p : K × A => g y p.1 p.2) := by
    exact ((hf'.comp continuous_snd).eval continuous_fst).add
      (continuous_const.mul (continuous_const.dist (continuous_subtype_val.comp continuous_snd)))
  let F (y : C(K, ℝ)) : C(K, ℝ) :=
    ⟨fun k => sInf (g y k '' univ), isCompact_univ.continuous_sInf (hg y)⟩
  have minValue (y : C(K, ℝ)) (k : K) :
      ∃ a : A, F y k = g y k a ∧ ∀ b : A, F y k ≤ g y k b := by
    have hcont : Continuous (g y k) := (hg y).comp (continuous_const.prodMk continuous_id)
    obtain ⟨a, _, ha, hle⟩ :=
      isCompact_univ.exists_sInf_image_eq_and_le Set.univ_nonempty hcont.continuousOn
    exact ⟨a, ha, fun b => ha.trans_le (hle b trivial)⟩
  have belowTerm (y : C(K, ℝ)) (k : K) (a : A) : F y k ≤ g y k a := by
    obtain ⟨_, _, h⟩ := minValue y k
    exact h a
  have oneSide (y z : C(K, ℝ)) (k : K) :
      F y k ≤ F z k + (L : ℝ) * dist y z := by
    obtain ⟨a, ha, _⟩ := minValue z k
    apply (belowTerm y k a).trans
    rw [ha]
    dsimp [g]
    have h := mul_le_mul_of_nonneg_left (dist_triangle y z (a : C(K, ℝ))) L.coe_nonneg
    linarith
  refine ⟨F, LipschitzWith.of_dist_le_mul (fun y z => ?_), fun a => ?_⟩
  · apply (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro k
    rw [Real.dist_eq, abs_le]
    have h₁ := oneSide y z k
    have h₂ := oneSide z y k
    rw [dist_comm z y] at h₂
    exact ⟨by linarith, by linarith⟩
  · ext k
    change F a k = (f a : C(K, ℝ)) k
    apply le_antisymm
    · simpa [g] using belowTerm a k a
    · obtain ⟨b, hb, _⟩ := minValue a k
      rw [hb]
      have h := (ContinuousMap.dist_apply_le_dist (f := (f a : C(K, ℝ)))
        (g := (f b : C(K, ℝ))) k).trans (hf.dist_le_mul a b)
      rw [Real.dist_eq] at h
      have hdiff := (abs_le.mp h).2
      change (f a : C(K, ℝ)) k - (f b : C(K, ℝ)) k ≤ (L : ℝ) * dist
        (a : C(K, ℝ)) (b : C(K, ℝ)) at hdiff
      dsimp [g]
      linarith
