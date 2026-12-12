import OMAReductions.R_mo_479178_R1

/- Credit: @bigdegenenergy. -/

-- On a one-dimensional space, taking the trace recovers the scalar of an endomorphism.
private lemma char_mul_of_finrank_one {G : Type} [Group G] (V : FDRep ℂ G)
    (hd : Module.finrank ℂ V = 1) (g h : G) :
    V.character (g * h) = V.character g * V.character h := by
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ g)
  obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ h)
  change V.ρ g = a • (1 : Module.End ℂ V) at ha
  change V.ρ h = b • (1 : Module.End ℂ V) at hb
  have ht (c : ℂ) : LinearMap.trace ℂ V (c • (1 : Module.End ℂ V)) = c := by
    simp [LinearMap.trace_one, hd]
  change LinearMap.trace ℂ V (V.ρ (g * h)) =
    LinearMap.trace ℂ V (V.ρ g) * LinearMap.trace ℂ V (V.ρ h)
  rw [map_mul, ha, hb, ht, ht, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ht]

private lemma im_eq_zero_of_square_one {z : ℂ} (h : z ^ 2 = 1) : z.im = 0 := by
  have hp : (z - 1) * (z + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with hm | hp
  · simp [sub_eq_zero.mp hm]
  · have he : z = -1 := by linear_combination hp
    simp [he]

theorem OMA.solution : OMA.R_mo_479178_R1.H1 := by
  classical
  intro G _ _ hc x hx hnc V hd hn
  have hmul := char_mul_of_finrank_one V hd
  have hone : V.character 1 = 1 := by simp [FDRep.char_one, hd]
  have hprod (g : G) : V.character g⁻¹ * V.character g = 1 := by
    rw [← hmul, inv_mul_cancel, hone]
  have hinv (g : G) : V.character g⁻¹ = (V.character g)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ ?_).mp (hprod g)
    intro hz
    simpa [hz] using hprod g
  have hconj {g h : G} (hc' : IsConj g h) : V.character g = V.character h := by
    obtain ⟨t, ht⟩ := isConj_iff.mp hc'
    rw [← ht, V.char_conj]
  -- The two classes of x and its inverse exhaust the non-self-inverse classes.
  let s : Set (ConjClasses G) := {ConjClasses.mk x, ConjClasses.mk x⁻¹}
  have hs : s = OMA.S_mo_479178.nonRealClasses G := by
    apply Set.eq_of_subset_of_ncard_le
    · intro c hm
      rcases (show c = ConjClasses.mk x ∨ c = ConjClasses.mk x⁻¹ by
        simpa [s] using hm) with rfl | rfl
      · exact ⟨x, rfl, hnc⟩
      · exact ⟨x⁻¹, rfl, fun h => hnc (by simpa using h.symm)⟩
    · have hne : ConjClasses.mk x ≠ ConjClasses.mk x⁻¹ :=
        fun h => hnc (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      rw [hc, show s.ncard = 2 from Set.ncard_pair hne]
    · exact Set.finite_of_ncard_ne_zero (by rw [hc]; decide)
  obtain ⟨g, hg⟩ := hn
  have hgn : ¬ IsConj g g⁻¹ := by
    intro h
    apply hg
    apply im_eq_zero_of_square_one
    simpa only [pow_two, ← hconj h] using hprod g
  have hmem : ConjClasses.mk g ∈ s := by
    rw [hs]
    exact ⟨g, rfl, hgn⟩
  have hxim : (V.character x).im ≠ 0 := by
    intro hz
    apply hg
    rcases (show ConjClasses.mk g = ConjClasses.mk x ∨
        ConjClasses.mk g = ConjClasses.mk x⁻¹ by simpa [s] using hmem) with h | h
    · rw [hconj (ConjClasses.mk_eq_mk_iff_isConj.mp h), hz]
    · simp [hconj (ConjClasses.mk_eq_mk_iff_isConj.mp h), hinv, Complex.inv_im, hz]
  have hpow (n : ℕ) : V.character (x ^ n) = (V.character x) ^ n := by
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ, pow_succ, hmul, ih]
  have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz4 : (V.character x) ^ 4 = 1 := by rw [← hpow, hx4, hone]
  have hf : ((V.character x) ^ 2 - 1) * ((V.character x) ^ 2 + 1) = 0 := by
    linear_combination hz4
  rcases mul_eq_zero.mp hf with h | h
  · exact (hxim (im_eq_zero_of_square_one (sub_eq_zero.mp h))).elim
  · have hsq : (V.character x) ^ 2 = -1 := by linear_combination h
    have him := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero] at him
    have hp : (V.character x).re * (V.character x).im = 0 := by
      linear_combination him / 2
    exact (mul_eq_zero.mp hp).resolve_right hxim
