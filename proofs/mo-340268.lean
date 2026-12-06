import OMAStatements.S_mo_340268

namespace OMA.X_mo_340268

open OMA.S_mo_340268

lemma q_cont (m : ℕ) : Continuous (q m) := by
  unfold q
  fun_prop

lemma q_zero (m : ℕ) : q m 0 = 0 := by
  simp [q]

/-- The upper (s = 1) and lower (s = -1) hemisphere parametrisations. -/
noncomputable def hemi (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) (x : B m) : C m :=
  ⟨(x.val, s * Real.sqrt (1 - q m x.val)), by
    have h : 0 ≤ 1 - q m x.val := by linarith [x.property]
    show q m x.val + (s * Real.sqrt (1 - q m x.val)) ^ 2 = 1
    rw [mul_pow, hs, one_mul, Real.sq_sqrt h]
    ring⟩

lemma hemi_cont (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) : Continuous (hemi m s hs) := by
  unfold hemi
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : B m => q m x.val := (q_cont m).comp continuous_subtype_val
  exact continuous_subtype_val.prodMk (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub h1)))

lemma hemi_inj (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) : Function.Injective (hemi m s hs) := by
  intro x y h
  have h1 := congrArg (fun c : C m => c.val.1) h
  exact Subtype.ext h1

end OMA.X_mo_340268

open OMA.S_mo_340268 OMA.X_mo_340268 in
theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  refine ⟨hemi m 1 (by norm_num), hemi m (-1) (by norm_num), hemi_cont m 1 _, hemi_inj m 1 _,
    hemi_cont m (-1) _, hemi_inj m (-1) _, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    simp [hemi, hx]
  · rintro ⟨H, hH, hinj, h0, h1, hb⟩
    let z : B m := ⟨0, by rw [q_zero]; norm_num⟩
    let φ : ℝ → ℝ := fun t => (H t z).val.2
    have hφ : Continuous φ := by
      have h2 : Continuous fun t : ℝ => Function.uncurry H (t, z) :=
        hH.comp (continuous_id.prodMk continuous_const)
      exact (continuous_snd.comp (continuous_subtype_val.comp h2))
    have hφ0 : φ 0 = 1 := by
      show (H 0 z).val.2 = 1
      rw [h0 z]
      simp [hemi, z, q_zero]
    have hφ1 : φ 1 ≤ 0 := by
      have hz : H 1 z ∈ Set.range (H 1) := ⟨z, rfl⟩
      rw [h1] at hz
      obtain ⟨y, hy⟩ := hz
      show (H 1 z).val.2 ≤ 0
      rw [← hy]
      simp [hemi, Real.sqrt_nonneg]
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨hφ1, by rw [hφ0]; norm_num⟩
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hφ.continuousOn hmem
    have hprop := (H t z).property
    have hφt' : (H t z).val.2 = 0 := hφt
    have hq : q m (H t z).val.1 = 1 := by
      rw [hφt'] at hprop
      simpa using hprop
    let b : B m := ⟨(H t z).val.1, le_of_eq hq⟩
    have hbz : H t b = H t z := by
      rw [hb t ht b hq]
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · show 1 * Real.sqrt (1 - q m (H t z).val.1) = (H t z).val.2
        rw [hq, hφt']
        simp
    have hbz' : b = z := hinj t ht hbz
    have hval : (H t z).val.1 = 0 := congrArg Subtype.val hbz'
    rw [hval, q_zero] at hq
    norm_num at hq
