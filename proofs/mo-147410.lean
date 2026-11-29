import OMAStatements.S_mo_147410

theorem OMA.solution : type_of% @OMA.S_mo_147410.main := by
  intro 𝕜 _ E _ _ _ F G _ _ hFG x hx0 hodd heven
  let P : ℕ → Submodule 𝕜 E := fun n => if n % 2 = 0 then F else G
  have hP2 : ∀ n m, P (n + 2 * m) = P n := by
    intro n m
    simp only [P]
    have : (n + 2 * m) % 2 = n % 2 := by omega
    rw [this]
  have hA : ∀ n, x n ∈ P n := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · cases m with
      | zero => simpa [P] using hx0
      | succ m =>
        have h1 : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [h1, heven m]
        have : P (2 * m + 2) = F := by simp [P]
        rw [this]; exact Submodule.starProjection_apply_mem _ _
    · rw [hodd m]
      have : P (2 * m + 1) = G := by simp [P]
      rw [this]; exact Submodule.starProjection_apply_mem _ _
  have hB : ∀ n, ∀ s ∈ P (n + 1), inner 𝕜 (x n - x (n + 1)) s = 0 := by
    intro n s hs
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have : P (2 * m + 1) = G := by simp [P]
      rw [this] at hs
      rw [hodd m]
      exact Submodule.starProjection_inner_eq_zero _ _ hs
    · have : P (2 * m + 1 + 1) = F := by simp [P]; omega
      rw [this] at hs
      have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
      rw [h2, heven m]
      exact Submodule.starProjection_inner_eq_zero _ _ hs
  -- key inner product formula
  have key : ∀ k j, inner 𝕜 (x j) (x (j + k)) = (((‖x ((2 * j + k + 1) / 2)‖ ^ 2 : ℝ)) : 𝕜) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
      · cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [inner_self_eq_norm_sq_to_K]
          have : (2 * j + 1) / 2 = j := by omega
          rw [this]; simp
        | succ i =>
          have hmem : x j ∈ P (j + 2 * (i + 1)) := by
            have := hA j
            rwa [← hP2 j (i + 1)] at this
          have h1 := hB (j + 2 * i + 1) (x j) (by
            have e : j + 2 * i + 1 + 1 = j + 2 * (i + 1) := by ring
            rw [e]; exact hmem)
          have h3 : inner 𝕜 (x j) (x (j + 2 * i + 1) - x (j + 2 * i + 1 + 1)) = 0 := by
            rw [← inner_conj_symm, h1]; simp
          rw [inner_sub_right] at h3
          have e : j + 2 * (i + 1) = j + 2 * i + 1 + 1 := by ring
          rw [e, ← sub_eq_zero.mp h3]
          have := ih (2 * i + 1) (by omega) j
          have e2 : j + 2 * i + 1 = j + (2 * i + 1) := by ring
          rw [e2, this]
          have : (2 * j + (2 * i + 1) + 1) / 2 = (2 * j + 2 * (i + 1) + 1) / 2 := by omega
          rw [this]
      · have hmem : x (j + (2 * i + 1)) ∈ P (j + 1) := by
          have e : j + (2 * i + 1) = (j + 1) + 2 * i := by ring
          rw [e]
          have := hA ((j + 1) + 2 * i)
          rwa [hP2] at this
        have h1 := hB j _ hmem
        rw [inner_sub_left, sub_eq_zero] at h1
        rw [h1]
        have e : j + (2 * i + 1) = (j + 1) + 2 * i := by ring
        rw [e, ih (2 * i) (by omega) (j + 1)]
        have : (2 * (j + 1) + 2 * i + 1) / 2 = (2 * j + (2 * i + 1) + 1) / 2 := by omega
        rw [this]
  -- distance estimate
  have dist_le : ∀ j k, j ≤ k → ‖x j - x k‖ ^ 2 ≤ ‖x j‖ ^ 2 - ‖x k‖ ^ 2 := by
    intro j k hjk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have h := key d j
    rw [norm_sub_sq (𝕜 := 𝕜), h]
    simp only [RCLike.ofReal_re]
    set h' := (2 * j + d + 1) / 2 with hh
    have hmono : ∀ a b, a ≤ b → ‖x b‖ ≤ ‖x a‖ := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step hle ih =>
        rename_i c
        refine le_trans ?_ ih
        have h0 : inner 𝕜 (x c - x (c + 1)) (x (c + 1)) = 0 := hB c _ (hA (c + 1))
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
        rw [sub_add_cancel] at this
        nlinarith [sq_nonneg ‖x c - x (c + 1)‖, norm_nonneg (x c), norm_nonneg (x (c + 1))]
    have : ‖x (j + d)‖ ≤ ‖x h'‖ := hmono _ _ (by omega)
    nlinarith [norm_nonneg (x (j + d)), norm_nonneg (x h')]
  -- Cauchy
  have hanti : Antitone (fun n => ‖x n‖ ^ 2) := by
    intro a b hab
    have := dist_le a b hab
    nlinarith [sq_nonneg ‖x a - x b‖]
  have hconv : ∃ L, Filter.Tendsto (fun n => ‖x n‖ ^ 2) Filter.atTop (nhds L) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩⟩
  obtain ⟨L, hL⟩ := hconv
  have hLle : ∀ n, L ≤ ‖x n‖ ^ 2 := fun n => hanti.le_of_tendsto hL n
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have := (Metric.tendsto_atTop.mp hL) (ε ^ 2) (by positivity)
    obtain ⟨N, hN⟩ := this
    refine ⟨N, fun m hm n hn => ?_⟩
    have hNN := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hNN
    have key2 : ∀ a b, N ≤ a → a ≤ b → ‖x a - x b‖ ^ 2 < ε ^ 2 := by
      intro a b ha hab
      have h1 := dist_le a b hab
      have h2 := hanti ha
      have h3 := hLle b
      simp only at h2
      linarith [hNN.2]
    rw [dist_eq_norm]
    have : ‖x m - x n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with h | h
      · exact key2 m n hm h
      · rw [norm_sub_rev]; exact key2 n m hn h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsub : ∀ c, Filter.Tendsto (fun n : ℕ => 2 * n + c) Filter.atTop Filter.atTop := by
    intro c
    exact Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have hyF : F.starProjection y = y := by
    have h1 : Filter.Tendsto (fun n => F.starProjection (x (2 * n + 1))) Filter.atTop
        (nhds (F.starProjection y)) :=
      (F.starProjection.continuous.tendsto y).comp (hy.comp (hsub 1))
    have h2 : Filter.Tendsto (fun n => x (2 * n + 2)) Filter.atTop (nhds y) := hy.comp (hsub 2)
    have h3 : (fun n => F.starProjection (x (2 * n + 1))) = fun n => x (2 * n + 2) := by
      funext n; exact (heven n).symm
    rw [h3] at h1
    exact (tendsto_nhds_unique h1 h2)
  have hyG : G.starProjection y = y := by
    have h1 : Filter.Tendsto (fun n => G.starProjection (x (2 * n))) Filter.atTop
        (nhds (G.starProjection y)) :=
      (G.starProjection.continuous.tendsto y).comp (hy.comp (hsub 0))
    have h2 : Filter.Tendsto (fun n => x (2 * n + 1)) Filter.atTop (nhds y) := hy.comp (hsub 1)
    have h3 : (fun n => G.starProjection (x (2 * n))) = fun n => x (2 * n + 1) := by
      funext n; exact (hodd n).symm
    rw [h3] at h1
    exact (tendsto_nhds_unique h1 h2)
  have hy0 : y = 0 := by
    have : y ∈ F ⊓ G := ⟨Submodule.starProjection_eq_self_iff.mp hyF,
      Submodule.starProjection_eq_self_iff.mp hyG⟩
    rw [hFG] at this
    simpa using this
  rw [← hy0]; exact hy
