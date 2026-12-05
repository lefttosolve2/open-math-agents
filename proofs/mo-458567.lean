import OMAStatements.S_mo_458567

-- 利用环面平移族构造覆盖映射的连续截面，再由实直线上的介值定理导出矛盾
open OMA.S_mo_458567

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458567.main) := by
  rintro ⟨e, he⟩
  -- 构造沿环面第一坐标平移 r 的自同胚族及其到恒等映射的同痕
  let c (r : ℝ) : T := ((r : AddCircle (1 : ℝ)), 0)
  let tr (r : ℝ) : T ≃ₜ T := Homeomorph.addRight (c r)
  let γ (r : ℝ) : G := ⟨tr r, fun t => tr (t.1 * r),
    by change Continuous (fun p : unitInterval × T => p.2 + c (p.1.1 * r)); fun_prop,
    by ext ⟨x, y⟩ <;> simp [tr, c], by ext ⟨x, y⟩ <;> simp [tr, c], by simp⟩
  -- 在紧致开拓扑与商拓扑下，诱导出的实提升函数 ψ 连续
  have hγ : Continuous γ := continuous_induced_rng.mpr <|
    ContinuousMap.continuous_of_continuous_uncurry _ <| by
      change Continuous (fun p : ℝ × T => p.2 + c p.1); fun_prop
  let ψ (r : ℝ) : ℝ := (e (Quot.mk _ (γ r))).1
  have hψ : Continuous ψ := continuous_fst.comp (e.continuous.comp (continuous_coinduced_rng.comp hγ))
  -- 对任意实数 r，ψ r - r 恒为整数
  have hmod (r : ℝ) : ∃ k : ℤ, ψ r - r = k := by
    have h1 := congrArg Prod.fst (he (γ r)); simp [proj, γ, tr, c] at h1
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show ((ψ r - r : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [QuotientAddGroup.mk_sub, h1, sub_self])
    exact ⟨k, by simpa using hk.symm⟩
  -- AddCircle 1 中 1 = 0 导致 ψ 1 = ψ 0，进而由介值定理在 [0, 1] 上取到半整数矛盾
  have h01 : ψ 1 = ψ 0 := by
    have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, one_zsmul _⟩
    simp [ψ, show γ 1 = γ 0 from Subtype.ext (by simp [γ, tr, c, h10])]
  obtain ⟨k₀, hk₀⟩ := hmod 0
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (hψ.sub continuous_id).continuousOn
    (⟨by linarith, by linarith⟩ : ψ 0 - 1 / 2 ∈ Set.Icc (ψ 1 - 1) (ψ 0 - 0))
  obtain ⟨k₁, hk₁⟩ := hmod x
  change ψ x - x = ψ 0 - 1 / 2 at hx
  exact absurd (by exact_mod_cast (by linarith : (2 * k₁ : ℝ) = 2 * k₀ - 1) : 2 * k₁ = 2 * k₀ - 1)
    (by omega)
