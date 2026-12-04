import OMAStatements.S_mo_196474

-- Credit: @Oceanswave

/-!
# Disproof of mo-196474: Distinct Diagonal Lattice Orbits Can Share the Same Diagonal Stabilizer

For `p = 3` and `n = 3`, consider the two full `ℤ_[3]`-lattices in `ℚ_[3]^3`:
- `L₁ = {x ∈ ℤ_[3]^3 | x₀ ≡ x₁ ≡ x₂ (mod 3)}` (spanned by `(1,1,1), (0,3,0), (0,0,3)`),
- `L₂ = {x ∈ ℤ_[3]^3 | x₀ + x₁ + x₂ ≡ 0 (mod 3)}` (spanned by `(1,-1,0), (1,0,-1), (3,0,0)`).

Both lattices have the exact same stabilizer in the diagonal torus `(ℚ_[3]ˣ)^3`, namely
`{u ∈ (ℤ_[3]ˣ)^3 | u₀ ≡ u₁ ≡ u₂ (mod 3)}`. However, no diagonal `u` sends `L₁` to `L₂`: any such
`u` would satisfy `‖u₀‖ = 1` (by testing `(3,0,0)`), yet `(1,-1,0) ∈ L₂` would force
`(u₀⁻¹, -u₁⁻¹, 0) ∈ L₁`, whence `‖u₀⁻¹ - 0‖ < 1`, contradiction.
-/

open OMA.S_mo_196474

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  classical
  intro hmain
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3_ne : (3 : ℚ_[3]) ≠ 0 := by exact_mod_cast (by decide : (3 : ℕ) ≠ 0)
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    have hp := Padic.norm_p (p := 3)
    simpa using hp
  have hsmul : ∀ (c : ℤ_[3]) (a : ℚ_[3]), c • a = (c : ℚ_[3]) * a := fun c a => by
    rw [Algebra.smul_def, PadicInt.algebraMap_apply]
  have hlt1_le : ∀ a : ℚ_[3], ‖a‖ < 1 → ‖a‖ ≤ (3 : ℝ)⁻¹ := fun a ha => by
    have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one a 0).mp (by simpa using ha)
    simpa using h
  have hmul3_le : ∀ a : ℚ_[3], ‖(3 : ℚ_[3]) * a‖ < 1 → ‖a‖ ≤ 1 := fun a ha => by
    rw [norm_mul, hnorm3] at ha
    have hlt3 : ‖a‖ < ((3 : ℕ) : ℝ) ^ (1 : ℤ) := by norm_num; linarith
    have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one a 1).mp hlt3
    simpa using h
  have hunit_norm_one : ∀ u : ℚ_[3]ˣ,
      ‖(u : ℚ_[3])‖ ≤ 1 → ‖((u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 → ‖(u : ℚ_[3])‖ = 1 := fun u h1 h2 => by
    have hprod : ‖(u : ℚ_[3])‖ * ‖((u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    nlinarith [norm_nonneg (u : ℚ_[3]), norm_nonneg ((u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])]
  have hdiv3_le : ∀ a : ℚ_[3], ‖a‖ < 1 → ‖a / (3 : ℚ_[3])‖ ≤ 1 := fun a ha => by
    rw [norm_div, hnorm3]
    have hle := hlt1_le a ha
    rw [div_le_one (by norm_num)]
    exact hle
  let L₁ : Lattice 3 3 :=
    { carrier := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 - x 1‖ < 1 ∧ ‖x 0 - x 2‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        refine ⟨fun i => (Padic.nonarchimedean (x i) (y i)).trans (max_le (hx.1 i) (hy.1 i)), ?_, ?_⟩
        · have hsub : (x + y) 0 - (x + y) 1 = (x 0 - x 1) + (y 0 - y 1) := by simp; ring
          rw [hsub]
          exact (Padic.nonarchimedean _ _).trans_lt (max_lt hx.2.1 hy.2.1)
        · have hsub : (x + y) 0 - (x + y) 2 = (x 0 - x 2) + (y 0 - y 2) := by simp; ring
          rw [hsub]
          exact (Padic.nonarchimedean _ _).trans_lt (max_lt hx.2.2 hy.2.2)
      smul_mem' := fun c {x} hx => by
        have hc : ‖(c : ℚ_[3])‖ ≤ 1 := c.2
        refine ⟨fun i => ?_, ?_, ?_⟩
        · rw [Pi.smul_apply, hsmul, norm_mul]
          exact mul_le_one₀ hc (norm_nonneg _) (hx.1 i)
        · have hsub : (c • x) 0 - (c • x) 1 = (c : ℚ_[3]) * (x 0 - x 1) := by
            simp only [Pi.smul_apply, hsmul]; ring
          rw [hsub, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx.2.1
        · have hsub : (c • x) 0 - (c • x) 2 = (c : ℚ_[3]) * (x 0 - x 2) := by
            simp only [Pi.smul_apply, hsmul]; ring
          rw [hsub, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx.2.2 }
  let L₂ : Lattice 3 3 :=
    { carrier := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 + x 1 + x 2‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        refine ⟨fun i => (Padic.nonarchimedean (x i) (y i)).trans (max_le (hx.1 i) (hy.1 i)), ?_⟩
        have hsum : (x + y) 0 + (x + y) 1 + (x + y) 2 = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by
          simp; ring
        rw [hsum]
        exact (Padic.nonarchimedean _ _).trans_lt (max_lt hx.2 hy.2)
      smul_mem' := fun c {x} hx => by
        have hc : ‖(c : ℚ_[3])‖ ≤ 1 := c.2
        refine ⟨fun i => ?_, ?_⟩
        · rw [Pi.smul_apply, hsmul, norm_mul]
          exact mul_le_one₀ hc (norm_nonneg _) (hx.1 i)
        · have hsum : (c • x) 0 + (c • x) 1 + (c • x) 2 = (c : ℚ_[3]) * (x 0 + x 1 + x 2) := by
            simp only [Pi.smul_apply, hsmul]; ring
          rw [hsum, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx.2 }
  have h3e0_L₁ : (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L₁ := by
    refine ⟨fun i => by fin_cases i; { simp [hnorm3]; norm_num }; { simp }; { simp }, ?_, ?_⟩
    · simp [hnorm3]; norm_num
    · simp [hnorm3]; norm_num
  have h3e1_L₁ : (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L₁ := by
    refine ⟨fun i => by fin_cases i; { simp }; { simp [hnorm3]; norm_num }; { simp }, ?_, ?_⟩
    · simp [hnorm3]; norm_num
    · simp
  have h3e2_L₁ : (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L₁ := by
    refine ⟨fun i => by fin_cases i; { simp }; { simp }; { simp [hnorm3]; norm_num }, ?_, ?_⟩
    · simp
    · simp [hnorm3]; norm_num
  have h3e0_L₂ : (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L₂ := by
    refine ⟨fun i => by fin_cases i; { simp [hnorm3]; norm_num }; { simp }; { simp }, ?_⟩
    simp [hnorm3]; norm_num
  have h3e1_L₂ : (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L₂ := by
    refine ⟨fun i => by fin_cases i; { simp }; { simp [hnorm3]; norm_num }; { simp }, ?_⟩
    simp [hnorm3]; norm_num
  have h3e2_L₂ : (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L₂ := by
    refine ⟨fun i => by fin_cases i; { simp }; { simp }; { simp [hnorm3]; norm_num }, ?_⟩
    simp [hnorm3]; norm_num
  have hspan_top : ∀ L : Lattice 3 3,
      (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L → (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L →
      (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L →
      Submodule.span ℚ_[3] (L : Set (Fin 3 → ℚ_[3])) = ⊤ := fun L h0 h1 h2 => by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = (x 0 / 3) • (![3, 0, 0] : Fin 3 → ℚ_[3]) +
        (x 1 / 3) • (![0, 3, 0] : Fin 3 → ℚ_[3]) +
        (x 2 / 3) • (![0, 0, 3] : Fin 3 → ℚ_[3]) := by
      ext i
      fin_cases i <;> simp [div_mul_cancel₀ _ h3_ne]
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1)))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))
  have hFull₁ : Full L₁ := by
    refine ⟨Module.Finite.iff_fg.mpr ?_, hspan_top L₁ h3e0_L₁ h3e1_L₁ h3e2_L₁⟩
    refine ⟨({(![1, 1, 1] : Fin 3 → ℚ_[3]), ![0, 3, 0], ![0, 0, 3]} : Finset (Fin 3 → ℚ_[3])),
      le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · refine ⟨fun i => by fin_cases i <;> simp, ?_, ?_⟩ <;> simp
      · exact h3e1_L₁
      · exact h3e2_L₁
    · intro x hx
      let c₀ : ℤ_[3] := ⟨x 0, hx.1 0⟩
      let c₁ : ℤ_[3] := ⟨(x 1 - x 0) / 3, hdiv3_le _ (by rw [norm_sub_rev]; exact hx.2.1)⟩
      let c₂ : ℤ_[3] := ⟨(x 2 - x 0) / 3, hdiv3_le _ (by rw [norm_sub_rev]; exact hx.2.2)⟩
      have hc₀ : (c₀ : ℚ_[3]) = x 0 := rfl
      have hc₁ : (c₁ : ℚ_[3]) = (x 1 - x 0) / 3 := rfl
      have hc₂ : (c₂ : ℚ_[3]) = (x 2 - x 0) / 3 := rfl
      have hx_eq : x = c₀ • (![1, 1, 1] : Fin 3 → ℚ_[3]) +
          c₁ • (![0, 3, 0] : Fin 3 → ℚ_[3]) + c₂ • (![0, 0, 3] : Fin 3 → ℚ_[3]) := by
        ext i
        fin_cases i <;> simp [hsmul, hc₀, hc₁, hc₂, div_mul_cancel₀ _ h3_ne]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ c₀ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp)))
  have hFull₂ : Full L₂ := by
    refine ⟨Module.Finite.iff_fg.mpr ?_, hspan_top L₂ h3e0_L₂ h3e1_L₂ h3e2_L₂⟩
    refine ⟨({(![1, -1, 0] : Fin 3 → ℚ_[3]), ![1, 0, -1], ![3, 0, 0]} : Finset (Fin 3 → ℚ_[3])),
      le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · refine ⟨fun i => by fin_cases i <;> simp, ?_⟩; simp
      · refine ⟨fun i => by fin_cases i <;> simp, ?_⟩; simp
      · exact h3e0_L₂
    · intro x hx
      let c₀ : ℤ_[3] := ⟨-x 1, by rw [norm_neg]; exact hx.1 1⟩
      let c₁ : ℤ_[3] := ⟨-x 2, by rw [norm_neg]; exact hx.1 2⟩
      let c₂ : ℤ_[3] := ⟨(x 0 + x 1 + x 2) / 3, hdiv3_le _ hx.2⟩
      have hc₀ : (c₀ : ℚ_[3]) = -x 1 := rfl
      have hc₁ : (c₁ : ℚ_[3]) = -x 2 := rfl
      have hc₂ : (c₂ : ℚ_[3]) = (x 0 + x 1 + x 2) / 3 := rfl
      have hx_eq : x = c₀ • (![1, -1, 0] : Fin 3 → ℚ_[3]) +
          c₁ • (![1, 0, -1] : Fin 3 → ℚ_[3]) + c₂ • (![3, 0, 0] : Fin 3 → ℚ_[3]) := by
        ext i
        fin_cases i
        · simp [hsmul, hc₀, hc₁, hc₂, div_mul_cancel₀ _ h3_ne]; ring
        · simp [hsmul, hc₀, hc₁, hc₂]
        · simp [hsmul, hc₀, hc₁, hc₂]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ c₀ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp)))
  let Good (u : Fin 3 → ℚ_[3]ˣ) : Prop :=
    (∀ i, ‖(u i : ℚ_[3])‖ = 1) ∧
      ‖(u 0 : ℚ_[3]) - (u 1 : ℚ_[3])‖ < 1 ∧ ‖(u 0 : ℚ_[3]) - (u 2 : ℚ_[3])‖ < 1
  have hGood_inv : ∀ u : Fin 3 → ℚ_[3]ˣ, Good u → Good (fun i => (u i)⁻¹) := by
    intro u ⟨hn, h01, h02⟩
    have hn' : ∀ i, ‖(((u i)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ = 1 := fun i => by
      have hprod : ‖(u i : ℚ_[3])‖ * ‖(((u i)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ = 1 := by
        rw [← norm_mul, Units.mul_inv, norm_one]
      rw [hn i, one_mul] at hprod
      exact hprod
    refine ⟨hn', ?_, ?_⟩
    · have hd : (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) - (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) =
          (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) *
            ((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) := by
        calc (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) - (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])
            = (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (u 1 : ℚ_[3]) -
              (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (u 0 : ℚ_[3]) * (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) := by
              rw [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul, one_mul]
          _ = _ := by ring
      rw [hd, norm_mul, norm_mul, hn' 0, hn' 1, one_mul, one_mul, norm_sub_rev]
      exact h01
    · have hd : (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) - (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) =
          (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) *
            ((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) := by
        calc (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) - (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])
            = (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (u 2 : ℚ_[3]) -
              (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * (u 0 : ℚ_[3]) * (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) := by
              rw [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul, one_mul]
          _ = _ := by ring
      rw [hd, norm_mul, norm_mul, hn' 0, hn' 2, one_mul, one_mul, norm_sub_rev]
      exact h02
  have hStab₁ : ∀ u : Fin 3 → ℚ_[3]ˣ, Related u L₁ L₁ ↔ Good u := by
    intro u
    constructor
    · intro hu
      have hnorm : ∀ i, ‖(u i : ℚ_[3])‖ = 1 := fun i => by
        fin_cases i
        · have h1 : ‖(u 0 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![3, 0, 0]).mp h3e0_L₁
            have hlt : ‖(3 : ℚ_[3]) * (u 0 : ℚ_[3])‖ < 1 := by
              simpa [mul_comm] using hm.2.1
            exact hmul3_le _ hlt
          have h2 : ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3, 0, 0] j) = ![3, 0, 0] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e0_L₁)
            have hlt : ‖(3 : ℚ_[3]) * (((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ < 1 := by
              simpa [mul_comm] using hm.2.1
            exact hmul3_le _ hlt
          exact hunit_norm_one (u 0) h1 h2
        · have h1 : ‖(u 1 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![0, 3, 0]).mp h3e1_L₁
            have hlt : ‖(3 : ℚ_[3]) * (u 1 : ℚ_[3])‖ < 1 := by
              simpa [mul_comm, norm_neg] using hm.2.1
            exact hmul3_le _ hlt
          have h2 : ‖(((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![0, (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3, 0] j) = ![0, 3, 0] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e1_L₁)
            have hlt : ‖(3 : ℚ_[3]) * (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ < 1 := by
              simpa [mul_comm, norm_neg] using hm.2.1
            exact hmul3_le _ hlt
          exact hunit_norm_one (u 1) h1 h2
        · have h1 : ‖(u 2 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![0, 0, 3]).mp h3e2_L₁
            have hlt : ‖(3 : ℚ_[3]) * (u 2 : ℚ_[3])‖ < 1 := by
              simpa [mul_comm, norm_neg] using hm.2.2
            exact hmul3_le _ hlt
          have h2 : ‖(((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![0, 0, (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3] j) = ![0, 0, 3] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e2_L₁)
            have hlt : ‖(3 : ℚ_[3]) * (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ < 1 := by
              simpa [mul_comm, norm_neg] using hm.2.2
            exact hmul3_le _ hlt
          exact hunit_norm_one (u 2) h1 h2
      have h111 : (![1, 1, 1] : Fin 3 → ℚ_[3]) ∈ L₁ := by
        refine ⟨fun i => by fin_cases i <;> simp, ?_, ?_⟩ <;> simp
      have hm := (hu ![1, 1, 1]).mp h111
      exact ⟨hnorm, by simpa using hm.2.1, by simpa using hm.2.2⟩
    · intro hgood
      have hfwd : ∀ v : Fin 3 → ℚ_[3]ˣ, Good v →
          ∀ x ∈ L₁, (fun i => (v i : ℚ_[3]) * x i) ∈ L₁ := by
        intro v ⟨hvn, hv01, hv02⟩ x hx
        refine ⟨fun i => by rw [norm_mul, hvn i, one_mul]; exact hx.1 i, ?_, ?_⟩
        · have heq : (v 0 : ℚ_[3]) * x 0 - (v 1 : ℚ_[3]) * x 1 =
              (v 0 : ℚ_[3]) * (x 0 - x 1) + ((v 0 : ℚ_[3]) - (v 1 : ℚ_[3])) * x 1 := by ring
          rw [heq]
          refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
          · rw [norm_mul, hvn 0, one_mul]; exact hx.2.1
          · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hx.1 1)).trans_lt hv01
        · have heq : (v 0 : ℚ_[3]) * x 0 - (v 2 : ℚ_[3]) * x 2 =
              (v 0 : ℚ_[3]) * (x 0 - x 2) + ((v 0 : ℚ_[3]) - (v 2 : ℚ_[3])) * x 2 := by ring
          rw [heq]
          refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
          · rw [norm_mul, hvn 0, one_mul]; exact hx.2.2
          · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hx.1 2)).trans_lt hv02
      intro x
      refine ⟨hfwd u hgood x, fun hx => ?_⟩
      have hback := hfwd (fun i => (u i)⁻¹) (hGood_inv u hgood) _ hx
      convert hback using 1
      ext i
      simp
  have hStab₂ : ∀ u : Fin 3 → ℚ_[3]ˣ, Related u L₂ L₂ ↔ Good u := by
    intro u
    constructor
    · intro hu
      have hnorm : ∀ i, ‖(u i : ℚ_[3])‖ = 1 := fun i => by
        fin_cases i
        · have h1 : ‖(u 0 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![3, 0, 0]).mp h3e0_L₂
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          have h2 : ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3, 0, 0] j) = ![3, 0, 0] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e0_L₂)
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          exact hunit_norm_one (u 0) h1 h2
        · have h1 : ‖(u 1 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![0, 3, 0]).mp h3e1_L₂
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          have h2 : ‖(((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![0, (((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3, 0] j) = ![0, 3, 0] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e1_L₂)
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          exact hunit_norm_one (u 1) h1 h2
        · have h1 : ‖(u 2 : ℚ_[3])‖ ≤ 1 := by
            have hm := (hu ![0, 0, 3]).mp h3e2_L₂
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          have h2 : ‖(((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
            have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
                ![0, 0, (((u 2)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3] j) = ![0, 0, 3] := by
              ext j; fin_cases j <;> simp
            have hm := (hu _).mpr (heq ▸ h3e2_L₂)
            exact hmul3_le _ (by simpa [mul_comm] using hm.2)
          exact hunit_norm_one (u 2) h1 h2
      have h1m10 : (![1, -1, 0] : Fin 3 → ℚ_[3]) ∈ L₂ := by
        refine ⟨fun i => by fin_cases i <;> simp, ?_⟩; simp
      have h10m1 : (![1, 0, -1] : Fin 3 → ℚ_[3]) ∈ L₂ := by
        refine ⟨fun i => by fin_cases i <;> simp, ?_⟩; simp
      have hm1 := (hu ![1, -1, 0]).mp h1m10
      have hm2 := (hu ![1, 0, -1]).mp h10m1
      refine ⟨hnorm, ?_, ?_⟩
      · simpa [sub_eq_add_neg] using hm1.2
      · simpa [sub_eq_add_neg] using hm2.2
    · intro hgood
      have hfwd : ∀ v : Fin 3 → ℚ_[3]ˣ, Good v →
          ∀ x ∈ L₂, (fun i => (v i : ℚ_[3]) * x i) ∈ L₂ := by
        intro v ⟨hvn, hv01, hv02⟩ x hx
        refine ⟨fun i => by rw [norm_mul, hvn i, one_mul]; exact hx.1 i, ?_⟩
        have heq : (v 0 : ℚ_[3]) * x 0 + (v 1 : ℚ_[3]) * x 1 + (v 2 : ℚ_[3]) * x 2 =
            ((v 0 : ℚ_[3]) * (x 0 + x 1 + x 2) + ((v 1 : ℚ_[3]) - (v 0 : ℚ_[3])) * x 1) +
              ((v 2 : ℚ_[3]) - (v 0 : ℚ_[3])) * x 2 := by ring
        rw [heq]
        refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
        · refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
          · rw [norm_mul, hvn 0, one_mul]; exact hx.2
          · rw [norm_mul, norm_sub_rev]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hx.1 1)).trans_lt hv01
        · rw [norm_mul, norm_sub_rev]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hx.1 2)).trans_lt hv02
      intro x
      refine ⟨hfwd u hgood x, fun hx => ?_⟩
      have hback := hfwd (fun i => (u i)⁻¹) (hGood_inv u hgood) _ hx
      convert hback using 1
      ext i
      simp
  have hsame : ∀ u : Fin 3 → ℚ_[3]ˣ, Related u L₁ L₁ ↔ Related u L₂ L₂ := fun u =>
    (hStab₁ u).trans (hStab₂ u).symm
  obtain ⟨u, hu⟩ := hmain 3 (by decide) 3 L₁ L₂ hFull₁ hFull₂ hsame
  have hu0_le : ‖(u 0 : ℚ_[3])‖ ≤ 1 := by
    have hm := (hu ![3, 0, 0]).mp h3e0_L₁
    exact hmul3_le _ (by simpa [mul_comm] using hm.2)
  have hu0_inv_le : ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
    have heq : (fun j : Fin 3 => (u j : ℚ_[3]) *
        ![(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * 3, 0, 0] j) = ![3, 0, 0] := by
      ext j; fin_cases j <;> simp
    have hm := (hu _).mpr (heq ▸ h3e0_L₂)
    exact hmul3_le _ (by simpa [mul_comm] using hm.2.1)
  have hu0_one : ‖(u 0 : ℚ_[3])‖ = 1 := hunit_norm_one (u 0) hu0_le hu0_inv_le
  have hu0_inv_one : ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ = 1 := by
    have hprod : ‖(u 0 : ℚ_[3])‖ * ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    rw [hu0_one, one_mul] at hprod
    exact hprod
  have h1m10 : (![1, -1, 0] : Fin 3 → ℚ_[3]) ∈ L₂ := by
    refine ⟨fun i => by fin_cases i <;> simp, ?_⟩; simp
  let w : Fin 3 → ℚ_[3] := ![(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]), -(((u 1)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]), 0]
  have huw : (fun j : Fin 3 => (u j : ℚ_[3]) * w j) = ![1, -1, 0] := by
    ext j
    fin_cases j <;> simp [w]
  have hw_L₁ : w ∈ L₁ := (hu w).mpr (huw ▸ h1m10)
  have hw0_lt : ‖(((u 0)⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ < 1 := by
    simpa [w] using hw_L₁.2.2
  linarith
