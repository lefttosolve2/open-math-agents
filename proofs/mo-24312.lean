import OMAStatements.S_mo_24312

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24312.main) := by
  intro hmain
  let e : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have he0 : (0 : Fin 1 →₀ ℕ) ≠ e := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (by simpa [e] using congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h)
  have hanti : Finset.HasAntidiagonal.antidiagonal e = {(0, e), (e, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hab => ?_, fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    have h0 : a 0 + b 0 = 1 := by simpa [e] using congr_arg (fun f : Fin 1 →₀ ℕ => f 0) hab
    have hfe : ∀ f : Fin 1 →₀ ℕ, (f 0 = 0 → f = 0) ∧ (f 0 = 1 → f = e) := fun f =>
      ⟨fun h => Finsupp.ext fun i => by fin_cases i; exact h,
       fun h => Finsupp.ext fun i => by fin_cases i; simpa [e] using h⟩
    rcases (by omega : (a 0 = 0 ∧ b 0 = 1) ∨ (a 0 = 1 ∧ b 0 = 0)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(hfe a).1 ha, (hfe b).2 hb⟩
    · exact Or.inr ⟨(hfe a).2 ha, (hfe b).1 hb⟩
  let h : MvPowerSeries (Fin 1) (ZMod 4) →ₐ[ZMod 4] MvPowerSeries (Fin 0) (ZMod 4) :=
    { toFun := fun f => MvPowerSeries.C (MvPowerSeries.coeff 0 f + 2 * MvPowerSeries.coeff e f)
      map_one' := by rw [MvPowerSeries.coeff_zero_one, MvPowerSeries.coeff_one, if_neg he0.symm, mul_zero, add_zero, map_one]
      map_mul' := fun f g => by
        rw [← map_mul]; congr 1
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, hanti,
          Finset.sum_singleton, Finset.sum_pair (fun hp => he0 (Prod.mk.inj hp).1)]
        have h4 : (2 : ZMod 4) * 2 = 0 := by decide
        linear_combination -(MvPowerSeries.coeff e f * MvPowerSeries.coeff e g) * h4
      map_zero' := by simp only [map_zero, mul_zero, add_zero]
      map_add' := fun f g => by rw [← map_add]; congr 1; simp only [map_add]; ring
      commutes' := fun r => by
        change MvPowerSeries.C (MvPowerSeries.coeff 0 (MvPowerSeries.C r) + 2 * MvPowerSeries.coeff e (MvPowerSeries.C r)) = MvPowerSeries.C r
        rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_C_of_ne_zero he0.symm, mul_zero, add_zero] }
  have hadic : OMA.S_mo_24312.AdicContinuous h := fun _ => ⟨2, fun f hf d _ => by
    change MvPowerSeries.coeff d (MvPowerSeries.C (MvPowerSeries.coeff 0 f + 2 * MvPowerSeries.coeff e f)) = 0
    rw [hf 0 (by rw [map_zero]; exact Nat.zero_lt_two),
      hf e (by dsimp only [e]; rw [Finsupp.degree_single]; exact Nat.one_lt_two),
      mul_zero, add_zero, map_zero, map_zero]⟩
  have hX := hmain (ZMod 4) 1 0 h hadic 0
  change MvPowerSeries.constantCoeff (MvPowerSeries.C
    (MvPowerSeries.coeff 0 (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod 4)) +
      2 * MvPowerSeries.coeff e (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod 4)))) = 0 at hX
  dsimp only [e] at hX
  rw [MvPowerSeries.constantCoeff_C, MvPowerSeries.coeff_zero_X,
    MvPowerSeries.coeff_index_single_self_X, zero_add, mul_one] at hX
  exact (by decide : (2 : ZMod 4) ≠ 0) hX
