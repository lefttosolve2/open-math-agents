import OMAStatements.S_mo_366212

open Filter PowerSeries OMA.S_mo_366212

private abbrev R := ℕ → ℤ

private def evalCoordinate (j : ℕ) : PowerSeries R →+* PowerSeries ℤ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℕ => ℤ) j)

private noncomputable def A : Ideal (PowerSeries R) where
  carrier := {s | ∀ᶠ j in hyperfilter ℕ, evalCoordinate j s = 0}
  zero_mem' := by simp
  add_mem' := by
    intro s t hs ht
    filter_upwards [hs, ht] with j hj hk
    rw [map_add, hj, hk, add_zero]
  smul_mem' := by
    intro r s hs
    filter_upwards [hs] with j hj
    rw [smul_eq_mul, map_mul, hj, mul_zero]

private theorem A_prime : A.IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
  · intro h
    have hh : (1 : PowerSeries R) ∈ A := h ▸ Submodule.mem_top
    change (∀ᶠ j in hyperfilter ℕ, evalCoordinate j 1 = 0) at hh
    exact (by simpa using hh : (hyperfilter ℕ : Filter ℕ) = ⊥) |> NeBot.ne inferInstance
  · intro s t h
    change (∀ᶠ j in hyperfilter ℕ, evalCoordinate j (s * t) = 0) at h
    change (∀ᶠ j in hyperfilter ℕ, evalCoordinate j s = 0) ∨
      (∀ᶠ j in hyperfilter ℕ, evalCoordinate j t = 0)
    exact Ultrafilter.eventually_or.mp (by
      simpa only [map_mul, mul_eq_zero] using h)

private noncomputable def f (i : ℕ) : PowerSeries R := C (Pi.single i 1)

private theorem f_mem (i : ℕ) : f i ∈ A := by
  change ∀ᶠ j in hyperfilter ℕ, evalCoordinate j (f i) = 0
  have h : ∀ᶠ j in hyperfilter ℕ, j ≠ i :=
    hyperfilter_le_cofinite (eventually_cofinite_ne i)
  filter_upwards [h] with j hj
  simp [f, evalCoordinate, PowerSeries.map_C, Pi.single_eq_of_ne hj]

private theorem eval_sum (j : ℕ) : evalCoordinate j (seriesSum f) = X ^ j := by
  ext n
  rw [show coeff n (evalCoordinate j (seriesSum f)) =
      (∑ i ∈ Finset.range (n + 1), coeff (n - i) (f i)) j by
    simp [evalCoordinate, seriesSum, coeff_map]]
  rw [coeff_X_pow]
  change (Pi.evalRingHom (fun _ : ℕ => ℤ) j)
    (∑ i ∈ Finset.range (n + 1), coeff (n - i) (f i)) = _
  rw [map_sum]
  by_cases h : n = j
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single n]
    · simp [f, coeff_C]
    · intro i hi hne
      simp [f, coeff_C, apply_ite, Pi.single_eq_of_ne hne.symm]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hle : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    by_cases he : i = j
    · subst i
      simp [f, coeff_C, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle (Ne.symm h))]
    · simp [f, coeff_C, apply_ite, Pi.single_eq_of_ne (Ne.symm he)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366212.main) := by
  intro h
  have hX : (X : PowerSeries R) ∉ A := by
    change ¬ ∀ᶠ j in hyperfilter ℕ, evalCoordinate j X = 0
    simpa [evalCoordinate, PowerSeries.map_X, PowerSeries.X_ne_zero] using
      (NeBot.ne (inferInstance : NeBot (hyperfilter ℕ : Filter ℕ)))
  have hsum := h R A A_prime hX f f_mem
  change (∀ᶠ j in hyperfilter ℕ, evalCoordinate j (seriesSum f) = 0) at hsum
  have hj := hsum.exists
  obtain ⟨j, hj⟩ := hj
  exact (pow_ne_zero j PowerSeries.X_ne_zero) (eval_sum j ▸ hj)
