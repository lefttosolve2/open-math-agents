import OMAStatements.S_mo_326237

open OMA.S_mo_326237 Filter

private lemma exists_sq_complex (z : ℂ) : ∃ w : ℂ, w * w = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  exact ⟨w, by simpa [sq] using hw⟩

private lemma not_X_mul_sq_eq_sq {F σ : Type*} [CommRing F] [IsDomain F] (i : σ)
    (A B : MvPolynomial σ F) (hB : B ≠ 0) : A * A ≠ MvPolynomial.X i * (B * B) := by
  classical
  intro h
  let e1 : σ ≃ Option {j : σ // j ≠ i} :=
    { toFun := fun j => if hj : j = i then none else some ⟨j, hj⟩
      invFun := fun o => match o with | none => i | some x => x.1
      left_inv := fun j => by by_cases hj : j = i <;> simp [hj]
      right_inv := fun o => by cases o with | none => simp | some x => simp [x.2] }
  let φ : MvPolynomial σ F ≃+* Polynomial (MvPolynomial {j : σ // j ≠ i} F) :=
    (MvPolynomial.renameEquiv F e1).trans (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i})
  have hφ := congrArg φ h
  simp only [map_mul] at hφ
  have hXi : φ (MvPolynomial.X i) = Polynomial.X := by
    simp [φ, e1]
  rw [hXi] at hφ
  have hB' : φ B ≠ 0 := fun h0 => hB (φ.injective (by simpa using h0))
  have hA' : φ A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hφ
    exact mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hB' hB') hφ.symm
  have hd := congrArg Polynomial.natDegree hφ
  rw [Polynomial.natDegree_mul hA' hA',
    Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hB' hB'),
    Polynomial.natDegree_X, Polynomial.natDegree_mul hB' hB'] at hd
  omega

private lemma alg_indep_no_sqrt {F K : Type*} [CommRing F] [IsDomain F] [CommRing K] [Algebra F K]
    {σ : Type*} {x : σ → K} (hind : AlgebraicIndependent F x) (i : σ)
    (A B : MvPolynomial σ F) (hB : MvPolynomial.aeval x B ≠ 0)
    (h : MvPolynomial.aeval x A * MvPolynomial.aeval x A =
      x i * (MvPolynomial.aeval x B * MvPolynomial.aeval x B)) : False := by
  have hpoly : MvPolynomial.aeval x (A * A) =
      MvPolynomial.aeval x (MvPolynomial.X i * (B * B)) := by
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X]
    exact h
  have hEq : A * A = MvPolynomial.X i * (B * B) :=
    (algebraicIndependent_iff_injective_aeval.mp hind) hpoly
  have hBne : B ≠ 0 := fun h0 => hB (by rw [h0, map_zero])
  exact not_X_mul_sq_eq_sq i A B hBne hEq

private lemma mem_adjoin_exists_div {F K : Type*} [Field F] [Field K] [Algebra F K]
    (s : Set K) (y : K) (hy : y ∈ IntermediateField.adjoin F s) :
    ∃ (A B : MvPolynomial s F),
      MvPolynomial.aeval ((↑) : s → K) B ≠ 0 ∧
      y = MvPolynomial.aeval ((↑) : s → K) A / MvPolynomial.aeval ((↑) : s → K) B := by
  let S : IntermediateField F K :=
    { carrier := {z | ∃ A B : MvPolynomial s F,
        MvPolynomial.aeval ((↑) : s → K) B ≠ 0 ∧
        z = MvPolynomial.aeval ((↑) : s → K) A / MvPolynomial.aeval ((↑) : s → K) B}
      mul_mem' := by
        rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
        refine ⟨A1 * A2, B1 * B2, by simp [hB1, hB2], by simp [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
        refine ⟨A1 * B2 + A2 * B1, B1 * B2, by simp [hB1, hB2], ?_⟩
        simp only [map_add, map_mul]
        rw [div_add_div _ _ hB1 hB2]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨A, B, hB, rfl⟩
        by_cases hA : MvPolynomial.aeval ((↑) : s → K) A = 0
        · refine ⟨0, 1, by simp, by simp [hA]⟩
        · exact ⟨B, A, hA, by simp [inv_div]⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩ }
  have hsS : s ≤ (S : Set K) := fun x hx =>
    ⟨MvPolynomial.X ⟨x, hx⟩, 1, by simp, by simp⟩
  have hle : IntermediateField.adjoin F s ≤ S :=
    IntermediateField.adjoin_le_iff.mpr hsS
  exact hle hy

private lemma adjoin_top_nonempty {F K : Type*} [Field F] [Field K] [Algebra F K]
    (h_ne : ∃ α : K, ∀ c : F, α ≠ algebraMap F K c)
    (s : Set K) (hadj : IntermediateField.adjoin F s = ⊤) : s.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rcases h_ne with ⟨α, hαne⟩
  have hα : α ∈ IntermediateField.adjoin F s := by rw [hadj]; exact IntermediateField.mem_top
  rw [hemp, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hα
  rcases hα with ⟨c, hc⟩
  exact hαne c hc.symm

private lemma not_purely_transcendental_abstract (F K : Type) [Field F] [Field K] [Algebra F K]
    (h_ne : ∃ α : K, ∀ c : F, α ≠ algebraMap F K c)
    (h_sqrt : ∀ t : K, ∃ y : K, y * y = t) :
    ¬ ∃ s : Set K, AlgebraicIndependent F ((↑) : s → K) ∧ IntermediateField.adjoin F s = ⊤ := by
  rintro ⟨s, hind, hadj⟩
  obtain ⟨t, ht⟩ := adjoin_top_nonempty h_ne s hadj
  obtain ⟨y, hy2⟩ := h_sqrt t
  have hy_mem : y ∈ IntermediateField.adjoin F s := by rw [hadj]; exact IntermediateField.mem_top
  obtain ⟨A, B, hB, hyeq⟩ := mem_adjoin_exists_div s y hy_mem
  have h1 : MvPolynomial.aeval ((↑) : s → K) A * MvPolynomial.aeval ((↑) : s → K) A =
      t * (MvPolynomial.aeval ((↑) : s → K) B * MvPolynomial.aeval ((↑) : s → K) B) := by
    rw [← hy2, hyeq]
    field_simp [hB]
  exact alg_indep_no_sqrt hind ⟨t, ht⟩ A B hB h1

private lemma germ_exists_nonconst (U : Ultrafilter ℕ)
    (hU_cof : (U : Filter ℕ) ≤ Filter.cofinite) :
    ∃ α : (U : Filter ℕ).Germ ℂ, ∀ c : ℂ, α ≠ diag ℂ U c := by
  refine ⟨((fun n : ℕ => (n : ℂ)) : Filter.Germ (U : Filter ℕ) ℂ), fun c hαc => ?_⟩
  have hev : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ℂ) = c := Filter.Germ.coe_eq.mp hαc
  have hfin : {n : ℕ | (n : ℂ) = c}.Finite :=
    Set.Subsingleton.finite (fun _ hm _ hn => Nat.cast_injective (hm.trans hn.symm))
  have hcompl : {n : ℕ | (n : ℂ) = c}ᶜ ∈ (U : Filter ℕ) :=
    hU_cof (Filter.mem_cofinite.mpr (by simpa using hfin))
  have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
    have h := Filter.inter_mem hev hcompl
    rwa [Set.inter_compl_self] at h
  exact Filter.empty_notMem _ hempty

private lemma germ_exists_sqrt (U : Ultrafilter ℕ) (t : (U : Filter ℕ).Germ ℂ) :
    ∃ y : (U : Filter ℕ).Germ ℂ, y * y = t := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep t
  let g : ℕ → ℂ := fun n => Classical.choose (exists_sq_complex (f n))
  have hg : ∀ n, g n * g n = f n := fun n => Classical.choose_spec (exists_sq_complex (f n))
  refine ⟨(g : Filter.Germ (U : Filter ℕ) ℂ), ?_⟩
  change ((fun n => g n * g n : ℕ → ℂ) : Filter.Germ (U : Filter ℕ) ℂ) = _
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall hg)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro hmain
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hPT := hmain ℂ ℕ U
  exact @not_purely_transcendental_abstract ℂ ((U : Filter ℕ).Germ ℂ) _ _ (diag ℂ U).toAlgebra
    (germ_exists_nonconst U (Ultrafilter.of_le Filter.cofinite))
    (germ_exists_sqrt U) hPT
