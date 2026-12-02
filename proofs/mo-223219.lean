import OMAStatements.S_mo_223219
import Mathlib

open OMA.S_mo_223219

private lemma not_fd : ¬ FiniteDimensional ℂ H := by
  intro hfd
  let v : ℕ → H := fun i => lp.single 2 i (1 : ℂ)
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (fun f : H => (f : ℕ → ℂ) i) hg
    simp only [v, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
      lp.coeFn_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [lp.single_apply_self] using h
    · intro j _ hji
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) (Ne.symm hji)]
      simp
    · intro hi'
      exact absurd hi hi'
  have := hli.finite
  exact not_finite ℕ

private lemma ess_smul_one (c : ℝ) :
    essSpectrum ((c : ℂ) • (1 : H →L[ℂ] H)) = {c} := by
  ext r
  simp only [essSpectrum, Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hT : (c : ℂ) • (1 : H →L[ℂ] H) - (r : ℂ) • (1 : H →L[ℂ] H) =
      ((c - r : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← sub_smul]; push_cast; rfl
  rw [hT]
  constructor
  · intro hnf
    by_contra hrc
    apply hnf
    have hne : ((c - r : ℝ) : ℂ) ≠ 0 := by
      have : c - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrc)
      exact_mod_cast this
    set T : H →L[ℂ] H := ((c - r : ℝ) : ℂ) • (1 : H →L[ℂ] H) with hTdef
    have hTx : ∀ x : H, T x = ((c - r : ℝ) : ℂ) • x := by intro x; simp [hTdef]
    have hker : LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have : ((c - r : ℝ) : ℂ) • x = 0 := by rw [← hTx]; exact hx
      exact (smul_eq_zero.mp this).resolve_left hne
    have hsurj : ∀ y : H, T (((c - r : ℝ) : ℂ)⁻¹ • y) = y := by
      intro y; rw [hTx, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hrange : LinearMap.range (T : H →ₗ[ℂ] H) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y; exact ⟨_, hsurj y⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hker]; infer_instance
    · have : Set.range T = Set.univ := Set.eq_univ_of_forall fun y => ⟨_, hsurj y⟩
      rw [this]; exact isClosed_univ
    · haveI : Subsingleton (H ⧸ LinearMap.range (T : H →ₗ[ℂ] H)) :=
        Submodule.Quotient.subsingleton_iff.mpr hrange
      infer_instance
  · intro hrc hf
    subst hrc
    simp only [sub_self, Complex.ofReal_zero, zero_smul] at hf
    obtain ⟨hk, -, -⟩ := hf
    apply not_fd
    have hker : LinearMap.ker ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊤ := by
      ext x; simp
    rw [hker] at hk
    exact LinearEquiv.finiteDimensional (Submodule.topEquiv)

theorem OMA.solution : type_of% @OMA.S_mo_223219.main := by
  intro h
  let J : ℝ → (H →L[ℂ] H) := fun t => ((1 - 2 * t : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  let a : ℝ → ℝ := fun t => 1 - 2 * t
  have hcont : Continuous J := by
    simp only [J]
    fun_prop
  have hsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (J t) := by
    intro t _
    simp only [J]
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint, Complex.conj_ofReal]) (IsSelfAdjoint.one _)
  have hess : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ a t ∧ essSpectrum (J t) = Set.Icc (a t) (a t) := by
    intro t _
    refine ⟨le_rfl, ?_⟩
    rw [Set.Icc_self]
    exact ess_smul_one _
  have hbdd1 : BddBelow (a '' Set.Icc 0 1) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only [a]; linarith [ht.2]
  have hbdd2 : BddAbove (a '' Set.Icc 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only [a]; linarith [ht.1]
  have key := h J a a hcont hsa hess hbdd1 hbdd2
  have hint : (∫ t in (0 : ℝ)..1, J t) = ((0 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    simp only [J]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal]
    congr 2
    have h2 : ∫ x in (0 : ℝ)..1, (1 - 2 * x) = 0 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => 2 * x)
        intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
    exact h2
  rw [hint, ess_smul_one] at key
  have h1 : (1 : ℝ) ∈ Set.Icc (sInf (a '' Set.Icc 0 1)) (sSup (a '' Set.Icc 0 1)) := by
    have hmem : (1 : ℝ) ∈ a '' Set.Icc 0 1 := ⟨0, by simp, by simp [a]⟩
    exact ⟨csInf_le hbdd1 hmem, le_csSup hbdd2 hmem⟩
  rw [← key] at h1
  norm_num at h1
