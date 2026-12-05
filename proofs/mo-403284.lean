import OMAStatements.S_mo_403284

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  let idx0 : Fin n := ⟨0, by omega⟩
  -- Since K is infinite and f is nonconstant, f takes two distinct values
  have hne_const : ∃ a b : Fin n → K, MvPolynomial.eval a f ≠ MvPolynomial.eval b f := by
    by_contra hall
    push_neg at hall
    have hconst : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
      apply MvPolynomial.funext
      intro x
      simpa using hall x 0
    exact hf (MvPolynomial.eval 0 f) hconst
  obtain ⟨a, b, hab⟩ := hne_const
  let c : Fin n → K := fun i => b i - a i
  let u : Fin n → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.C (a i) + MvPolynomial.C (c i) * (MvPolynomial.X idx0) ^ 2
  refine ⟨u, ?_⟩
  let L := AlgebraicClosure K
  let alg : K →+* L := algebraMap K L
  let v : MvPolynomial (Fin n) L :=
    MvPolynomial.map alg (MvPolynomial.eval₂Hom MvPolynomial.C u f)
  -- Univariate polynomial h(T) = f(a + c * T^2) in K[T]
  let g : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X) f
  let h : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X ^ 2) f
  have hcomp : h = g.comp (Polynomial.X ^ 2) := by
    have h1 : (Polynomial.compRingHom (Polynomial.X ^ 2 : Polynomial K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X)) =
        MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X ^ 2) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    exact (RingHom.congr_fun h1 f).symm
  have hg_eval0 : g.eval 0 = MvPolynomial.eval a f := by
    have h1 : (Polynomial.evalRingHom (0 : K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X)) =
        MvPolynomial.eval a := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    exact RingHom.congr_fun h1 f
  have hg_eval1 : g.eval 1 = MvPolynomial.eval b f := by
    have h1 : (Polynomial.evalRingHom (1 : K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X)) =
        MvPolynomial.eval b := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp [c]
    exact RingHom.congr_fun h1 f
  have hg_deg : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hg_eval0 hg_eval1
    simp only [Polynomial.eval_C] at hg_eval0 hg_eval1
    exact hab (hg_eval0.symm.trans hg_eval1)
  have hh_deg : 2 ≤ h.natDegree := by
    rw [hcomp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    omega
  let hL : Polynomial L := h.map alg
  have hhL_deg : 2 ≤ hL.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective alg.injective]
    exact hh_deg
  have hhL_ne0 : hL ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hhL_deg
    omega
  -- Embedding ψ : L[T] →+* MvPolynomial (Fin n) L and retraction ρ : MvPolynomial (Fin n) L →+* L[T]
  let ψ : Polynomial L →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X idx0)
  let ρ : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = idx0 then Polynomial.X else 0)
  have hρψ : ∀ p : Polynomial L, ρ (ψ p) = p := by
    intro p
    have hcomp1 : ρ.comp ψ = RingHom.id (Polynomial L) := by
      apply Polynomial.ringHom_ext
      · intro r; simp [ρ, ψ]
      · simp [ρ, ψ]
    exact RingHom.congr_fun hcomp1 p
  have hv_eq : v = ψ hL := by
    have h1 : (MvPolynomial.map alg).comp (MvPolynomial.eval₂Hom MvPolynomial.C u) =
        ψ.comp ((Polynomial.mapRingHom alg).comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X ^ 2))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ]
      · intro i; simp [u, ψ]
    exact RingHom.congr_fun h1 f
  have hnot_unit_of_deg : ∀ p : Polynomial L, 1 ≤ p.natDegree → ¬ IsUnit (ψ p) := by
    intro p hp hunit
    have hunit_p : IsUnit p := by
      rw [← hρψ p]
      exact hunit.map ρ
    have hdeg0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_p
    omega
  change v ≠ 0 ∧ ¬ IsUnit v ∧ ¬ Irreducible v
  refine ⟨?_, ?_, ?_⟩
  · intro hv0
    have : hL = 0 := by
      rw [← hρψ hL, ← hv_eq, hv0, map_zero]
    exact hhL_ne0 this
  · rw [hv_eq]
    exact hnot_unit_of_deg hL (by omega)
  · rw [hv_eq]
    have hdeg_pos : hL.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hhL_ne0]
      exact_mod_cast (by omega : hL.natDegree ≠ 0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root hL hdeg_pos
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq_ne0 : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hhL_ne0 hq
    have hlin_ne0 : (Polynomial.X - Polynomial.C r : Polynomial L) ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hq_deg : 1 ≤ q.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hlin_ne0 hq_ne0, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    intro hirr
    have hmul : ψ hL = ψ (Polynomial.X - Polynomial.C r) * ψ q := by
      rw [hq, map_mul]
    rw [hmul] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h1 | h2
    · exact hnot_unit_of_deg (Polynomial.X - Polynomial.C r) (by rw [Polynomial.natDegree_X_sub_C]) h1
    · exact hnot_unit_of_deg q hq_deg h2
