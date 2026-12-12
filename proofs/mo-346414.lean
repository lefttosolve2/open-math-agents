import OMAStatements.S_mo_346414

open MvPolynomial

private theorem pointExists {m : ℕ} {I : Ideal (MvPolynomial (Fin m) ℂ)}
    (h : I ≠ ⊤) : (zeroLocus ℂ I).Nonempty := by
  by_contra he
  apply h
  apply Ideal.radical_eq_top.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  apply top_unique
  intro q _
  exact mem_vanishingIdeal_iff.mpr fun z hz => (he ⟨z, hz⟩).elim

private theorem properKer {m : ℕ} (z : Fin m → ℂ) :
    RingHom.ker (aeval (R := ℂ) z) ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin m) ℂ) ∈ RingHom.ker (aeval (R := ℂ) z) := by
    rw [h]
    trivial
  simpa using RingHom.mem_ker.mp h1

theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  let I := Ideal.span (Set.range p)
  have locus : {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} = zeroLocus ℂ I := by
    ext z
    change (∀ k, eval z (p k) = 0) ↔ _
    rw [mem_zeroLocus_iff]
    constructor
    · intro h
      have sub : I ≤ RingHom.ker (aeval (R := ℂ) z) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact RingHom.mem_ker.mpr (by rw [aeval_eq_eval]; exact h k)
      exact fun q hq => RingHom.mem_ker.mp (sub hq)
    · intro h k
      rw [← aeval_eq_eval]
      exact h _ (Ideal.subset_span (Set.mem_range_self k))
  rw [locus]
  have substEval (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
      (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
      aeval x (φ q) = aeval (fun i => eval x (φ (X i))) q := by
    have e : (aeval x).comp φ = aeval (fun i => eval x (φ (X i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_eq_eval]
    exact DFunLike.congr_fun e q
  constructor
  · rintro ⟨Z, hZ⟩
    let φ := bind₁ Z
    have ev (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
        aeval x (φ q) = aeval (fun i => eval x (Z i)) q := by
      simpa only [φ, aeval_eq_eval] using aeval_bind₁ x Z q
    refine ⟨φ, ?_, ?_⟩
    · change RingHom.ker φ = I.radical
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZ]
      ext q
      rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
      constructor
      · rintro h _ ⟨x, rfl⟩
        rw [← ev, h, map_zero]
      · intro h
        apply MvPolynomial.funext
        intro x
        rw [map_zero, ← aeval_eq_eval, ev]
        exact h _ (Set.mem_range_self x)
    · intro J hIJ hJ
      obtain ⟨z, hz⟩ := pointExists hJ
      have hzI : z ∈ zeroLocus ℂ I :=
        mem_zeroLocus_iff.mpr fun q hq => mem_zeroLocus_iff.mp hz q (hIJ hq)
      rw [hZ] at hzI
      obtain ⟨x, rfl⟩ := hzI
      have sub : Ideal.map φ J ≤ RingHom.ker (aeval (R := ℂ) x) := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro q hq
        apply Ideal.mem_comap.mpr
        apply RingHom.mem_ker.mpr
        rw [ev]
        exact mem_zeroLocus_iff.mp hz q hq
      exact fun e => properKer x (top_unique (e ▸ sub))
  · rintro ⟨φ, hk, hp⟩
    refine ⟨fun i => φ (X i), ?_⟩
    ext z
    constructor
    · intro hz
      have sub : I ≤ RingHom.ker (aeval (R := ℂ) z) :=
        fun q hq => RingHom.mem_ker.mpr (mem_zeroLocus_iff.mp hz q hq)
      obtain ⟨x, hx⟩ := pointExists (hp _ sub (properKer z))
      refine ⟨x, ?_⟩
      funext i
      have hi : X i - C (z i) ∈ RingHom.ker (aeval (R := ℂ) z) := by
        simp [RingHom.mem_ker]
      have he := mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem φ hi)
      rw [substEval, map_sub, aeval_X, aeval_C] at he
      exact sub_eq_zero.mp he
    · rintro ⟨x, rfl⟩
      apply mem_zeroLocus_iff.mpr
      intro q hq
      have h : q ∈ RingHom.ker φ := hk.symm ▸ Ideal.le_radical hq
      rw [← substEval, RingHom.mem_ker.mp h, map_zero]
