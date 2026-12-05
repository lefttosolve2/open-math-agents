import OMAStatements.S_mo_127212

open OMA.S_mo_127212

open MvPolynomial

private theorem fiber_surjective {p : ℕ} (hp : p.Prime) : Function.Surjective (toFiber p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact MvPolynomial.map_surjective _ ZMod.intCast_surjective

private theorem fiber_ker_le {p : ℕ} {P : Ideal ZXY}
    (h : P.comap MvPolynomial.C = Ideal.span {(p : ℤ)}) :
    RingHom.ker (toFiber p) ≤ P := by
  classical
  intro f hf
  have hf' : toFiber p f = 0 := RingHom.mem_ker.mp hf
  rw [MvPolynomial.as_sum f]
  apply P.sum_mem
  intro k _
  rw [← mul_one (f.coeff k), ← MvPolynomial.C_mul_monomial]
  apply Ideal.mul_mem_right
  change f.coeff k ∈ P.comap MvPolynomial.C
  rw [h, Ideal.mem_span_singleton]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hk := congrArg (MvPolynomial.coeff k) hf'
  simpa [toFiber, MvPolynomial.coeff_map] using hk

private theorem finite_maximal_contraction (I : Ideal ZXY) [Module.Finite ℤ (ZXY ⧸ I)]
    (P : Ideal ZXY) [P.IsMaximal] (hIP : I ≤ P) :
    (P.comap MvPolynomial.C).IsMaximal := by
  let q := Ideal.Quotient.mk I
  have hk : RingHom.ker q ≤ P := Ideal.mk_ker.trans_le hIP
  let J := P.map q
  letI : J.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hk
  have hJ : J.comap q = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_of_le_left hk]
  have he : q.comp (MvPolynomial.C : ℤ →+* ZXY) = algebraMap ℤ (ZXY ⧸ I) := by
    ext
    simp
  rw [← hJ, Ideal.comap_comap, he]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal J

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hP
      letI : P.IsPrime := hP
      have hC : (P.comap MvPolynomial.C).IsPrime := Ideal.comap_isPrime _ _
      rcases Ideal.isPrime_int_iff.mp hC with hb | ⟨p, hp, hPp⟩
      · let S := (nonZeroDivisors ℤ).map (MvPolynomial.C : ℤ →+* ZXY)
        letI := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℤ) (S := ℚ)
        have hd : Disjoint (S : Set ZXY) (P : Set ZXY) := by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hxP
          have hz : x ∈ P.comap MvPolynomial.C := hxP
          rw [hb, Ideal.mem_bot] at hz
          exact nonZeroDivisors.ne_zero hx hz
        have ht : toGeneric = algebraMap ZXY (MvPolynomial (Fin 2) ℚ) :=
          MvPolynomial.algebraMap_def.symm
        rw [ht]
        refine Or.inl ⟨P.map _, IsLocalization.isPrime_of_isPrime_disjoint S _ P hP hd, ?_⟩
        exact IsLocalization.under_map_of_isPrime_disjoint S _ hP hd
      · have hk := fiber_ker_le hPp
        have hs := fiber_surjective hp
        refine Or.inr ⟨p, hp, P.map (toFiber p), Ideal.map_isPrime_of_surjective hs hk, ?_⟩
        rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩)
      · exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ hJ
      · exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ hJ
  · intro I _ P
    constructor
    · rintro ⟨hIP, hP⟩
      letI : P.IsMaximal := hP
      have hC := finite_maximal_contraction I P hIP
      have hCb : P.comap MvPolynomial.C ≠ ⊥ := by
        intro he
        have hprop : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ :=
          Ideal.span_singleton_ne_top (by rw [Int.isUnit_iff]; norm_num)
        have he2 : P.comap MvPolynomial.C = Ideal.span {(2 : ℤ)} :=
          hC.eq_of_le hprop (he.symm ▸ bot_le)
        have h2 : (2 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := Ideal.subset_span (by simp)
        rw [← he2, he, Ideal.mem_bot] at h2
        omega
      obtain ⟨p, hp, hPp⟩ := (Ideal.isPrime_int_iff.mp hC.isPrime).resolve_left hCb
      have hk := fiber_ker_le hPp
      have hs := fiber_surjective hp
      refine ⟨p, hp, P.map (toFiber p), Ideal.IsMaximal.map_of_surjective_of_ker_le hs hk,
        Ideal.map_mono hIP, ?_⟩
      rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]
    · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
      letI : J.IsMaximal := hJ
      exact ⟨(Ideal.map_le_iff_le_comap).mp hIJ,
        Ideal.comap_isMaximal_of_surjective _ (fiber_surjective hp)⟩
