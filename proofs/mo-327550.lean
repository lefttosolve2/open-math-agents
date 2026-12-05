import OMAStatements.S_mo_327550

open CategoryTheory AlgebraicGeometry

universe u

theorem OMA.gen327 {A : Type u} [CommRing A] [IsDomain A] (hdim : ringKrullDim A = 1)
    (P : Ideal A) [hP : P.IsMaximal]
    (hs : ∀ s : Finset A, (↑s : Set A) ⊆ P → ∃ Q : Ideal A, Q.IsPrime ∧ Q ≠ P ∧ (↑s : Set A) ⊆ Q) :
    ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsAffine Y → ringKrullDim Γ(Y, ⊤) = 1 → Mono f →
        ConnectedSpace X → IsAffine X) := by
  classical
  intro H
  let pt : PrimeSpectrum A := ⟨P, hP.isPrime⟩
  have hcl : IsClosed ({pt} : Set (PrimeSpectrum A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal pt).2 hP
  let U : (Spec (CommRingCat.of A)).Opens := ⟨({pt}ᶜ : Set (PrimeSpectrum A)), hcl.isOpen_compl⟩
  have h1 : ringKrullDim Γ(Spec (CommRingCat.of A), ⊤) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv]
    exact hdim
  obtain ⟨Q0, hQ0, hQ0P, -⟩ := hs ∅ (by simp)
  have hUirr : IsIrreducible (({pt}ᶜ : Set (PrimeSpectrum A))) :=
    ⟨⟨⟨Q0, hQ0⟩, fun h => hQ0P (congrArg PrimeSpectrum.asIdeal h)⟩,
      (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.open_subset hcl.isOpen_compl
        (Set.subset_univ _)⟩
  have : ConnectedSpace U.toScheme := by
    have := isConnected_iff_connectedSpace.mp hUirr.isConnected
    exact this
  have hA := H U.ι inferInstance h1 inferInstance inferInstance
  have hc : IsCompact (({pt}ᶜ : Set (PrimeSpectrum A))) := by
    have : CompactSpace U.toScheme := inferInstance
    exact isCompact_iff_compactSpace.mpr this
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun f : P => (PrimeSpectrum.basicOpen (f : A) : Set (PrimeSpectrum A)))
    (fun _ => (PrimeSpectrum.basicOpen _).isOpen) (by
      intro x hx
      have hxP : ¬ P ≤ x.asIdeal := by
        intro hle
        apply hx
        have := hP.eq_of_le x.isPrime.ne_top hle
        show x = pt
        ext1; exact this.symm
      obtain ⟨f, hfP, hfx⟩ := Set.not_subset.mp hxP
      exact Set.mem_iUnion.mpr ⟨⟨f, hfP⟩, hfx⟩)
  obtain ⟨Q, hQ, hQP, hsQ⟩ := hs (t.image Subtype.val) (by
    intro a ha
    simp only [Finset.coe_image, Set.mem_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact b.2)
  have hmem : (⟨Q, hQ⟩ : PrimeSpectrum A) ∈ ({pt}ᶜ : Set (PrimeSpectrum A)) :=
    fun h => hQP (congrArg PrimeSpectrum.asIdeal h)
  have := ht hmem
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hi, hiQ⟩ := this
  exact hiQ (hsQ (by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩))


noncomputable section

abbrev OMA.R327 := AddMonoidAlgebra ℂ ℚ≥0

def OMA.ψ327 (N : ℕ) : Multiplicative ℚ≥0 →* ℂ where
  toFun q := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * ((Multiplicative.toAdd q : ℚ≥0) : ℂ)))
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.exp_add]; congr 1; simp [NNRat.cast_add]; ring

def OMA.χ327 (N : ℕ) : OMA.R327 →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (OMA.ψ327 N)

theorem OMA.χ327_agree (N : ℕ) (f : OMA.R327)
    (hf : ∀ q ∈ f.coeff.support, ∃ m : ℕ, (N : ℚ≥0) * q = m) :
    OMA.χ327 N f = OMA.χ327 0 f := by
  unfold OMA.χ327
  rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.lift_apply]
  apply Finsupp.sum_congr
  intro q hq
  obtain ⟨m, hm⟩ := hf q hq
  congr 1
  simp only [OMA.ψ327, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Nat.cast_zero, zero_mul, mul_zero, Complex.exp_zero]
  have : ((N : ℂ) * ((q : ℚ≥0) : ℂ)) = (m : ℂ) := by
    have := congrArg (fun x : ℚ≥0 => (x : ℂ)) hm
    simpa [NNRat.cast_mul] using this
  rw [this]
  have := Complex.exp_nat_mul_two_pi_mul_I m
  rw [← this]; congr 1; ring

theorem OMA.χ327_single (N : ℕ) (q : ℚ≥0) (c : ℂ) :
    OMA.χ327 N (AddMonoidAlgebra.single q c) =
      c * Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ))) := by
  unfold OMA.χ327
  rw [AddMonoidAlgebra.lift_single]
  simp [OMA.ψ327]

theorem OMA.χ327_half (N : ℕ) (hN : 1 ≤ N) :
    OMA.χ327 N (AddMonoidAlgebra.single (1 / (2 * N) : ℚ≥0) 1) = -1 := by
  rw [OMA.χ327_single]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have : 2 * Real.pi * Complex.I * ((N : ℂ) * (((1 / (2 * N) : ℚ≥0)) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_pi_mul_I]; ring

theorem OMA.χ327_zero (q : ℚ≥0) (c : ℂ) :
    OMA.χ327 0 (AddMonoidAlgebra.single q c) = c := by
  rw [OMA.χ327_single]; simp

theorem OMA.dim327 : ringKrullDim OMA.R327 = 1 := by
  classical
  let x : OMA.R327 := AddMonoidAlgebra.single 1 1
  let φ : Polynomial ℂ →ₐ[ℂ] OMA.R327 := Polynomial.aeval x
  let _ : Algebra (Polynomial ℂ) OMA.R327 := φ.toRingHom.toAlgebra
  have hmap : ∀ p, algebraMap (Polynomial ℂ) OMA.R327 p = Polynomial.aeval x p := fun p => rfl
  have hint : ∀ y : OMA.R327, IsIntegral (Polynomial ℂ) y := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact isIntegral_zero
    | add a b ha hb => exact ha.add hb
    | single q c =>
      have h1 : AddMonoidAlgebra.single q c =
          algebraMap (Polynomial ℂ) OMA.R327 (Polynomial.C c) * AddMonoidAlgebra.single q 1 := by
        rw [hmap, Polynomial.aeval_C, ← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [h1]
      refine (isIntegral_algebraMap).mul ?_
      refine IsIntegral.of_pow (n := q.den) q.den_pos ?_
      have : (AddMonoidAlgebra.single q (1:ℂ)) ^ q.den =
          algebraMap (Polynomial ℂ) OMA.R327 (Polynomial.X ^ q.num) := by
        rw [hmap, Polynomial.aeval_X_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow]
        congr 1
        · rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, NNRat.den_mul_eq_num]
        · simp
      rw [this]; exact isIntegral_algebraMap
  have : Algebra.IsIntegral (Polynomial ℂ) OMA.R327 := ⟨hint⟩
  have hle : Ring.KrullDimLE 1 OMA.R327 := by
    rw [Ring.krullDimLE_one_iff]
    intro I hI
    by_cases hb : I = ⊥
    · left; rw [hb, IsDomain.minimalPrimes_eq_singleton_bot]; rfl
    · right
      obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      have hne := Ideal.comap_ne_bot_of_integral_mem hy0 hyI (hint y)
      have : (I.comap (algebraMap (Polynomial ℂ) OMA.R327)).IsPrime := Ideal.comap_isPrime _ _
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap I (IsPrime.to_maximal_ideal hne)
  have hnot : ¬ Ring.KrullDimLE 0 OMA.R327 := by
    intro h
    have hbot : (⊥ : Ideal OMA.R327).IsMaximal := Ideal.isMaximal_of_isPrime ⊥
    have hker : RingHom.ker (OMA.χ327 0) ≠ ⊤ := by
      intro h'
      have : (1 : OMA.R327) ∈ RingHom.ker (OMA.χ327 0) := h' ▸ Submodule.mem_top
      simp at this
    have heq := hbot.eq_of_le hker bot_le
    have hmem : AddMonoidAlgebra.single (1 / (2 * ((1 : ℕ) : ℚ≥0))) (1 : ℂ) - 1 ∈ RingHom.ker (OMA.χ327 0) := by
      rw [RingHom.mem_ker, map_sub, map_one, OMA.χ327_zero, sub_self]
    rw [← heq] at hmem
    have h0 := congrArg (OMA.χ327 1) ((Submodule.mem_bot _).mp hmem)
    rw [map_sub, map_one, map_zero] at h0
    rw [OMA.χ327_half 1 le_rfl] at h0
    norm_num at h0
  rw [Ring.krullDimLE_iff] at hle hnot
  revert hle hnot
  generalize ringKrullDim OMA.R327 = d
  intro hle hnot
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le hnot
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd hle (by decide)
    | coe n =>
      have h1 : n ≤ 1 := by exact_mod_cast hle
      have h2 : ¬ n ≤ 0 := fun h => hnot (by exact_mod_cast h)
      have : n = 1 := by omega
      subst this; rfl

theorem OMA.fin327 (s : Finset OMA.R327) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ f ∈ s, OMA.χ327 N f = OMA.χ327 0 f := by
  classical
  refine ⟨∏ f ∈ s, ∏ q ∈ f.coeff.support, q.den, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun f _ =>
      Finset.prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne')
  · intro f hf
    apply OMA.χ327_agree
    intro q hq
    have hd : q.den ∣ ∏ f ∈ s, ∏ q ∈ f.coeff.support, q.den :=
      (Finset.dvd_prod_of_mem _ hq).trans (Finset.dvd_prod_of_mem _ hf)
    obtain ⟨k, hk⟩ := hd
    refine ⟨k * q.num, ?_⟩
    rw [hk]; push_cast
    rw [mul_comm (q.den : ℚ≥0) k, mul_assoc, NNRat.den_mul_eq_num]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := by
  classical
  let e : ULift OMA.R327 ≃+* OMA.R327 := ULift.ringEquiv
  let χ : ℕ → ULift OMA.R327 →+* ℂ := fun N => (OMA.χ327 N).toRingHom.comp e.toRingHom
  have hχ : ∀ N a, χ N a = OMA.χ327 N (e a) := fun _ _ => rfl
  have hsurj : Function.Surjective (χ 0) := fun c =>
    ⟨ULift.up (AddMonoidAlgebra.single 0 c), by rw [hχ]; exact OMA.χ327_zero 0 c⟩
  have : IsDomain (ULift OMA.R327) := MulEquiv.isDomain OMA.R327 e.toMulEquiv
  have hP : (RingHom.ker (χ 0)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  refine OMA.gen327 (A := ULift OMA.R327) ?_ (RingHom.ker (χ 0)) ?_
  · rw [ringKrullDim_eq_of_ringEquiv e]; exact OMA.dim327
  · intro s hs
    obtain ⟨N, hN, hNs⟩ := OMA.fin327 (s.image e)
    refine ⟨RingHom.ker (χ N), RingHom.ker_isPrime _, ?_, ?_⟩
    · intro h
      have hmem : ULift.up (AddMonoidAlgebra.single (1 / (2 * (N : ℚ≥0))) (1 : ℂ) - 1) ∈ RingHom.ker (χ 0) := by
        rw [RingHom.mem_ker, hχ]
        show OMA.χ327 0 (AddMonoidAlgebra.single (1 / (2 * (N : ℚ≥0))) (1 : ℂ) - 1) = 0
        rw [map_sub, map_one, OMA.χ327_zero, sub_self]
      rw [← h, RingHom.mem_ker, hχ] at hmem
      change OMA.χ327 N (AddMonoidAlgebra.single (1 / (2 * (N : ℚ≥0))) (1 : ℂ) - 1) = 0 at hmem
      rw [map_sub, map_one, OMA.χ327_half N hN] at hmem
      norm_num at hmem
    · intro a ha
      have h0 : χ 0 a = 0 := hs ha
      rw [SetLike.mem_coe, RingHom.mem_ker, hχ, hNs (e a) (Finset.mem_image_of_mem _ ha), ← hχ, h0]

