import OMAStatements.S_mo_354588
import Mathlib

namespace OMA.W270d

abbrev R := MvPolynomial (Fin 2) ℚ

noncomputable def ev0 : R →+* ℚ := MvPolynomial.eval (0 : Fin 2 → ℚ)

noncomputable def ψ : R →+* Polynomial ℚ :=
  (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ)).toRingHom

noncomputable def φ : R →+* R :=
  (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 2 → R)).toRingHom

noncomputable def P : Ideal R := RingHom.ker ev0
noncomputable def Q : Ideal R := RingHom.ker ψ

instance : P.IsPrime := RingHom.ker_isPrime _
instance : Q.IsPrime := RingHom.ker_isPrime _

theorem φC (a : ℚ) : φ (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [φ, MvPolynomial.algebraMap_eq]

theorem ψC (a : ℚ) : ψ (MvPolynomial.C a) = Polynomial.C a := by
  simp [ψ, Polynomial.algebraMap_eq]

theorem ψφ (r : R) : ψ (φ r) = Polynomial.C (ev0 r) := by
  have : ψ.comp φ = Polynomial.C.comp ev0 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φC, ψC, ev0]
    · intro i
      fin_cases i <;> simp [ψ, φ, ev0]
  exact congrArg (fun g => g r) this

theorem hPQ : P = Q.comap φ := by
  ext r
  simp [P, Q, RingHom.mem_ker, Ideal.mem_comap, ψφ]

theorem φ_inj : Function.Injective φ := by
  let L := FractionRing R
  have hX0 : algebraMap R L (MvPolynomial.X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R L)]
    exact MvPolynomial.X_ne_zero _
  let σ : R →+* L := MvPolynomial.eval₂Hom ((algebraMap R L).comp MvPolynomial.C)
    ![algebraMap R L (MvPolynomial.X 0),
      algebraMap R L (MvPolynomial.X 1) / algebraMap R L (MvPolynomial.X 0)]
  have h : σ.comp φ = algebraMap R L := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, φC]
      simp only [σ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · intro i
      fin_cases i
      · simp [σ, φ]
      · simp [σ, φ]
        exact mul_div_cancel₀ _ hX0
  intro a b hab
  apply IsFractionRing.injective R L
  rw [← h]
  simp [hab]

abbrev A := Localization.AtPrime P
abbrev B := Localization.AtPrime Q

noncomputable def f : A →+* B := Localization.localRingHom P Q φ hPQ

instance : IsLocalHom f := Localization.isLocalHom_localRingHom _ _ _ _

theorem f_alg (r : R) : f (algebraMap R A r) = algebraMap R B (φ r) :=
  Localization.localRingHom_to_map _ _ _ _ r

theorem f_inj : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  rw [f, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at ha
  obtain ⟨⟨m, hm⟩, hm0⟩ := ha
  have hm' : m ≠ 0 := by
    rintro rfl
    exact hm Q.zero_mem
  have hr : φ r = 0 := (mul_eq_zero.1 hm0).resolve_left hm'
  have : r = 0 := φ_inj (by rw [hr, map_zero])
  rw [this, IsLocalization.mk'_zero]

theorem instIC_A : IsIntegrallyClosed A :=
  isIntegrallyClosed_of_isLocalization A P.primeCompl P.primeCompl_le_nonZeroDivisors

theorem instIC_B : IsIntegrallyClosed B :=
  isIntegrallyClosed_of_isLocalization B Q.primeCompl Q.primeCompl_le_nonZeroDivisors


open IsLocalRing in
theorem res_big : ¬ OMA.S_mo_354588.degree (IsLocalRing.ResidueField.map f) ≤ 1 := by
  intro h
  let m := IsLocalRing.ResidueField.map f
  let γ : ℚ →+* ResidueField B := (residue B).comp ((algebraMap R B).comp MvPolynomial.C)
  have key : ∀ r : R, residue B (algebraMap R B (φ r)) = γ (ev0 r) := by
    intro r
    rw [← sub_eq_zero]
    simp only [γ, RingHom.comp_apply]
    rw [← map_sub, ← map_sub, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff B Q]
    show _ ∈ RingHom.ker ψ
    rw [RingHom.mem_ker, map_sub, ψφ, ψC, sub_self]
  have hrange : ∀ y, m y ∈ γ.fieldRange := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    have hs : ev0 (s : R) ≠ 0 := s.2
    refine ⟨ev0 r / ev0 s, ?_⟩
    have hspec := IsLocalization.mk'_spec A r s
    have h2 := congrArg (fun z => residue B (f z)) hspec
    simp only [map_mul, f_alg, key] at h2
    rw [map_div₀, ← h2, mul_div_assoc, div_self ((map_ne_zero γ).2 hs), mul_one]
    exact (IsLocalRing.ResidueField.map_residue f _).symm
  have hall : ∀ v, v ∈ m.range := by
    unfold OMA.S_mo_354588.degree at h
    let _ := m.toAlgebra
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 h
    obtain ⟨r1, hr1⟩ := hv₀ 1
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hr1
    intro v
    obtain ⟨r, hr⟩ := hv₀ v
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hr
    have hv0 : v₀ = m r1⁻¹ := by
      rw [map_inv₀]
      exact (eq_inv_of_mul_eq_one_right hr1)
    rw [hv0, ← map_mul] at hr
    exact ⟨_, hr⟩
  obtain ⟨y, hy⟩ := hall (residue B (algebraMap R B (MvPolynomial.X 1)))
  obtain ⟨c, hc⟩ := hrange y
  rw [hy] at hc
  simp only [γ, RingHom.comp_apply] at hc
  rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff B Q] at hc
  change _ ∈ RingHom.ker ψ at hc
  rw [RingHom.mem_ker, map_sub, ψC] at hc
  simp [ψ] at hc
  exact Polynomial.X_sub_C_ne_zero c (by rw [← neg_eq_zero, neg_sub]; exact hc)

theorem gen {A' B' : Type} [CommRing A'] [IsDomain A'] [CommRing B'] [IsDomain B']
    (f' : A' →+* B') (hf' : Function.Injective f')
    (H : ∀ b : B', ∃ a1 a2 : A', a2 ≠ 0 ∧ f' a2 * b = f' a1) :
    OMA.S_mo_354588.degree (OMA.S_mo_354588.onFrac f' hf') ≤ 1 := by
  let g := OMA.S_mo_354588.onFrac f' hf'
  let ι := algebraMap B' (FractionRing B')
  have hι : Function.Injective ι := IsFractionRing.injective B' (FractionRing B')
  have hg : ∀ a : A', g (algebraMap A' (FractionRing A') a) = ι (f' a) := by
    intro a
    simp only [g, OMA.S_mo_354588.onFrac, ι]
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hB : ∀ b : B', ι b ∈ g.fieldRange := by
    intro b
    obtain ⟨a1, a2, ha2, h⟩ := H b
    have hne : ι (f' a2) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι hι, map_eq_zero_iff f' hf']
      exact ha2
    have e : ι b = ι (f' a1) / ι (f' a2) := by
      rw [eq_div_iff hne, ← map_mul, mul_comm, h]
    rw [e, ← hg, ← hg]
    exact div_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  have hsurj : Function.Surjective g := by
    intro z
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective B' z
    exact div_mem (hB x) (hB y)
  unfold OMA.S_mo_354588.degree
  let _ := g.toAlgebra
  rw [rank_le_one_iff]
  refine ⟨1, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := hsurj v
  exact ⟨u, by rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]⟩

theorem HR : ∀ r : R, ∃ a1 a2 : A, a2 ≠ 0 ∧ f a2 * algebraMap R B r = f a1 := by
  intro r
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap R A (MvPolynomial.C a), 1, one_ne_zero, by rw [map_one, one_mul, f_alg, φC]⟩
  | add p q hp hq =>
    obtain ⟨a1, a2, h2, hp⟩ := hp
    obtain ⟨b1, b2, k2, hq⟩ := hq
    refine ⟨a1 * b2 + b1 * a2, a2 * b2, mul_ne_zero h2 k2, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_mul, ← hp, ← hq]
    ring
  | mul_X p i hp =>
    obtain ⟨a1, a2, h2, hp⟩ := hp
    fin_cases i
    · refine ⟨a1 * algebraMap R A (MvPolynomial.X 0), a2, h2, ?_⟩
      rw [map_mul, map_mul, f_alg, ← hp, mul_assoc]
      simp [φ]
    · refine ⟨a1 * algebraMap R A (MvPolynomial.X 1), a2 * algebraMap R A (MvPolynomial.X 0),
        mul_ne_zero h2 ?_, ?_⟩
      · rw [Ne, map_eq_zero_iff _ (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors)]
        exact MvPolynomial.X_ne_zero 0
      · rw [map_mul, map_mul, map_mul, f_alg, f_alg, ← hp]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
        simp
        ring

theorem HB : ∀ b : B, ∃ a1 a2 : A, a2 ≠ 0 ∧ f a2 * b = f a1 := by
  intro b
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl b
  obtain ⟨d1, d2, hd2, hd⟩ := HR r
  obtain ⟨c1, c2, hc2, hc⟩ := HR s
  have hu := IsLocalization.map_units B s
  have hc1 : c1 ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hc
    rcases hc with h | h
    · exact hc2 (map_eq_zero_iff f f_inj |>.1 h)
    · exact hu.ne_zero h
  refine ⟨c2 * d1, c1 * d2, mul_ne_zero hc1 hd2, ?_⟩
  have hspec := IsLocalization.mk'_spec B r s
  rw [map_mul, map_mul, ← hc, ← hd, ← hspec]
  ring

theorem frac_small : OMA.S_mo_354588.degree (OMA.S_mo_354588.onFrac f f_inj) ≤ 1 :=
  gen f f_inj HB

end OMA.W270d

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  intro h
  have := OMA.W270d.instIC_A
  have := OMA.W270d.instIC_B
  exact OMA.W270d.res_big
    ((h OMA.W270d.A OMA.W270d.B OMA.W270d.f OMA.W270d.f_inj).trans OMA.W270d.frac_small)


