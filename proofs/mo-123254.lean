import OMAStatements.S_mo_123254

open OMA.S_mo_123254

namespace OMA.P_mo_123254

/-! ### Part 1: Equivalence `O ≃+* ℤ_[3]` and ring-equiv transport -/

private noncomputable def equivPadicInt (p : ℕ) [Fact p.Prime] :
    (integralClosure ℤ_[p] ℚ_[p] : Subalgebra ℤ_[p] ℚ_[p]) ≃+* ℤ_[p] := by
  have hbot : (integralClosure ℤ_[p] ℚ_[p] : Subalgebra ℤ_[p] ℚ_[p]) = ⊥ :=
    IsIntegrallyClosed.integralClosure_eq_bot ℤ_[p] ℚ_[p]
  have h_inj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
    IsFractionRing.injective ℤ_[p] ℚ_[p]
  let g : ℤ_[p] →+* (integralClosure ℤ_[p] ℚ_[p] : Subalgebra ℤ_[p] ℚ_[p]) :=
    { toFun := fun x => ⟨algebraMap ℤ_[p] ℚ_[p] x, Subalgebra.algebraMap_mem _ x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  refine (RingEquiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro a b hab
    exact h_inj (congrArg (fun z : integralClosure ℤ_[p] ℚ_[p] => (z : ℚ_[p])) hab)
  · rintro ⟨x, hx⟩
    rw [hbot, Algebra.mem_bot] at hx
    rcases hx with ⟨a, rfl⟩
    exact ⟨a, Subtype.ext rfl⟩

private lemma ringEquiv_isUnit_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {x : R} : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

private lemma isLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) : IsLocalRing R := by
  let _ : Nontrivial R := e.toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e a) with h | h
  · left
    exact (ringEquiv_isUnit_iff e).mp h
  · right
    rw [← map_one e, ← map_sub e] at h
    exact (ringEquiv_isUnit_iff e).mp h

private lemma maximalIdeal_eq_comap_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    IsLocalRing.maximalIdeal R = Ideal.comap e.toRingHom (IsLocalRing.maximalIdeal S) := by
  ext x
  simp only [IsLocalRing.mem_maximalIdeal, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, mem_nonunits_iff, not_iff_not]
  exact (ringEquiv_isUnit_iff e).symm

private lemma maximalIdeal_pow_eq_comap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n =
      Ideal.comap e.toRingHom (IsLocalRing.maximalIdeal S ^ n) := by
  have hmap : Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
    rw [maximalIdeal_eq_comap_of_ringEquiv e]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  have hpow : Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R ^ n) =
      IsLocalRing.maximalIdeal S ^ n := by
    rw [Ideal.map_pow, hmap]
  rw [← hpow]
  ext x
  simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · intro hx
    exact Ideal.mem_map_of_mem _ hx
  · intro hx
    change e.toRingHom x ∈ Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R ^ n) at hx
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]

private lemma smod_iff_mem_pow {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • (⊤ : Submodule R R))] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
  simp [Algebra.algebraMap_self, Ideal.map_id]

private lemma isAdicComplete_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    (hS : IsAdicComplete (IsLocalRing.maximalIdeal S) S) :
    IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
  have smod_iff : ∀ (n : ℕ) (x y : R),
      x ≡ y [SMOD (IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R R))] ↔
        e x ≡ e y [SMOD (IsLocalRing.maximalIdeal S ^ n • (⊤ : Submodule S S))] := by
    intro n x y
    rw [smod_iff_mem_pow, smod_iff_mem_pow, maximalIdeal_pow_eq_comap e n, Ideal.mem_comap,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
  exact
    { toIsHausdorff := ⟨fun x hx => by
        have hx' : ∀ n : ℕ, e x ≡ 0 [SMOD (IsLocalRing.maximalIdeal S ^ n • (⊤ : Submodule S S))] :=
          fun n => by simpa using (smod_iff n x 0).mp (hx n)
        exact e.injective (by simpa using hS.toIsHausdorff.haus' (e x) hx')⟩
      toIsPrecomplete := ⟨fun {f} hf => by
        have hf' : ∀ {m n : ℕ}, m ≤ n →
            e (f m) ≡ e (f n) [SMOD (IsLocalRing.maximalIdeal S ^ m • (⊤ : Submodule S S))] :=
          fun hmn => (smod_iff _ _ _).mp (hf hmn)
        obtain ⟨L, hL⟩ := hS.toIsPrecomplete.prec hf'
        exact ⟨e.symm L, fun n => (smod_iff n (f n) (e.symm L)).mpr (by simpa using hL n)⟩⟩ }

private lemma isNoetherianRing_of_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (e : R ≃+* S) : IsNoetherianRing R := by
  classical
  refine isNoetherianRing_iff.mpr ⟨fun I => ?_⟩
  have hfg : (Ideal.map e.toRingHom I).FG := IsNoetherian.noetherian (Ideal.map e.toRingHom I)
  rcases hfg with ⟨s, hs⟩
  refine ⟨s.image e.symm, ?_⟩
  rw [Finset.coe_image]
  have hmap : Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
    rw [Ideal.map_map]
    have : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
      ext x; simp
    rw [this, Ideal.map_id]
  rw [← hmap, ← hs, Ideal.map_span]
  rfl

/-! ### Part 2: `MvPowerSeries (Fin 2) O` completeness and residue field -/

private noncomputable def residueEquivMvPowerSeries (O : Type*) [CommRing O] [IsLocalRing O] :
    IsLocalRing.ResidueField (MvPowerSeries (Fin 2) O) ≃+* IsLocalRing.ResidueField O := by
  have _ : IsLocalHom (MvPowerSeries.constantCoeff (σ := Fin 2) (R := O)) :=
    ⟨fun {f} hf => MvPowerSeries.isUnit_iff_constantCoeff.mpr hf⟩
  have _ : IsLocalHom (MvPowerSeries.C (σ := Fin 2) (R := O)) :=
    ⟨fun {x} hx => MvPowerSeries.isUnit_iff_constantCoeff.mp hx⟩
  let toF : IsLocalRing.ResidueField (MvPowerSeries (Fin 2) O) →+* IsLocalRing.ResidueField O :=
    IsLocalRing.ResidueField.map MvPowerSeries.constantCoeff
  let invF : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (MvPowerSeries (Fin 2) O) :=
    IsLocalRing.ResidueField.map MvPowerSeries.C
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun z => by
        obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective z
        simp only [toF, invF, IsLocalRing.ResidueField.map_residue]
        symm
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
        simp
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        simp [toF, invF, IsLocalRing.ResidueField.map_residue]
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

private def deg2 (α : Fin 2 →₀ ℕ) : ℕ := α 0 + α 1

private lemma deg2_add (α β : Fin 2 →₀ ℕ) : deg2 (α + β) = deg2 α + deg2 β := by
  simp only [deg2, Finsupp.add_apply]
  omega

private lemma deg2_eq_zero_iff (α : Fin 2 →₀ ℕ) : deg2 α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have h01 : α 0 = 0 ∧ α 1 = 0 := by
      dsimp [deg2] at h
      omega
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp [h01]
  · rintro rfl
    simp [deg2]

private lemma coeff_mem_pow_of_mem_pow {O : Type*} [CommRing O] [IsLocalRing O] :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin 2) O),
      f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n →
      ∀ α, deg2 α ≤ n → MvPowerSeries.coeff α f ∈ IsLocalRing.maximalIdeal O ^ (n - deg2 α) := by
  intro n
  induction n with
  | zero =>
    intro f _ α hα
    simp
  | succ n ih =>
    intro f hf α hα
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun f₁ hf₁ f₂ hf₂ => ?_)
      (fun _ _ h₁ h₂ => by rw [map_add]; exact Ideal.add_mem _ h₁ h₂)
    rw [MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rcases p with ⟨β, γ⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : deg2 β + deg2 γ = deg2 α := by rw [← deg2_add, hp]
    by_cases hγ : γ = 0
    · subst hγ
      simp only [add_zero] at hp
      subst hp
      by_cases hβn : deg2 β ≤ n
      · have hcc : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) f₂ ∈ IsLocalRing.maximalIdeal O := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hf₂ ⊢
          change ¬IsUnit (MvPowerSeries.constantCoeff f₂)
          rwa [← MvPowerSeries.isUnit_iff_constantCoeff]
        have hβ := ih f₁ hf₁ β hβn
        have hmul : MvPowerSeries.coeff β f₁ * MvPowerSeries.coeff 0 f₂ ∈
            IsLocalRing.maximalIdeal O ^ (n - deg2 β) * IsLocalRing.maximalIdeal O :=
          Ideal.mul_mem_mul hβ hcc
        rw [← pow_succ] at hmul
        have hexp : n - deg2 β + 1 = n + 1 - deg2 β := by omega
        rwa [hexp] at hmul
      · have hexp : n + 1 - deg2 β = 0 := by omega
        rw [hexp, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    · have hγpos : 0 < deg2 γ := by
        by_contra h0
        have : deg2 γ = 0 := by omega
        exact hγ ((deg2_eq_zero_iff γ).mp this)
      have hβle : deg2 β ≤ n := by omega
      have hβ := ih f₁ hf₁ β hβle
      have hsub : n + 1 - deg2 α ≤ n - deg2 β := by omega
      have hle : IsLocalRing.maximalIdeal O ^ (n - deg2 β) ≤
          IsLocalRing.maximalIdeal O ^ (n + 1 - deg2 α) :=
        Ideal.pow_le_pow_right hsub
      exact Ideal.mul_mem_right _ _ (hle hβ)

private lemma isHausdorff_mvPowerSeries {O : Type*} [CommRing O] [IsLocalRing O]
    (hO : IsHausdorff (IsLocalRing.maximalIdeal O) O) :
    IsHausdorff (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O)) (MvPowerSeries (Fin 2) O) := by
  refine ⟨fun f hf => ?_⟩
  ext α
  have hα : ∀ k : ℕ, MvPowerSeries.coeff α f ≡ 0
      [SMOD (IsLocalRing.maximalIdeal O ^ k • (⊤ : Submodule O O))] := by
    intro k
    rw [smod_iff_mem_pow, sub_zero]
    have hmem := (smod_iff_mem_pow _ (deg2 α + k) f 0).mp (hf (deg2 α + k))
    rw [sub_zero] at hmem
    have hres := coeff_mem_pow_of_mem_pow (deg2 α + k) f hmem α (by omega)
    simpa [Nat.add_sub_cancel_left] using hres
  simpa using hO.haus' (MvPowerSeries.coeff α f) hα

private lemma X_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O] (i : Fin 2) :
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) O) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

private lemma C_mem_maximalIdeal_pow {O : Type*} [CommRing O] [IsLocalRing O] :
    ∀ (k : ℕ) (x : O), x ∈ IsLocalRing.maximalIdeal O ^ k →
      (MvPowerSeries.C x : MvPowerSeries (Fin 2) O) ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ k := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_)
      (fun _ _ h₁ h₂ => by rw [map_add]; exact Ideal.add_mem _ h₁ h₂)
    rw [map_mul]
    refine Ideal.mul_mem_mul (ih a ha) ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hb

private lemma coeff_X_mul_eq {O : Type*} [CommRing O] (i : Fin 2) (f : MvPowerSeries (Fin 2) O)
    (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * f) =
      if α i = 0 then 0 else MvPowerSeries.coeff (α - Finsupp.single i 1) f := by
  rw [MvPowerSeries.coeff_mul]
  by_cases h0 : α i = 0
  · rw [if_pos h0]
    apply Finset.sum_eq_zero
    rintro ⟨β, γ⟩ hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    rw [MvPowerSeries.coeff_X]
    split_ifs with hβ
    · exfalso
      have hβ' : β = Finsupp.single i 1 := hβ
      have h1 := congrArg (fun φ : Fin 2 →₀ ℕ => φ i) hmem
      change β i + γ i = α i at h1
      rw [hβ', Finsupp.single_eq_same] at h1
      omega
    · simp
  · rw [if_neg h0]
    rw [Finset.sum_eq_single (Finsupp.single i 1, α - Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul]
    · rintro ⟨β, γ⟩ hmem hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      rw [MvPowerSeries.coeff_X]
      split_ifs with hβ
      · exfalso
        apply hne
        have hβ' : β = Finsupp.single i 1 := hβ
        have hmem' : β + γ = α := hmem
        exact Prod.ext hβ' (by rw [← hmem', ← hβ', add_tsub_cancel_left])
      · simp
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      apply Finsupp.ext
      intro j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega

private lemma mem_pow_of_coeff_zero_lt {O : Type*} [CommRing O] [IsLocalRing O] :
    ∀ (n : ℕ) (g : MvPowerSeries (Fin 2) O),
      (∀ α, deg2 α < n → MvPowerSeries.coeff α g = 0) →
      g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
  intro n
  induction n with
  | zero =>
    intro g _
    simp
  | succ n ih =>
    intro g hg
    let g0 : MvPowerSeries (Fin 2) O := fun α => MvPowerSeries.coeff (α + Finsupp.single 0 1) g
    let g1 : MvPowerSeries (Fin 2) O :=
      fun α => if α 0 = 0 then MvPowerSeries.coeff (α + Finsupp.single 1 1) g else 0
    have hdecomp : g = MvPowerSeries.X 0 * g0 + MvPowerSeries.X 1 * g1 := by
      apply MvPowerSeries.ext
      intro α
      rw [map_add, coeff_X_mul_eq, coeff_X_mul_eq]
      by_cases h0 : α 0 = 0
      · by_cases h1 : α 1 = 0
        · have hdeg : deg2 α = 0 := by simp [deg2, h0, h1]
          rw [if_pos h0, if_pos h1, add_zero, hg α (by omega)]
        · rw [if_pos h0, if_neg h1, zero_add]
          let β : Fin 2 →₀ ℕ := α - Finsupp.single 1 1
          change MvPowerSeries.coeff α g =
            if β 0 = 0 then MvPowerSeries.coeff (β + Finsupp.single 1 1) g else 0
          have hsub0 : β 0 = 0 := by
            simp [β, Finsupp.tsub_apply, Finsupp.single_apply, h0]
          rw [if_pos hsub0]
          refine congrArg (fun φ => MvPowerSeries.coeff φ g) ?_
          apply Finsupp.ext
          intro j
          fin_cases j <;> simp [β, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] <;> omega
      · rw [if_neg h0]
        let β : Fin 2 →₀ ℕ := α - Finsupp.single 1 1
        have h1 : MvPowerSeries.coeff β g1 = 0 ∨ α 1 = 0 := by
          by_cases hα1 : α 1 = 0
          · right; exact hα1
          · left
            change (if β 0 = 0 then MvPowerSeries.coeff (β + Finsupp.single 1 1) g else 0) = 0
            have hne : β 0 ≠ 0 := by
              simp [β, Finsupp.tsub_apply, Finsupp.single_apply, h0]
            rw [if_neg hne]
        have hzero : (if α 1 = 0 then 0 else MvPowerSeries.coeff β g1) = 0 := by
          rcases h1 with h | h <;> simp [h]
        rw [hzero, add_zero]
        let γ : Fin 2 →₀ ℕ := α - Finsupp.single 0 1
        change MvPowerSeries.coeff α g = MvPowerSeries.coeff (γ + Finsupp.single 0 1) g
        refine congrArg (fun φ => MvPowerSeries.coeff φ g) ?_
        apply Finsupp.ext
        intro j
        fin_cases j <;> simp [γ, Finsupp.tsub_apply, Finsupp.add_apply] <;> omega
    have hg0 : g0 ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
      refine ih g0 fun α hα => ?_
      change MvPowerSeries.coeff (α + Finsupp.single 0 1) g = 0
      apply hg
      rw [deg2_add]
      dsimp [deg2] at hα ⊢
      have h0s : (Finsupp.single (0 : Fin 2) 1) 0 = 1 := Finsupp.single_eq_same
      have h1s : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
      omega
    have hg1 : g1 ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
      refine ih g1 fun α hα => ?_
      change (if α 0 = 0 then MvPowerSeries.coeff (α + Finsupp.single 1 1) g else 0) = 0
      split_ifs with h0
      · apply hg
        rw [deg2_add]
        dsimp [deg2] at hα ⊢
        have h0s : (Finsupp.single (1 : Fin 2) 1) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
        have h1s : (Finsupp.single (1 : Fin 2) 1) 1 = 1 := Finsupp.single_eq_same
        omega
      · rfl
    rw [hdecomp, pow_succ]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_comm (MvPowerSeries.X 0) g0]
      exact Ideal.mul_mem_mul hg0 (X_mem_maximalIdeal 0)
    · rw [mul_comm (MvPowerSeries.X 1) g1]
      exact Ideal.mul_mem_mul hg1 (X_mem_maximalIdeal 1)

private lemma coeff_X_pow_mul {O : Type*} [CommRing O] (i : Fin 2) :
    ∀ (k : ℕ) (f : MvPowerSeries (Fin 2) O) (β : Fin 2 →₀ ℕ),
      MvPowerSeries.coeff β (MvPowerSeries.X i ^ k * f) =
        if k ≤ β i then MvPowerSeries.coeff (β - Finsupp.single i k) f else 0 := by
  intro k
  induction k with
  | zero =>
    intro f β
    simp
  | succ k ih =>
    intro f β
    rw [pow_succ', mul_assoc, coeff_X_mul_eq, ih]
    by_cases h0 : β i = 0
    · rw [if_pos h0, if_neg (by omega)]
    · rw [if_neg h0]
      let γ : Fin 2 →₀ ℕ := β - Finsupp.single i 1
      change (if k ≤ γ i then MvPowerSeries.coeff (γ - Finsupp.single i k) f else 0) =
        if k + 1 ≤ β i then MvPowerSeries.coeff (β - Finsupp.single i (k + 1)) f else 0
      have hsub : γ i = β i - 1 := by simp [γ]
      rw [hsub]
      by_cases hk : k + 1 ≤ β i
      · rw [if_pos (by omega), if_pos hk]
        refine congrArg (fun φ => MvPowerSeries.coeff φ f) ?_
        apply Finsupp.ext
        intro t
        simp only [γ, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with ht
        · subst ht; omega
        · omega
      · rw [if_neg (by omega), if_neg hk]

private lemma coeff_C_mul_X_pow {O : Type*} [CommRing O] (i j : ℕ) (c : O) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α
        (MvPowerSeries.C c * MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j) =
      if α 0 = i ∧ α 1 = j then c else 0 := by
  have heq : MvPowerSeries.C c * MvPowerSeries.X (0 : Fin 2) ^ i * MvPowerSeries.X (1 : Fin 2) ^ j =
      MvPowerSeries.X 1 ^ j * (MvPowerSeries.X 0 ^ i * MvPowerSeries.C c) := by ring
  change MvPowerSeries.coeff α
    (MvPowerSeries.C c * MvPowerSeries.X (0 : Fin 2) ^ i * MvPowerSeries.X (1 : Fin 2) ^ j) = _
  rw [heq, coeff_X_pow_mul 1 j]
  by_cases hj : j ≤ α 1
  · rw [if_pos hj, coeff_X_pow_mul 0 i]
    have hsub0 : (α - Finsupp.single (1 : Fin 2) j) 0 = α 0 := by
      simp [Finsupp.tsub_apply]
    rw [hsub0]
    by_cases hi : i ≤ α 0
    · rw [if_pos hi]
      have hzero_iff : α - Finsupp.single (1 : Fin 2) j - Finsupp.single (0 : Fin 2) i = 0 ↔
          α 0 = i ∧ α 1 = j := by
        constructor
        · intro h
          have h0' := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h
          have h1' := congrArg (fun φ : Fin 2 →₀ ℕ => φ 1) h
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.coe_zero, Pi.zero_apply] at h0' h1'
          omega
        · rintro ⟨rfl, rfl⟩
          apply Finsupp.ext
          intro t
          fin_cases t <;> simp [Finsupp.tsub_apply]
      simp only [MvPowerSeries.coeff_C, hzero_iff]
    · rw [if_neg hi, if_neg]
      rintro ⟨rfl, _⟩
      exact hi (le_refl _)
  · rw [if_neg hj, if_neg]
    rintro ⟨_, rfl⟩
    exact hj (le_refl _)

private noncomputable def truncPoly {O : Type*} [CommRing O] (n : ℕ) (f : MvPowerSeries (Fin 2) O) :
    MvPowerSeries (Fin 2) O :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i),
    MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f) *
      MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j

private lemma coeff_truncPoly {O : Type*} [CommRing O] (n : ℕ) (f : MvPowerSeries (Fin 2) O)
    (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (truncPoly n f) =
      if deg2 α < n then MvPowerSeries.coeff α f else 0 := by
  unfold truncPoly
  simp only [map_sum, coeff_C_mul_X_pow]
  split_ifs with hlt
  · rw [Finset.sum_eq_single (α 0)]
    · rw [Finset.sum_eq_single (α 1)]
      · rw [if_pos ⟨rfl, rfl⟩]
        refine congrArg (fun φ => MvPowerSeries.coeff φ f) ?_
        apply Finsupp.ext
        intro t
        fin_cases t <;> simp [Finsupp.add_apply]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨_, rfl⟩
        exact hj rfl
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; dsimp [deg2] at hlt; omega
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨rfl, _⟩
      exact hi rfl
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]; dsimp [deg2] at hlt; omega
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    dsimp [deg2] at hlt
    omega

private lemma mem_pow_of_coeff_mem_pow {O : Type*} [CommRing O] [IsLocalRing O] (n : ℕ)
    (f : MvPowerSeries (Fin 2) O)
    (hf : ∀ α, deg2 α ≤ n → MvPowerSeries.coeff α f ∈ IsLocalRing.maximalIdeal O ^ (n - deg2 α)) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
  have htrunc : truncPoly n f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
    refine Ideal.sum_mem _ fun i hi => Ideal.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    let α := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
    have hdeg : deg2 α = i + j := by
      simp [deg2, α, Finsupp.add_apply]
    have hle : deg2 α ≤ n := by omega
    have hC := C_mem_maximalIdeal_pow (n - deg2 α) (MvPowerSeries.coeff α f) (hf α hle)
    have hX0 : MvPowerSeries.X (0 : Fin 2) ^ i ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ i :=
      Ideal.pow_mem_pow (X_mem_maximalIdeal 0) i
    have hX1 : MvPowerSeries.X (1 : Fin 2) ^ j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ j :=
      Ideal.pow_mem_pow (X_mem_maximalIdeal 1) j
    have hmul : MvPowerSeries.C (MvPowerSeries.coeff α f) * MvPowerSeries.X 0 ^ i *
        MvPowerSeries.X 1 ^ j ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ (n - deg2 α + i + j) := by
      rw [pow_add, pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hC hX0) hX1
    have hexp : n - deg2 α + i + j = n := by omega
    rwa [hexp] at hmul
  have hrem : f - truncPoly n f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ n := by
    apply mem_pow_of_coeff_zero_lt
    intro α hα
    rw [map_sub, coeff_truncPoly, if_pos hα, sub_self]
  simpa using Ideal.add_mem _ htrunc hrem

private lemma isAdicComplete_mvPowerSeries {O : Type*} [CommRing O] [IsLocalRing O]
    (hO : IsAdicComplete (IsLocalRing.maximalIdeal O) O) :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O)) (MvPowerSeries (Fin 2) O) := by
  refine
    { toIsHausdorff := isHausdorff_mvPowerSeries hO.toIsHausdorff
      toIsPrecomplete := ⟨fun {s} hs => ?_⟩ }
  have hcoeff_cauchy : ∀ α : Fin 2 →₀ ℕ, ∀ {m n : ℕ}, m ≤ n →
      MvPowerSeries.coeff α (s (m + deg2 α)) ≡ MvPowerSeries.coeff α (s (n + deg2 α))
        [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))] := by
    intro α m n hmn
    rw [smod_iff_mem_pow, ← map_sub]
    have hsub : s (m + deg2 α) - s (n + deg2 α) ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) O) ^ (m + deg2 α) :=
      (smod_iff_mem_pow _ (m + deg2 α) _ _).mp (hs (Nat.add_le_add_right hmn (deg2 α)))
    have hres := coeff_mem_pow_of_mem_pow (m + deg2 α) _ hsub α (Nat.le_add_left _ _)
    simpa [Nat.add_sub_cancel_right] using hres
  have hlim : ∀ α : Fin 2 →₀ ℕ, ∃ l : O, ∀ k : ℕ,
      MvPowerSeries.coeff α (s (k + deg2 α)) ≡ l
        [SMOD (IsLocalRing.maximalIdeal O ^ k • (⊤ : Submodule O O))] :=
    fun α => hO.toIsPrecomplete.prec (hcoeff_cauchy α)
  choose L hL using hlim
  let Lps : MvPowerSeries (Fin 2) O := L
  refine ⟨Lps, fun n => ?_⟩
  rw [smod_iff_mem_pow]
  apply mem_pow_of_coeff_mem_pow n (s n - Lps)
  intro α hα
  rw [map_sub]
  have hL' := (smod_iff_mem_pow _ (n - deg2 α)
    (MvPowerSeries.coeff α (s (n - deg2 α + deg2 α))) (L α)).mp (hL α (n - deg2 α))
  have hne : n - deg2 α + deg2 α = n := Nat.sub_add_cancel hα
  rw [hne] at hL'
  exact hL'

/-! ### Part 3: Evaluation of `MvPowerSeries (Fin 2) O` at `(b, c) ∈ m_A × m_A` -/

private noncomputable def truncMvPoly {O : Type*} [CommRing O] (n : ℕ)
    (f : MvPowerSeries (Fin 2) O) : MvPolynomial (Fin 2) O :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j)
      (MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f)

private lemma coeff_truncMvPoly {O : Type*} [CommRing O] (n : ℕ)
    (f : MvPowerSeries (Fin 2) O) (α : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff α (truncMvPoly n f) =
      if deg2 α < n then MvPowerSeries.coeff α f else 0 := by
  unfold truncMvPoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have h_eq_iff : ∀ i j : ℕ,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j = α) ↔
        (α 0 = i ∧ α 1 = j) := by
    intro i j
    constructor
    · intro h
      have h0 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h
      have h1 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 1) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      apply Finsupp.ext
      intro t
      fin_cases t <;> simp [Finsupp.add_apply]
  split_ifs with hlt
  · rw [Finset.sum_eq_single (α 0)]
    · rw [Finset.sum_eq_single (α 1)]
      · rw [if_pos ((h_eq_iff (α 0) (α 1)).mpr ⟨rfl, rfl⟩)]
        refine congrArg (fun φ => MvPowerSeries.coeff φ f) ?_
        exact (h_eq_iff (α 0) (α 1)).mpr ⟨rfl, rfl⟩
      · intro j _ hj
        rw [if_neg]
        rw [h_eq_iff]
        rintro ⟨_, rfl⟩
        exact hj rfl
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; dsimp [deg2] at hlt; omega
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rw [h_eq_iff]
      rintro ⟨rfl, _⟩
      exact hi rfl
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]; dsimp [deg2] at hlt; omega
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    rw [if_neg]
    rw [h_eq_iff]
    rintro ⟨rfl, rfl⟩
    dsimp [deg2] at hlt
    omega

private lemma polyEval_mem_pow {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    (I : Ideal A) (b c : A) (hb : b ∈ I) (hc : c ∈ I) (N : ℕ)
    (P : MvPolynomial (Fin 2) O) (hP : ∀ α, deg2 α < N → MvPolynomial.coeff α P = 0) :
    MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] P ∈ I ^ N := by
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.mem_support_iff] at hα
  have hdeg : N ≤ deg2 α := by
    by_contra hlt
    exact hα (hP α (by omega))
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : (Finsupp.prod α fun i k => (![b, c] i) ^ k) = b ^ α 0 * c ^ α 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_two]
  rw [hprod]
  have hmem : b ^ α 0 * c ^ α 1 ∈ I ^ (deg2 α) := by
    dsimp [deg2]
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hb (α 0)) (Ideal.pow_mem_pow hc (α 1))
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hdeg hmem)

private lemma evalBC_cauchy {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A)
    (hc : c ∈ IsLocalRing.maximalIdeal A) (f : MvPowerSeries (Fin 2) O) :
    ∀ {m n : ℕ}, m ≤ n →
      MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly m f) ≡
        MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f)
          [SMOD (IsLocalRing.maximalIdeal A ^ m • (⊤ : Submodule A A))] := by
  intro m n hmn
  rw [smod_iff_mem_pow, ← map_sub]
  apply polyEval_mem_pow _ b c hb hc m
  intro α hα
  rw [MvPolynomial.coeff_sub, coeff_truncMvPoly, coeff_truncMvPoly,
    if_pos hα, if_pos (by omega), sub_self]

private noncomputable def evalBCVal {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A) (hc : c ∈ IsLocalRing.maximalIdeal A)
    (f : MvPowerSeries (Fin 2) O) : A :=
  Classical.choose (hA.toIsPrecomplete.prec (evalBC_cauchy b c hb hc f))

private lemma evalBCVal_spec {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A) (hc : c ∈ IsLocalRing.maximalIdeal A)
    (f : MvPowerSeries (Fin 2) O) (n : ℕ) :
    MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f) - evalBCVal hA b c hb hc f ∈
      IsLocalRing.maximalIdeal A ^ n :=
  (smod_iff_mem_pow _ n _ _).mp
    (Classical.choose_spec (hA.toIsPrecomplete.prec (evalBC_cauchy b c hb hc f)) n)

private noncomputable def evalBCHom {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A) (hc : c ∈ IsLocalRing.maximalIdeal A) :
    MvPowerSeries (Fin 2) O →ₐ[O] A where
  toFun := evalBCVal hA b c hb hc
  map_one' := by
    rw [← sub_eq_zero]
    apply hA.toIsHausdorff.haus'
    intro n
    rw [smod_iff_mem_pow, sub_zero]
    have hn := evalBCVal_spec hA b c hb hc (1 : MvPowerSeries (Fin 2) O) (n + 1)
    have h1 : truncMvPoly (n + 1) (1 : MvPowerSeries (Fin 2) O) = 1 := by
      ext α
      rw [coeff_truncMvPoly, MvPolynomial.coeff_one, MvPowerSeries.coeff_one]
      by_cases hlt : deg2 α < n + 1
      · rw [if_pos hlt]
        by_cases h0 : α = 0
        · subst h0; simp
        · simp [h0, Ne.symm h0]
      · rw [if_neg hlt, if_neg]
        rintro rfl; simp [deg2] at hlt
    rw [h1, map_one] at hn
    have hneg := Submodule.neg_mem _ hn
    rw [neg_sub] at hneg
    exact Ideal.pow_le_pow_right (by omega) hneg
  map_mul' := fun f g => by
    rw [← sub_eq_zero]
    apply hA.toIsHausdorff.haus'
    intro n
    rw [smod_iff_mem_pow, sub_zero]
    have hf := evalBCVal_spec hA b c hb hc f n
    have hg := evalBCVal_spec hA b c hb hc g n
    have hfg := evalBCVal_spec hA b c hb hc (f * g) n
    have hpoly : MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n (f * g)) -
        MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f) *
          MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n g) ∈
          IsLocalRing.maximalIdeal A ^ n := by
      rw [← map_mul, ← map_sub]
      apply polyEval_mem_pow _ b c hb hc n
      intro α hα
      rw [MvPolynomial.coeff_sub, coeff_truncMvPoly, if_pos hα, MvPowerSeries.coeff_mul,
        MvPolynomial.coeff_mul, sub_eq_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : deg2 p.1 + deg2 p.2 = deg2 α := by rw [← deg2_add, hp]
      rw [coeff_truncMvPoly, coeff_truncMvPoly, if_pos (by omega), if_pos (by omega)]
    have hprod : evalBCVal hA b c hb hc f * evalBCVal hA b c hb hc g -
        MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f) *
          MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n g) ∈
          IsLocalRing.maximalIdeal A ^ n := by
      have h1 : (evalBCVal hA b c hb hc f -
          MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f)) *
          evalBCVal hA b c hb hc g ∈ IsLocalRing.maximalIdeal A ^ n :=
        Ideal.mul_mem_right _ _ (by simpa [neg_sub] using Submodule.neg_mem _ hf)
      have h2 : MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n f) *
          (evalBCVal hA b c hb hc g -
          MvPolynomial.eval₂Hom (algebraMap O A) ![b, c] (truncMvPoly n g)) ∈
          IsLocalRing.maximalIdeal A ^ n :=
        Ideal.mul_mem_left _ _ (by simpa [neg_sub] using Submodule.neg_mem _ hg)
      convert Ideal.add_mem _ h1 h2 using 1
      ring
    convert Ideal.sub_mem _ (Ideal.add_mem _ (Submodule.neg_mem _ hfg) hpoly) hprod using 1
    ring
  map_zero' := by
    apply hA.toIsHausdorff.haus'
    intro n
    rw [smod_iff_mem_pow, sub_zero]
    have hn := evalBCVal_spec hA b c hb hc (0 : MvPowerSeries (Fin 2) O) n
    have h0 : truncMvPoly n (0 : MvPowerSeries (Fin 2) O) = 0 := by
      ext α; simp [coeff_truncMvPoly]
    rw [h0, map_zero, zero_sub] at hn
    simpa using Submodule.neg_mem _ hn
  map_add' := fun f g => by
    rw [← sub_eq_zero]
    apply hA.toIsHausdorff.haus'
    intro n
    rw [smod_iff_mem_pow, sub_zero]
    have hf := evalBCVal_spec hA b c hb hc f n
    have hg := evalBCVal_spec hA b c hb hc g n
    have hfg := evalBCVal_spec hA b c hb hc (f + g) n
    have htr : truncMvPoly n (f + g) = truncMvPoly n f + truncMvPoly n g := by
      ext α; simp [coeff_truncMvPoly, map_add]; split_ifs <;> ring
    rw [htr, map_add] at hfg
    convert Ideal.sub_mem _ (Ideal.add_mem _ hf hg) hfg using 1
    ring
  commutes' := fun x => by
    rw [← sub_eq_zero]
    apply hA.toIsHausdorff.haus'
    intro n
    rw [smod_iff_mem_pow, sub_zero]
    have hn := evalBCVal_spec hA b c hb hc (MvPowerSeries.C x) (n + 1)
    have hC : truncMvPoly (n + 1) (MvPowerSeries.C x) = MvPolynomial.C x := by
      ext α
      rw [coeff_truncMvPoly, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
      by_cases hlt : deg2 α < n + 1
      · rw [if_pos hlt]
        by_cases h0 : α = 0
        · subst h0; simp
        · simp [h0, Ne.symm h0]
      · rw [if_neg hlt, if_neg]
        rintro rfl; simp [deg2] at hlt
    rw [hC, MvPolynomial.eval₂Hom_C] at hn
    have hneg := Submodule.neg_mem _ hn
    rw [neg_sub] at hneg
    exact Ideal.pow_le_pow_right (by omega) hneg

private lemma evalBCHom_X0 {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A) (hc : c ∈ IsLocalRing.maximalIdeal A) :
    evalBCHom hA b c hb hc (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) O) = b := by
  rw [← sub_eq_zero]
  apply hA.toIsHausdorff.haus'
  intro n
  rw [smod_iff_mem_pow, sub_zero]
  have hn := evalBCVal_spec hA b c hb hc (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) O) (n + 2)
  have hX : truncMvPoly (n + 2) (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) O) =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) O) := by
    ext α
    rw [coeff_truncMvPoly, MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
    by_cases hlt : deg2 α < n + 2
    · rw [if_pos hlt]
      by_cases h0 : α = Finsupp.single 0 1
      · subst h0; simp
      · simp [h0, Ne.symm h0]
    · rw [if_neg hlt, if_neg]
      rintro rfl
      simp [deg2, Finsupp.single_apply] at hlt
  have hev : MvPolynomial.eval₂Hom (algebraMap O A) ![b, c]
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) O) = b := by
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  rw [hX, hev] at hn
  have hneg := Submodule.neg_mem _ hn
  rw [neg_sub] at hneg
  exact Ideal.pow_le_pow_right (by omega) hneg

private lemma evalBCHom_X1 {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [Algebra O A] (hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (b c : A) (hb : b ∈ IsLocalRing.maximalIdeal A) (hc : c ∈ IsLocalRing.maximalIdeal A) :
    evalBCHom hA b c hb hc (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) O) = c := by
  rw [← sub_eq_zero]
  apply hA.toIsHausdorff.haus'
  intro n
  rw [smod_iff_mem_pow, sub_zero]
  have hn := evalBCVal_spec hA b c hb hc (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) O) (n + 2)
  have hX : truncMvPoly (n + 2) (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) O) =
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) O) := by
    ext α
    rw [coeff_truncMvPoly, MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
    by_cases hlt : deg2 α < n + 2
    · rw [if_pos hlt]
      by_cases h0 : α = Finsupp.single 1 1
      · subst h0; simp
      · simp [h0, Ne.symm h0]
    · rw [if_neg hlt, if_neg]
      rintro rfl
      simp [deg2, Finsupp.single_apply] at hlt
  have hev : MvPolynomial.eval₂Hom (algebraMap O A) ![b, c]
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) O) = c := by
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  rw [hX, hev] at hn
  have hneg := Submodule.neg_mem _ hn
  rw [neg_sub] at hneg
  exact Ideal.pow_le_pow_right (by omega) hneg

/-! ### Part 4: `sqrt(1 - X_0 X_1)` and `ρ_univ` -/

private lemma isUnit_two_padicInt3 : IsUnit (2 : ℤ_[3]) := by
  by_contra hnu
  have hm : (2 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hres : IsLocalRing.residue ℤ_[3] (2 : ℤ_[3]) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hm
  have hmap := congrArg PadicInt.residueField.toRingHom hres
  simp only [map_ofNat, map_zero] at hmap
  exact absurd hmap (by decide)

private noncomputable def inv2Padic3 : ℤ_[3] := Ring.inverse (2 : ℤ_[3])

private lemma two_mul_inv2Padic3 : (2 : ℤ_[3]) * inv2Padic3 = 1 :=
  Ring.mul_inverse_cancel _ isUnit_two_padicInt3

private noncomputable def sqrtCoeff : ℕ → ℤ_[3]
  | 0 => 1
  | 1 => -inv2Padic3
  | n + 2 => -inv2Padic3 *
      ∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
        sqrtCoeff i.1 * sqrtCoeff (n + 2 - i.1)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Icc.mp i.2).2; omega
  · have := (Finset.mem_Icc.mp i.2).1; omega

private lemma sqrtCoeff_succ_succ (n : ℕ) :
    sqrtCoeff (n + 2) =
      -inv2Padic3 * ∑ i ∈ Finset.Icc 1 (n + 1), sqrtCoeff i * sqrtCoeff (n + 2 - i) := by
  rw [sqrtCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun i => sqrtCoeff i * sqrtCoeff (n + 2 - i))

private lemma sqrtCoeff_conv :
    ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * sqrtCoeff (n - i) =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  intro n
  rcases n with _ | _ | k
  · simp [sqrtCoeff]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsub1 : (0 + 1 - 0 : ℕ) = 1 := rfl
    rw [hsub1, tsub_self, sqrtCoeff, sqrtCoeff, mul_one, one_mul]
    rw [if_neg (by omega), if_pos rfl]
    calc -inv2Padic3 + -inv2Padic3 = -(2 * inv2Padic3) := by ring
      _ = -1 := by rw [two_mul_inv2Padic3]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [tsub_zero, tsub_self]
    have h0 : sqrtCoeff 0 = 1 := by simp [sqrtCoeff]
    have hsum : ∑ x ∈ Finset.range (k + 1), sqrtCoeff (x + 1) * sqrtCoeff (k + 2 - (x + 1)) =
        ∑ i ∈ Finset.Icc 1 (k + 1), sqrtCoeff i * sqrtCoeff (k + 2 - i) := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_comm 1 x]
    rw [hsum, h0, one_mul, mul_one, sqrtCoeff_succ_succ]
    set S := ∑ i ∈ Finset.Icc 1 (k + 1), sqrtCoeff i * sqrtCoeff (k + 2 - i)
    calc S + (-inv2Padic3 * S) + (-inv2Padic3 * S)
        = (1 - 2 * inv2Padic3) * S := by ring
      _ = 0 := by rw [two_mul_inv2Padic3, sub_self, zero_mul]

private noncomputable def aSeries :
    MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3]) :=
  let eO := equivPadicInt 3
  fun α => if α 0 = α 1 then eO.symm (sqrtCoeff (α 0)) else 0

private lemma aSeries_sq :
    aSeries * aSeries = 1 - MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) := by
  let eO := equivPadicInt 3
  apply MvPowerSeries.ext
  intro α
  rw [MvPowerSeries.coeff_mul, map_sub, MvPowerSeries.coeff_one]
  have hX01 : MvPowerSeries.coeff α
      ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3])) *
        MvPowerSeries.X (1 : Fin 2)) =
      if α = Finsupp.single 0 1 + Finsupp.single 1 1 then 1 else 0 := by
    rw [coeff_X_mul_eq (0 : Fin 2)]
    by_cases h0 : α 0 = 0
    · rw [if_pos h0, if_neg]
      intro h
      have := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h
      simp [Finsupp.add_apply, Finsupp.single_apply, h0] at this
    · rw [if_neg h0, MvPowerSeries.coeff_X]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2
        apply Finsupp.ext; intro t; fin_cases t
        · simp [Finsupp.add_apply, Finsupp.single_apply]
          have := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h1
          simp [Finsupp.tsub_apply, Finsupp.single_apply] at this
          omega
        · simp [Finsupp.add_apply, Finsupp.single_apply]
          have := congrArg (fun φ : Fin 2 →₀ ℕ => φ 1) h1
          simp [Finsupp.tsub_apply, Finsupp.single_apply] at this
          exact this
      · exfalso; apply h1
        subst h3
        apply Finsupp.ext; intro t; fin_cases t <;> simp [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      · rfl
  change MvPowerSeries.coeff α (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) = _ at hX01
  rw [hX01]
  by_cases hα : α 0 = α 1
  · set n := α 0
    have hα1 : α 1 = n := hα.symm
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        MvPowerSeries.coeff p.1 aSeries * MvPowerSeries.coeff p.2 aSeries =
        ∑ i ∈ Finset.range (n + 1), eO.symm (sqrtCoeff i * sqrtCoeff (n - i)) := by
      refine Finset.sum_bij_ne_zero (fun p _ _ => p.1 0) ?_ ?_ ?_ ?_
      · intro p hp _
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        have := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) hp
        simp only [Finsupp.add_apply] at this
        omega
      · intro p₁ hp₁ hnz₁ p₂ hp₂ hnz₂ heq
        change MvPowerSeries.coeff p₁.1 aSeries * MvPowerSeries.coeff p₁.2 aSeries ≠ 0 at hnz₁
        change MvPowerSeries.coeff p₂.1 aSeries * MvPowerSeries.coeff p₂.2 aSeries ≠ 0 at hnz₂
        have hp1_01 : p₁.1 0 = p₁.1 1 := by
          by_contra hne
          apply hnz₁
          change (if p₁.1 0 = p₁.1 1 then _ else 0) * _ = 0
          rw [if_neg hne, zero_mul]
        have hp2_01 : p₂.1 0 = p₂.1 1 := by
          by_contra hne
          apply hnz₂
          change (if p₂.1 0 = p₂.1 1 then _ else 0) * _ = 0
          rw [if_neg hne, zero_mul]
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        have h1eq : p₁.1 = p₂.1 := by
          apply Finsupp.ext; intro t; fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact heq
          · exact hp1_01.symm.trans (heq.trans hp2_01)
        exact Prod.ext h1eq (add_left_cancel (a := p₁.1) (by rw [hp₁, h1eq, hp₂]))
      · intro i hi hnz
        rw [Finset.mem_range] at hi
        let β : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 i
        let γ : Fin 2 →₀ ℕ := Finsupp.single 0 (n - i) + Finsupp.single 1 (n - i)
        refine ⟨(β, γ), ?_, ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]
          apply Finsupp.ext; intro t; fin_cases t <;> simp [β, γ, Finsupp.add_apply, Finsupp.single_apply] <;> omega
        · have hβ : β 0 = β 1 := by simp [β, Finsupp.add_apply, Finsupp.single_apply]
          have hγ : γ 0 = γ 1 := by simp [γ, Finsupp.add_apply, Finsupp.single_apply]
          change (if β 0 = β 1 then eO.symm (sqrtCoeff (β 0)) else 0) *
            (if γ 0 = γ 1 then eO.symm (sqrtCoeff (γ 0)) else 0) ≠ 0
          rw [if_pos hβ, if_pos hγ, ← map_mul]
          simpa [β, γ, Finsupp.add_apply, Finsupp.single_apply] using hnz
        · simp [β, Finsupp.add_apply, Finsupp.single_apply]
      · intro p hp hnz
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1_01 : p.1 0 = p.1 1 := by
          by_contra hne; apply hnz
          change (if p.1 0 = p.1 1 then _ else 0) * _ = 0
          rw [if_neg hne, zero_mul]
        have hp2_01 : p.2 0 = p.2 1 := by
          by_contra hne; apply hnz
          change _ * (if p.2 0 = p.2 1 then _ else 0) = 0
          rw [if_neg hne, mul_zero]
        have hsum0 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) hp
        simp only [Finsupp.add_apply] at hsum0
        have hp2eq : p.2 0 = n - p.1 0 := by omega
        change (if p.1 0 = p.1 1 then eO.symm (sqrtCoeff (p.1 0)) else 0) *
          (if p.2 0 = p.2 1 then eO.symm (sqrtCoeff (p.2 0)) else 0) = _
        rw [if_pos hp1_01, if_pos hp2_01, hp2eq, ← map_mul]
    rw [hsum, ← map_sum, sqrtCoeff_conv n]
    have hα0 : α = 0 ↔ n = 0 := by
      constructor
      · rintro rfl; rfl
      · intro hn; apply Finsupp.ext; intro t; fin_cases t <;> simp [n, hα1, hn]
    have hαs : α = Finsupp.single 0 1 + Finsupp.single 1 1 ↔ n = 1 := by
      constructor
      · intro h; have := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h
        simp [Finsupp.add_apply, Finsupp.single_apply] at this; exact this
      · intro hn; apply Finsupp.ext; intro t; fin_cases t <;> simp [n, hα1, hn, Finsupp.add_apply, Finsupp.single_apply]
    simp only [hα0, hαs]
    rcases n with _ | _ | k <;> simp
  · have hsum0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        MvPowerSeries.coeff p.1 aSeries * MvPowerSeries.coeff p.2 aSeries = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨β, γ⟩ hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hβ : β 0 = β 1
      · by_cases hγ : γ 0 = γ 1
        · exfalso; apply hα
          have h0 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) hp
          have h1 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 1) hp
          simp only [Finsupp.add_apply] at h0 h1
          omega
        · change _ * (if γ 0 = γ 1 then _ else 0) = 0
          rw [if_neg hγ, mul_zero]
      · change (if β 0 = β 1 then _ else 0) * _ = 0
        rw [if_neg hβ, zero_mul]
    rw [hsum0]
    have hne0 : α ≠ 0 := by rintro rfl; exact hα rfl
    have hne1 : α ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; apply hα
      have h0 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 0) h
      have h1 := congrArg (fun φ : Fin 2 →₀ ℕ => φ 1) h
      simp [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
      omega
    rw [if_neg hne0, if_neg hne1, sub_zero]

/-! ### Part 5 & 6: Counterexample and `OMA.disproof` -/

private lemma not_module_finite_mvPowerSeries {O : Type*} [CommRing O] [IsLocalRing O]
    (resO : O →+* ZMod 3) (hsurj : Function.Surjective resO)
    (alg : Algebra O (MvPowerSeries (Fin 2) O))
    (hC : ∀ x : O, @algebraMap O (MvPowerSeries (Fin 2) O) _ _ alg x = MvPowerSeries.C x) :
    ¬ @Module.Finite O (MvPowerSeries (Fin 2) O) _ _ alg.toModule := by
  intro hfin
  obtain ⟨s, hs⟩ := @Module.Finite.fg_top O (MvPowerSeries (Fin 2) O) _ _ alg.toModule hfin
  let k := s.card + 1
  let T : MvPowerSeries (Fin 2) O → (Fin k → ZMod 3) :=
    fun f i => resO (MvPowerSeries.coeff (Finsupp.single 0 i.val) f)
  have hT_zero : T 0 = 0 := by ext i; simp [T]
  have hT_add : ∀ f g, T (f + g) = T f + T g := fun f g => by ext i; simp [T, map_add]
  have hT_smul : ∀ (r : O) (f : MvPowerSeries (Fin 2) O),
      T (@HSMul.hSMul O (MvPowerSeries (Fin 2) O) (MvPowerSeries (Fin 2) O)
        (@instHSMul O (MvPowerSeries (Fin 2) O) alg.toSMul) r f) = (resO r) • T f := by
    intro r f
    ext i
    change resO (MvPowerSeries.coeff (Finsupp.single 0 i.val)
      (@HSMul.hSMul O (MvPowerSeries (Fin 2) O) (MvPowerSeries (Fin 2) O)
        (@instHSMul O (MvPowerSeries (Fin 2) O) alg.toSMul) r f)) =
      resO r * resO (MvPowerSeries.coeff (Finsupp.single 0 i.val) f)
    rw [@Algebra.smul_def O (MvPowerSeries (Fin 2) O) _ _ alg, hC r,
      MvPowerSeries.coeff_C_mul, map_mul]
  have hT_surj : Function.Surjective T := by
    intro v
    choose l hl using fun i : Fin k => hsurj (v i)
    refine ⟨∑ i : Fin k, MvPowerSeries.C (l i) * MvPowerSeries.X (0 : Fin 2) ^ i.val, ?_⟩
    ext i
    simp only [T, map_sum]
    have hcoeff : ∀ j : Fin k,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i.val)
          (MvPowerSeries.C (l j) * MvPowerSeries.X (0 : Fin 2) ^ j.val) =
          if i = j then l j else 0 := by
      intro j
      have h := coeff_C_mul_X_pow (O := O) j.val 0 (l j) (Finsupp.single (0 : Fin 2) i.val)
      simp only [pow_zero, mul_one] at h
      rw [h, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (fun heq => hij (Fin.ext heq.1)), if_neg hij]
    simp only [hcoeff]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, hl i]
    · intro j _ hji
      rw [if_neg hji.symm, map_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hspan : Submodule.span (ZMod 3) ((s.image T : Finset (Fin k → ZMod 3)) : Set (Fin k → ZMod 3)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨f, rfl⟩ := hT_surj v
    have hf : f ∈ @Submodule.span O (MvPowerSeries (Fin 2) O) _ _ alg.toModule
        (s : Set (MvPowerSeries (Fin 2) O)) := by rw [hs]; trivial
    refine @Submodule.span_induction O (MvPowerSeries (Fin 2) O) _ _ alg.toModule
        (s : Set (MvPowerSeries (Fin 2) O)) (fun x _ => T x ∈ Submodule.span (ZMod 3)
          ((s.image T : Finset (Fin k → ZMod 3)) : Set (Fin k → ZMod 3))) ?_ ?_ ?_ ?_ f hf
    · intro g hg
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem T hg))
    · rw [hT_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [hT_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [hT_smul]
      exact Submodule.smul_mem _ (resO r) hx
  have hle : Module.finrank (ZMod 3) (Fin k → ZMod 3) ≤ (s.image T).card := by
    have h := finrank_span_le_card (R := ZMod 3) (s.image T : Set (Fin k → ZMod 3))
    rw [hspan] at h
    simpa using h
  have hcard : (s.image T).card ≤ s.card := Finset.card_image_le
  have hdim : Module.finrank (ZMod 3) (Fin k → ZMod 3) = k := Module.finrank_fin_fun (ZMod 3)
  omega

private lemma totallyDisconnectedSpace_of_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs x hx y hy => ?_⟩
  by_contra hxy
  have hne := hs {x} {x}ᶜ (isOpen_discrete {x}) (isOpen_discrete {x}ᶜ)
    (fun z _ => by by_cases h : z = x <;> simp [h])
    ⟨x, hx, rfl⟩ ⟨y, hy, Ne.symm hxy⟩
  rcases hne with ⟨z, _, hz1, hz2⟩
  exact hz2 hz1

private noncomputable def eRes3
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (eO : (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ℤ_[3])
    [IsLocalHom eO.toRingHom] [IsLocalHom eO.symm.toRingHom] :
    IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3 :=
  { toFun := PadicInt.residueField.toRingHom.comp (IsLocalRing.ResidueField.map eO.toRingHom)
    invFun := (IsLocalRing.ResidueField.map eO.symm.toRingHom).comp
      PadicInt.residueField.symm.toRingHom
    left_inv := fun z => by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      simp [IsLocalRing.ResidueField.map_residue]
    right_inv := fun z => by
      obtain ⟨x, rfl⟩ := PadicInt.residueField.surjective z
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
      simp [IsLocalRing.ResidueField.map_residue]
    map_mul' := fun a b => by simp [map_mul]
    map_add' := fun a b => by simp [map_add] }

private def Jbar3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := ![![1, 0], ![0, -1]]

private lemma hJbar3 : Jbar3 * Jbar3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def JbarGL3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  ⟨Jbar3, Jbar3, hJbar3, hJbar3⟩

private def rhoBar3 : Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  { toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else JbarGL3
    map_one' := by simp
    map_mul' := fun x y => by
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hadd : (1 : ZMod 2) + 1 = 0 := by decide
      change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then
        (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) else JbarGL3) =
        (if Multiplicative.toAdd x = 0 then 1 else JbarGL3) *
        (if Multiplicative.toAdd y = 0 then 1 else JbarGL3)
      rcases hz2 (Multiplicative.toAdd x) with hx | hx <;>
        rcases hz2 (Multiplicative.toAdd y) with hy | hy <;>
        simp [hx, hy, hadd]
      ext i j
      exact (congrFun (congrFun hJbar3 i) j).symm }

private noncomputable abbrev RObj3
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsNoetherianRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))
      (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3) :
    OMA.S_mo_123254.CNLObj (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) (ZMod 3)
      (e_res.toRingHom.comp (IsLocalRing.residue (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))) :=
  let _ : IsLocalHom (algebraMap (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])
      (MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))) :=
    ⟨fun {x} hx => MvPowerSeries.isUnit_iff_constantCoeff.mp hx⟩
  let R_resIso := (residueEquivMvPowerSeries (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])).trans e_res
  { carrier := MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])
    commRing := inferInstance
    isLocalRing := inferInstance
    isNoetherian := inferInstance
    algebra := inferInstance
    isLocalHom := inferInstance
    isComplete := isAdicComplete_mvPowerSeries inferInstance
    resIso := R_resIso
    res_comp := by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply, R_resIso, RingEquiv.toRingHom_eq_coe]
      change e_res (residueEquivMvPowerSeries _
        (IsLocalRing.residue (MvPowerSeries (Fin 2) _) (MvPowerSeries.C x))) =
        e_res (IsLocalRing.residue _ x)
      simp [residueEquivMvPowerSeries, IsLocalRing.ResidueField.map_residue] }

private noncomputable def Mmat3 :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])) :=
  ![![aSeries, MvPowerSeries.X 0], ![MvPowerSeries.X 1, -aSeries]]

private lemma hMmat3_00 : Mmat3 0 0 = aSeries := rfl
private lemma hMmat3_01 : Mmat3 0 1 = MvPowerSeries.X 0 := rfl
private lemma hMmat3_10 : Mmat3 1 0 = MvPowerSeries.X 1 := rfl
private lemma hMmat3_11 : Mmat3 1 1 = -aSeries := rfl

private lemma hMmat3_sq : Mmat3 * Mmat3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · rw [hMmat3_00, hMmat3_01, hMmat3_10, aSeries_sq]; ring
  · rw [hMmat3_00, hMmat3_01, hMmat3_11]; ring
  · rw [hMmat3_10, hMmat3_11, hMmat3_00]; ring
  · rw [hMmat3_10, hMmat3_01, hMmat3_11, neg_mul, mul_neg, neg_neg, aSeries_sq]; ring

private noncomputable def Mgl3 :
    Matrix.GeneralLinearGroup (Fin 2)
      (MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])) :=
  ⟨Mmat3, Mmat3, hMmat3_sq, hMmat3_sq⟩

private lemma hMgl3_sq : Mgl3 * Mgl3 = 1 := by
  ext1
  exact Matrix.ext fun i j => congrFun (congrFun hMmat3_sq i) j

private noncomputable def rhoUniv3
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsNoetherianRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))
      (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3)
    [TopologicalSpace (Multiplicative (ZMod 2))] [DiscreteTopology (Multiplicative (ZMod 2))]
    [IsTopologicalGroup (Multiplicative (ZMod 2))] :
    OMA.S_mo_123254.Lift (Multiplicative (ZMod 2)) 2 rhoBar3 (RObj3 e_res) :=
  let hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let hadd : (1 : ZMod 2) + 1 = 0 := by decide
  { toMonoidHom :=
      { toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else Mgl3
        map_one' := by simp
        map_mul' := fun x y => by
          change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then
            (1 : Matrix.GeneralLinearGroup (Fin 2) (RObj3 e_res).carrier) else Mgl3) =
            (if Multiplicative.toAdd x = 0 then 1 else Mgl3) *
            (if Multiplicative.toAdd y = 0 then 1 else Mgl3)
          rcases hz2 (Multiplicative.toAdd x) with hx | hx <;>
            rcases hz2 (Multiplicative.toAdd y) with hy | hy <;>
            simp [hx, hy, hadd, hMgl3_sq] }
    continuous_entries := by
      intro _ _
      letI := (IsLocalRing.maximalIdeal (RObj3 e_res).carrier).adicTopology
      exact continuous_of_discreteTopology
    lifts := fun g i j => by
      have hcc_a : MvPowerSeries.constantCoeff aSeries = 1 := by
        change aSeries 0 = 1
        simp [aSeries, sqrtCoeff]
      have hres_a : (RObj3 e_res).res aSeries = 1 := by
        change ((residueEquivMvPowerSeries _).trans e_res)
          (IsLocalRing.residue _ aSeries) = 1
        simp [residueEquivMvPowerSeries, IsLocalRing.ResidueField.map_residue, hcc_a]
      have hres_X0 : (RObj3 e_res).res (MvPowerSeries.X 0) = 0 := by
        change ((residueEquivMvPowerSeries _).trans e_res)
          (IsLocalRing.residue _ (MvPowerSeries.X 0)) = 0
        simp [residueEquivMvPowerSeries, IsLocalRing.ResidueField.map_residue]
      have hres_X1 : (RObj3 e_res).res (MvPowerSeries.X 1) = 0 := by
        change ((residueEquivMvPowerSeries _).trans e_res)
          (IsLocalRing.residue _ (MvPowerSeries.X 1)) = 0
        simp [residueEquivMvPowerSeries, IsLocalRing.ResidueField.map_residue]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hz2 (Multiplicative.toAdd g) with hg | hg
      · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
        subst hg1
        simp only [map_one, Units.val_one]
        fin_cases i <;> fin_cases j <;> simp [Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · have hgσ : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
        have hgne : g ≠ 1 := by rw [hgσ]; decide
        simp only [hg, h10, ↓reduceIte, rhoBar3, MonoidHom.coe_mk, OneHom.coe_mk]
        fin_cases i <;> fin_cases j <;>
          simp [Fin.isValue, Fin.zero_eta, Fin.mk_one, Mgl3, Mmat3, JbarGL3, Jbar3]
        · exact hres_a
        · exact hres_X0
        · exact hres_X1
        · exact hres_a }

private lemma hRep3_phi_res
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsNoetherianRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))
      (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3)
    (A : OMA.S_mo_123254.CNLObj (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) (ZMod 3)
      (e_res.toRingHom.comp (IsLocalRing.residue (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))))
    (b' c' : A.carrier)
    (hb' : b' ∈ IsLocalRing.maximalIdeal A.carrier)
    (hc' : c' ∈ IsLocalRing.maximalIdeal A.carrier) :
    A.res.comp (evalBCHom A.isComplete b' c' hb' hc').toRingHom = (RObj3 e_res).res := by
  ext f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hspec : MvPolynomial.eval₂Hom (algebraMap (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) A.carrier)
      ![b', c'] (truncMvPoly 1 f) - evalBCHom A.isComplete b' c' hb' hc' f ∈
      IsLocalRing.maximalIdeal A.carrier := by
    have h := evalBCVal_spec A.isComplete b' c' hb' hc' f 1
    rw [pow_one] at h
    exact h
  have hres_diff : A.res (MvPolynomial.eval₂Hom
      (algebraMap (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) A.carrier) ![b', c']
      (truncMvPoly 1 f) - evalBCHom A.isComplete b' c' hb' hc' f) = 0 := by
    simp only [OMA.S_mo_123254.CNLObj.res, RingHom.coe_comp, Function.comp_apply]
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hspec, map_zero]
  rw [map_sub, sub_eq_zero] at hres_diff
  rw [← hres_diff]
  have htr1 : truncMvPoly 1 f = MvPolynomial.C (MvPowerSeries.constantCoeff f) := by
    ext α
    simp only [coeff_truncMvPoly, MvPolynomial.coeff_C]
    by_cases hlt : deg2 α < 1 <;> by_cases h0 : α = 0
    · subst h0; simp [deg2]
    · exfalso; exact h0 ((deg2_eq_zero_iff α).mp (by omega))
    · exfalso; subst h0; simp [deg2] at hlt
    · simp [hlt, Ne.symm h0]
  rw [htr1, MvPolynomial.eval₂Hom_C]
  have hAcomp := congrFun (congrArg DFunLike.coe A.res_comp) (MvPowerSeries.constantCoeff f)
  simp only [RingHom.coe_comp, Function.comp_apply] at hAcomp
  change A.resIso.toRingHom (IsLocalRing.residue A.carrier (algebraMap _ A.carrier (MvPowerSeries.constantCoeff f))) =
    ((residueEquivMvPowerSeries _).trans e_res) (IsLocalRing.residue _ f)
  rw [hAcomp]
  simp [residueEquivMvPowerSeries, IsLocalRing.ResidueField.map_residue]

private lemma hRep3_unique
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsNoetherianRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))
      (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3)
    [TopologicalSpace (Multiplicative (ZMod 2))] [DiscreteTopology (Multiplicative (ZMod 2))]
    [IsTopologicalGroup (Multiplicative (ZMod 2))]
    {A : OMA.S_mo_123254.CNLObj (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) (ZMod 3)
      (e_res.toRingHom.comp (IsLocalRing.residue (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])))}
    {ρ : OMA.S_mo_123254.Lift (Multiplicative (ZMod 2)) 2 rhoBar3 A}
    (φ φ' : OMA.S_mo_123254.CNLHom (RObj3 e_res) A)
    (hφ : OMA.S_mo_123254.IsPushforward φ (rhoUniv3 e_res) ρ)
    (hφ' : OMA.S_mo_123254.IsPushforward φ' (rhoUniv3 e_res) ρ) :
    φ' = φ := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hσ1 : Multiplicative.toAdd σ = 1 := rfl
  have hσ_ne : σ ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  cases φ' with | mk φ'_alg hφ'_res =>
  cases φ with | mk φ_alg' hφ_res' =>
  congr 1
  ext f
  have hX0' : φ'_alg (MvPowerSeries.X 0) = φ_alg' (MvPowerSeries.X 0) := by
    have h1 := hφ' σ 0 1
    have h2 := hφ σ 0 1
    simpa [rhoUniv3, hσ1, hσ_ne, h10, Mgl3, Mmat3] using h1.trans h2.symm
  have hX1' : φ'_alg (MvPowerSeries.X 1) = φ_alg' (MvPowerSeries.X 1) := by
    have h1 := hφ' σ 1 0
    have h2 := hφ σ 1 0
    simpa [rhoUniv3, hσ1, hσ_ne, h10, Mgl3, Mmat3] using h1.trans h2.symm
  rw [← sub_eq_zero]
  apply A.isComplete.toIsHausdorff.haus'
  intro n
  rw [smod_iff_mem_pow, sub_zero]
  have hrem : f - truncPoly n f ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2)
        (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])) ^ n := by
    apply mem_pow_of_coeff_zero_lt
    intro α hα
    rw [map_sub, coeff_truncPoly, if_pos hα, sub_self]
  have h_ideal : ∀ (g : OMA.S_mo_123254.CNLHom (RObj3 e_res) A)
      (x : MvPowerSeries (Fin 2) (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])),
      x ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2)
        (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])) ^ n →
      g.toAlgHom x ∈ IsLocalRing.maximalIdeal A.carrier ^ n := by
    intro g x hx
    have hle : Ideal.map g.toAlgHom.toRingHom (IsLocalRing.maximalIdeal (RObj3 e_res).carrier) ≤
        IsLocalRing.maximalIdeal A.carrier := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
      intro hu
      letI : IsLocalHom g.toAlgHom.toRingHom := g.isLocalHom
      exact (IsLocalRing.mem_maximalIdeal _).mp hy (IsLocalHom.map_nonunit _ hu)
    have hpow : Ideal.map g.toAlgHom.toRingHom (IsLocalRing.maximalIdeal (RObj3 e_res).carrier ^ n) ≤
        IsLocalRing.maximalIdeal A.carrier ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hle n
    exact hpow (Ideal.mem_map_of_mem _ hx)
  have h1 := h_ideal ⟨φ'_alg, hφ'_res⟩ _ hrem
  have h2 := h_ideal ⟨φ_alg', hφ_res'⟩ _ hrem
  have hC : ∀ c : (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]),
      φ'_alg (MvPowerSeries.C c) = φ_alg' (MvPowerSeries.C c) := fun c =>
    (φ'_alg.commutes c).trans (φ_alg'.commutes c).symm
  have htr_eq : φ'_alg (truncPoly n f) = φ_alg' (truncPoly n f) := by
    simp only [truncPoly, map_sum, map_mul, map_pow, hC, hX0', hX1']
  have hdiff : φ'_alg f - φ_alg' f =
      φ'_alg (f - truncPoly n f) - φ_alg' (f - truncPoly n f) := by
    rw [map_sub, map_sub, htr_eq]
    ring
  rw [hdiff]
  exact Ideal.sub_mem _ h1 h2

private lemma hRep3
    [IsLocalRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsNoetherianRing (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    [IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]))
      (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])]
    (e_res : IsLocalRing.ResidueField (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3]) ≃+* ZMod 3)
    [TopologicalSpace (Multiplicative (ZMod 2))] [DiscreteTopology (Multiplicative (ZMod 2))]
    [IsTopologicalGroup (Multiplicative (ZMod 2))] :
    OMA.S_mo_123254.Represents (Multiplicative (ZMod 2)) 2 rhoBar3 (RObj3 e_res) (rhoUniv3 e_res) := by
  intro A ρ
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hσ1 : Multiplicative.toAdd σ = 1 := rfl
  have hσ_ne : σ ≠ 1 := by decide
  have hσ_sq : σ * σ = 1 := by decide
  let N := (ρ.toMonoidHom σ).val
  let a' := N 0 0
  let b' := N 0 1
  let c' := N 1 0
  let d' := N 1 1
  have hN_sq : N * N = 1 := by
    have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) A.carrier => u.val)
      (by rw [← map_mul, hσ_sq, map_one] : ρ.toMonoidHom σ * ρ.toMonoidHom σ = 1)
    simpa [N] using this
  have hb'_res : A.res b' = 0 := by simpa [b', N, rhoBar3, hσ1, hσ_ne, JbarGL3, Jbar3] using ρ.lifts σ 0 1
  have hc'_res : A.res c' = 0 := by simpa [c', N, rhoBar3, hσ1, hσ_ne, JbarGL3, Jbar3] using ρ.lifts σ 1 0
  have ha'_res : A.res a' = 1 := by simpa [a', N, rhoBar3, hσ1, hσ_ne, JbarGL3, Jbar3] using ρ.lifts σ 0 0
  have hd'_res : A.res d' = -1 := by simpa [d', N, rhoBar3, hσ1, hσ_ne, JbarGL3, Jbar3] using ρ.lifts σ 1 1
  have hb' : b' ∈ IsLocalRing.maximalIdeal A.carrier := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    exact A.resIso.injective (by simpa [OMA.S_mo_123254.CNLObj.res] using hb'_res)
  have hc' : c' ∈ IsLocalRing.maximalIdeal A.carrier := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    exact A.resIso.injective (by simpa [OMA.S_mo_123254.CNLObj.res] using hc'_res)
  have ha2 : a' * a' + b' * c' = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a', b', c'] using congrFun (congrFun hN_sq 0) 0
  have hd2 : c' * b' + d' * d' = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, b', c', d'] using congrFun (congrFun hN_sq 1) 1
  have had_unit : IsUnit (a' - d') := by
    by_contra hnu
    have hm := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h0 : A.res (a' - d') = 0 := by
      simp [OMA.S_mo_123254.CNLObj.res, (IsLocalRing.residue_eq_zero_iff _).mpr hm]
    rw [map_sub, ha'_res, hd'_res] at h0
    exact absurd h0 (by decide)
  have hd'_eq : d' = -a' := by
    have hmul : (a' + d') * (a' - d') = 0 := by
      calc (a' + d') * (a' - d') = (a' * a' + b' * c') - (c' * b' + d' * d') := by ring
        _ = 1 - 1 := by rw [ha2, hd2]
        _ = 0 := sub_self 1
    rcases had_unit with ⟨u, hu⟩
    have h0 : (a' + d') * (u : A.carrier) = 0 := hu ▸ hmul
    have h1 : a' + d' = 0 := by
      calc a' + d' = (a' + d') * (u : A.carrier) * (u⁻¹ : A.carrierˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [h0, zero_mul]
    exact eq_neg_of_add_eq_zero_right h1
  let φ_alg : (RObj3 e_res).carrier →ₐ[(integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])] A.carrier :=
    evalBCHom A.isComplete b' c' hb' hc'
  have hφ_res : A.res.comp φ_alg.toRingHom = (RObj3 e_res).res :=
    hRep3_phi_res e_res A b' c' hb' hc'
  have _ : IsLocalHom φ_alg.toRingHom := ⟨fun {f} hf => by
    by_contra hnu
    have hm : f ∈ IsLocalRing.maximalIdeal (RObj3 e_res).carrier :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h0 : (RObj3 e_res).res f = 0 := by
      simp [OMA.S_mo_123254.CNLObj.res, (IsLocalRing.residue_eq_zero_iff _).mpr hm]
    have hA0 : A.res (φ_alg f) = 0 := by
      change (A.res.comp φ_alg.toRingHom) f = 0
      rw [hφ_res, h0]
    have hAm : φ_alg f ∈ IsLocalRing.maximalIdeal A.carrier := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      exact A.resIso.injective (by simpa [OMA.S_mo_123254.CNLObj.res] using hA0)
    exact ((IsLocalRing.mem_maximalIdeal _).mp hAm) hf⟩
  let φ : OMA.S_mo_123254.CNLHom (RObj3 e_res) A := ⟨φ_alg, hφ_res⟩
  have hφ_push : OMA.S_mo_123254.IsPushforward φ (rhoUniv3 e_res) ρ := by
    have ha_eq : φ_alg aSeries = a' := by
      have hsq : φ_alg aSeries * φ_alg aSeries = a' * a' := by
        rw [← map_mul, aSeries_sq, map_sub, map_one, map_mul, evalBCHom_X0, evalBCHom_X1]
        exact (eq_sub_iff_add_eq.mpr ha2).symm
      have hunit : IsUnit (φ_alg aSeries + a') := by
        by_contra hnu
        have hm := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have h0 : A.res (φ_alg aSeries + a') = 0 := by
          simp [OMA.S_mo_123254.CNLObj.res, (IsLocalRing.residue_eq_zero_iff _).mpr hm]
        rw [map_add, show A.res (φ_alg aSeries) = (A.res.comp φ_alg.toRingHom) aSeries from rfl,
          hφ_res] at h0
        have hres_a : (RObj3 e_res).res aSeries = 1 := by
          simpa [rhoUniv3, hσ1, hσ_ne, Mgl3, Mmat3, rhoBar3, JbarGL3, Jbar3] using
            (rhoUniv3 e_res).lifts σ 0 0
        rw [hres_a, ha'_res] at h0
        exact absurd h0 (by decide)
      have hmul : (φ_alg aSeries - a') * (φ_alg aSeries + a') = 0 := by
        calc (φ_alg aSeries - a') * (φ_alg aSeries + a')
            = φ_alg aSeries * φ_alg aSeries - a' * a' := by ring
          _ = 0 := sub_eq_zero.mpr hsq
      rcases hunit with ⟨u, hu⟩
      have h0 : (φ_alg aSeries - a') * (u : A.carrier) = 0 := hu ▸ hmul
      have h1 : φ_alg aSeries - a' = 0 := by
        calc φ_alg aSeries - a'
            = (φ_alg aSeries - a') * (u : A.carrier) * (u⁻¹ : A.carrierˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = 0 := by rw [h0, zero_mul]
      exact sub_eq_zero.mp h1
    intro g i j
    rcases hz2 (Multiplicative.toAdd g) with hg | hg
    · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
      subst hg1
      simp only [map_one, Units.val_one]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · have hgσ : g = σ := Multiplicative.toAdd.injective hg
      subst hgσ
      have hne10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [rhoUniv3, MonoidHom.coe_mk, OneHom.coe_mk, hσ1, hne10, ↓reduceIte, Mgl3]
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · exact ha_eq
      · exact evalBCHom_X0 A.isComplete b' c' hb' hc'
      · exact evalBCHom_X1 A.isComplete b' c' hb' hc'
      · rw [hMmat3_11, map_neg, ha_eq, ← hd'_eq]
  exact ⟨φ, hφ_push, fun φ' hφ' => hRep3_unique e_res φ φ' hφ_push hφ'⟩

end OMA.P_mo_123254

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123254.main) := by
  intro hmain
  let eO := OMA.P_mo_123254.equivPadicInt 3
  let O := (integralClosure ℤ_[3] ℚ_[3] : Subalgebra ℤ_[3] ℚ_[3])
  letI : IsLocalRing O := OMA.P_mo_123254.isLocalRing_of_ringEquiv eO
  letI : IsNoetherianRing O := OMA.P_mo_123254.isNoetherianRing_of_equiv eO
  letI : IsAdicComplete (IsLocalRing.maximalIdeal O) O :=
    OMA.P_mo_123254.isAdicComplete_of_ringEquiv eO inferInstance
  have _ : IsLocalHom eO.toRingHom := ⟨fun {x} hx => (OMA.P_mo_123254.ringEquiv_isUnit_iff eO).mp hx⟩
  have _ : IsLocalHom eO.symm.toRingHom :=
    ⟨fun {x} hx => (OMA.P_mo_123254.ringEquiv_isUnit_iff eO.symm).mp hx⟩
  let e_res := OMA.P_mo_123254.eRes3 eO
  let resO : O →+* ZMod 3 := e_res.toRingHom.comp (IsLocalRing.residue O)
  have hresO_surj : Function.Surjective resO :=
    e_res.surjective.comp IsLocalRing.residue_surjective
  let G := Multiplicative (ZMod 2)
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  letI : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  letI : CompactSpace G := Finite.compactSpace
  letI : T2Space G := DiscreteTopology.toT2Space
  letI : TotallyDisconnectedSpace G := OMA.P_mo_123254.totallyDisconnectedSpace_of_discrete G
  letI : TopologicalSpace PUnit := ⊥
  haveI : DiscreteTopology PUnit := ⟨rfl⟩
  letI : IsTopologicalGroup PUnit :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  letI : CompactSpace PUnit := Finite.compactSpace
  letI : T2Space PUnit := DiscreteTopology.toT2Space
  letI : TotallyDisconnectedSpace PUnit := OMA.P_mo_123254.totallyDisconnectedSpace_of_discrete PUnit
  let f : PUnit →* G := 1
  have hf_norm : f.range.Normal := by
    have hbot : f.range = ⊥ := by ext g; simp [f]
    rw [hbot]; infer_instance
  have hρ_cont : letI : TopologicalSpace (ZMod 3) := ⊥
      ∀ i j : Fin 2, Continuous (fun g => (OMA.P_mo_123254.rhoBar3 g).val i j) := by
    intro _ _
    exact continuous_of_discreteTopology
  let R_obj := OMA.P_mo_123254.RObj3 e_res
  let ρ_univ := OMA.P_mo_123254.rhoUniv3 e_res
  have hRep := OMA.P_mo_123254.hRep3 e_res
  let R'_obj : OMA.S_mo_123254.CNLObj O (ZMod 3) resO :=
    { carrier := O
      commRing := inferInstance
      isLocalRing := inferInstance
      isNoetherian := inferInstance
      algebra := Algebra.id O
      isLocalHom := inferInstance
      isComplete := inferInstance
      resIso := e_res
      res_comp := rfl }
  let ρ'_univ : OMA.S_mo_123254.Lift PUnit 2 (OMA.P_mo_123254.rhoBar3.comp f) R'_obj :=
    { toMonoidHom := 1
      continuous_entries := by
        intro _ _
        simp only [MonoidHom.one_apply, Units.val_one]
        exact @continuous_const _ R'_obj.carrier _ (IsLocalRing.maximalIdeal R'_obj.carrier).adicTopology _
      lifts := fun _ i j => by
        simp only [MonoidHom.one_apply, Units.val_one, map_one, MonoidHom.comp_apply, f]
        fin_cases i <;> fin_cases j <;> simp }
  have hRep' : OMA.S_mo_123254.Represents PUnit 2 (OMA.P_mo_123254.rhoBar3.comp f) R'_obj ρ'_univ := by
    intro A ρ
    have _ : IsLocalHom (Algebra.ofId O A.carrier).toRingHom := A.isLocalHom
    let φ : OMA.S_mo_123254.CNLHom R'_obj A := ⟨Algebra.ofId O A.carrier, A.res_comp⟩
    refine ⟨φ, fun _ i j => ?_, fun φ' _ => ?_⟩
    · have h1 : (ρ.toMonoidHom PUnit.unit) = 1 := ρ.toMonoidHom.map_one
      simp only [φ, ρ'_univ, MonoidHom.one_apply, Units.val_one]
      rw [h1]
      fin_cases i <;> fin_cases j <;> simp
    · cases φ' with | mk φ'_alg hφ'_res =>
      congr 1
      exact AlgHom.ext fun x => AlgHom.commutes φ'_alg x
  let ψ : OMA.S_mo_123254.CNLHom R'_obj R_obj :=
    { toAlgHom := Algebra.ofId O (MvPowerSeries (Fin 2) O)
      isLocalHom := ⟨fun {x} hx => MvPowerSeries.isUnit_iff_constantCoeff.mp hx⟩
      res_comp := R_obj.res_comp }
  have hψ : ∀ g' : PUnit, ∀ i j : Fin 2,
      ψ.toAlgHom ((ρ'_univ.toMonoidHom g').val i j) = (ρ_univ.toMonoidHom (f g')).val i j := by
    intro g' i j
    simp only [ψ, ρ'_univ, MonoidHom.one_apply, Units.val_one, f]
    fin_cases i <;> fin_cases j <;> simp [Fin.isValue, Fin.zero_eta, Fin.mk_one, map_one]
  have hfin := hmain 3 ℚ_[3] (ZMod 3) e_res PUnit G f continuous_of_discreteTopology
    (fun _ _ _ => rfl) hf_norm 2 (by decide) OMA.P_mo_123254.rhoBar3 hρ_cont
    R_obj ρ_univ hRep R'_obj ρ'_univ hRep' ψ hψ
  exact OMA.P_mo_123254.not_module_finite_mvPowerSeries resO hresO_surj
    ψ.toAlgHom.toRingHom.toAlgebra (fun _ => rfl) hfin
