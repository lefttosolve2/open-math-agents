import OMAStatements.S_mo_348091
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Localization.FractionRing

namespace OMA.P_mo_348091

open OMA.S_mo_348091

/-! ## Core Helpers for the Level-`n` Tame Character -/

private theorem varpi_ne_zero {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] {π : K} {ϖ : L}
    (hπ : π ≠ 0) (hϖ : ϖ ^ n = algebraMap K L π) : ϖ ≠ 0 := by
  intro h0
  rw [h0, zero_pow (NeZero.ne n)] at hϖ
  exact hπ ((algebraMap K L).injective (hϖ.symm.trans (map_zero _).symm))

private theorem tameCharVal_pow_eq_one {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] {π : K} {ϖ : L}
    (hπ : π ≠ 0) (hϖ : ϖ ^ n = algebraMap K L π) (σ : L ≃ₐ[K] L) :
    (tameCharVal ϖ σ) ^ n = 1 := by
  have hϖ0 : ϖ ≠ 0 := varpi_ne_zero hπ hϖ
  unfold tameCharVal
  rw [div_pow, ← map_pow, hϖ, AlgEquiv.commutes]
  exact div_self (pow_ne_zero n hϖ0 |> fun h => hϖ ▸ h)

private theorem fixes_of_pow_eq_one {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] {I : Subgroup (L ≃ₐ[K] L)}
    (hI : FixesRootsOfUnity n I) {τ : L ≃ₐ[K] L} (hτ : τ ∈ I) {x : L} (hx : x ^ n = 1) :
    τ x = x := by
  let ζ : rootsOfUnity n L := rootsOfUnity.mkOfPowEq x hx
  have hζ : ((ζ : Lˣ) : L) = x := rfl
  simpa [hζ] using hI τ hτ ζ

/-! ## Part 1: Homomorphism Property and Independence of Uniformizer / `n`-th Root -/

private theorem part1_proof : part1_tame_character_hom_and_independence := by
  intro K L _ _ _ n _ π ϖ I hπ hϖ hI
  have hϖ0 : ϖ ≠ 0 := varpi_ne_zero hπ hϖ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ _
    exact tameCharVal_pow_eq_one hπ hϖ τ
  · intro τ₁ hτ₁ τ₂ _
    have hpow₂ : (tameCharVal ϖ τ₂) ^ n = 1 := tameCharVal_pow_eq_one hπ hϖ τ₂
    have hfix : τ₁ (tameCharVal ϖ τ₂) = tameCharVal ϖ τ₂ :=
      fixes_of_pow_eq_one hI hτ₁ hpow₂
    have hτ₂ : τ₂ ϖ = tameCharVal ϖ τ₂ * ϖ := by
      unfold tameCharVal
      exact (div_mul_cancel₀ (τ₂ ϖ) hϖ0).symm
    change τ₁ (τ₂ ϖ) / ϖ = (τ₁ ϖ / ϖ) * tameCharVal ϖ τ₂
    rw [hτ₂, map_mul, hfix]
    ring
  · intro ϖ' hϖ' τ hτ
    have hϖ'0 : ϖ' ≠ 0 := varpi_ne_zero hπ hϖ'
    let η : L := ϖ' / ϖ
    have hη_ne : η ≠ 0 := div_ne_zero hϖ'0 hϖ0
    have hη_pow : η ^ n = 1 := by
      dsimp only [η]
      rw [div_pow, hϖ', hϖ]
      exact div_self (by rw [← hϖ]; exact pow_ne_zero n hϖ0)
    have hfix : τ η = η := fixes_of_pow_eq_one hI hτ hη_pow
    have hmul : ϖ' = η * ϖ := (div_mul_cancel₀ ϖ' hϖ0).symm
    unfold tameCharVal
    rw [hmul, map_mul, hfix]
    field_simp [hη_ne, hϖ0]
  · intro u v hu hv hfix_v τ hτ
    have hv0 : v ≠ 0 := varpi_ne_zero hu hv
    unfold tameCharVal
    rw [map_mul, hfix_v τ hτ]
    field_simp [hv0, hϖ0]

/-! ## Part 2: Deligne's Conjugation Equivariance (SGA 7-1 Exp. I (0.3.1)) -/

private theorem part2_proof : part2_conjugation_equivariance_deligne := by
  intro K L _ _ _ n _ π ϖ I hπ hϖ hI
  have hϖ0 : ϖ ≠ 0 := varpi_ne_zero hπ hϖ
  refine ⟨?_, ?_⟩
  · intro g τ hτ
    let η : L := tameCharVal ϖ g⁻¹
    have hη_pow : η ^ n = 1 := tameCharVal_pow_eq_one hπ hϖ g⁻¹
    have hfix_η : τ η = η := fixes_of_pow_eq_one hI hτ hη_pow
    have hg_inv : g⁻¹ ϖ = η * ϖ := by
      dsimp only [η, tameCharVal]
      exact (div_mul_cancel₀ (g⁻¹ ϖ) hϖ0).symm
    have hτ_val : τ ϖ = tameCharVal ϖ τ * ϖ := by
      unfold tameCharVal
      exact (div_mul_cancel₀ (τ ϖ) hϖ0).symm
    have hconj : (g * τ * g⁻¹) ϖ = g (tameCharVal ϖ τ) * ϖ := by
      change g (τ (g⁻¹ ϖ)) = g (tameCharVal ϖ τ) * ϖ
      rw [hg_inv, map_mul, hfix_η, hτ_val, map_mul, map_mul]
      have hrearr : g η * (g (tameCharVal ϖ τ) * g ϖ) = g (tameCharVal ϖ τ) * g (η * ϖ) := by
        rw [map_mul]; ring
      rw [hrearr, ← hg_inv]
      simp
    change (g * τ * g⁻¹) ϖ / ϖ = g (tameCharVal ϖ τ)
    rw [hconj, mul_div_cancel_right₀ _ hϖ0]
  · intro g₁ g₂ τ hcoset _
    have hpow : (tameCharVal ϖ τ) ^ n = 1 := tameCharVal_pow_eq_one hπ hϖ τ
    have hfix : (g₁⁻¹ * g₂) (tameCharVal ϖ τ) = tameCharVal ϖ τ :=
      fixes_of_pow_eq_one hI hcoset hpow
    have h1 := congrArg g₁ hfix
    change g₁ (g₁⁻¹ (g₂ (tameCharVal ϖ τ))) = g₁ (tameCharVal ϖ τ) at h1
    simpa using h1.symm

/-! ## Part 3: Compatibility with the Inverse System `ℤ̂(1) = lim← μ_n` -/

private theorem part3_proof : part3_compatibility_inverse_system := by
  intro K L _ _ _ m n _ _ π ϖ I _ _ _ τ _
  unfold tameCharVal
  rw [div_pow, map_pow]

/-! ## Part 4: Frobenius Cyclotomic Law & Concrete Nontrivial Witness `ℂ(T) / ℝ(T³)` -/

private noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_re, omega3]
    ring_nf
    rw [h3]
    norm_num
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_im, omega3]
    have h3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
    ring_nf
    rw [h3']
    ring

private theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [omega3, Complex.one_re] at hre
  norm_num at hre

private theorem omega3_ne_zero : omega3 ≠ 0 := by
  intro h
  have h3 := omega3_pow_three
  rw [h, zero_pow (by decide)] at h3
  exact zero_ne_one h3

private theorem conj_omega3_eq_inv : starRingEnd ℂ omega3 = omega3⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im, omega3]
    ring

private noncomputable def scalePolyHom (c : ℂ) : Polynomial ℂ →+* Polynomial ℂ :=
  (Polynomial.aeval (Polynomial.C c * Polynomial.X)).toRingHom

private theorem scalePolyHom_comp (c₁ c₂ : ℂ) :
    (scalePolyHom c₁).comp (scalePolyHom c₂) = scalePolyHom (c₁ * c₂) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [scalePolyHom]
  · simp [scalePolyHom, map_mul, mul_assoc, mul_comm c₁ c₂]

private theorem scalePolyHom_one : scalePolyHom (1 : ℂ) = RingHom.id (Polynomial ℂ) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [scalePolyHom]
  · simp [scalePolyHom]

private noncomputable def tauPolyEquiv : Polynomial ℂ ≃+* Polynomial ℂ where
  toFun := scalePolyHom omega3
  invFun := scalePolyHom omega3⁻¹
  left_inv p := by
    change ((scalePolyHom omega3⁻¹).comp (scalePolyHom omega3)) p = p
    rw [scalePolyHom_comp, inv_mul_cancel₀ omega3_ne_zero, scalePolyHom_one]
    rfl
  right_inv p := by
    change ((scalePolyHom omega3).comp (scalePolyHom omega3⁻¹)) p = p
    rw [scalePolyHom_comp, mul_inv_cancel₀ omega3_ne_zero, scalePolyHom_one]
    rfl
  map_mul' := (scalePolyHom omega3).map_mul
  map_add' := (scalePolyHom omega3).map_add

private noncomputable def conjPolyEquiv : Polynomial ℂ ≃+* Polynomial ℂ where
  toFun := Polynomial.map (starRingEnd ℂ)
  invFun := Polynomial.map (starRingEnd ℂ)
  left_inv p := by
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    rw [hcomp, Polynomial.map_id]
  right_inv p := by
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    rw [hcomp, Polynomial.map_id]
  map_mul' _ _ := Polynomial.map_mul (starRingEnd ℂ)
  map_add' _ _ := Polynomial.map_add (starRingEnd ℂ)

private theorem part4_proof : part4_frobenius_law_and_nontrivial_witness := by
  refine ⟨?_, ?_⟩
  · intro K L _ _ _ n q _ π ϖ I g hπ hϖ hI hg_frob τ hτ
    rw [(part2_proof K L n π ϖ I hπ hϖ hI).1 g τ hτ]
    have hpow : (tameCharVal ϖ τ) ^ n = 1 := tameCharVal_pow_eq_one hπ hϖ τ
    let ζ : rootsOfUnity n L := rootsOfUnity.mkOfPowEq (tameCharVal ϖ τ) hpow
    have hζ : ((ζ : Lˣ) : L) = tameCharVal ϖ τ := rfl
    simpa [hζ] using hg_frob ζ
  · let τRat : RatFunc ℂ ≃+* RatFunc ℂ :=
      IsFractionRing.ringEquivOfRingEquiv tauPolyEquiv
    let gRat : RatFunc ℂ ≃+* RatFunc ℂ :=
      IsFractionRing.ringEquivOfRingEquiv conjPolyEquiv
    let K : Subfield (RatFunc ℂ) :=
      { carrier := {x : RatFunc ℂ | gRat x = x ∧ τRat x = x}
        mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => by
          simp only [Set.mem_ofPred_eq, map_mul, ha1, ha2, hb1, hb2, and_self]
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one, and_self]
        add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => by
          simp only [Set.mem_ofPred_eq, map_add, ha1, ha2, hb1, hb2, and_self]
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, and_self]
        neg_mem' := fun {a} ⟨ha1, ha2⟩ => by
          simp only [Set.mem_ofPred_eq, map_neg, ha1, ha2, and_self]
        inv_mem' := fun {a} ⟨ha1, ha2⟩ => by
          simp only [Set.mem_ofPred_eq, map_inv₀, ha1, ha2, and_self] }
    let Xr : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
    have hτ_alg : ∀ p : Polynomial ℂ,
        τRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (tauPolyEquiv p) := fun p =>
      IsFractionRing.ringEquivOfRingEquiv_algebraMap tauPolyEquiv p
    have hg_alg : ∀ p : Polynomial ℂ,
        gRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (conjPolyEquiv p) := fun p =>
      IsFractionRing.ringEquivOfRingEquiv_algebraMap conjPolyEquiv p
    have hτX : τRat Xr = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) * Xr := by
      dsimp only [Xr]
      rw [hτ_alg]
      have hp : tauPolyEquiv Polynomial.X = Polynomial.C omega3 * Polynomial.X := by
        simp [tauPolyEquiv, scalePolyHom]
      rw [hp, map_mul]
    have hgX : gRat Xr = Xr := by
      dsimp only [Xr]
      rw [hg_alg]
      simp [conjPolyEquiv]
    have hτC : ∀ c : ℂ,
        τRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := by
      intro c
      rw [hτ_alg]
      simp [tauPolyEquiv, scalePolyHom]
    have hgC : ∀ c : ℂ,
        gRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (starRingEnd ℂ c)) := by
      intro c
      rw [hg_alg]
      simp [conjPolyEquiv]
    have hX3_mem : Xr ^ 3 ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [map_pow, hgX]
      · rw [map_pow, hτX, mul_pow, ← map_pow, ← map_pow, omega3_pow_three, map_one, map_one,
          one_mul]
    let π : K := ⟨Xr ^ 3, hX3_mem⟩
    have hXr_ne : Xr ≠ 0 := by
      intro h0
      have hX0 : (Polynomial.X : Polynomial ℂ) = 0 :=
        (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (h0.trans (map_zero _).symm)
      exact Polynomial.X_ne_zero hX0
    have hπ_ne : π ≠ 0 := by
      intro h0
      have h1 : Xr ^ 3 = 0 := congrArg Subtype.val h0
      exact pow_ne_zero 3 hXr_ne h1
    let τ : RatFunc ℂ ≃ₐ[K] RatFunc ℂ :=
      { τRat with
        commutes' := fun k => k.2.2 }
    let g : RatFunc ℂ ≃ₐ[K] RatFunc ℂ :=
      { gRat with
        commutes' := fun k => k.2.1 }
    let I : Subgroup (RatFunc ℂ ≃ₐ[K] RatFunc ℂ) := Subgroup.zpowers τ
    have hτ_fixes_mu3 : ∀ ζ : rootsOfUnity 3 (RatFunc ℂ),
        τ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) = ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      intro ζ
      let z : RatFunc ℂ := ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ)
      have hz3 : z ^ 3 = 1 := by
        have h1 : (ζ : (RatFunc ℂ)ˣ) ^ 3 = 1 := by
          have := ζ.2
          rwa [mem_rootsOfUnity] at this
        have h2 := congrArg (fun u : (RatFunc ℂ)ˣ => (u : RatFunc ℂ)) h1
        simpa [z] using h2
      let w : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)
      have hw3 : w ^ 3 = 1 := by
        dsimp only [w]
        rw [← map_pow, ← map_pow, omega3_pow_three, map_one, map_one]
      have hw_sum : 1 + w + w ^ 2 = 0 := by
        have hfac : (w - 1) * (1 + w + w ^ 2) = 0 := by
          calc (w - 1) * (1 + w + w ^ 2) = w ^ 3 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hw3
        have hw_ne1 : w ≠ 1 := by
          intro h1
          have hp : (Polynomial.C omega3 : Polynomial ℂ) = 1 :=
            IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h1.trans (map_one _).symm)
          have hc : omega3 = 1 := by
            have := congrArg (fun p : Polynomial ℂ => p.coeff 0) hp
            simpa using this
          exact omega3_ne_one hc
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne1)
      have hsplit : (z - 1) * (z - w) * (z - w ^ 2) = 0 := by
        calc (z - 1) * (z - w) * (z - w ^ 2)
            = z ^ 3 - w ^ 3 - z ^ 2 * (1 + w + w ^ 2) + z * w * (1 + w + w ^ 2) := by ring
          _ = 0 := by rw [hz3, hw3, hw_sum]; ring
      have hcases : z = 1 ∨ z = w ∨ z = w ^ 2 := by
        rcases mul_eq_zero.mp hsplit with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
      change τ z = z
      rcases hcases with h1 | h2 | h3
      · rw [h1, map_one]
      · rw [h2]; exact hτC omega3
      · rw [h3, map_pow]; congr 1; exact hτC omega3
    have hI_fixes : FixesRootsOfUnity 3 I := by
      intro σ hσ ζ
      rcases Subgroup.mem_zpowers_iff.mp hσ with ⟨k, rfl⟩
      have hfix_zpow : ∀ m : ℤ,
          (τ ^ m) ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) = ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [zpow_add, zpow_one]
          change (τ ^ (m : ℤ)) (τ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ)) = _
          rw [hτ_fixes_mu3 ζ, ih]
        | pred m ih =>
          rw [zpow_sub, zpow_one]
          change (τ ^ (- (m : ℤ))) (τ⁻¹ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ)) = _
          have hinv : τ⁻¹ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) = ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
            have h1 := congrArg (τ⁻¹ : RatFunc ℂ ≃ₐ[K] RatFunc ℂ) (hτ_fixes_mu3 ζ)
            change τ.symm (τ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ)) =
              τ.symm ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) at h1
            rw [τ.symm_apply_apply] at h1
            exact h1.symm
          rw [hinv, ih]
      exact hfix_zpow k
    have hchar_τ : tameCharVal Xr τ =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) := by
      unfold tameCharVal
      change τRat Xr / Xr = _
      rw [hτX, mul_div_cancel_right₀ _ hXr_ne]
    have hchar_conj : tameCharVal Xr (g * τ * g⁻¹) = (tameCharVal Xr τ)⁻¹ := by
      have hdel := (part2_proof K (RatFunc ℂ) 3 π Xr I hπ_ne rfl hI_fixes).1 g τ
        (Subgroup.mem_zpowers τ)
      rw [hdel, hchar_τ]
      change gRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) = _
      rw [hgC omega3, conj_omega3_eq_inv]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ omega3_ne_zero, map_one, map_one]
    have hne_conj : g * τ * g⁻¹ ≠ τ := by
      intro heq
      have h1 : (tameCharVal Xr τ)⁻¹ = tameCharVal Xr τ := by
        rw [← hchar_conj, heq]
      rw [hchar_τ] at h1
      have h2 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) ^ 2 = 1 := by
        have hw_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) ≠ 0 := by
          intro h0
          have hp : (Polynomial.C omega3 : Polynomial ℂ) = 0 :=
            IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h0.trans (map_zero _).symm)
          exact omega3_ne_zero (by simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) hp)
        calc (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) ^ 2
            = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3))⁻¹ *
                (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) := by
                  rw [sq, h1]
          _ = 1 := inv_mul_cancel₀ hw_ne
      have h3 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) ^ 3 = 1 := by
        rw [← map_pow, ← map_pow, omega3_pow_three, map_one, map_one]
      have hw1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) = 1 := by
        calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)
            = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) * 1 := (mul_one _).symm
          _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3) *
                (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) ^ 2 := by rw [h2]
          _ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C omega3)) ^ 3 := by ring
          _ = 1 := h3
      have hp1 : (Polynomial.C omega3 : Polynomial ℂ) = 1 :=
        IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (hw1.trans (map_one _).symm)
      exact omega3_ne_one (by simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) hp1)
    exact ⟨K, π, I, g, τ, hπ_ne, rfl, hI_fixes, Subgroup.mem_zpowers τ, hne_conj, hchar_conj⟩

end OMA.P_mo_348091

theorem OMA.solution : type_of% @OMA.S_mo_348091.main :=
  ⟨OMA.P_mo_348091.part1_proof,
   OMA.P_mo_348091.part2_proof,
   OMA.P_mo_348091.part3_proof,
   OMA.P_mo_348091.part4_proof⟩
