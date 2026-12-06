import OMAReductions.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1_H2_R1

/-!
# Proof of `aist-apn-x3-trace-ccz-permutation.R1.H1.R1.H2.R1.H1`

Proves that any pair of bijective linear graph projections `(L₁, L₂)` for `F n a` induces two
disjoint `ZMod 2`-subspaces `V₀, W₀ ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ` of `finrank ≥ n - 1` consisting of Walsh
zeros of `x ↦ x^3`.
-/

open OMA.S_aist_apn_x3_trace_ccz_permutation

theorem OMA.solution : OMA.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1_H2_R1.H1 := by
  intro n hn_pos a ha L₁ L₂ hL h1_bij h2_bij
  letI : Fact (0 < n) := ⟨hn_pos⟩
  let F2n := GaloisField 2 n
  have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) F2n) :=
    Algebra.trace_surjective (ZMod 2) F2n
  -- Trace pairing Φ : (F2n × F2n) →ₗ[ZMod 2] ((F2n × F2n) →ₗ[ZMod 2] ZMod 2)
  let Φ : (F2n × F2n) →ₗ[ZMod 2] ((F2n × F2n) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun p =>
        { toFun := fun q => Algebra.trace (ZMod 2) F2n (p.1 * q.1 + p.2 * q.2)
          map_add' := fun q₁ q₂ => by
            simp only [mul_add, add_add_add_comm, map_add]
          map_smul' := fun c q => by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Algebra.smul_def]
            ring_nf
            rw [← mul_add, ← Algebra.smul_def, map_smul, smul_eq_mul] }
      map_add' := fun p₁ p₂ => by
        ext q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
          Prod.snd_add, add_mul, add_add_add_comm, map_add]
      map_smul' := fun c p => by
        ext q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Algebra.smul_def]
        ring_nf
        rw [← mul_add, ← Algebra.smul_def, map_smul, smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨z, hz⟩ := htr_surj 1
    have hp1 : p.1 = 0 := by
      by_contra hne
      have hq := LinearMap.congr_fun hp (p.1⁻¹ * z, 0)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, mul_zero, add_zero,
        ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at hq
      exact one_ne_zero hq
    have hp2 : p.2 = 0 := by
      by_contra hne
      have hq := LinearMap.congr_fun hp (0, p.2⁻¹ * z)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, mul_zero, zero_add,
        ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at hq
      exact one_ne_zero hq
    exact Prod.ext hp1 hp2
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Module.finrank_linearMap])).mp hΦ_inj
  let Φe : (F2n × F2n) ≃ₗ[ZMod 2] ((F2n × F2n) →ₗ[ZMod 2] ZMod 2) :=
    LinearEquiv.ofBijective Φ hΦ_bij
  -- Dual embeddings of (F2n →ₗ[ZMod 2] ZMod 2) via L₁ and L₂
  let T₁ : (F2n →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (F2n × F2n) :=
    { toFun := fun ℓ => Φe.symm (ℓ.comp L₁)
      map_add' := fun ℓ₁ ℓ₂ => by
        rw [← map_add]
        congr 1
        ext p
        simp
      map_smul' := fun c ℓ => by
        rw [← map_smul]
        congr 1
        ext p
        simp }
  let T₂ : (F2n →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (F2n × F2n) :=
    { toFun := fun ℓ => Φe.symm (ℓ.comp L₂)
      map_add' := fun ℓ₁ ℓ₂ => by
        rw [← map_add]
        congr 1
        ext p
        simp
      map_smul' := fun c ℓ => by
        rw [← map_smul]
        congr 1
        ext p
        simp }
  let V := LinearMap.range T₁
  let W := LinearMap.range T₂
  have hL_equiv : (F2n × F2n) ≃ (F2n × F2n) := Equiv.ofBijective _ hL
  have hT₁_inj : Function.Injective T₁ := by
    rw [injective_iff_map_eq_zero]
    intro ℓ hℓ
    have hcomp : ℓ.comp L₁ = 0 := by
      have := congrArg Φe hℓ
      simpa [T₁] using this
    ext y
    obtain ⟨q, hq⟩ := hL_equiv.surjective (y, 0)
    have hq1 : L₁ q = y := congrArg Prod.fst hq
    simpa [hq1] using LinearMap.congr_fun hcomp q
  have hT₂_inj : Function.Injective T₂ := by
    rw [injective_iff_map_eq_zero]
    intro ℓ hℓ
    have hcomp : ℓ.comp L₂ = 0 := by
      have := congrArg Φe hℓ
      simpa [T₂] using this
    ext y
    obtain ⟨q, hq⟩ := hL_equiv.surjective (0, y)
    have hq2 : L₂ q = y := congrArg Prod.snd hq
    simpa [hq2] using LinearMap.congr_fun hcomp q
  have hVW_disj : Disjoint V W := by
    rw [Submodule.disjoint_def]
    intro p hpV hpW
    rcases hpV with ⟨ℓ₁, rfl⟩
    rcases hpW with ⟨ℓ₂, hℓ⟩
    have hcomp : ℓ₁.comp L₁ = ℓ₂.comp L₂ := by
      have := congrArg Φe hℓ
      simpa [T₁, T₂] using this
    have hℓ₁_zero : ℓ₁ = 0 := by
      ext y
      obtain ⟨q, hq⟩ := hL_equiv.surjective (y, 0)
      have hq1 : L₁ q = y := congrArg Prod.fst hq
      have hq2 : L₂ q = 0 := congrArg Prod.snd hq
      have hc := LinearMap.congr_fun hcomp q
      simp [hq1, hq2] at hc
      exact hc
    simp [hℓ₁_zero]
  -- Hyperplane H₀ := ker (p ↦ Tr(p.2 * a⁻¹))
  let φ : (F2n × F2n) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => Algebra.trace (ZMod 2) F2n (p.2 * a⁻¹)
      map_add' := fun p₁ p₂ => by simp [add_mul, map_add]
      map_smul' := fun c p => by
        simp only [Prod.smul_snd, smul_eq_mul, Algebra.smul_def]
        ring_nf
        rw [← Algebra.smul_def, map_smul, smul_eq_mul] }
  let H₀ := LinearMap.ker φ
  let V₀ := V ⊓ H₀
  let W₀ := W ⊓ H₀
  have hV₀W₀_disj : Disjoint V₀ W₀ := hVW_disj.mono inf_le_left inf_le_left
  have hfin_F2n : Module.finrank (ZMod 2) F2n = n := by
    simpa [F2n] using GaloisField.finrank_GaloisField 2 n
  have hfin_V : Module.finrank (ZMod 2) V = n := by
    rw [LinearMap.finrank_range_of_inj hT₁_inj, Module.finrank_linearMap, hfin_F2n,
      Module.finrank_self, mul_one]
  have hfin_W : Module.finrank (ZMod 2) W = n := by
    rw [LinearMap.finrank_range_of_inj hT₂_inj, Module.finrank_linearMap, hfin_F2n,
      Module.finrank_self, mul_one]
  have hfin_inter : ∀ U : Submodule (ZMod 2) (F2n × F2n),
      Module.finrank (ZMod 2) U - 1 ≤ Module.finrank (ZMod 2) (U ⊓ H₀) := by
    intro U
    have hker : LinearMap.ker (φ.domRestrict U) = Submodule.comap U.subtype H₀ := rfl
    have hsum := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
    have hrng : Module.finrank (ZMod 2) (LinearMap.range (φ.domRestrict U)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (φ.domRestrict U))
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (φ.domRestrict U)) =
        Module.finrank (ZMod 2) (U ⊓ H₀) := by
      rw [hker]
      exact (U.equivMapOfInjective U.subtype Subtype.val_injective (Submodule.comap U.subtype H₀)).finrank_eq.trans
        (by rw [Submodule.map_comap_subtype])
    omega
  have hfin_V₀ : n - 1 ≤ Module.finrank (ZMod 2) V₀ := by
    simpa [hfin_V] using hfin_inter V
  have hfin_W₀ : n - 1 ≤ Module.finrank (ZMod 2) W₀ := by
    simpa [hfin_W] using hfin_inter W
  -- Helper: any nonzero ℓ : F2n →ₗ[ZMod 2] ZMod 2 is balanced
  have hbal_lin : ∀ ℓ : F2n →ₗ[ZMod 2] ZMod 2, ℓ ≠ 0 →
      (∑ y : F2n, if ℓ y = 0 then (1 : ℤ) else -1) = 0 := by
    intro ℓ hℓ
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, ℓ y₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hℓ (LinearMap.ext h)
    have h_bij : Function.Bijective (fun y => y + y₀) := (Equiv.addRight y₀).bijective
    have hsum_eq : (∑ y : F2n, if ℓ y = 0 then (1 : ℤ) else -1) =
        ∑ y : F2n, if ℓ (y + y₀) = 0 then (1 : ℤ) else -1 :=
      (Fintype.sum_bijective (fun y => y + y₀) h_bij _ _ (fun _ => rfl)).symm
    have hy₀_one : ℓ y₀ = 1 := by
      fin_cases h : ℓ y₀
      · exact absurd h hy₀
      · rfl
    have h_neg : (∑ y : F2n, if ℓ (y + y₀) = 0 then (1 : ℤ) else -1) =
        -(∑ y : F2n, if ℓ y = 0 then (1 : ℤ) else -1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_add, hy₀_one]
      fin_cases h : ℓ y <;> simp [h]
    omega
  -- Helper: for p = Φe.symm (ℓ.comp L) with p ∈ H₀, trace(p.1*x + p.2*x^3) = ℓ (L (x, F n a x))
  have hwalsh : ∀ (L : (F2n × F2n) →ₗ[ZMod 2] F2n),
      Function.Bijective (fun x => L (x, F n a x)) →
      ∀ (ℓ : F2n →ₗ[ZMod 2] ZMod 2), ℓ ≠ 0 →
      ∀ p, p = Φe.symm (ℓ.comp L) → p ∈ H₀ →
      (∑ x : F2n, if Algebra.trace (ZMod 2) F2n (p.1 * x + p.2 * x ^ 3) = 0
        then (1 : ℤ) else -1) = 0 := by
    intro L hL_bij ℓ hℓ p hp hpH
    have hp_eq : Φ p = ℓ.comp L := by
      rw [hp]
      exact Φe.apply_symm_apply _
    have hpH' : Algebra.trace (ZMod 2) F2n (p.2 * a⁻¹) = 0 := hpH
    have htr_diff : ∀ x : F2n,
        Algebra.trace (ZMod 2) F2n (p.1 * x + p.2 * x ^ 3) = ℓ (L (x, F n a x)) := by
      intro x
      have h1 : Algebra.trace (ZMod 2) F2n (p.1 * x + p.2 * F n a x) = ℓ (L (x, F n a x)) := by
        simpa [Φ] using LinearMap.congr_fun hp_eq (x, F n a x)
      rw [← h1]
      have hF_eq : p.1 * x + p.2 * F n a x =
          (p.1 * x + p.2 * x ^ 3) +
            Algebra.trace (ZMod 2) F2n (a ^ 3 * x ^ 9) • (p.2 * a⁻¹) := by
        simp only [F, tr, Algebra.smul_def]
        ring
      rw [hF_eq, map_add, map_smul, hpH', smul_zero, add_zero]
    simp_rw [htr_diff]
    rw [Fintype.sum_bijective (fun x => L (x, F n a x)) hL_bij _ _ (fun _ => rfl)]
    exact hbal_lin ℓ hℓ
  refine ⟨V₀, W₀, hV₀W₀_disj, hfin_V₀, hfin_W₀, ?_, ?_⟩
  · intro p ⟨⟨ℓ, hp⟩, hpH⟩ hp_ne
    have hℓ : ℓ ≠ 0 := by
      rintro rfl
      simp [T₁] at hp
      exact hp_ne hp.symm
    exact hwalsh L₁ h1_bij ℓ hℓ p hp.symm hpH
  · intro p ⟨⟨ℓ, hp⟩, hpH⟩ hp_ne
    have hℓ : ℓ ≠ 0 := by
      rintro rfl
      simp [T₂] at hp
      exact hp_ne hp.symm
    exact hwalsh L₂ h2_bij ℓ hℓ p hp.symm hpH
