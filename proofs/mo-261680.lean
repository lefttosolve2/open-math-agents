import OMAStatements.S_mo_261680

open OMA.S_mo_261680
open scoped Polynomial

namespace OMA.P_mo_261680

open Polynomial

/-!
### Section 1: Hilbert's Theorem 90 for finite cyclic Galois extensions
-/

lemma hilbert90_cyclic {K F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F]
    (σ : F ≃ₐ[K] F) (hgen : ∀ g : F ≃ₐ[K] F, ∃ k : Fin (Module.finrank K F), g = σ ^ (k : ℕ))
    (w : Fˣ) (hnorm : Algebra.norm K (w : F) = 1) :
    ∃ u : Fˣ, (w : F) = σ (u : F) / (u : F) := by
  classical
  set d := Module.finrank K F
  have hd_pos : 0 < d := Module.finrank_pos
  have hcard : Nat.card (F ≃ₐ[K] F) = d := IsGalois.card_aut_eq_finrank K F
  have hbij : Function.Bijective (fun k : Fin d => σ ^ (k : ℕ)) := by
    have hsurj : Function.Surjective (fun k : Fin d => σ ^ (k : ℕ)) := by
      intro g
      obtain ⟨k, hk⟩ := hgen g
      exact ⟨k, hk.symm⟩
    exact ⟨(Finite.injective_iff_surjective_of_equiv
      (Finite.equivFinOfCardEq hcard).symm).mpr hsurj, hsurj⟩
  have hσd : σ ^ d = 1 := by
    haveI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    rw [← hcard]
    exact pow_card_eq_one
  have hprod : (∏ k : Fin d, (σ ^ (k : ℕ)) (w : F)) = 1 := by
    have h1 := Algebra.norm_eq_prod_automorphisms K (w : F)
    rw [hnorm, map_one] at h1
    rw [← Equiv.prod_comp (Equiv.ofBijective _ hbij)] at h1
    simpa using h1.symm
  let a : ℕ → F := fun n => ∏ i ∈ Finset.range n, (σ ^ i) (w : F)
  have ha0 : a 0 = 1 := by simp [a]
  have ha_succ : ∀ n, a (n + 1) = (w : F) * σ (a n) := by
    intro n
    simp only [a, map_prod]
    rw [Finset.prod_range_succ']
    simp only [pow_zero, AlgEquiv.one_apply, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_succ', AlgEquiv.mul_apply]
  have had : a d = 1 := by
    rw [show a d = ∏ k : Fin d, (σ ^ (k : ℕ)) (w : F) from
      (Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) (w : F)) d).symm]
    exact hprod
  have hli : LinearIndependent F (fun k : Fin d => (((σ ^ (k : ℕ)).toAlgHom.toMonoidHom : F →* F) : F → F)) := by
    refine (linearIndependent_monoidHom F F).comp
      (fun k : Fin d => ((σ ^ (k : ℕ)).toAlgHom.toMonoidHom : F →* F)) ?_
    intro i j hij
    apply hbij.1
    ext x
    exact DFunLike.congr_fun hij x
  have hne : (∑ k : Fin d, a k • (((σ ^ (k : ℕ)).toAlgHom.toMonoidHom : F →* F) : F → F)) ≠ 0 := by
    intro hzero
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) (fun k : Fin d => a k) hzero ⟨0, hd_pos⟩
    simp [ha0] at hcoeff
  have ⟨y, hy⟩ : ∃ y : F, (∑ k : Fin d, a k * (σ ^ (k : ℕ)) y) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    ext y
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h y
  let v : F := ∑ k : Fin d, a k * (σ ^ (k : ℕ)) y
  have hv_ne : v ≠ 0 := hy
  have hrel : (w : F) * σ v = v := by
    simp only [v, map_sum, map_mul, Finset.mul_sum]
    have h1 : ∀ k : Fin d, (w : F) * (σ (a k) * σ ((σ ^ (k : ℕ)) y)) =
        a ((k : ℕ) + 1) * (σ ^ ((k : ℕ) + 1)) y := by
      intro k
      rw [← mul_assoc, ← ha_succ, pow_succ', AlgEquiv.mul_apply]
    simp_rw [h1]
    rw [Fin.sum_univ_eq_sum_range (fun k => a (k + 1) * (σ ^ (k + 1)) y)]
    rw [Fin.sum_univ_eq_sum_range (fun k => a k * (σ ^ k) y)]
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    rw [hd', Finset.sum_range_succ, Finset.sum_range_succ']
    rw [show d' + 1 = d from hd'.symm, had, hσd, ha0, pow_zero, AlgEquiv.one_apply, one_mul]
  refine ⟨(Units.mk0 v hv_ne)⁻¹, ?_⟩
  have hσv_ne : σ v ≠ 0 := (map_ne_zero σ).mpr hv_ne
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, inv_div_inv]
  exact (eq_div_iff hσv_ne).mpr hrel

/-!
### Section 2: Complete DVR properties under finite separable extension
-/

lemma isAdicComplete_of_linearEquiv {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) [IsAdicComplete I M] : IsAdicComplete I N := by
  have hmap : ∀ (n : ℕ) (x : N), x ∈ (I ^ n • ⊤ : Submodule R N) ↔
      e.symm x ∈ (I ^ n • ⊤ : Submodule R M) := by
    intro n x
    constructor
    · intro hx
      have h1 := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) hx
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at h1
      exact h1
    · intro hx
      have h1 := Submodule.mem_map_of_mem (f := e.toLinearMap) hx
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at h1
      simpa using h1
  exact
    { haus' := fun x hx => by
        have hx' : ∀ n : ℕ, e.symm x ≡ 0 [SMOD (I ^ n • ⊤ : Submodule R M)] := by
          intro n
          rw [SModEq.zero]
          exact (hmap n x).mp (SModEq.zero.mp (hx n))
        have := IsHausdorff.haus' (I := I) (e.symm x) hx'
        exact e.symm.injective (by simpa using this)
      prec' := fun f hf => by
        have hf' : ∀ {m n}, m ≤ n → e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R M)] := by
          intro m n hmn
          rw [SModEq.sub_mem, ← map_sub]
          exact (hmap m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn))
        obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => e.symm (f n)) hf'
        refine ⟨e L, fun n => ?_⟩
        rw [SModEq.sub_mem]
        have h1 := SModEq.sub_mem.mp (hL n)
        rw [hmap n (f n - e L), map_sub, LinearEquiv.symm_apply_apply]
        exact h1 }

lemma isAdicComplete_pi {R ι : Type*} [CommRing R] (I : Ideal R) [Fintype ι]
    [IsAdicComplete I R] : IsAdicComplete I (ι → R) := by
  classical
  have hmem : ∀ (n : ℕ) (x : ι → R), x ∈ (I ^ n • ⊤ : Submodule R (ι → R)) ↔
      ∀ i : ι, x i ∈ (I ^ n • ⊤ : Submodule R R) := by
    intro n x
    constructor
    · intro hx i
      have h1 := Submodule.mem_map_of_mem (f := LinearMap.proj (R := R) (φ := fun _ : ι => R) i) hx
      rw [Submodule.map_smul'', Submodule.map_top,
        LinearMap.range_eq_top.mpr (Function.surjective_eval i)] at h1
      exact h1
    · intro hx
      have h2 : x = ∑ i : ι, x i • Pi.single i (1 : R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h2]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : x i ∈ I ^ n := by simpa [Ideal.smul_eq_mul] using hx i
      exact Submodule.smul_mem_smul hi trivial
  exact
    { haus' := fun x hx => by
        ext i
        apply IsHausdorff.haus' (I := I) (x i)
        intro n
        exact SModEq.zero.mpr ((hmem n x).mp (SModEq.zero.mp (hx n)) i)
      prec' := fun f hf => by
        have hcomp : ∀ i : ι, ∃ L : R, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
          intro i
          apply IsPrecomplete.prec' (I := I) (fun n => f n i)
          intro m n hmn
          rw [SModEq.sub_mem]
          exact (hmem m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn)) i
        choose L hL using hcomp
        refine ⟨L, fun n => ?_⟩
        rw [SModEq.sub_mem, hmem]
        intro i
        exact SModEq.sub_mem.mp (hL i n) }

lemma isAdicComplete_of_pow_le {S : Type*} [CommRing S] (I J : Ideal S) (e : ℕ) (he : 0 < e)
    (h1 : I ^ e ≤ J) (h2 : J ≤ I) [IsAdicComplete J S] : IsAdicComplete I S := by
  have hsmul : ∀ (A : Ideal S), (A • ⊤ : Submodule S S) = A := fun A => by
    simp [Ideal.smul_eq_mul]
  exact
    { haus' := fun x hx => by
        apply IsHausdorff.haus' (I := J) x
        intro n
        rw [SModEq.zero, hsmul]
        have hxn : x ∈ I ^ (e * n) := by simpa [SModEq.zero, hsmul] using hx (e * n)
        rw [pow_mul] at hxn
        exact Ideal.pow_right_mono h1 n hxn
      prec' := fun f hf => by
        have hfJ : ∀ {m n}, m ≤ n → f (e * m) ≡ f (e * n) [SMOD (J ^ m • ⊤ : Submodule S S)] := by
          intro m n hmn
          rw [SModEq.sub_mem, hsmul]
          have hfm : f (e * m) - f (e * n) ∈ I ^ (e * m) := by
            simpa [SModEq.sub_mem, hsmul] using hf (Nat.mul_le_mul_left e hmn)
          rw [pow_mul] at hfm
          exact Ideal.pow_right_mono h1 m hfm
        obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) (fun m => f (e * m)) hfJ
        refine ⟨L, fun n => ?_⟩
        rw [SModEq.sub_mem, hsmul]
        have hne : n ≤ e * n := Nat.le_mul_of_pos_left n he
        have hstep1 : f n - f (e * n) ∈ I ^ n := by
          simpa [SModEq.sub_mem, hsmul] using hf hne
        have hstep2 : f (e * n) - L ∈ J ^ n := by
          simpa [SModEq.sub_mem, hsmul] using hL n
        have hstep2' : f (e * n) - L ∈ I ^ n := Ideal.pow_right_mono h2 n hstep2
        have := Submodule.add_mem (I ^ n) hstep1 hstep2'
        rwa [sub_add_sub_cancel] at this }

lemma isLocalRing_integralClosure {R K E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    let S := integralClosure R E
    IsLocalRing S ∧ IsDiscreteValuationRing S ∧
      IsAdicComplete (IsLocalRing.maximalIdeal R) S := by
  intro S
  haveI : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R K E S
  haveI : Module.Finite R S := IsIntegralClosure.finite R K E S
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  have hinjRS : Function.Injective (algebraMap R S) := by
    intro a b hab
    have h1 : algebraMap R E a = algebraMap R E b := by
      have h0 := congrArg (algebraMap S E) hab
      rw [← IsScalarTower.algebraMap_apply R S E, ← IsScalarTower.algebraMap_apply R S E] at h0
      exact h0
    have h2 : algebraMap K E (algebraMap R K a) = algebraMap K E (algebraMap R K b) := by
      rw [← IsScalarTower.algebraMap_apply R K E, ← IsScalarTower.algebraMap_apply R K E]
      exact h1
    exact IsFractionRing.injective R K ((algebraMap K E).injective h2)
  haveI : Module.IsTorsionFree R S :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} hrx => by
      rw [Algebra.smul_def] at hrx
      rcases mul_eq_zero.mp hrx with hr | hx
      · left; exact hinjRS (by simpa using hr)
      · right; exact hx
  haveI : Module.Free R S := Module.free_of_finite_type_torsion_free'
  have hcompR : IsAdicComplete (IsLocalRing.maximalIdeal R) S := by
    let b := Module.Free.chooseBasis R S
    haveI := isAdicComplete_pi (ι := Module.Free.ChooseBasisIndex R S) (IsLocalRing.maximalIdeal R)
    exact isAdicComplete_of_linearEquiv (IsLocalRing.maximalIdeal R) b.equivFun.symm
  let J : Ideal S := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)
  haveI hcompJ : IsAdicComplete J S :=
    (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal R) S).mpr hcompR
  haveI : HenselianRing S J := IsAdicComplete.henselianRing S J
  haveI : Algebra.IsIntegral R S := ⟨fun x => integralClosure.isIntegral x⟩
  have hS_not_field : ¬ IsField S := by
    intro hSf
    have hRf : IsField R := (Algebra.IsIntegral.isField_iff_isField (R := R) (S := S) hinjRS).mpr hSf
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨y, hy⟩ := hRf.mul_inv_cancel hϖ.ne_zero
    exact hϖ.not_isUnit ⟨⟨ϖ, y, hy, mul_comm ϖ y ▸ hy⟩, rfl⟩
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : ϖ ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    have h0 : algebraMap R S ϖ = 0 := by
      have h1 : algebraMap R S ϖ ∈ J := Ideal.mem_map_of_mem (algebraMap R S) hmem
      rw [hbot, Ideal.mem_bot] at h1
      exact h1
    exact hϖ.ne_zero (hinjRS (by simpa using h0))
  have hJ_le_max : ∀ M : Ideal S, M.IsMaximal → J ≤ M := by
    intro M hM
    rw [Ideal.map_le_iff_le_comap]
    have hcomap_max : (M.comap (algebraMap R S)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hcomap_max).symm
  have hlocal : IsLocalRing S := by
    obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal S
    refine IsLocalRing.of_unique_max_ideal ⟨M₁, hM₁, fun M₂ hM₂ => ?_⟩
    by_contra hne
    have hM₁_ne_bot : M₁ ≠ ⊥ := by
      intro hbot
      have hJbot : J = ⊥ := le_bot_iff.mp (hbot ▸ hJ_le_max M₁ hM₁)
      exact hJ_ne_bot hJbot
    have hM₁_dvd : M₁ ∣ J := Ideal.dvd_iff_le.mpr (hJ_le_max M₁ hM₁)
    have hfin : ∃ k : ℕ, ∃ B : Ideal S, J = M₁ ^ k * B ∧ ¬ M₁ ∣ B := by
      classical
      have hnotall : ∃ n : ℕ, ¬ M₁ ^ n ∣ J := by
        by_contra hall
        push_neg at hall
        obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
          by_contra h; push_neg at h
          exact hJ_ne_bot (Submodule.eq_bot_iff _ |>.mpr fun x hx => h x hx)
        have hhaus : IsHausdorff M₁ S := IsHausdorff.of_isDomain M₁ hM₁.ne_top
        exact hx0 (hhaus.haus' x fun n => by
          rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
          exact (Ideal.dvd_iff_le.mp (hall n)) hxJ)
      let m := Nat.find hnotall
      have hm_not : ¬ M₁ ^ m ∣ J := Nat.find_spec hnotall
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm', pow_zero] at hm_not
        exact hm_not (one_dvd J)
      have hk_dvd : M₁ ^ (m - 1) ∣ J := by
        have := Nat.find_min hnotall (Nat.sub_lt hm_pos one_pos)
        push_neg at this
        exact this
      obtain ⟨B, hB⟩ := hk_dvd
      refine ⟨m - 1, B, hB, fun hdiv => ?_⟩
      obtain ⟨C, rfl⟩ := hdiv
      have hpow : M₁ ^ m ∣ J := ⟨C, by
        rw [hB, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]⟩
      exact hm_not hpow
    obtain ⟨k, B, hJB, hndvd⟩ := hfin
    have hcop_base : IsCoprime M₁ B := by
      rw [Ideal.isCoprime_iff_add, Submodule.add_eq_sup, Ideal.one_eq_top]
      have hnotle : ¬ B ≤ M₁ := fun hle => hndvd (Ideal.dvd_iff_le.mpr hle)
      by_contra hne_top
      have hle := hM₁.eq_of_le hne_top le_sup_left
      exact hnotle (hle ▸ le_sup_right)
    have hcop : IsCoprime (M₁ ^ k) B := hcop_base.pow_left
    rw [Ideal.isCoprime_iff_exists] at hcop
    obtain ⟨a, ha, b, hb, hab⟩ := hcop
    have hab_prod : a * b ∈ J := by
      rw [hJB]
      exact Ideal.mul_mem_mul ha hb
    have ha_sub : a ^ 2 - a ∈ J := by
      have : a ^ 2 - a = -(a * b) := by
        have hb' : b = 1 - a := eq_sub_of_add_eq' hab
        rw [hb']; ring
      rw [this]
      exact J.neg_mem hab_prod
    let f : S[X] := X ^ 2 - X
    have hf_monic : f.Monic := by
      have : f = X ^ 2 + (-X) := sub_eq_add_neg _ _
      rw [this]
      exact (Polynomial.monic_X_pow 2).add_of_left (by
        simp [Polynomial.degree_neg, Polynomial.degree_X])
    have hf_eval : f.eval a ∈ J := by simpa [f] using ha_sub
    have hf_deriv : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a)) := by
      have hd : f.derivative.eval a = 2 * a - 1 := by
        simp [f, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]
      rw [hd]
      have hsq : Ideal.Quotient.mk J (2 * a - 1) * Ideal.Quotient.mk J (2 * a - 1) = 1 := by
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
        have hcalc : (2 * a - 1) * (2 * a - 1) - 1 = 4 * (a ^ 2 - a) := by ring
        rw [hcalc]
        exact J.mul_mem_left 4 ha_sub
      exact ⟨⟨Ideal.Quotient.mk J (2 * a - 1), Ideal.Quotient.mk J (2 * a - 1), hsq, hsq⟩, rfl⟩
    obtain ⟨e, he_root, he_sub⟩ := HenselianRing.is_henselian f hf_monic a hf_eval hf_deriv
    have he_eq : e * (e - 1) = 0 := by
      have h1 : e ^ 2 - e = 0 := by simpa [f, Polynomial.IsRoot] using he_root
      linear_combination h1
    have hB_le_M₂ : B ≤ M₂ := by
      have hJM₂ : M₁ ^ k * B ≤ M₂ := hJB ▸ hJ_le_max M₂ hM₂
      rcases hM₂.isPrime.mul_le.mp hJM₂ with h1 | h2
      · have hM₁M₂ : M₁ ≤ M₂ := hM₂.isPrime.le_of_pow_le h1
        exact False.elim (hne (hM₁.eq_of_le hM₂.ne_top hM₁M₂).symm)
      · exact h2
    rcases mul_eq_zero.mp he_eq with rfl | he1
    · have haJ : a ∈ J := by simpa using J.neg_mem he_sub
      have haM₂ : a ∈ M₂ := hJ_le_max M₂ hM₂ haJ
      have hbM₂ : b ∈ M₂ := hB_le_M₂ hb
      have h1M₂ : (1 : S) ∈ M₂ := hab ▸ M₂.add_mem haM₂ hbM₂
      exact hM₂.ne_top (Ideal.eq_top_of_isUnit_mem M₂ h1M₂ isUnit_one)
    · have he_one : e = 1 := sub_eq_zero.mp he1
      rw [he_one] at he_sub
      have hbJ : b ∈ J := by
        have : b = 1 - a := eq_sub_of_add_eq' hab
        rwa [this]
      have hbM₁ : b ∈ M₁ := hJ_le_max M₁ hM₁ hbJ
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk', pow_zero, one_mul] at hJB
        exact hndvd (hJB ▸ hM₁_dvd)
      have haM₁ : a ∈ M₁ := Ideal.pow_le_self (Nat.ne_of_gt hk_pos) ha
      have h1M₁ : (1 : S) ∈ M₁ := hab ▸ M₁.add_mem haM₁ hbM₁
      exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁ h1M₁ isUnit_one)
  have hdvr : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE S hS_not_field).out 2 0).mp ‹IsDedekindDomain S›
  exact ⟨hlocal, hdvr, hcompR⟩

lemma residueField_equiv_of_finite {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    [IsLocalHom (algebraMap R S)] :
    Nonempty (IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S) ∧
    Function.Surjective (RingHom.comp (IsLocalRing.residue S) (algebraMap R S)) := by
  let φ : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S :=
    IsLocalRing.ResidueField.map (algebraMap R S)
  letI : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) := φ.toAlgebra
  have hcomp_eq : RingHom.comp (IsLocalRing.residue S) (algebraMap R S) =
      RingHom.comp φ (IsLocalRing.residue R) := by
    ext r
    simp [φ, IsLocalRing.ResidueField.map_residue]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    have hs_int : IsIntegral R s := Algebra.IsIntegral.isIntegral s
    obtain ⟨p, hp_monic, hp_eval⟩ := hs_int
    let q : (IsLocalRing.ResidueField R)[X] := p.map (IsLocalRing.residue R)
    have hq_monic : q.Monic := hp_monic.map _
    have hq_eval : Polynomial.aeval (IsLocalRing.residue S s) q = 0 := by
      have h1 : Polynomial.eval₂ (RingHom.comp (IsLocalRing.residue S) (algebraMap R S))
          (IsLocalRing.residue S s) p = 0 := by
        rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (RingHom.comp φ (IsLocalRing.residue R)) (IsLocalRing.residue S s) p = 0
      rw [← hcomp_eq]
      exact h1
    have halg : IsIntegral (IsLocalRing.ResidueField R) (IsLocalRing.residue S s) :=
      ⟨q, hq_monic, hq_eval⟩
    let m := minpoly (IsLocalRing.ResidueField R) (IsLocalRing.residue S s)
    have hm_irr : Irreducible m := minpoly.irreducible halg
    have hm_deg : m.degree ≠ 0 := by
      intro h0
      exact hm_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root m hm_deg
    have hdvd : X - C r ∣ m := Polynomial.dvd_iff_isRoot.mpr hr
    have hnotu : ¬ IsUnit (X - C r) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_sub_C]
      exact one_ne_zero
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hm_irr.isUnit_or_isUnit hu).resolve_left hnotu
    have h0 := minpoly.aeval (IsLocalRing.ResidueField R) (IsLocalRing.residue S s)
    rw [show minpoly (IsLocalRing.ResidueField R) (IsLocalRing.residue S s) = m from rfl, hu,
      map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hu_ne : Polynomial.aeval (IsLocalRing.residue S s) u ≠ 0 :=
      (hu_unit.map (Polynomial.aeval (IsLocalRing.residue S s))).ne_zero
    have hsub : IsLocalRing.residue S s - φ r = 0 := (mul_eq_zero.mp h0).resolve_right hu_ne
    exact ⟨r, (sub_eq_zero.mp hsub).symm⟩
  have hcomp_surj : Function.Surjective (RingHom.comp (IsLocalRing.residue S) (algebraMap R S)) := by
    rw [hcomp_eq]
    exact hsurj.comp IsLocalRing.residue_surjective
  exact ⟨⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩⟩, hcomp_surj⟩

/-!
### Section 3: Norm surjectivity for cyclic degree-p Galois extensions
-/

lemma isAlgClosed_of_ringEquiv {k K : Type*} [Field k] [Field K] [IsAlgClosed k]
    (e : k ≃+* K) : IsAlgClosed K :=
  IsAlgClosed.of_exists_root _ fun q _ hq_irr => by
    let q' := q.map e.symm.toRingHom
    have hq'_deg : q'.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
      intro h0; exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q' hq'_deg
    refine ⟨e r, ?_⟩
    have h1 : e.symm (q.eval (e r)) = q'.eval r := by
      dsimp only [q']
      change e.symm.toRingHom (q.eval (e r)) = (q.map e.symm.toRingHom).eval r
      rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
      simp
    change q.eval (e r) = 0
    exact e.symm.injective (by rw [h1, hr, map_zero])

lemma euler_trace_identity {E : Type*} [Field E] (p : ℕ) (r : Fin p → E)
    (hinj : Function.Injective r) :
    let f : E[X] := ∏ i : Fin p, (X - C (r i))
    ∀ m : ℕ, m < p →
      ∑ i : Fin p, (r i) ^ m / f.derivative.eval (r i) = if m = p - 1 then 1 else 0 := by
  classical
  intro f m hm
  have hderiv : f.derivative = ∑ j : Fin p, ∏ k ∈ Finset.univ.erase j, (X - C (r k)) := by
    rw [show f = ∏ i : Fin p, (X - C (r i)) from rfl, Polynomial.derivative_prod_finset]
    apply Finset.sum_congr rfl
    intro j _
    simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  have hfd_ne : ∀ i : Fin p, f.derivative.eval (r i) ≠ 0 := by
    intro i
    rw [hderiv, Polynomial.eval_finset_sum]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun k hk => by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h.symm)
    · intro j _ hji
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let Q : E[X] := (∑ i : Fin p, C ((r i) ^ m / f.derivative.eval (r i)) *
      ∏ k ∈ Finset.univ.erase i, (X - C (r k))) - X ^ m
  have hQ_eval : ∀ j : Fin p, Q.eval (r j) = 0 := by
    intro j
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single j]
    · have hprod_eq : (∏ k ∈ Finset.univ.erase j, (X - C (r k))).eval (r j) =
          f.derivative.eval (r j) := by
        rw [hderiv, Polynomial.eval_finset_sum, Finset.sum_eq_single j]
        · intro i _ hij
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp)
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hprod_eq, div_mul_cancel₀ _ (hfd_ne j), sub_self]
    · intro i _ hij
      rw [Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp),
        mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hQ_deg : Q.natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := p - 1) ?_) (by omega)
      intro i _
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      simp [Finset.card_erase_of_mem, Polynomial.natDegree_X_sub_C]
    · simpa using hm
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hroots : (Finset.univ.image r).val ≤ Q.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ Finset.univ.image r
      · rw [Finset.mem_image] at ha
        obtain ⟨j, _, rfl⟩ := ha
        rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))]
        exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hne).mpr (hQ_eval j))
      · have ha' : a ∉ (Finset.univ.image r).val := ha
        rw [Multiset.count_eq_zero.mpr ha']
        exact Nat.zero_le _
    have hcard_le : (Finset.univ.image r).card ≤ Q.natDegree := by
      calc (Finset.univ.image r).card = (Finset.univ.image r).val.card := rfl
        _ ≤ Q.roots.card := Multiset.card_le_card hroots
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard_le
    omega
  have hcoeff : Q.coeff (p - 1) = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
  simp only [Q, Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  have hlead : ∀ i : Fin p, (∏ k ∈ Finset.univ.erase i, (X - C (r k))).coeff (p - 1) = 1 := by
    intro i
    have hmonic : (∏ k ∈ Finset.univ.erase i, (X - C (r k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hdeg : (∏ k ∈ Finset.univ.erase i, (X - C (r k))).natDegree = p - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
      simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem]
    rw [← hdeg]
    exact hmonic.leadingCoeff
  simp_rw [hlead, mul_one] at hcoeff
  rw [sub_eq_zero] at hcoeff
  rw [hcoeff]
  by_cases hmp : m = p - 1
  · simp [hmp]
  · simp [hmp, Ne.symm hmp]

lemma newton_identities {E : Type*} [CommRing E] (p : ℕ) (y : Fin p → E) :
    let P : E[X] := ∏ i : Fin p, (1 + C (y i) * X)
    ∀ j : ℕ, 1 ≤ j → j < p →
      (j : E) * P.coeff j =
        ∑ k ∈ Finset.range j, (-1 : E) ^ k * P.coeff (j - 1 - k) * (∑ i : Fin p, (y i) ^ (k + 1)) := by
  intro P j hj1 hjp
  have hderiv : P.derivative = ∑ i : Fin p, C (y i) * ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X) := by
    rw [show P = ∏ i : Fin p, (1 + C (y i) * X) from rfl, Polynomial.derivative_prod_finset]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, Polynomial.derivative_X,
      mul_one, one_mul, add_zero, mul_comm]
  let S : E[X] := ∑ k ∈ Finset.range p, C ((-1 : E) ^ k * ∑ i : Fin p, (y i) ^ (k + 1)) * X ^ k
  have hgeom : ∀ i : Fin p,
      (1 + C (y i) * X) * (∑ k ∈ Finset.range p, C ((-1 : E) ^ k * (y i) ^ k) * X ^ k) =
        1 - C ((-1 : E) ^ p * (y i) ^ p) * X ^ p := by
    intro i
    have h1 : (1 + C (y i) * X) * (∑ k ∈ Finset.range p, (-C (y i) * X) ^ k) =
        1 - (-C (y i) * X) ^ p := by
      have := geom_sum_mul (-C (y i) * X) p
      linear_combination -this
    have h2 : ∀ k : ℕ, (-C (y i) * X) ^ k = C ((-1 : E) ^ k * (y i) ^ k) * X ^ k := by
      intro k
      rw [mul_pow, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_pow, map_neg, map_one]
    simp_rw [h2] at h1
    exact h1
  have hident : P * S = P.derivative -
      ∑ i : Fin p, C (y i) * (C ((-1 : E) ^ p * (y i) ^ p) * X ^ p) *
        ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X) := by
    have hPS : P * S = ∑ i : Fin p, C (y i) *
        ((1 + C (y i) * X) * (∑ k ∈ Finset.range p, C ((-1 : E) ^ k * (y i) ^ k) * X ^ k)) *
        ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X) := by
      have hS_eq : S = ∑ i : Fin p, C (y i) *
          ∑ k ∈ Finset.range p, C ((-1 : E) ^ k * (y i) ^ k) * X ^ k := by
        simp only [S, Finset.mul_sum, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, ← map_mul, pow_succ']
        ring
      rw [hS_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hPi : P = (1 + C (y i) * X) * ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      rw [hPi]; ring
    rw [hPS]
    simp_rw [hgeom, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one]
    rw [hderiv]
  have hcoeff := congrArg (fun q : E[X] => q.coeff (j - 1)) hident
  have hrhs_zero : (∑ i : Fin p, C (y i) * (C ((-1 : E) ^ p * (y i) ^ p) * X ^ p) *
      ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X)).coeff (j - 1) = 0 := by
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hrewrite : C (y i) * (C ((-1 : E) ^ p * (y i) ^ p) * X ^ p) *
        ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X) =
        X ^ p * (C (y i * ((-1 : E) ^ p * (y i) ^ p)) * ∏ k ∈ Finset.univ.erase i, (1 + C (y k) * X)) := by
      simp only [map_mul]; ring
    rw [hrewrite, Polynomial.coeff_X_pow_mul']
    rw [if_neg (by omega)]
  rw [Polynomial.coeff_sub, hrhs_zero, sub_zero, Polynomial.coeff_derivative] at hcoeff
  have hderiv_c : P.coeff (j - 1 + 1) * (((j - 1 : ℕ) : E) + 1) = (j : E) * P.coeff j := by
    have hj : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hjE : (((j - 1 : ℕ) : E) + 1) = (j : E) := by
      rw [← Nat.cast_one (R := E), ← Nat.cast_add, hj]
    rw [hj, hjE, mul_comm]
  rw [hderiv_c] at hcoeff
  rw [← hcoeff, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * S.coeff b)]
  rw [show (j - 1).succ = j from Nat.sub_add_cancel hj1]
  have hsum_eq : ∀ k ∈ Finset.range j,
      P.coeff (j - 1 - k) * S.coeff k =
        (-1 : E) ^ k * P.coeff (j - 1 - k) * (∑ i : Fin p, (y i) ^ (k + 1)) := by
    intro k hk
    have hkp : k < p := lt_trans (Finset.mem_range.mp hk) hjp
    have hSk : S.coeff k = (-1 : E) ^ k * ∑ i : Fin p, (y i) ^ (k + 1) := by
      simp only [S, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hk'; exact False.elim (hk' (Finset.mem_range.mpr hkp))
    rw [hSk]; ring
  have hflip : ∑ k ∈ Finset.range j, P.coeff (j - 1 - (j - 1 - k)) * S.coeff (j - 1 - k) =
      ∑ k ∈ Finset.range j, P.coeff (j - 1 - k) * S.coeff k :=
    Finset.sum_range_reflect (fun k => P.coeff (j - 1 - k) * S.coeff k) j
  calc ∑ k ∈ Finset.range j, P.coeff k * S.coeff (j - 1 - k)
      = ∑ k ∈ Finset.range j, P.coeff (j - 1 - (j - 1 - k)) * S.coeff (j - 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≤ j - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
          rw [Nat.sub_sub_self hkj]
    _ = ∑ k ∈ Finset.range j, P.coeff (j - 1 - k) * S.coeff k := hflip
    _ = ∑ k ∈ Finset.range j, (-1 : E) ^ k * P.coeff (j - 1 - k) *
          (∑ i : Fin p, (y i) ^ (k + 1)) := Finset.sum_congr rfl hsum_eq

lemma addVal_sum_ge {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (s : Finset ι) (f : ι → R) (b : ℕ∞) (hb : ∀ i ∈ s, b ≤ IsDiscreteValuationRing.addVal R (f i)) :
    b ≤ IsDiscreteValuationRing.addVal R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hb a (Finset.mem_insert_self a s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi)))
      IsDiscreteValuationRing.addVal_add

lemma addVal_prod {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) = ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

lemma addVal_eq_zero_of_isUnit {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {u : R} (hu : IsUnit u) : IsDiscreteValuationRing.addVal R u = 0 := by
  have h1 : IsDiscreteValuationRing.addVal R u + IsDiscreteValuationRing.addVal R ((hu.unit⁻¹ : Rˣ) : R) = 0 := by
    rw [← IsDiscreteValuationRing.addVal_mul, hu.mul_val_inv, IsDiscreteValuationRing.addVal_one]
  exact (add_eq_zero.mp h1).1

set_option maxHeartbeats 800000 in
lemma norm_surjective_prime_galois (p : ℕ) [hp : Fact p.Prime]
    (R K E : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (hdeg : Module.finrank K E = p) :
    ∀ w : Kˣ, ∃ v : Eˣ, Algebra.norm K (v : E) = (w : K) := by
  classical
  letI : Algebra R E := RingHom.toAlgebra ((algebraMap K E).comp (algebraMap R K))
  haveI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S := integralClosure R E
  haveI : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R K E S
  haveI : Module.Finite R S := IsIntegralClosure.finite R K E S
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  have ⟨hS_local, hS_dvr, hS_compR⟩ := isLocalRing_integralClosure (R := R) (K := K) (E := E)
  haveI : IsLocalRing S := hS_local
  haveI : IsDiscreteValuationRing S := hS_dvr
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal R) S := hS_compR
  have hinjRS : Function.Injective (algebraMap R S) := by
    intro a b hab
    have h1 := congrArg (algebraMap S E) hab
    simp only [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R K E] at h1
    exact IsFractionRing.injective R K ((algebraMap K E).injective h1)
  haveI : IsLocalHom (algebraMap R S) := by
    constructor
    intro a ha
    haveI : Algebra.IsIntegral R S := ⟨fun x => integralClosure.isIntegral x⟩
    by_contra hna
    have hmem : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    have hmap : algebraMap R S a ∈ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) :=
      Ideal.mem_map_of_mem _ hmem
    have hle : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (IsLocalRing.maximalIdeal S)
      exact le_of_eq (IsLocalRing.eq_maximalIdeal hmax).symm
    exact ((IsLocalRing.mem_maximalIdeal (algebraMap R S a)).mp (hle hmap)) ha
  have ⟨⟨eRes⟩, hRes_surj⟩ := residueField_equiv_of_finite (R := R) (S := S)
  haveI : CharP (IsLocalRing.ResidueField S) p :=
    ⟨fun m => by rw [← map_natCast eRes, map_eq_zero_iff eRes eRes.injective, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p]⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField S) := isAlgClosed_of_ringEquiv eRes
  -- Galois generator σ of order p
  have hcard : Nat.card (E ≃ₐ[K] E) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hnt : Nontrivial (E ≃ₐ[K] E) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact hp.out.one_lt
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : E ≃ₐ[K] E)
  have hord : orderOf σ = p := by
    have hdvd : orderOf σ ∣ p := by
      rw [← hcard]; exact orderOf_dvd_natCard σ
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
    · exact False.elim (hσ_ne (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hbij : Function.Bijective (fun i : Fin p => σ ^ (i : ℕ)) := by
    have hinj : Function.Injective (fun i : Fin p => σ ^ (i : ℕ)) := by
      intro i j hij
      have h := pow_inj_mod.mp hij
      rw [hord, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h
      exact Fin.ext h
    exact ⟨hinj, (Finite.injective_iff_surjective_of_equiv
      (Finite.equivFinOfCardEq hcard).symm).mp hinj⟩
  -- Restrict σ to S
  have hσ_mem : ∀ x : S, σ (x : E) ∈ S := fun x =>
    (x.2.map (σ.toAlgHom.restrictScalars R))
  let σS : S ≃+* S :=
    { toFun := fun x => ⟨σ (x : E), hσ_mem x⟩
      invFun := fun x => ⟨σ.symm (x : E), x.2.map (σ.symm.toAlgHom.restrictScalars R)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σ _ _)
      map_add' := fun x y => Subtype.ext (map_add σ _ _) }
  have hσS_mul : ∀ (f g : S ≃+* S) (x : S), (f * g) x = f (g x) := fun _ _ _ => rfl
  have hσS_one : ∀ x : S, (1 : S ≃+* S) x = x := fun _ => rfl
  have hσS_pow : ∀ (n : ℕ) (x : S), ((σS ^ n) x : E) = (σ ^ n) (x : E) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', hσS_mul, pow_succ', AlgEquiv.mul_apply]
      exact congrArg σ (ih x)
  have hσS_R : ∀ r : R, σS (algebraMap R S r) = algebraMap R S r := by
    intro r
    apply Subtype.ext
    change σ (algebraMap R E r) = algebraMap R E r
    rw [IsScalarTower.algebraMap_apply R K E]
    exact σ.commutes _
  have hσS_res : ∀ x : S, IsLocalRing.residue S (σS x) = IsLocalRing.residue S x := by
    intro x
    obtain ⟨r, hr⟩ := hRes_surj (IsLocalRing.residue S x)
    have hdiff : x - algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub]
      change IsLocalRing.residue S x - (RingHom.comp (IsLocalRing.residue S) (algebraMap R S)) r = 0
      rw [hr, sub_self]
    have hdiff' : σS x - algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
      have : σS (x - algebraMap R S r) ∈ IsLocalRing.maximalIdeal S := by
        rw [IsLocalRing.mem_maximalIdeal] at hdiff ⊢
        intro hu
        exact hdiff ((MulEquiv.isUnit_map σS.toMulEquiv).mp hu)
      rwa [map_sub, hσS_R] at this
    rw [← sub_eq_zero, ← map_sub]
    have h1 : σS x - x = (σS x - algebraMap R S r) - (x - algebraMap R S r) := by ring
    rw [h1, ← RingHom.mem_ker, IsLocalRing.ker_residue]
    exact Submodule.sub_mem _ hdiff' hdiff
  -- Integral norm and trace from S to R
  have hnorm_mem : ∀ x : S, ∃ r : R, algebraMap R K r = Algebra.norm K (x : E) := by
    intro x
    have hint : IsIntegral R (Algebra.norm K (x : E)) := by
      have h1 : IsIntegral R (algebraMap K E (Algebra.norm K (x : E))) := by
        rw [Algebra.norm_eq_prod_automorphisms]
        exact IsIntegral.prod _ fun g _ => x.2.map (g.toAlgHom.restrictScalars R)
      exact (isIntegral_algebraMap_iff (algebraMap K E).injective).mp h1
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  have htrace_mem : ∀ x : S, ∃ r : R, algebraMap R K r = Algebra.trace K E (x : E) := by
    intro x
    have hint : IsIntegral R (Algebra.trace K E (x : E)) := by
      have h1 : IsIntegral R (algebraMap K E (Algebra.trace K E (x : E))) := by
        rw [trace_eq_sum_automorphisms]
        exact IsIntegral.sum _ fun g _ => x.2.map (g.toAlgHom.restrictScalars R)
      exact (isIntegral_algebraMap_iff (algebraMap K E).injective).mp h1
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  let normS : S → R := fun x => (hnorm_mem x).choose
  let traceS : S → R := fun x => (htrace_mem x).choose
  have hnormS_K : ∀ x : S, algebraMap R K (normS x) = Algebra.norm K (x : E) :=
    fun x => (hnorm_mem x).choose_spec
  have htraceS_K : ∀ x : S, algebraMap R K (traceS x) = Algebra.trace K E (x : E) :=
    fun x => (htrace_mem x).choose_spec
  have hnormS_prod : ∀ x : S, algebraMap R S (normS x) = ∏ i : Fin p, (σS ^ (i : ℕ)) x := by
    intro x
    apply Subtype.ext
    have hL : ((algebraMap R S (normS x)) : E) = algebraMap K E (algebraMap R K (normS x)) := by
      change algebraMap S E (algebraMap R S (normS x)) = _
      rw [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R K E]
    have hR : ((∏ i : Fin p, (σS ^ (i : ℕ)) x : S) : E) = ∏ i : Fin p, ((σS ^ (i : ℕ)) x : E) :=
      map_prod (algebraMap S E) _ _
    rw [hL, hR, hnormS_K, Algebra.norm_eq_prod_automorphisms]
    rw [← Equiv.prod_comp (Equiv.ofBijective _ hbij)]
    simp only [Equiv.ofBijective_apply, hσS_pow]
  have htraceS_sum : ∀ x : S, algebraMap R S (traceS x) = ∑ i : Fin p, (σS ^ (i : ℕ)) x := by
    intro x
    apply Subtype.ext
    have hL : ((algebraMap R S (traceS x)) : E) = algebraMap K E (algebraMap R K (traceS x)) := by
      change algebraMap S E (algebraMap R S (traceS x)) = _
      rw [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R K E]
    have hR : ((∑ i : Fin p, (σS ^ (i : ℕ)) x : S) : E) = ∑ i : Fin p, ((σS ^ (i : ℕ)) x : E) :=
      map_sum (algebraMap S E) _ _
    rw [hL, hR, htraceS_K, trace_eq_sum_automorphisms]
    rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
    simp only [Equiv.ofBijective_apply, hσS_pow]
  have hnormS_mul : ∀ x y : S, normS (x * y) = normS x * normS y := by
    intro x y
    apply IsFractionRing.injective R K
    simp only [map_mul, hnormS_K, Subalgebra.coe_mul]
  have hnormS_one : normS 1 = 1 := by
    apply IsFractionRing.injective R K
    simp [hnormS_K]
  -- Uniformizers πE of S and πK = normS πE of R
  obtain ⟨πE, hπE⟩ := IsDiscreteValuationRing.exists_irreducible S
  let πK : R := normS πE
  have haddVal_σS : ∀ (n : ℕ) (x : S), IsDiscreteValuationRing.addVal S ((σS ^ n) x) =
      IsDiscreteValuationRing.addVal S x := by
    intro n x
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨m, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπE
    obtain ⟨u, hmu⟩ := hassoc.symm
    have h1 : (σS ^ n) x = ((σS ^ n) u) * ((σS ^ n) πE) ^ m := by
      rw [← hmu, map_mul, map_pow, mul_comm]
    have h2 : Irreducible ((σS ^ n) πE) :=
      (MulEquiv.irreducible_iff (σS ^ n).toMulEquiv).mpr hπE
    have hu : IsUnit ((σS ^ n) u) := (MulEquiv.isUnit_map (σS ^ n).toMulEquiv).mpr u.isUnit
    rw [h1, ← hu.unit_spec, IsDiscreteValuationRing.addVal_def' hu.unit h2 m,
      ← hmu, mul_comm, IsDiscreteValuationRing.addVal_def' u hπE m]
  have hval_πK_S : IsDiscreteValuationRing.addVal S (algebraMap R S πK) = p := by
    rw [hnormS_prod, addVal_prod]
    simp_rw [haddVal_σS, IsDiscreteValuationRing.addVal_uniformizer hπE]
    simp
  -- Show ramification index e = p and πK is a uniformizer of R
  obtain ⟨ϖR, hϖR⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖR_S_ne : algebraMap R S ϖR ≠ 0 := fun h => hϖR.ne_zero (hinjRS (by simpa using h))
  have hϖR_S_not_unit : ¬ IsUnit (algebraMap R S ϖR) := fun hu =>
    hϖR.not_isUnit (isUnit_of_map_unit (algebraMap R S) ϖR hu)
  have hval_ϖR_pos : 0 < (IsDiscreteValuationRing.addVal S (algebraMap R S ϖR)).toNat := by
    have hne_top : IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) ≠ ⊤ :=
      (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hϖR_S_ne
    have hne_zero : IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) ≠ 0 := by
      intro h0
      have h1 : IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) ≤
          IsDiscreteValuationRing.addVal S 1 := by simp [h0]
      rw [IsDiscreteValuationRing.addVal_le_iff_dvd] at h1
      exact hϖR_S_not_unit (isUnit_of_dvd_one h1)
    exact Nat.pos_of_ne_zero fun h0 => hne_zero (by rw [← ENat.coe_toNat hne_top, h0]; rfl)
  have hπK_ne : πK ≠ 0 := by
    intro h0
    rw [h0, map_zero, IsDiscreteValuationRing.addVal_zero] at hval_πK_S
    exact ENat.top_ne_natCast p hval_πK_S
  obtain ⟨k, huk_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπK_ne hϖR
  obtain ⟨uk, huk⟩ := huk_assoc.symm
  have hke : k * (IsDiscreteValuationRing.addVal S (algebraMap R S ϖR)).toNat = p := by
    have h1 : IsDiscreteValuationRing.addVal S (algebraMap R S πK) =
        k * IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) := by
      rw [← huk, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_pow]
      have hu0 : IsDiscreteValuationRing.addVal S (algebraMap R S uk) = 0 :=
        addVal_eq_zero_of_isUnit (uk.isUnit.map (algebraMap R S))
      rw [hu0, add_zero, nsmul_eq_mul]
    rw [hval_πK_S] at h1
    have hne_top : IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) ≠ ⊤ :=
      (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hϖR_S_ne
    rw [← ENat.coe_toNat hne_top] at h1
    norm_cast at h1
    exact h1.symm
  have he_ne_one : (IsDiscreteValuationRing.addVal S (algebraMap R S ϖR)).toNat ≠ 1 := by
    intro he1
    have hϖR_irr : Irreducible (algebraMap R S ϖR) := by
      obtain ⟨m, hum_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖR_S_ne hπE
      obtain ⟨um, hum⟩ := hum_assoc.symm
      have hm1 : m = 1 := by
        have h1 : IsDiscreteValuationRing.addVal S (algebraMap R S ϖR) = m := by
          rw [← hum, mul_comm, IsDiscreteValuationRing.addVal_def' um hπE m]
        rw [h1] at he1
        simpa using he1
      have hassoc : Associated πE (algebraMap R S ϖR) := ⟨um, by rw [← hum, hm1, pow_one]⟩
      exact hassoc.irreducible hπE
    have hmax_eq : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) =
        IsLocalRing.maximalIdeal S := by
      rw [Irreducible.maximalIdeal_eq hϖR, Ideal.map_span,
        Set.image_singleton, Irreducible.maximalIdeal_eq hϖR_irr]
    -- S / m_R S = S / m_S ≃ ResidueField R has dim 1, contradicting free rank p ≥ 2
    have hsurj_RS : Function.Surjective (algebraMap R S) := by
      intro x
      have hstep : ∀ n : ℕ, ∃ r : R, x - algebraMap R S r ∈ IsLocalRing.maximalIdeal S ^ n := by
        intro n
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
          obtain ⟨r, hr⟩ := ih
          rw [Irreducible.maximalIdeal_eq hϖR_irr,
            Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
          obtain ⟨q, hq⟩ := hr
          obtain ⟨c, hc⟩ := hRes_surj (IsLocalRing.residue S q)
          refine ⟨r + c * ϖR ^ n, ?_⟩
          have hsub : x - algebraMap R S (r + c * ϖR ^ n) =
              (algebraMap R S ϖR) ^ n * (q - algebraMap R S c) := by
            rw [map_add, map_mul, map_pow, ← sub_sub, hq]; ring
          rw [hsub, Irreducible.maximalIdeal_eq hϖR_irr,
            Ideal.span_singleton_pow, pow_succ, Ideal.mem_span_singleton]
          have hqc : q - algebraMap R S c ∈ IsLocalRing.maximalIdeal S := by
            rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub]
            change IsLocalRing.residue S q - (RingHom.comp (IsLocalRing.residue S) (algebraMap R S)) c = 0
            rw [hc, sub_self]
          rw [Irreducible.maximalIdeal_eq hϖR_irr,
            Ideal.mem_span_singleton] at hqc
          obtain ⟨t, ht⟩ := hqc
          exact ⟨t, by rw [ht]; ring⟩
      choose r hr using hstep
      have hcauchy : ∀ {m n}, m ≤ n →
          r m ≡ r n [SMOD (IsLocalRing.maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
        intro m n hmn
        rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
        have hdiff : algebraMap R S (r m - r n) ∈ IsLocalRing.maximalIdeal S ^ m := by
          have : algebraMap R S (r m - r n) =
              (x - algebraMap R S (r n)) - (x - algebraMap R S (r m)) := by
            rw [map_sub]; ring
          rw [this]
          exact Submodule.sub_mem _ (Ideal.pow_le_pow_right hmn (hr n)) (hr m)
        rw [Irreducible.maximalIdeal_eq hϖR_irr,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
        rw [Irreducible.maximalIdeal_eq hϖR,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        obtain ⟨q, hq⟩ := hdiff
        have hdiv : (ϖR : R) ^ m ∣ r m - r n := by
          rw [← IsDiscreteValuationRing.addVal_le_iff_dvd]
          have h1 : IsDiscreteValuationRing.addVal S (algebraMap R S (r m - r n)) ≥ m := by
            rw [hq, IsDiscreteValuationRing.addVal_mul, hϖR_irr.addVal_pow]
            exact le_self_add
          by_cases h0 : r m - r n = 0
          · simp [h0]
          obtain ⟨j, huj_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible h0 hϖR
          obtain ⟨uj, huj⟩ := huj_assoc.symm
          have h2 : IsDiscreteValuationRing.addVal S (algebraMap R S (r m - r n)) = j := by
            have hu' : IsUnit (algebraMap R S uj) := uj.isUnit.map (algebraMap R S)
            rw [← huj, map_mul, map_pow, mul_comm, ← hu'.unit_spec,
              IsDiscreteValuationRing.addVal_def' hu'.unit hϖR_irr j]
          rw [h2] at h1
          rw [← huj, mul_comm, IsDiscreteValuationRing.addVal_def' uj hϖR j, hϖR.addVal_pow]
          exact h1
        exact hdiv
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal R) r hcauchy
      refine ⟨L, ?_⟩
      have hzero : x - algebraMap R S L = 0 := by
        apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal S)
        intro n
        rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
        have h1 : x - algebraMap R S L =
            (x - algebraMap R S (r n)) + algebraMap R S (r n - L) := by rw [map_sub]; ring
        rw [h1]
        refine Submodule.add_mem _ (hr n) ?_
        have h2 : r n - L ∈ IsLocalRing.maximalIdeal R ^ n := by
          simpa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hL n
        rw [← hmax_eq, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ h2
      exact (sub_eq_zero.mp hzero).symm
    have hKE_surj : Function.Surjective (algebraMap K E) := by
      intro z
      obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) z
      obtain ⟨rs, hrs⟩ := hsurj_RS s
      obtain ⟨rt, hrt⟩ := hsurj_RS t.1
      refine ⟨algebraMap R K rs / algebraMap R K rt, ?_⟩
      rw [map_div₀, ← IsScalarTower.algebraMap_apply R K E, ← IsScalarTower.algebraMap_apply R K E,
        IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R S E, hrs, hrt]
      have hte : (algebraMap S E t.1) ≠ 0 := fun h =>
        (nonZeroDivisors.ne_zero t.2) (IsFractionRing.injective S E (by simpa using h))
      rw [div_eq_iff hte, ← hst, mul_comm]
      exact (IsLocalization.mk'_spec' E s t).symm
    have hfin1 : Module.finrank K E = 1 := by
      haveI : Module.Finite K E := inferInstance
      let eKE : K ≃ₗ[K] E := LinearEquiv.ofBijective (Algebra.linearMap K E)
        ⟨(algebraMap K E).injective, hKE_surj⟩
      rw [← eKE.finrank_eq, Module.finrank_self]
    rw [hdeg] at hfin1
    exact hp.out.ne_one hfin1
  have he_eq_p : (IsDiscreteValuationRing.addVal S (algebraMap R S ϖR)).toNat = p := by
    have hdvd : (IsDiscreteValuationRing.addVal S (algebraMap R S ϖR)).toNat ∣ p := ⟨k, by rw [mul_comm]; exact hke.symm⟩
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
    · exact False.elim (he_ne_one h1)
    · exact hp'
  have hk_eq_one : k = 1 := by
    rw [he_eq_p] at hke
    have := hp.out.pos
    nlinarith
  have hπK : Irreducible πK := by
    have hassoc : Associated ϖR πK := ⟨uk, by rw [← huk, hk_eq_one, pow_one]⟩
    exact hassoc.irreducible hϖR
  have hval_RS : ∀ r : R, IsDiscreteValuationRing.addVal S (algebraMap R S r) =
      p * IsDiscreteValuationRing.addVal R r := by
    intro r
    by_cases hr : r = 0
    · simp [hr, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    obtain ⟨n, hun_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hπK
    obtain ⟨u, hun⟩ := hun_assoc.symm
    rw [← hun, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, hval_πK_S, mul_comm (πK ^ n),
      IsDiscreteValuationRing.addVal_def' u hπK n]
    have hu0 : IsDiscreteValuationRing.addVal S (algebraMap R S u) = 0 :=
      addVal_eq_zero_of_isUnit (u.isUnit.map (algebraMap R S))
    rw [hu0, add_zero, nsmul_eq_mul, mul_comm]
  -- S is m_S-adically complete
  have hJ_eq_pow : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S ^ p := by
    rw [Irreducible.maximalIdeal_eq hπK, Ideal.map_span,
      Set.image_singleton, Irreducible.maximalIdeal_eq hπE,
      Ideal.span_singleton_pow]
    obtain ⟨u, hu⟩ : Associated (πE ^ p) (algebraMap R S πK) := by
      have h1 : IsDiscreteValuationRing.addVal S (πE ^ p) = p := hπE.addVal_pow p
      have h2 : πE ^ p ∣ algebraMap R S πK :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [h1, hval_πK_S])
      have h3 : algebraMap R S πK ∣ πE ^ p :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [h1, hval_πK_S])
      exact associated_of_dvd_dvd h2 h3
    rw [← hu]
    exact Ideal.span_singleton_mul_right_unit u.isUnit _
  haveI hS_compS : IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
    haveI hcompJ : IsAdicComplete (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) S :=
      (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal R) S).mpr hS_compR
    exact isAdicComplete_of_pow_le (IsLocalRing.maximalIdeal S)
      (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) p hp.out.pos
      (le_of_eq hJ_eq_pow.symm) (hJ_eq_pow ▸ Ideal.pow_le_self hp.out.ne_zero)
  -- Express every element of S as ∑ m : Fin p, c_m * πE^m
  have hS_span : ∀ z : S, ∃ c : Fin p → R, z = ∑ m : Fin p, algebraMap R S (c m) * πE ^ (m : ℕ) := by
    intro z
    have hstep : ∀ n : ℕ, ∃ c : Fin p → R,
        z - ∑ m : Fin p, algebraMap R S (c m) * πE ^ (m : ℕ) ∈
          Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ^ n := by
      intro n
      induction n with
      | zero => exact ⟨fun _ => 0, by simp⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        rw [Irreducible.maximalIdeal_eq hπK, Ideal.map_span,
          Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
        obtain ⟨q, hq⟩ := hc
        -- Write q = ∑ m : Fin p, d_m * πE^m + r_p with r_p ∈ m_S^p
        have hq_exp : ∀ k : ℕ, k ≤ p → ∃ d : Fin p → R,
            q - ∑ m : Fin p, (if (m : ℕ) < k then algebraMap R S (d m) * πE ^ (m : ℕ) else 0) ∈
              IsLocalRing.maximalIdeal S ^ k := by
          intro k
          induction k with
          | zero => intro _; exact ⟨fun _ => 0, by simp⟩
          | succ k ihk =>
            intro hkp
            obtain ⟨d, hd⟩ := ihk (Nat.le_of_succ_le hkp)
            rw [Irreducible.maximalIdeal_eq hπE,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
            obtain ⟨q', hq'⟩ := hd
            obtain ⟨a, ha⟩ := hRes_surj (IsLocalRing.residue S q')
            let d' : Fin p → R := fun m => if (m : ℕ) = k then a else d m
            refine ⟨d', ?_⟩
            have hsum_diff :
                (∑ m : Fin p, if (m : ℕ) < k + 1 then algebraMap R S (d' m) * πE ^ (m : ℕ) else 0) -
                (∑ m : Fin p, if (m : ℕ) < k then algebraMap R S (d m) * πE ^ (m : ℕ) else 0) =
                algebraMap R S a * πE ^ k := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k, hkp⟩ : Fin p)]
              · simp [d']
              · intro m _ hm
                have hmk : (m : ℕ) ≠ k := fun h => hm (Fin.ext h)
                by_cases hlt : (m : ℕ) < k
                · have hlt' : (m : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
                  simp [d', hmk, hlt, hlt']
                · have hlt' : ¬ (m : ℕ) < k + 1 := by omega
                  simp [hlt, hlt']
              · intro hk'; exact False.elim (hk' (Finset.mem_univ _))
            have hrew : q - ∑ m : Fin p, (if (m : ℕ) < k + 1 then algebraMap R S (d' m) * πE ^ (m : ℕ) else 0) =
                πE ^ k * (q' - algebraMap R S a) := by
              have : q - ∑ m : Fin p, (if (m : ℕ) < k + 1 then algebraMap R S (d' m) * πE ^ (m : ℕ) else 0) =
                  (q - ∑ m : Fin p, (if (m : ℕ) < k then algebraMap R S (d m) * πE ^ (m : ℕ) else 0)) -
                  algebraMap R S a * πE ^ k := by
                rw [← hsum_diff]; ring
              rw [this, hq']; ring
            rw [hrew, Irreducible.maximalIdeal_eq hπE,
              Ideal.span_singleton_pow, pow_succ, Ideal.mem_span_singleton]
            have hqa : q' - algebraMap R S a ∈ IsLocalRing.maximalIdeal S := by
              rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub]
              change IsLocalRing.residue S q' - (RingHom.comp (IsLocalRing.residue S) (algebraMap R S)) a = 0
              rw [ha, sub_self]
            rw [Irreducible.maximalIdeal_eq hπE,
              Ideal.mem_span_singleton] at hqa
            obtain ⟨t, ht⟩ := hqa
            exact ⟨t, by rw [ht]; ring⟩
        obtain ⟨d, hd⟩ := hq_exp p le_rfl
        simp only [Fin.is_lt, ↓reduceIte] at hd
        rw [← hJ_eq_pow] at hd
        refine ⟨fun m => c m + πK ^ n * d m, ?_⟩
        have hcalc : z - ∑ m : Fin p, algebraMap R S (c m + πK ^ n * d m) * πE ^ (m : ℕ) =
            algebraMap R S πK ^ n * (q - ∑ m : Fin p, algebraMap R S (d m) * πE ^ (m : ℕ)) := by
          simp_rw [map_add, map_mul, map_pow, add_mul, Finset.sum_add_distrib]
          rw [← sub_sub, hq, mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro m _; ring
        rw [hcalc, pow_succ]
        have hπKn : algebraMap R S πK ^ n ∈ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ^ n := by
          rw [← Ideal.map_pow, ← map_pow]
          exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow
            ((IsLocalRing.mem_maximalIdeal πK).mpr hπK.not_isUnit) n)
        exact Ideal.mul_mem_mul hπKn hd
    -- Use adic completeness of R to pass to the limit in each coordinate
    choose c hc using hstep
    have hc_cauchy : ∀ (m : Fin p) {a b : ℕ}, a ≤ b →
        c a m ≡ c b m [SMOD (IsLocalRing.maximalIdeal R ^ a • ⊤ : Submodule R R)] := by
      intro m a b hab
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      have hdiff : ∑ j : Fin p, algebraMap R S (c a j - c b j) * πE ^ (j : ℕ) ∈
          Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ^ a := by
        have h1 : ∑ j : Fin p, algebraMap R S (c a j - c b j) * πE ^ (j : ℕ) =
            (z - ∑ j : Fin p, algebraMap R S (c b j) * πE ^ (j : ℕ)) -
            (z - ∑ j : Fin p, algebraMap R S (c a j) * πE ^ (j : ℕ)) := by
          simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
        rw [h1]
        exact Submodule.sub_mem _ (Ideal.pow_le_pow_right hab (hc b)) (hc a)
      rw [hJ_eq_pow, ← pow_mul, Irreducible.maximalIdeal_eq hπE,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
      have hval_sum : IsDiscreteValuationRing.addVal S
          (∑ j : Fin p, algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) ≥ p * a := by
        obtain ⟨q, hq⟩ := hdiff
        rw [hq, IsDiscreteValuationRing.addVal_mul, hπE.addVal_pow]
        exact le_self_add
      -- All terms have distinct valuations mod p, so min valuation ≤ val of sum
      have hterm_le : ∀ j : Fin p,
          IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) ≥ p * a := by
        by_contra hnot
        push_neg at hnot
        let s : Finset (Fin p) := Finset.univ.filter fun j =>
          IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) < p * a
        have hs_ne : s.Nonempty := by
          obtain ⟨j, hj⟩ := hnot
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        obtain ⟨j0, hj0_mem, hj0_min⟩ := s.exists_min_image
          (fun j => IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ))) hs_ne
        have hj0_lt : IsDiscreteValuationRing.addVal S (algebraMap R S (c a j0 - c b j0) * πE ^ (j0 : ℕ)) < p * a :=
          (Finset.mem_filter.mp hj0_mem).2
        have hstrict : ∀ j : Fin p, j ≠ j0 →
            IsDiscreteValuationRing.addVal S (algebraMap R S (c a j0 - c b j0) * πE ^ (j0 : ℕ)) <
            IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) := by
          intro j hjj0
          by_cases hjs : j ∈ s
          · have hle := hj0_min j hjs
            refine lt_of_le_of_ne hle fun heq => hjj0 ?_
            have hv0_ne : IsDiscreteValuationRing.addVal S (algebraMap R S (c a j0 - c b j0) * πE ^ (j0 : ℕ)) ≠ ⊤ :=
              ne_top_of_lt hj0_lt
            have hvj_ne : IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) ≠ ⊤ := by
              rw [← heq]; exact hv0_ne
            rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at heq hv0_ne hvj_ne
            rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at heq
            have hr0_ne : IsDiscreteValuationRing.addVal R (c a j0 - c b j0) ≠ ⊤ := by
              intro h; simp [h, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hv0_ne
            have hrj_ne : IsDiscreteValuationRing.addVal R (c a j - c b j) ≠ ⊤ := by
              intro h; simp [h, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hvj_ne
            rw [← ENat.coe_toNat hr0_ne, ← ENat.coe_toNat hrj_ne] at heq
            norm_cast at heq
            have hmod := congrArg (· % p) heq
            simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j0.2, Nat.mod_eq_of_lt j.2] at hmod
            exact Fin.ext hmod.symm
          · have hge : (p * a : ℕ∞) ≤ IsDiscreteValuationRing.addVal S
                (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) := by
              have := (Finset.mem_filter.not.mp hjs)
              push_neg at this
              exact this (Finset.mem_univ j)
            exact lt_of_lt_of_le hj0_lt hge
        have hsum_eq : IsDiscreteValuationRing.addVal S
            (∑ j : Fin p, algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) =
            IsDiscreteValuationRing.addVal S (algebraMap R S (c a j0 - c b j0) * πE ^ (j0 : ℕ)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hrest : IsDiscreteValuationRing.addVal S
              (algebraMap R S (c a j0 - c b j0) * πE ^ (j0 : ℕ)) <
              IsDiscreteValuationRing.addVal S
                (∑ j ∈ Finset.univ.erase j0, algebraMap R S (c a j - c b j) * πE ^ (j : ℕ)) := by
            rcases (Finset.univ.erase j0).eq_empty_or_nonempty with hemp | hne
            · rw [hemp, Finset.sum_empty, IsDiscreteValuationRing.addVal_zero]
              exact lt_of_lt_of_le hj0_lt le_top
            · obtain ⟨j1, hj1, hmin1⟩ := (Finset.univ.erase j0).exists_min_image
                (fun j => IsDiscreteValuationRing.addVal S (algebraMap R S (c a j - c b j) * πE ^ (j : ℕ))) hne
              refine lt_of_lt_of_le (hstrict j1 (Finset.mem_erase.mp hj1).1) ?_
              exact addVal_sum_ge _ _ _ hmin1
          rw [add_comm]
          exact (IsDiscreteValuationRing.addVal S).map_add_eq_of_lt_right hrest
        rw [hsum_eq] at hval_sum
        exact not_lt_of_ge hval_sum hj0_lt
      have hm_ge := hterm_le m
      rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at hm_ge
      rw [Irreducible.maximalIdeal_eq hπK,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow]
      by_cases h0 : c a m - c b m = 0
      · simp [h0]
      have hne_top : IsDiscreteValuationRing.addVal R (c a m - c b m) ≠ ⊤ :=
        (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr h0
      rw [← ENat.coe_toNat hne_top] at hm_ge ⊢
      norm_cast at hm_ge ⊢
      have hm_lt : (m : ℕ) < p := m.2
      have hp_pos : 0 < p := hp.out.pos
      nlinarith
    have hex : ∀ m : Fin p, ∃ L : R, ∀ n, c n m ≡ L [SMOD (IsLocalRing.maximalIdeal R ^ n • ⊤ : Submodule R R)] :=
      fun m => IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal R) (fun n => c n m) (hc_cauchy m)
    choose L hL using hex
    refine ⟨L, ?_⟩
    have hzero : z - ∑ m : Fin p, algebraMap R S (L m) * πE ^ (m : ℕ) = 0 := by
      haveI hhausJ : IsHausdorff (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) S :=
        ((IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal R) S).mpr hS_compR).toIsHausdorff
      apply hhausJ.haus'
      intro n
      rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
      have h1 : z - ∑ m : Fin p, algebraMap R S (L m) * πE ^ (m : ℕ) =
          (z - ∑ m : Fin p, algebraMap R S (c n m) * πE ^ (m : ℕ)) +
          ∑ m : Fin p, algebraMap R S (c n m - L m) * πE ^ (m : ℕ) := by
        simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
      rw [h1]
      refine Submodule.add_mem _ (hc n) (Submodule.sum_mem _ fun m _ => ?_)
      have hm : c n m - L m ∈ IsLocalRing.maximalIdeal R ^ n := by
        simpa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hL m n
      rw [← Ideal.map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hm)
    exact sub_eq_zero.mp hzero
  -- Ramification jump t = addVal S (σS πE / πE - 1) ≥ 1
  have hσπE_assoc : Associated πE (σS πE) := by
    have h1 : IsDiscreteValuationRing.addVal S (σS πE) = 1 := by
      rw [show σS πE = (σS ^ 1) πE by simp, haddVal_σS, IsDiscreteValuationRing.addVal_uniformizer hπE]
    exact associated_of_dvd_dvd
      (IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [h1, IsDiscreteValuationRing.addVal_uniformizer hπE]))
      (IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [h1, IsDiscreteValuationRing.addVal_uniformizer hπE]))
  obtain ⟨uη, huη⟩ := hσπE_assoc
  let η : S := (uη : S) - 1
  have hσπE_eq : σS πE = πE * (1 + η) := by
    simp only [η, add_sub_cancel]; exact huη.symm
  have hη_mem : η ∈ IsLocalRing.maximalIdeal S := by
    have hprod_u : (∏ i : Fin p, (σS ^ (i : ℕ)) (uη : S)) = 1 := by
      have h1 : ∀ i : Fin p, (σS ^ ((i : ℕ) + 1)) πE = (σS ^ (i : ℕ)) πE * (σS ^ (i : ℕ)) (uη : S) := by
        intro i
        rw [pow_succ, hσS_mul, ← huη, map_mul]
      have hprod_eq : (∏ i : Fin p, (σS ^ ((i : ℕ) + 1)) πE) =
          (∏ i : Fin p, (σS ^ (i : ℕ)) πE) * (∏ i : Fin p, (σS ^ (i : ℕ)) (uη : S)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => h1 i
      have hshift : (∏ i : Fin p, (σS ^ ((i : ℕ) + 1)) πE) = ∏ i : Fin p, (σS ^ (i : ℕ)) πE := by
        rw [Fin.prod_univ_eq_prod_range (fun n => (σS ^ (n + 1)) πE),
          Fin.prod_univ_eq_prod_range (fun n => (σS ^ n) πE)]
        cases p with
        | zero => exact False.elim (hp.out.ne_zero rfl)
        | succ p' =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ']
          have hσSp : σS ^ (p' + 1) = 1 := by
            ext x
            rw [hσS_one, hσS_pow, ← hord, pow_orderOf_eq_one, AlgEquiv.one_apply]
          simp [hσSp, mul_comm]
      have hπprod_ne : (∏ i : Fin p, (σS ^ (i : ℕ)) πE) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by
          intro h0
          have := haddVal_σS i πE
          rw [h0, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_uniformizer hπE] at this
          exact ENat.top_ne_one this
      rw [hshift] at hprod_eq
      exact mul_left_cancel₀ hπprod_ne (by rw [mul_one]; exact hprod_eq.symm)
    have hres_pow : (IsLocalRing.residue S (uη : S)) ^ p = 1 := by
      have h1 := congrArg (IsLocalRing.residue S) hprod_u
      rw [map_prod, map_one] at h1
      have hres_σ : ∀ n : ℕ, IsLocalRing.residue S ((σS ^ n) (uη : S)) = IsLocalRing.residue S (uη : S) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', hσS_mul, hσS_res, ih]
      simp_rw [hres_σ, Finset.prod_const, Finset.card_fin] at h1
      exact h1
    have hres_eq : IsLocalRing.residue S (uη : S) = 1 := by
      have hsub0 : (IsLocalRing.residue S (uη : S) - 1) ^ p = 0 := by
        rw [sub_pow_char, hres_pow, one_pow, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, hres_eq, map_one, sub_self]
  have hη_ne : η ≠ 0 := by
    intro h0
    have hfix : σS πE = πE := by rw [hσπE_eq, h0, add_zero, mul_one]
    have hσS_id : ∀ z : S, σS z = z := by
      intro z
      obtain ⟨c, rfl⟩ := hS_span z
      simp [map_sum, map_mul, map_pow, hσS_R, hfix]
    apply hσ_ne
    ext z
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) z
    rw [← hst, AlgEquiv.one_apply]
    have hte : (t.1 : E) ≠ 0 := fun h => (nonZeroDivisors.ne_zero t.2) (Subtype.ext h)
    have h1 : σ (s : E) = (s : E) := congrArg Subtype.val (hσS_id s)
    have h2 : σ (t.1 : E) = (t.1 : E) := congrArg Subtype.val (hσS_id t.1)
    have h3 : (t.1 : E) * (IsLocalization.mk' E s t) = (s : E) := IsLocalization.mk'_spec' E s t
    have h4 := congrArg σ h3
    rw [map_mul, h1, h2] at h4
    exact mul_left_cancel₀ hte (h4.trans h3.symm)
  let t : ℕ := (IsDiscreteValuationRing.addVal S η).toNat
  have hη_val : IsDiscreteValuationRing.addVal S η = t :=
    (ENat.coe_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hη_ne)).symm
  have ht_pos : 1 ≤ t := by
    have hne0 : IsDiscreteValuationRing.addVal S η ≠ 0 := by
      intro h0
      have hunit : IsUnit η := isUnit_of_dvd_one
        (IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by simp [h0]))
      exact ((IsLocalRing.mem_maximalIdeal η).mp hη_mem) hunit
    rw [hη_val] at hne0
    exact Nat.one_le_iff_ne_zero.mpr (by intro h0; exact hne0 (by simp [h0]))
  -- Compute addVal S (σS^i πE - πE) = t + 1 for 1 ≤ i < p
  have hσ_η : σS η - η ∈ IsLocalRing.maximalIdeal S ^ (t + 1) := by
    obtain ⟨m, hum_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hη_ne hπE
    obtain ⟨u, hum⟩ := hum_assoc.symm
    have hm : m = t := by
      have h1 : IsDiscreteValuationRing.addVal S η = m := by
        rw [← hum, mul_comm, IsDiscreteValuationRing.addVal_def' u hπE m]
      rw [hη_val] at h1
      exact (ENat.coe_inj.mp h1).symm
    rw [hm] at hum
    have h1 : σS η - η = (σS (u : S) - (u : S)) * (σS πE) ^ t +
        (u : S) * ((σS πE) ^ t - πE ^ t) := by
      rw [← hum, map_mul, map_pow]; ring
    rw [h1]
    refine Submodule.add_mem _ ?_ ?_
    · have hu_diff : σS (u : S) - (u : S) ∈ IsLocalRing.maximalIdeal S := by
        rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, hσS_res, sub_self]
      have hpow_mem : (σS πE) ^ t ∈ IsLocalRing.maximalIdeal S ^ t := by
        rw [Irreducible.maximalIdeal_eq hπE,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton,
          ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow,
          IsDiscreteValuationRing.addVal_pow,
          show σS πE = (σS ^ 1) πE by simp, haddVal_σS,
          IsDiscreteValuationRing.addVal_uniformizer hπE, nsmul_one]
      rw [pow_succ']
      exact Ideal.mul_mem_mul hu_diff hpow_mem
    · have hpow_diff : (σS πE) ^ t - πE ^ t ∈ IsLocalRing.maximalIdeal S ^ (t + 1) := by
        rw [hσπE_eq, mul_pow, ← mul_sub_one]
        have hsub : (1 + η) ^ t - 1 ∈ IsLocalRing.maximalIdeal S := by
          have hη0 : IsLocalRing.residue S η = 0 := by
            rw [← RingHom.mem_ker, IsLocalRing.ker_residue]; exact hη_mem
          rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, map_pow, map_add,
            map_one, hη0, add_zero, one_pow, sub_self]
        rw [pow_succ]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal πE).mpr hπE.not_isUnit) t) hsub
      exact Ideal.mul_mem_left _ _ hpow_diff
  have hσi_approx : ∀ i : ℕ, (σS ^ i) πE - πE * (1 + (i : S) * η) ∈
      IsLocalRing.maximalIdeal S ^ (t + 2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hσ_ih : (σS ^ (i + 1)) πE - σS πE * (1 + (i : S) * σS η) ∈
          IsLocalRing.maximalIdeal S ^ (t + 2) := by
        have hmem := ih
        rw [Irreducible.maximalIdeal_eq hπE,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton,
          ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow] at hmem ⊢
        have h2 : (σS ^ (i + 1)) πE - σS πE * (1 + (i : S) * σS η) =
            (σS ^ 1) ((σS ^ i) πE - πE * (1 + (i : S) * η)) := by
          simp [pow_succ', hσS_mul, map_sub, map_mul, map_add, map_natCast]
        rw [h2, haddVal_σS]
        exact hmem
      have hdiff : σS πE * (1 + (i : S) * σS η) - πE * (1 + ((i + 1 : ℕ) : S) * η) =
          (i : S) * σS πE * (σS η - η) + (i : S) * πE * η ^ 2 := by
        rw [hσπE_eq, Nat.cast_add, Nat.cast_one]; ring
      have hterm1 : (i : S) * σS πE * (σS η - η) ∈ IsLocalRing.maximalIdeal S ^ (t + 2) := by
        rw [show t + 2 = 1 + (t + 1) by omega, pow_add, pow_one, mul_assoc]
        refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ?_ hσ_η)
        rw [IsLocalRing.mem_maximalIdeal]
        exact ((MulEquiv.irreducible_iff σS.toMulEquiv).mpr hπE).not_isUnit
      have hterm2 : (i : S) * πE * η ^ 2 ∈ IsLocalRing.maximalIdeal S ^ (t + 2) := by
        rw [Irreducible.maximalIdeal_eq hπE,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton,
          ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow,
          IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_uniformizer hπE, IsDiscreteValuationRing.addVal_pow,
          hη_val, nsmul_eq_mul]
        calc ((t + 2 : ℕ) : ℕ∞) ≤ 1 + 2 * (t : ℕ∞) := by norm_cast; omega
          _ ≤ IsDiscreteValuationRing.addVal S (i : S) + 1 + 2 * (t : ℕ∞) := by
              rw [add_assoc]; exact le_add_self
      have hsum := Submodule.add_mem (IsLocalRing.maximalIdeal S ^ (t + 2)) hσ_ih
        (Submodule.add_mem _ hterm1 hterm2)
      rw [← hdiff, sub_add_sub_cancel] at hsum
      exact hsum
  have hval_diff : ∀ i : Fin p, (i : ℕ) ≠ 0 →
      IsDiscreteValuationRing.addVal S ((σS ^ (i : ℕ)) πE - πE) = t + 1 := by
    intro i hi0
    have h1 : (σS ^ (i : ℕ)) πE - πE =
        ((σS ^ (i : ℕ)) πE - πE * (1 + ((i : ℕ) : S) * η)) + ((i : ℕ) : S) * πE * η := by ring
    have hi_unit : IsUnit ((i : ℕ) : S) := by
      have hne : IsLocalRing.residue S ((i : ℕ) : S) ≠ 0 := by
        rw [map_natCast]
        intro h0
        have hdvd : p ∣ (i : ℕ) := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField S) p _).mp h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd
        omega
      by_contra hnu
      have hmem : ((i : ℕ) : S) ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      exact hne (by rw [← RingHom.mem_ker, IsLocalRing.ker_residue]; exact hmem)
    have hval_main : IsDiscreteValuationRing.addVal S (((i : ℕ) : S) * πE * η) = t + 1 := by
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_uniformizer hπE, hη_val]
      have hu0 : IsDiscreteValuationRing.addVal S ((i : ℕ) : S) = 0 :=
        addVal_eq_zero_of_isUnit hi_unit
      rw [hu0, zero_add, add_comm]
    have hval_err : (t + 1 : ℕ∞) <
        IsDiscreteValuationRing.addVal S ((σS ^ (i : ℕ)) πE - πE * (1 + ((i : ℕ) : S) * η)) := by
      have hmem := hσi_approx i
      rw [Irreducible.maximalIdeal_eq hπE,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow] at hmem
      exact lt_of_lt_of_le (by norm_cast; omega) hmem
    rw [h1]
    rw [(IsDiscreteValuationRing.addVal S).map_add_eq_of_lt_right (hval_main.symm ▸ hval_err), hval_main]
  -- Derivative of minimal polynomial of πE: f'(πE) has valuation (p - 1) * (t + 1)
  let fE : E[X] := ∏ i : Fin p, (X - C ((σ ^ (i : ℕ)) (πE : E)))
  let fpS : S := ∏ i ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), (πE - (σS ^ (i : ℕ)) πE)
  have hfpS_eq : (fpS : E) = fE.derivative.eval (πE : E) := by
    have hderiv : fE.derivative = ∑ j : Fin p, ∏ k ∈ Finset.univ.erase j, (X - C ((σ ^ (k : ℕ)) (πE : E))) := by
      rw [show fE = ∏ i : Fin p, (X - C ((σ ^ (i : ℕ)) (πE : E))) from rfl, Polynomial.derivative_prod_finset]
      apply Finset.sum_congr rfl
      intro j _
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hderiv, Polynomial.eval_finset_sum, Finset.sum_eq_single (⟨0, hp.out.pos⟩ : Fin p)]
    · have hprodE : (fpS : E) = ∏ i ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ((πE : E) - ((σS ^ (i : ℕ)) πE : E)) := by
        change algebraMap S E (∏ i ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), (πE - (σS ^ (i : ℕ)) πE)) = _
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro i _
        exact map_sub (algebraMap S E) _ _
      rw [hprodE, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hσS_pow]
    · intro j _ hj0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩)
        (by simp [pow_zero])
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hfpS_val : IsDiscreteValuationRing.addVal S fpS = (p - 1) * (t + 1) := by
    simp only [fpS, addVal_prod]
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
        IsDiscreteValuationRing.addVal S (πE - (σS ^ (i : ℕ)) πE) = t + 1 := by
      intro i hi
      rw [← neg_sub, (IsDiscreteValuationRing.addVal S).map_neg]
      exact hval_diff i (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul]
    norm_cast
  have hσ_r_inj : Function.Injective (fun i : Fin p => (σ ^ (i : ℕ)) (πE : E)) := by
    intro i j hij
    by_contra hne
    have h1 : (σ ^ (i : ℕ)) (πE : E) = (σ ^ (j : ℕ)) (πE : E) := hij
    have hdiff_ne : ∀ k : Fin p, (k : ℕ) ≠ 0 → (σS ^ (k : ℕ)) πE - πE ≠ 0 := by
      intro k hk h0
      have hv := hval_diff k hk
      rw [h0, IsDiscreteValuationRing.addVal_zero] at hv
      exact ENat.top_ne_natCast (t + 1) (by exact_mod_cast hv)
    let k : Fin p := ⟨(i.1 + p - j.1) % p, Nat.mod_lt _ hp.out.pos⟩
    have hk0 : (k : ℕ) ≠ 0 := by
      intro h0
      have hdvd : p ∣ (i.1 + p - j.1) := Nat.dvd_of_mod_eq_zero h0
      have hlt : i.1 < p := i.2
      have hlt' : j.1 < p := j.2
      obtain ⟨q, hq⟩ := hdvd
      have : i.1 = j.1 := by
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · rcases eq_or_ne q 1 with rfl | hq1
          · omega
          · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
            omega
      exact hne (Fin.ext this)
    have hσk : (σS ^ (k : ℕ)) πE = πE := by
      apply Subtype.ext
      rw [hσS_pow]
      have hσp : σ ^ p = 1 := by rw [← hord, pow_orderOf_eq_one]
      have hpow_eq : σ ^ (k : ℕ) * σ ^ (j : ℕ) = σ ^ (i : ℕ) := by
        rw [← pow_add]
        have h1' : ((k : ℕ) + (j : ℕ)) % orderOf σ = (i : ℕ) % orderOf σ := by
          rw [hord]
          simp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.1 + p - j.1 + j.1 = i.1 + p := by omega
          rw [this, Nat.add_mod_right]
        exact pow_inj_mod.mpr h1'
      apply (σ ^ (j : ℕ)).injective
      have hcomm : σ ^ (j : ℕ) * σ ^ (k : ℕ) = σ ^ (k : ℕ) * σ ^ (j : ℕ) := by
        rw [← pow_add, ← pow_add, add_comm]
      change (σ ^ (j : ℕ) * σ ^ (k : ℕ)) (πE : E) = (σ ^ (j : ℕ)) (πE : E)
      rw [hcomm, hpow_eq, h1]
    exact hdiff_ne k hk0 (sub_eq_zero.mpr hσk)
  -- Trace valuation lemma via Euler's identity
  have htrace_euler : ∀ z : S, ∀ c : Fin p → R,
      z = ∑ m : Fin p, algebraMap R S (c m) * πE ^ (m : ℕ) →
      Algebra.trace K E ((z : E) / (fpS : E)) = algebraMap R K (c ⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩) := by
    intro z c hz
    apply (algebraMap K E).injective
    rw [trace_eq_sum_automorphisms, ← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
    simp only [Equiv.ofBijective_apply, map_div₀]
    have hσ_fp : ∀ i : Fin p, (σ ^ (i : ℕ)) (fpS : E) = fE.derivative.eval ((σ ^ (i : ℕ)) (πE : E)) := by
      intro i
      rw [hfpS_eq]
      have hfE_K : ∀ g : E ≃ₐ[K] E, fE.map (g : E →+* E) = fE := by
        intro g
        simp only [fE, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hbi : Function.Bijective (fun k : Fin p => g * σ ^ (k : ℕ)) :=
          (Equiv.mulLeft g).bijective.comp hbij
        calc (∏ x : Fin p, (X - C (g ((σ ^ (x : ℕ)) (πE : E)))))
            = ∏ h : E ≃ₐ[K] E, (X - C (h (πE : E))) :=
                Equiv.prod_comp (Equiv.ofBijective _ hbi) (fun h : E ≃ₐ[K] E => X - C (h (πE : E)))
          _ = ∏ i : Fin p, (X - C ((σ ^ (i : ℕ)) (πE : E))) :=
                (Equiv.prod_comp (Equiv.ofBijective _ hbij) (fun h : E ≃ₐ[K] E => X - C (h (πE : E)))).symm
      have hderiv_map : fE.derivative.map (σ ^ (i : ℕ)).toRingHom = fE.derivative := by
        rw [← Polynomial.derivative_map]
        exact congrArg Polynomial.derivative (hfE_K (σ ^ (i : ℕ)))
      have h1 : (σ ^ (i : ℕ)).toRingHom (fE.derivative.eval (πE : E)) =
          (fE.derivative.map (σ ^ (i : ℕ)).toRingHom).eval ((σ ^ (i : ℕ)).toRingHom (πE : E)) := by
        rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
        simp [RingHom.comp_id]
      change (σ ^ (i : ℕ)).toRingHom (fE.derivative.eval (πE : E)) =
        fE.derivative.eval ((σ ^ (i : ℕ)).toRingHom (πE : E))
      rw [h1, hderiv_map]
    simp_rw [hσ_fp]
    have hzE : (z : E) = ∑ m : Fin p, algebraMap K E (algebraMap R K (c m)) * (πE : E) ^ (m : ℕ) := by
      have h0 := congrArg (algebraMap S E) hz
      simp only [map_sum, map_mul, map_pow] at h0
      change algebraMap S E z = _
      rw [h0]
      apply Finset.sum_congr rfl
      intro m _
      rw [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R K E]
      rfl
    simp_rw [hzE, map_sum, map_mul, map_pow, AlgEquiv.commutes, Finset.sum_div]
    rw [Finset.sum_comm]
    have hterm : ∀ m : Fin p,
        (∑ i : Fin p, algebraMap K E (algebraMap R K (c m)) * ((σ ^ (i : ℕ)) (πE : E)) ^ (m : ℕ) /
          fE.derivative.eval ((σ ^ (i : ℕ)) (πE : E))) =
        if (m : ℕ) = p - 1 then algebraMap K E (algebraMap R K (c m)) else 0 := by
      intro m
      simp_rw [mul_div_assoc, ← Finset.mul_sum]
      rw [euler_trace_identity p (fun i => (σ ^ (i : ℕ)) (πE : E)) hσ_r_inj m m.2]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single (⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩ : Fin p)]
    · simp
    · intro m _ hm
      have : (m : ℕ) ≠ p - 1 := fun h => hm (Fin.ext h)
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have htrace_ge : ∀ (r : ℕ),
      (((r + (p - 1) * (t + 1)) / p : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (traceS (πE ^ r)) := by
    intro r
    set q := (r + (p - 1) * (t + 1)) / p
    have hle : p * q ≤ r + (p - 1) * (t + 1) := Nat.mul_div_le _ _
    have hdvd : algebraMap R S (πK ^ q) ∣ πE ^ r * fpS := by
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, map_pow, IsDiscreteValuationRing.addVal_pow,
        hval_πK_S, IsDiscreteValuationRing.addVal_mul, hπE.addVal_pow, hfpS_val, nsmul_eq_mul]
      exact_mod_cast (by rw [mul_comm]; exact hle)
    obtain ⟨z, hz⟩ := hdvd
    obtain ⟨c, hc⟩ := hS_span z
    have htr : traceS (πE ^ r) = πK ^ q * c ⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩ := by
      apply IsFractionRing.injective R K
      rw [htraceS_K, map_mul, map_pow]
      have hfpE_ne : (fpS : E) ≠ 0 := by
        intro h0
        have := hfpS_val
        rw [show fpS = 0 from Subtype.ext h0, IsDiscreteValuationRing.addVal_zero] at this
        exact ENat.top_ne_natCast ((p - 1) * (t + 1)) (by exact_mod_cast this)
      have hdiv : ((πE ^ r : S) : E) = algebraMap K E (algebraMap R K (πK ^ q)) * ((z : E) / (fpS : E)) := by
        have hzE := congrArg (algebraMap S E) hz
        simp only [map_mul, ← IsScalarTower.algebraMap_apply R S E,
          IsScalarTower.algebraMap_apply R K E] at hzE
        rw [mul_div_assoc', eq_div_iff hfpE_ne]
        exact hzE
      rw [hdiv, ← Algebra.smul_def, map_smul, smul_eq_mul, htrace_euler z c hc, map_pow]
    rw [htr, IsDiscreteValuationRing.addVal_mul, hπK.addVal_pow]
    exact le_self_add
  have htrace_t : IsDiscreteValuationRing.addVal R (traceS (πE ^ t)) = t := by
    have hval_prod : IsDiscreteValuationRing.addVal S (πE ^ t * fpS) = ((p * t + (p - 1) : ℕ) : ℕ∞) := by
      rw [IsDiscreteValuationRing.addVal_mul, hπE.addVal_pow, hfpS_val]
      have hp1 : 1 ≤ p := hp.out.one_le
      norm_cast
      zify [hp1]; ring
    have hdvd : algebraMap R S (πK ^ t) ∣ πE ^ t * fpS := by
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, map_pow, IsDiscreteValuationRing.addVal_pow,
        hval_πK_S, hval_prod, nsmul_eq_mul]
      norm_cast; nlinarith
    obtain ⟨z, hz⟩ := hdvd
    have hz_val : IsDiscreteValuationRing.addVal S z = p - 1 := by
      have h1 := congrArg (IsDiscreteValuationRing.addVal S) hz
      rw [hval_prod, IsDiscreteValuationRing.addVal_mul, map_pow, IsDiscreteValuationRing.addVal_pow,
        hval_πK_S, nsmul_eq_mul] at h1
      have hne_top : IsDiscreteValuationRing.addVal S z ≠ ⊤ := by
        intro htop
        rw [htop, add_top] at h1
        exact ENat.top_ne_natCast (p * t + (p - 1)) h1.symm
      rw [← ENat.natCast_toNat hne_top] at h1 ⊢
      have h1' : (p * t + (p - 1) : ℕ) = t * p + (IsDiscreteValuationRing.addVal S z).toNat := by
        exact_mod_cast h1
      have h2' : (IsDiscreteValuationRing.addVal S z).toNat = p - 1 := by nlinarith
      exact_mod_cast h2'
    obtain ⟨c, hc⟩ := hS_span z
    have htr : traceS (πE ^ t) = πK ^ t * c ⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩ := by
      apply IsFractionRing.injective R K
      rw [htraceS_K, map_mul, map_pow]
      have hfpE_ne : (fpS : E) ≠ 0 := by
        intro h0
        have := hfpS_val
        rw [show fpS = 0 from Subtype.ext h0, IsDiscreteValuationRing.addVal_zero] at this
        exact ENat.top_ne_natCast ((p - 1) * (t + 1)) (by exact_mod_cast this)
      have hdiv : ((πE ^ t : S) : E) = algebraMap K E (algebraMap R K (πK ^ t)) * ((z : E) / (fpS : E)) := by
        have hzE := congrArg (algebraMap S E) hz
        simp only [map_mul, ← IsScalarTower.algebraMap_apply R S E,
          IsScalarTower.algebraMap_apply R K E] at hzE
        rw [mul_div_assoc', eq_div_iff hfpE_ne]
        exact hzE
      rw [hdiv, ← Algebra.smul_def, map_smul, smul_eq_mul, htrace_euler z c hc, map_pow]
    -- Show c (p - 1) is a unit in R because addVal S z = p - 1
    have hc_val0 : IsDiscreteValuationRing.addVal R (c ⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩) = 0 := by
      by_contra hne0
      have hterm_ne : ∀ m : Fin p,
          IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) ≠ p - 1 := by
        intro m heq
        rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at heq
        have hcm_ne : IsDiscreteValuationRing.addVal R (c m) ≠ ⊤ := by
          intro h; rw [h, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero), top_add] at heq
          exact ENat.top_ne_natCast (p - 1) (by exact_mod_cast heq)
        rw [← ENat.coe_toNat hcm_ne] at heq
        norm_cast at heq
        have hcm0 : (IsDiscreteValuationRing.addVal R (c m)).toNat = 0 := by
          by_contra hpos
          have : p * (IsDiscreteValuationRing.addVal R (c m)).toNat ≥ p :=
            Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hpos)
          omega
        have hm_eq : (m : ℕ) = p - 1 := by
          rw [hcm0, mul_zero, zero_add] at heq
          exact heq
        have hm_fin : m = ⟨p - 1, Nat.sub_lt hp.out.pos one_pos⟩ := Fin.ext hm_eq
        rw [hm_fin] at hcm0 hcm_ne
        exact hne0 (by rw [← ENat.coe_toNat hcm_ne, hcm0]; rfl)
      -- Wait: if all terms had distinct valuations mod p, the minimum valuation of terms equals addVal S z = p - 1!
      -- So some term MUST have valuation p - 1!
      have hex_lt : ∃ m : Fin p, IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) ≤ p - 1 := by
        by_contra hall
        push_neg at hall
        have hge : ∀ m : Fin p, (p : ℕ∞) ≤ IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) := by
          intro m
          have hm := hall m
          by_cases htop : IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) = ⊤
          · rw [htop]; exact le_top
          rw [← ENat.coe_toNat htop] at hm ⊢
          norm_cast at hm ⊢
          omega
        have hsum_ge : (p : ℕ∞) ≤ IsDiscreteValuationRing.addVal S z := by
          rw [hc]
          exact addVal_sum_ge Finset.univ _ _ fun m _ => hge m
        rw [hz_val] at hsum_ge
        norm_cast at hsum_ge
        omega
      let s := Finset.univ.filter fun m : Fin p =>
        IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) ≤ p - 1
      have hs_ne : s.Nonempty := by
        obtain ⟨m, hm⟩ := hex_lt
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
      obtain ⟨m0, hm0_mem, hm0_min⟩ := s.exists_min_image
        (fun m => IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ))) hs_ne
      have hm0_le : IsDiscreteValuationRing.addVal S (algebraMap R S (c m0) * πE ^ (m0 : ℕ)) ≤ p - 1 :=
        (Finset.mem_filter.mp hm0_mem).2
      have hstrict : ∀ m : Fin p, m ≠ m0 →
          IsDiscreteValuationRing.addVal S (algebraMap R S (c m0) * πE ^ (m0 : ℕ)) <
          IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) := by
        intro m hmm0
        by_cases hms : m ∈ s
        · refine lt_of_le_of_ne (hm0_min m hms) fun heq => hmm0 ?_
          have hv0_ne : IsDiscreteValuationRing.addVal S (algebraMap R S (c m0) * πE ^ (m0 : ℕ)) ≠ ⊤ :=
            ne_top_of_le_ne_top (by exact ENat.coe_ne_top _) hm0_le
          rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at heq hv0_ne
          rw [IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow] at heq
          have hr0_ne : IsDiscreteValuationRing.addVal R (c m0) ≠ ⊤ := by
            intro h; simp [h, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hv0_ne
          have hrm_ne : IsDiscreteValuationRing.addVal R (c m) ≠ ⊤ := by
            intro h; rw [h, ENat.mul_top (Nat.cast_ne_zero.mpr hp.out.ne_zero), top_add] at heq
            exact hv0_ne heq
          rw [← ENat.coe_toNat hr0_ne, ← ENat.coe_toNat hrm_ne] at heq
          norm_cast at heq
          have hmod := congrArg (· % p) heq
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt m0.2, Nat.mod_eq_of_lt m.2] at hmod
          exact Fin.ext hmod.symm
        · have hgt : ((p - 1 : ℕ) : ℕ∞) < IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ)) := by
            have := Finset.mem_filter.not.mp hms
            push_neg at this
            exact this (Finset.mem_univ m)
          exact lt_of_le_of_lt hm0_le hgt
      have hsum_eq : IsDiscreteValuationRing.addVal S z =
          IsDiscreteValuationRing.addVal S (algebraMap R S (c m0) * πE ^ (m0 : ℕ)) := by
        rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
        have hrest : IsDiscreteValuationRing.addVal S (algebraMap R S (c m0) * πE ^ (m0 : ℕ)) <
            IsDiscreteValuationRing.addVal S
              (∑ m ∈ Finset.univ.erase m0, algebraMap R S (c m) * πE ^ (m : ℕ)) := by
          rcases (Finset.univ.erase m0).eq_empty_or_nonempty with hemp | hne
          · rw [hemp, Finset.sum_empty, IsDiscreteValuationRing.addVal_zero]
            exact lt_of_le_of_lt hm0_le (ENat.coe_lt_top _)
          · obtain ⟨m1, hm1, hmin1⟩ := (Finset.univ.erase m0).exists_min_image
              (fun m => IsDiscreteValuationRing.addVal S (algebraMap R S (c m) * πE ^ (m : ℕ))) hne
            refine lt_of_lt_of_le (hstrict m1 (Finset.mem_erase.mp hm1).1) ?_
            exact addVal_sum_ge _ _ _ hmin1
        rw [add_comm]
        exact (IsDiscreteValuationRing.addVal S).map_add_eq_of_lt_right hrest
      exact hterm_ne m0 (hsum_eq.symm.trans hz_val)
    rw [htr, IsDiscreteValuationRing.addVal_mul, hπK.addVal_pow, hc_val0, add_zero]
  -- Norm expansion for 1 + x * πE^r (x : R)
  have hnorm_poly : ∀ (r : ℕ), ∃ a : ℕ → R,
      a 0 = 1 ∧ a 1 = traceS (πE ^ r) ∧ a p = πK ^ r ∧
      (∀ x : R, normS (1 + algebraMap R S x * πE ^ r) = ∑ j ∈ Finset.range (p + 1), a j * x ^ j) ∧
      (∀ j : ℕ, 1 ≤ j → j < p →
        (j : R) * a j = ∑ k ∈ Finset.range j, (-1 : R) ^ k * a (j - 1 - k) * traceS (πE ^ ((k + 1) * r))) := by
    intro r
    let P : S[X] := ∏ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X)
    have hP_inv : ∀ j : ℕ, ∃ aj : R, algebraMap R S aj = P.coeff j := by
      intro j
      have hfix : σS (P.coeff j) = P.coeff j := by
        have hP_map : P.map (σS : S →+* S) = P := by
          simp only [P, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
          have hshift : (∏ i : Fin p, (1 + C ((σS ^ ((i : ℕ) + 1)) (πE ^ r)) * X)) =
              ∏ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X) := by
            rw [Fin.prod_univ_eq_prod_range (fun n => 1 + C ((σS ^ (n + 1)) (πE ^ r)) * X),
              Fin.prod_univ_eq_prod_range (fun n => 1 + C ((σS ^ n) (πE ^ r)) * X)]
            obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
            rw [hp', Finset.prod_range_succ, Finset.prod_range_succ']
            have hσSp : σS ^ (p' + 1) = 1 := by
              ext x
              rw [hσS_one, hσS_pow, show p' + 1 = p from hp'.symm, ← hord, pow_orderOf_eq_one,
                AlgEquiv.one_apply]
            have hσS0 : σS ^ 0 = 1 := pow_zero σS
            rw [hσSp, hσS0, mul_comm]
          rw [← hshift]
          apply Finset.prod_congr rfl
          intro i _
          rw [pow_succ', hσS_mul]
          rfl
        have := congrArg (fun q : S[X] => q.coeff j) hP_map
        simpa [Polynomial.coeff_map] using this
      have hK : (P.coeff j : E) ∈ Set.range (algebraMap K E) := by
        rw [← IntermediateField.mem_bot, ← IsGalois.fixedField_top (F := K) (E := E),
          IntermediateField.mem_fixedField_iff]
        intro g _
        obtain ⟨k, rfl⟩ := hbij.2 g
        have hpow : ∀ n : ℕ, (σS ^ n) (P.coeff j) = P.coeff j := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', hσS_mul, ih, hfix]
        rw [← hσS_pow]
        exact congrArg Subtype.val (hpow k)
      obtain ⟨c, hc⟩ := hK
      have hint : IsIntegral R c := (isIntegral_algebraMap_iff (algebraMap K E).injective).mp
        (hc ▸ (P.coeff j).2)
      obtain ⟨aj, haj⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      refine ⟨aj, Subtype.ext ?_⟩
      change algebraMap R E aj = (P.coeff j : E)
      rw [IsScalarTower.algebraMap_apply R K E, haj, hc]
    choose a ha using hP_inv
    refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
    · apply hinjRS
      rw [ha, map_one]
      have h0 : P.eval 0 = 1 := by simp [P, Polynomial.eval_prod]
      rw [Polynomial.coeff_zero_eq_eval_zero, h0]
    · apply hinjRS
      rw [ha, htraceS_sum]
      have h1 : P.coeff 1 = P.derivative.eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1]
      have hderiv : P.derivative = ∑ i : Fin p, C ((σS ^ (i : ℕ)) (πE ^ r)) *
          ∏ k ∈ Finset.univ.erase i, (1 + C ((σS ^ (k : ℕ)) (πE ^ r)) * X) := by
        rw [show P = ∏ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X) from rfl,
          Polynomial.derivative_prod_finset]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
          Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, Polynomial.derivative_X,
          mul_one, one_mul, add_zero]
        rw [mul_comm]
      rw [hderiv, Polynomial.eval_finset_sum]
      simp [Polynomial.eval_prod]
    · apply hinjRS
      rw [ha, map_pow, hnormS_prod, ← Finset.prod_pow]
      have hdeg : ∀ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X).natDegree ≤ 1 := by
        intro i
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hcoeff_p : P.coeff p = ∏ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X).coeff 1 := by
        have h1 := Polynomial.coeff_prod_of_natDegree_le Finset.univ
          (fun i : Fin p => 1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X) 1 (fun i _ => hdeg i)
        simpa [P] using h1
      rw [hcoeff_p]
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by decide), zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, if_pos rfl, mul_one, map_pow]
    · intro x
      apply hinjRS
      rw [hnormS_prod, map_sum]
      have heval : P.eval (algebraMap R S x) = ∏ i : Fin p, (σS ^ (i : ℕ)) (1 + algebraMap R S x * πE ^ r) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_add, map_one, map_mul]
        apply Finset.prod_congr rfl
        intro i _
        have hσx : (σS ^ (i : ℕ)) (algebraMap R S x) = algebraMap R S x := by
          induction (i : ℕ) with
          | zero => rfl
          | succ n ih => rw [pow_succ', hσS_mul, ih, hσS_R]
        rw [hσx, mul_comm]
      rw [← heval, Polynomial.eval_eq_sum_range' (n := p + 1)]
      · apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, map_pow, ha]
      · refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        have hle : ∑ i : Fin p, (1 + C ((σS ^ (i : ℕ)) (πE ^ r)) * X).natDegree ≤ ∑ _i : Fin p, 1 := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        simpa using Nat.lt_succ_of_le hle
    · intro j hj1 hjp
      apply hinjRS
      rw [map_mul, map_natCast, ha, map_sum]
      have hnewt := newton_identities p (fun i : Fin p => (σS ^ (i : ℕ)) (πE ^ r)) j hj1 hjp
      rw [hnewt]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ha, htraceS_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_pow, ← pow_mul, mul_comm r]
  -- Local surjectivity on 1 + m_R^n for every n ≥ 1
  have hstep_norm : ∀ (n : ℕ), 1 ≤ n → ∀ u : R, u - 1 ∈ IsLocalRing.maximalIdeal R ^ n →
      ∃ y : S, y ∈ IsLocalRing.maximalIdeal S ^ n ∧
        normS (1 + y) - u ∈ IsLocalRing.maximalIdeal R ^ (n + 1) := by
    intro n hn u hu
    rw [Irreducible.maximalIdeal_eq hπK,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    have hu_eq : u = 1 + πK ^ n * c := eq_add_of_sub_eq' (by rw [hc, mul_comm])
    by_cases hlt : n < t
    · -- Case 1: 1 ≤ n < t, use y = x * πE^n
      obtain ⟨a, ha0, ha1, hap, hnorm_eq, hnewt⟩ := hnorm_poly n
      have ha_ge : ∀ j : ℕ, 1 ≤ j → j < p → ((n + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (a j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj1 hjp
          have hident := hnewt j hj1 hjp
          have hj_unit : IsUnit (j : R) := by
            have hne : IsLocalRing.residue R (j : R) ≠ 0 := by
              rw [map_natCast]
              intro h0
              have hdvd : p ∣ j := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p _).mp h0
              have := Nat.le_of_dvd (by omega) hdvd
              omega
            by_contra hnu
            exact hne (by rw [← RingHom.mem_ker, IsLocalRing.ker_residue]; exact (IsLocalRing.mem_maximalIdeal _).mpr hnu)
          have hvj0 : IsDiscreteValuationRing.addVal R (j : R) = 0 :=
            addVal_eq_zero_of_isUnit hj_unit
          have hsum_ge : ((n + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R ((j : R) * a j) := by
            rw [hident]
            refine addVal_sum_ge (Finset.range j) _ _ fun k hk => ?_
            rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul]
            refine le_trans ?_ le_add_self
            refine le_trans ?_ (htrace_ge ((k + 1) * n))
            norm_cast
            have h1' : (k + 1) * n ≥ n := Nat.le_mul_of_pos_left n (Nat.succ_pos k)
            have h2' : (p - 1) * (t + 1) ≥ (p - 1) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
            have hp2 : 2 ≤ p := hp.out.two_le
            have h3' : p * (n + 1) ≤ (k + 1) * n + (p - 1) * (t + 1) := by
              zify [hp.out.one_le] at h2' ⊢; nlinarith
            exact (Nat.le_div_iff_mul_le hp.out.pos).mpr (by rw [mul_comm]; exact h3')
          rw [IsDiscreteValuationRing.addVal_mul, hvj0, zero_add] at hsum_ge
          exact hsum_ge
      -- Pick x ∈ R with residue R (x^p) = residue R c
      obtain ⟨xbar, hxbar⟩ : ∃ xbar : IsLocalRing.ResidueField R, xbar ^ p = IsLocalRing.residue R c := by
        let q : (IsLocalRing.ResidueField R)[X] := X ^ p - C (IsLocalRing.residue R c)
        have hq_deg : q.degree ≠ 0 := by
          have h1 : q.natDegree = p := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · simp
            · simp [hp.out.pos]
          rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at h1; exact hp.out.ne_zero h1.symm)]
          simp [h1, hp.out.ne_zero]
        obtain ⟨xbar, hxbar⟩ := IsAlgClosed.exists_root q hq_deg
        exact ⟨xbar, by simpa [q, Polynomial.IsRoot, sub_eq_zero] using hxbar⟩
      obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective xbar
      refine ⟨algebraMap R S x * πE ^ n, ?_, ?_⟩
      · rw [Irreducible.maximalIdeal_eq hπE,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨algebraMap R S x, by ring⟩
      · rw [hnorm_eq x, hu_eq]
        rw [Finset.sum_range_succ, hap]
        have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
        rw [show ∑ j ∈ Finset.range p, a j * x ^ j =
            (∑ k ∈ Finset.range (p - 1), a (k + 1) * x ^ (k + 1)) + 1 by
          conv_lhs => rw [hp_eq]
          rw [Finset.sum_range_succ', ha0]; simp]
        have hcalc : (∑ k ∈ Finset.range (p - 1), a (k + 1) * x ^ (k + 1)) + 1 + πK ^ n * x ^ p -
            (1 + πK ^ n * c) =
            (∑ k ∈ Finset.range (p - 1), a (k + 1) * x ^ (k + 1)) + πK ^ n * (x ^ p - c) := by ring
        rw [hcalc]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun k hk => ?_) ?_
        · rw [Irreducible.maximalIdeal_eq hπK,
            Ideal.span_singleton_pow, Ideal.mem_span_singleton,
            ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow,
            IsDiscreteValuationRing.addVal_mul]
          exact le_trans (ha_ge (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)) le_self_add
        · rw [pow_succ]
          refine Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (IsLocalRing.mem_maximalIdeal _ |>.mpr hπK.not_isUnit) n) ?_
          rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, map_pow, hx, hxbar, sub_self]
    · by_cases heq : n = t
      · -- Case 2: n = t, use y = x * πE^t
        have htr_n : IsDiscreteValuationRing.addVal R (traceS (πE ^ n)) = n := heq ▸ htrace_t
        obtain ⟨a, ha0, ha1, hap, hnorm_eq, hnewt⟩ := hnorm_poly n
        have ha1_val : IsDiscreteValuationRing.addVal R (a 1) = n := ha1 ▸ htr_n
        have ha_ge : ∀ j : ℕ, 2 ≤ j → j < p → ((n + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (a j) := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ih =>
            intro hj2 hjp
            have hident := hnewt j (by omega) hjp
            have hj_unit : IsUnit (j : R) := by
              have hne : IsLocalRing.residue R (j : R) ≠ 0 := by
                rw [map_natCast]
                intro h0
                have hdvd : p ∣ j := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p _).mp h0
                have := Nat.le_of_dvd (by omega) hdvd
                omega
              by_contra hnu
              exact hne (by rw [← RingHom.mem_ker, IsLocalRing.ker_residue]; exact (IsLocalRing.mem_maximalIdeal _).mpr hnu)
            have hvj0 : IsDiscreteValuationRing.addVal R (j : R) = 0 :=
              addVal_eq_zero_of_isUnit hj_unit
            have hsum_ge : ((n + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R ((j : R) * a j) := by
              rw [hident]
              refine addVal_sum_ge (Finset.range j) _ _ fun k hk => ?_
              rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul]
              by_cases hk0 : k = 0
              · subst hk0
                simp only [pow_zero, one_mul, Nat.sub_zero, zero_add]
                rw [IsDiscreteValuationRing.addVal_one, zero_add, htr_n]
                have hjm1 : ((n : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (a (j - 1)) := by
                  by_cases hj2' : j = 2
                  · rw [hj2', ha1_val]
                  · exact le_trans (by norm_cast; omega) (ih (j - 1) (by omega) (by omega) (by omega))
                calc ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) + (n : ℕ∞) := by norm_cast; omega
                  _ ≤ IsDiscreteValuationRing.addVal R (a (j - 1)) + n := add_le_add hjm1 le_rfl
              · refine le_trans ?_ le_add_self
                refine le_trans ?_ (htrace_ge ((k + 1) * n))
                norm_cast
                have hk2 : 2 ≤ k + 1 := by omega
                have h3' : p * (n + 1) ≤ (k + 1) * n + (p - 1) * (t + 1) := by
                  rw [← heq]; zify [hp.out.one_le]; nlinarith
                exact (Nat.le_div_iff_mul_le hp.out.pos).mpr (by rw [mul_comm]; exact h3')
            rw [IsDiscreteValuationRing.addVal_mul, hvj0, zero_add] at hsum_ge
            exact hsum_ge
        -- Write a 1 = πK^n * c0 with c0 a unit in R
        have ha1_dvd : πK ^ n ∣ a 1 :=
          IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [hπK.addVal_pow, ha1_val])
        obtain ⟨c0, hc0⟩ := ha1_dvd
        -- Solve c0 * xbar + xbar^p = cbar in ResidueField R
        obtain ⟨xbar, hxbar⟩ : ∃ xbar : IsLocalRing.ResidueField R,
            IsLocalRing.residue R c0 * xbar + xbar ^ p = IsLocalRing.residue R c := by
          let q : (IsLocalRing.ResidueField R)[X] :=
            X ^ p + C (IsLocalRing.residue R c0) * X - C (IsLocalRing.residue R c)
          have hq_deg : q.degree ≠ 0 := by
            have h1 : q.natDegree = p := by
              have hlt1 : (C (IsLocalRing.residue R c0) * X - C (IsLocalRing.residue R c)).natDegree < p := by
                refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ (by simp [hp.out.pos]))
                exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp [hp.out.one_lt])
              have hrew : q = X ^ p + (C (IsLocalRing.residue R c0) * X - C (IsLocalRing.residue R c)) := by
                simp only [q]; ring
              rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt1)]
              simp
            rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at h1; exact hp.out.ne_zero h1.symm)]
            simp [h1, hp.out.ne_zero]
          obtain ⟨xbar, hxbar⟩ := IsAlgClosed.exists_root q hq_deg
          refine ⟨xbar, ?_⟩
          have h0 : xbar ^ p + IsLocalRing.residue R c0 * xbar - IsLocalRing.residue R c = 0 := by
            simpa [q, Polynomial.IsRoot] using hxbar
          linear_combination h0
        obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective xbar
        refine ⟨algebraMap R S x * πE ^ n, ?_, ?_⟩
        · rw [Irreducible.maximalIdeal_eq hπE,
            Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨algebraMap R S x, by ring⟩
        · rw [hnorm_eq x, hu_eq]
          rw [Finset.sum_range_succ, hap]
          have hp2 : p = (p - 2) + 2 := (Nat.sub_add_cancel hp.out.two_le).symm
          have hsplit : ∑ j ∈ Finset.range p, a j * x ^ j =
              1 + a 1 * x + ∑ k ∈ Finset.range (p - 2), a (k + 2) * x ^ (k + 2) := by
            conv_lhs => rw [hp2]
            rw [Finset.sum_range_succ', Finset.sum_range_succ', ha0]
            simp only [pow_zero, mul_one, pow_one, zero_add]
            ring
          rw [hsplit, hc0]
          have hcalc : 1 + πK ^ n * c0 * x + (∑ k ∈ Finset.range (p - 2), a (k + 2) * x ^ (k + 2)) +
              πK ^ n * x ^ p - (1 + πK ^ n * c) =
              (∑ k ∈ Finset.range (p - 2), a (k + 2) * x ^ (k + 2)) +
              πK ^ n * (c0 * x + x ^ p - c) := by ring
          rw [hcalc]
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun k hk => ?_) ?_
          · rw [Irreducible.maximalIdeal_eq hπK,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton,
              ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow,
              IsDiscreteValuationRing.addVal_mul]
            exact le_trans (ha_ge (k + 2) (by omega) (by have := Finset.mem_range.mp hk; omega)) le_self_add
          · rw [pow_succ]
            refine Ideal.mul_mem_mul
              (Ideal.pow_mem_pow (IsLocalRing.mem_maximalIdeal _ |>.mpr hπK.not_isUnit) n) ?_
            rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, map_add, map_mul, map_pow,
              hx, hxbar, sub_self]
      · -- Case 3: n > t, use y = x * πK^(n - t) * πE^t
        have hgt : t < n := by omega
        set m := n - t
        have hm_pos : 1 ≤ m := by omega
        obtain ⟨a, ha0, ha1, hap, hnorm_eq, hnewt⟩ := hnorm_poly t
        have ha1_val : IsDiscreteValuationRing.addVal R (a 1) = t := ha1 ▸ htrace_t
        have ha1_dvd : πK ^ t ∣ a 1 :=
          IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [hπK.addVal_pow, ha1_val])
        obtain ⟨c0, hc0⟩ := ha1_dvd
        have hc0_unit : IsUnit c0 := by
          have hv : IsDiscreteValuationRing.addVal R c0 = 0 := by
            have h1 := congrArg (IsDiscreteValuationRing.addVal R) hc0
            rw [ha1_val, IsDiscreteValuationRing.addVal_mul, hπK.addVal_pow] at h1
            have hne_top : IsDiscreteValuationRing.addVal R c0 ≠ ⊤ := by
              intro h; rw [h, add_top] at h1; exact ENat.top_ne_natCast t h1.symm
            rw [← ENat.coe_toNat hne_top] at h1 ⊢
            norm_cast at h1 ⊢; omega
          exact isUnit_of_dvd_one (IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by simp [hv]))
        have ha_ge : ∀ j : ℕ, 2 ≤ j → j < p → ((t + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (a j) := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ih =>
            intro hj2 hjp
            have hident := hnewt j (by omega) hjp
            have hj_unit : IsUnit (j : R) := by
              have hne : IsLocalRing.residue R (j : R) ≠ 0 := by
                rw [map_natCast]
                intro h0
                have hdvd : p ∣ j := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p _).mp h0
                have := Nat.le_of_dvd (by omega) hdvd
                omega
              by_contra hnu
              exact hne (by rw [← RingHom.mem_ker, IsLocalRing.ker_residue]; exact (IsLocalRing.mem_maximalIdeal _).mpr hnu)
            have hvj0 : IsDiscreteValuationRing.addVal R (j : R) = 0 :=
              addVal_eq_zero_of_isUnit hj_unit
            have hsum_ge : ((t + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R ((j : R) * a j) := by
              rw [hident]
              refine addVal_sum_ge (Finset.range j) _ _ fun k hk => ?_
              rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul]
              by_cases hk0 : k = 0
              · subst hk0
                simp only [pow_zero, one_mul, Nat.sub_zero, zero_add]
                rw [IsDiscreteValuationRing.addVal_one, zero_add, htrace_t]
                have hjm1 : ((t : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (a (j - 1)) := by
                  by_cases hj2' : j = 2
                  · rw [hj2', ha1_val]
                  · exact le_trans (by norm_cast; omega) (ih (j - 1) (by omega) (by omega) (by omega))
                calc ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) + (t : ℕ∞) := by norm_cast; omega
                  _ ≤ IsDiscreteValuationRing.addVal R (a (j - 1)) + t := add_le_add hjm1 le_rfl
              · refine le_trans ?_ le_add_self
                refine le_trans ?_ (htrace_ge ((k + 1) * t))
                norm_cast
                have hk2 : 2 ≤ k + 1 := by omega
                have h3' : p * (t + 1) ≤ (k + 1) * t + (p - 1) * (t + 1) := by
                  zify [hp.out.one_le]; nlinarith
                exact (Nat.le_div_iff_mul_le hp.out.pos).mpr (by rw [mul_comm]; exact h3')
            rw [IsDiscreteValuationRing.addVal_mul, hvj0, zero_add] at hsum_ge
            exact hsum_ge
        let x : R := ((hc0_unit.unit⁻¹ : Rˣ) : R) * c
        refine ⟨algebraMap R S (x * πK ^ m) * πE ^ t, ?_, ?_⟩
        · rw [Irreducible.maximalIdeal_eq hπE,
            Ideal.span_singleton_pow, Ideal.mem_span_singleton,
            ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow,
            IsDiscreteValuationRing.addVal_mul, hval_RS, hπE.addVal_pow,
            IsDiscreteValuationRing.addVal_mul, hπK.addVal_pow, mul_add]
          calc (n : ℕ∞) ≤ p * (m : ℕ∞) + t := by
                norm_cast
                have := hp.out.two_le
                have htm : t + m = n := by omega
                nlinarith
            _ ≤ p * IsDiscreteValuationRing.addVal R x + p * (m : ℕ∞) + t := by
                rw [add_assoc]; exact le_add_self
        · rw [hnorm_eq (x * πK ^ m), hu_eq, Finset.sum_range_succ, hap]
          have hp2 : p = (p - 2) + 2 := (Nat.sub_add_cancel hp.out.two_le).symm
          have hsplit : ∑ j ∈ Finset.range p, a j * (x * πK ^ m) ^ j =
              1 + a 1 * (x * πK ^ m) + ∑ k ∈ Finset.range (p - 2), a (k + 2) * (x * πK ^ m) ^ (k + 2) := by
            conv_lhs => rw [hp2]
            rw [Finset.sum_range_succ', Finset.sum_range_succ', ha0]
            simp only [pow_zero, mul_one, pow_one, zero_add]
            ring
          rw [hsplit, hc0]
          have hlin : πK ^ t * c0 * (x * πK ^ m) = πK ^ n * c := by
            have htm : t + m = n := by omega
            have hc0x : c0 * x = c := by
              simp only [x, ← mul_assoc]
              rw [hc0_unit.mul_val_inv, one_mul]
            calc πK ^ t * c0 * (x * πK ^ m) = (πK ^ t * πK ^ m) * (c0 * x) := by ring
              _ = πK ^ (t + m) * c := by rw [← pow_add, hc0x]
              _ = πK ^ n * c := by rw [htm]
          rw [hlin]
          have hcalc : 1 + πK ^ n * c + (∑ k ∈ Finset.range (p - 2), a (k + 2) * (x * πK ^ m) ^ (k + 2)) +
              πK ^ t * (x * πK ^ m) ^ p - (1 + πK ^ n * c) =
              (∑ k ∈ Finset.range (p - 2), a (k + 2) * (x * πK ^ m) ^ (k + 2)) +
              πK ^ t * (x * πK ^ m) ^ p := by ring
          rw [hcalc]
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun k hk => ?_) ?_
          · rw [Irreducible.maximalIdeal_eq hπK,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton,
              ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow,
              IsDiscreteValuationRing.addVal_mul, mul_pow, IsDiscreteValuationRing.addVal_mul,
              ← pow_mul, hπK.addVal_pow]
            have ha_k := ha_ge (k + 2) (by omega) (by have := Finset.mem_range.mp hk; omega)
            calc ((n + 1 : ℕ) : ℕ∞) ≤ (t + 1 : ℕ∞) + ((m * (k + 2) : ℕ) : ℕ∞) := by
                  norm_cast
                  have htm : t + m = n := by omega
                  nlinarith
              _ ≤ IsDiscreteValuationRing.addVal R (a (k + 2)) +
                  (IsDiscreteValuationRing.addVal R (x ^ (k + 2)) + (m * (k + 2) : ℕ∞)) :=
                  add_le_add ha_k le_add_self
          · rw [Irreducible.maximalIdeal_eq hπK,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton,
              ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow,
              IsDiscreteValuationRing.addVal_mul, hπK.addVal_pow, mul_pow,
              IsDiscreteValuationRing.addVal_mul, ← pow_mul, hπK.addVal_pow]
            calc ((n + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) + ((m * p : ℕ) : ℕ∞) := by
                  norm_cast
                  have := hp.out.two_le
                  have htm : t + m = n := by omega
                  nlinarith
              _ ≤ (t : ℕ∞) + (IsDiscreteValuationRing.addVal R (x ^ p) + (m * p : ℕ∞)) :=
                  add_le_add le_rfl le_add_self
  -- Lift 1 + m_R to norms via adic completeness of S
  have hnorm_one_plus : ∀ u : R, u - 1 ∈ IsLocalRing.maximalIdeal R → ∃ x : S, normS x = u := by
    intro u hu1
    have hu_unit : IsUnit u := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro huM
      have h1M : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have := Submodule.sub_mem _ huM hu1
        rwa [sub_sub_cancel] at this
      exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top (Ideal.eq_top_of_isUnit_mem _ h1M isUnit_one)
    -- Construct sequence x_n ∈ S with x_{n+1} - x_n ∈ m_S^n and normS x_n - u ∈ m_R^n
    let hrec : ∀ (n : ℕ) (prev : { x : S // IsUnit (normS x) ∧
        normS x - u ∈ IsLocalRing.maximalIdeal R ^ (n + 1) }),
        { x' : S // (IsUnit (normS x') ∧ normS x' - u ∈ IsLocalRing.maximalIdeal R ^ (n + 2)) ∧
          x' - prev.1 ∈ IsLocalRing.maximalIdeal S ^ (n + 1) } := by
      intro n ⟨x, hx_u, hx_mod⟩
      let r : R := ((hx_u.unit⁻¹ : Rˣ) : R) * u
      have hr_mod : r - 1 ∈ IsLocalRing.maximalIdeal R ^ (n + 1) := by
        have hinv : ((hx_u.unit⁻¹ : Rˣ) : R) * normS x = 1 := by
          have h : ((hx_u.unit⁻¹ : Rˣ) : R) * (hx_u.unit : R) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rwa [hx_u.unit_spec] at h
        have hcalc : r - 1 = ((hx_u.unit⁻¹ : Rˣ) : R) * (u - normS x) := by
          simp only [r, mul_sub, hinv]
        rw [hcalc]
        exact Ideal.mul_mem_left _ _ (by simpa using (IsLocalRing.maximalIdeal R ^ (n + 1)).neg_mem hx_mod)
      let hy_ex := hstep_norm (n + 1) (Nat.succ_pos n) r hr_mod
      let y : S := Classical.choose hy_ex
      have hy_mem : y ∈ IsLocalRing.maximalIdeal S ^ (n + 1) := (Classical.choose_spec hy_ex).1
      have hy_norm : normS (1 + y) - r ∈ IsLocalRing.maximalIdeal R ^ (n + 2) := (Classical.choose_spec hy_ex).2
      refine ⟨x * (1 + y), ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [hnormS_mul]
        refine hx_u.mul ?_
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hM
        have h1M : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have hrm : r - 1 ∈ IsLocalRing.maximalIdeal R :=
            Ideal.pow_le_self (Nat.succ_ne_zero n) hr_mod
          have hnm : normS (1 + y) - r ∈ IsLocalRing.maximalIdeal R :=
            Ideal.pow_le_self (Nat.succ_ne_zero (n + 1)) hy_norm
          have htot : normS (1 + y) - 1 ∈ IsLocalRing.maximalIdeal R := by
            have := Submodule.add_mem _ hnm hrm
            rwa [sub_add_sub_cancel] at this
          have := Submodule.sub_mem _ hM htot
          rwa [sub_sub_cancel] at this
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1M isUnit_one)
      · rw [hnormS_mul]
        have hmul : normS x * ((hx_u.unit⁻¹ : Rˣ) : R) = 1 := by
          have h : (hx_u.unit : R) * ((hx_u.unit⁻¹ : Rˣ) : R) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rwa [hx_u.unit_spec] at h
        have hcalc : normS x * normS (1 + y) - u = normS x * (normS (1 + y) - r) := by
          simp only [r, mul_sub, ← mul_assoc, hmul, one_mul]
        rw [hcalc]
        exact Ideal.mul_mem_left _ _ hy_norm
      · have hcalc : x * (1 + y) - x = x * y := by ring
        rw [hcalc]
        exact Ideal.mul_mem_left _ _ hy_mem
    let seq : (n : ℕ) → { x : S // IsUnit (normS x) ∧ normS x - u ∈ IsLocalRing.maximalIdeal R ^ (n + 1) } :=
      fun n => Nat.recOn n
        ⟨1, by rw [hnormS_one]; exact isUnit_one, by
          rw [hnormS_one, pow_one]
          simpa using (IsLocalRing.maximalIdeal R).neg_mem hu1⟩
        fun k prev => ⟨(hrec k prev).1, (hrec k prev).2.1⟩
    let f : ℕ → S := fun n => (seq n).1
    have hf_step : ∀ k : ℕ, f (k + 1) - f k ∈ IsLocalRing.maximalIdeal S ^ (k + 1) :=
      fun k => (hrec k (seq k)).2.2
    have hf_cauchy : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (IsLocalRing.maximalIdeal S ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      induction hmn with
      | refl => simp
      | @step k hmk ih =>
        have h1 : f m - f (k + 1) = (f m - f k) - (f (k + 1) - f k) := by ring
        rw [h1]
        exact Submodule.sub_mem _ ih (Ideal.pow_le_pow_right (Nat.le_succ_of_le hmk) (hf_step k))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal S) f hf_cauchy
    refine ⟨L, ?_⟩
    have hzero : normS L - u = 0 := by
      apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal R)
      intro n
      rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
      have h1 : normS L - u = (normS L - normS (f (p * n))) + (normS (f (p * n)) - u) := by ring
      rw [h1]
      refine Submodule.add_mem _ ?_ (Ideal.pow_le_pow_right (by have := hp.out.one_le; nlinarith) (seq (p * n)).2.2)
      -- Show normS L - normS (f (p * n)) ∈ m_R^n because L - f (p * n) ∈ m_S^(p * n)
      have hLf : f (p * n) - L ∈ IsLocalRing.maximalIdeal S ^ (p * n) := by
        simpa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hL (p * n)
      have hprod_diff : algebraMap R S (normS L - normS (f (p * n))) ∈
          IsLocalRing.maximalIdeal S ^ (p * n) := by
        rw [map_sub, hnormS_prod, hnormS_prod]
        have hfactor : ∀ (k : ℕ), (∏ i ∈ Finset.range k, (σS ^ i) L) -
            (∏ i ∈ Finset.range k, (σS ^ i) (f (p * n))) ∈ IsLocalRing.maximalIdeal S ^ (p * n) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hcalc : (∏ i ∈ Finset.range k, (σS ^ i) L) * (σS ^ k) L -
                (∏ i ∈ Finset.range k, (σS ^ i) (f (p * n))) * (σS ^ k) (f (p * n)) =
                ((∏ i ∈ Finset.range k, (σS ^ i) L) - (∏ i ∈ Finset.range k, (σS ^ i) (f (p * n)))) *
                  (σS ^ k) L +
                (∏ i ∈ Finset.range k, (σS ^ i) (f (p * n))) * ((σS ^ k) L - (σS ^ k) (f (p * n))) := by ring
            rw [hcalc]
            refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ihk) (Ideal.mul_mem_left _ _ ?_)
            rw [← map_sub, Irreducible.maximalIdeal_eq hπE,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton,
              ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow, haddVal_σS,
              ← neg_sub, (IsDiscreteValuationRing.addVal S).map_neg]
            rw [Irreducible.maximalIdeal_eq hπE,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton,
              ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow] at hLf
            exact hLf
        rw [Fin.prod_univ_eq_prod_range (fun i => (σS ^ i) L),
          Fin.prod_univ_eq_prod_range (fun i => (σS ^ i) (f (p * n)))]
        exact hfactor p
      rw [Irreducible.maximalIdeal_eq hπE,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπE.addVal_pow, hval_RS] at hprod_diff
      rw [Irreducible.maximalIdeal_eq hπK,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπK.addVal_pow]
      by_cases h0 : normS L - normS (f (p * n)) = 0
      · simp [h0]
      have hne_top : IsDiscreteValuationRing.addVal R (normS L - normS (f (p * n))) ≠ ⊤ :=
        (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr h0
      rw [← ENat.coe_toNat hne_top] at hprod_diff ⊢
      norm_cast at hprod_diff ⊢
      exact Nat.le_of_mul_le_mul_left hprod_diff hp.out.pos
    exact sub_eq_zero.mp hzero
  -- Surjectivity on all of Rˣ
  have hnorm_unit : ∀ u : Rˣ, ∃ x : Sˣ, normS (x : S) = (u : R) := by
    intro u
    obtain ⟨abar, habar⟩ : ∃ abar : IsLocalRing.ResidueField R, abar ^ p = IsLocalRing.residue R (u : R) := by
      let q : (IsLocalRing.ResidueField R)[X] := X ^ p - C (IsLocalRing.residue R (u : R))
      have hq_deg : q.degree ≠ 0 := by
        have h1 : q.natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp [hp.out.pos]
        rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at h1; exact hp.out.ne_zero h1.symm)]
        simp [h1, hp.out.ne_zero]
      obtain ⟨abar, habar⟩ := IsAlgClosed.exists_root q hq_deg
      exact ⟨abar, by simpa [q, Polynomial.IsRoot, sub_eq_zero] using habar⟩
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective abar
    have ha_unit : IsUnit a := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hM
      have h0 : abar = 0 := by rw [← ha, ← RingHom.mem_ker, IsLocalRing.ker_residue]; exact hM
      rw [h0, zero_pow hp.out.ne_zero] at habar
      have huM : (u : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.ker_residue, RingHom.mem_ker, ← habar]
      exact (IsLocalRing.mem_maximalIdeal _ |>.mp huM) u.isUnit
    have hnorm_a : normS (algebraMap R S a) = a ^ p := by
      apply hinjRS
      rw [hnormS_prod, map_pow]
      have hσa : ∀ i : Fin p, (σS ^ (i : ℕ)) (algebraMap R S a) = algebraMap R S a := by
        intro i
        induction (i : ℕ) with
        | zero => rfl
        | succ n ih => rw [pow_succ', hσS_mul, ih, hσS_R]
      simp [hσa]
    let u' : R := ((ha_unit.unit⁻¹ : Rˣ) : R) ^ p * (u : R)
    have hu'_mod : u' - 1 ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, map_one]
      have h1 : IsLocalRing.residue R (a ^ p) * IsLocalRing.residue R u' = IsLocalRing.residue R (u : R) := by
        rw [← map_mul]
        congr 1
        simp only [u', ← mul_assoc, ← mul_pow, ha_unit.mul_val_inv, one_pow, one_mul]
      rw [map_pow, ha, habar] at h1
      have hne0 : IsLocalRing.residue R (u : R) ≠ 0 := fun h0 =>
        ((IsLocalRing.mem_maximalIdeal (u : R)).mp (by rw [← IsLocalRing.ker_residue]; exact h0)) u.isUnit
      have hu'1 : IsLocalRing.residue R u' = 1 := mul_left_cancel₀ hne0 (by rwa [mul_one])
      rw [hu'1, sub_self]
    obtain ⟨y, hy⟩ := hnorm_one_plus u' hu'_mod
    have hxy_norm : normS (algebraMap R S a * y) = (u : R) := by
      rw [hnormS_mul, hnorm_a, hy]
      simp only [u', ← mul_assoc, ← mul_pow, ha_unit.mul_val_inv, one_pow, one_mul]
    have hxy_unit : IsUnit (algebraMap R S a * y) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hM
      have h1 : IsDiscreteValuationRing.addVal S (algebraMap R S (u : R)) ≥ 1 := by
        rw [← hxy_norm, hnormS_prod, addVal_prod]
        have hge1 : ∀ i : Fin p, 1 ≤ IsDiscreteValuationRing.addVal S ((σS ^ (i : ℕ)) (algebraMap R S a * y)) := by
          intro i
          rw [haddVal_σS]
          have hne0 : IsDiscreteValuationRing.addVal S (algebraMap R S a * y) ≠ 0 := fun h0 =>
            ((IsLocalRing.mem_maximalIdeal _).mp hM) (isUnit_of_dvd_one
              (IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by simp [h0])))
          by_cases htop : IsDiscreteValuationRing.addVal S (algebraMap R S a * y) = ⊤
          · rw [htop]; exact le_top
          rw [← ENat.natCast_toNat htop] at hne0 ⊢
          norm_cast at hne0 ⊢; omega
        have hsum1 : (1 : ℕ∞) ≤ ∑ _i : Fin p, (1 : ℕ∞) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_one]
          exact_mod_cast hp.out.one_le
        exact le_trans hsum1 (Finset.sum_le_sum fun i _ => hge1 i)
      have hu0 : IsDiscreteValuationRing.addVal S (algebraMap R S (u : R)) = 0 :=
        addVal_eq_zero_of_isUnit (u.isUnit.map (algebraMap R S))
      rw [hu0] at h1
      exact not_lt_of_ge h1 (by norm_cast)
    exact ⟨hxy_unit.unit, hxy_norm⟩
  -- Finally, surjectivity on all of Kˣ
  intro w
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (w : K)
  have hr0 : r ≠ 0 := by
    intro h0
    have hw0 : (w : K) = 0 := by rw [← hrs, h0]; exact IsLocalization.mk'_zero _
    exact w.ne_zero hw0
  have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨mr, hur_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr0 hπK
  obtain ⟨ur, hur⟩ := hur_assoc.symm
  obtain ⟨ms, hus_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hs0 hπK
  obtain ⟨us, hus⟩ := hus_assoc.symm
  obtain ⟨xr, hxr⟩ := hnorm_unit ur
  obtain ⟨xs, hxs⟩ := hnorm_unit us
  have hπE_ne : (πE : E) ≠ 0 := fun h => hπE.ne_zero (Subtype.ext h)
  have hxr_ne : ((xr : S) : E) ≠ 0 := fun h => xr.ne_zero (Subtype.ext h)
  have hxs_ne : ((xs : S) : E) ≠ 0 := fun h => xs.ne_zero (Subtype.ext h)
  let vE : E := ((πE : E) ^ mr * ((xr : S) : E)) / ((πE : E) ^ ms * ((xs : S) : E))
  have hvE_ne : vE ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero mr hπE_ne) hxr_ne)
    (mul_ne_zero (pow_ne_zero ms hπE_ne) hxs_ne)
  refine ⟨Units.mk0 vE hvE_ne, ?_⟩
  have hden_ne : (πE : E) ^ ms * ((xs : S) : E) ≠ 0 :=
    mul_ne_zero (pow_ne_zero ms hπE_ne) hxs_ne
  have hnorm_den : Algebra.norm K ((πE : E) ^ ms * ((xs : S) : E)) = algebraMap R K s.1 := by
    rw [map_mul, map_pow, ← hnormS_K, ← hnormS_K, hxs, ← map_pow, ← map_mul, hus]
  have hnorm_num : Algebra.norm K ((πE : E) ^ mr * ((xr : S) : E)) = algebraMap R K r := by
    rw [map_mul, map_pow, ← hnormS_K, ← hnormS_K, hxr, ← map_pow, ← map_mul, hur]
  have hsK_ne : algebraMap R K s.1 ≠ 0 := fun h => hs0 (IsFractionRing.injective R K (by simpa using h))
  have hmul_eq : Algebra.norm K vE * Algebra.norm K ((πE : E) ^ ms * ((xs : S) : E)) =
      Algebra.norm K ((πE : E) ^ mr * ((xr : S) : E)) := by
    rw [← map_mul, div_mul_cancel₀ _ hden_ne]
  rw [Units.val_mk0]
  rw [hnorm_den, hnorm_num] at hmul_eq
  rw [← eq_div_iff hsK_ne] at hmul_eq
  rw [hmul_eq, div_eq_iff hsK_ne, ← hrs, mul_comm]
  exact (IsLocalization.mk'_spec' K r s).symm

/-!
### Section 4: Tower induction for norm surjectivity
-/

lemma norm_surjective_tower_same_univ.{u} (p : ℕ) [hp : Fact p.Prime] :
    ∀ (m : ℕ) (L : Type u) [Field L] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    (chain : Fin (m + 1) → IntermediateField K L),
    chain 0 = ⊥ →
    (∀ i : Fin m, chain i.castSucc ≤ chain i.succ) →
    (∀ i : Fin (m + 1), FiniteDimensional K (chain i) ∧ IsGalois K (chain i) ∧
      Module.finrank K (chain i) = p ^ (i : ℕ)) →
    ∀ w : Kˣ, ∃ v : (chain (Fin.last m))ˣ, Algebra.norm K (v : chain (Fin.last m)) = (w : K) := by
  intro m
  induction m with
  | zero =>
    intro L _ R _ _ _ _ _ _ K _ _ _ _ chain h0 _ hstep w
    haveI : FiniteDimensional K (chain 0) := (hstep 0).1
    refine ⟨Units.mk0 (algebraMap K (chain 0) (w : K)) (by simp [w.ne_zero]), ?_⟩
    have hfin1 : Module.finrank K (chain 0) = 1 := by
      simpa using (hstep 0).2.2
    change Algebra.norm K (algebraMap K (chain 0) (w : K)) = (w : K)
    rw [Algebra.norm_algebraMap, hfin1, pow_one]
  | succ m ih =>
    intro L _ R _ _ _ _ _ _ K _ _ _ _ chain h0 hle hstep w
    let E1 := chain 1
    haveI : FiniteDimensional K E1 := (hstep 1).1
    haveI : IsGalois K E1 := (hstep 1).2.1
    have hdeg_E1 : Module.finrank K E1 = p := by
      simpa using (hstep 1).2.2
    obtain ⟨v1, hv1⟩ := norm_surjective_prime_galois p R K E1 hdeg_E1 w
    letI : Algebra R E1 := RingHom.toAlgebra ((algebraMap K E1).comp (algebraMap R K))
    haveI : IsScalarTower R K E1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let S1 := integralClosure R E1
    haveI : IsFractionRing S1 E1 := IsIntegralClosure.isFractionRing_of_finite_extension R K E1 S1
    haveI : Module.Finite R S1 := IsIntegralClosure.finite R K E1 S1
    have ⟨hS1_local, hS1_dvr, hS1_compR⟩ := isLocalRing_integralClosure (R := R) (K := K) (E := E1)
    haveI : IsLocalRing S1 := hS1_local
    haveI : IsDiscreteValuationRing S1 := hS1_dvr
    haveI : IsLocalHom (algebraMap R S1) := by
      constructor
      intro a ha
      haveI : Algebra.IsIntegral R S1 := ⟨fun x => integralClosure.isIntegral x⟩
      by_contra hna
      have hmem : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
      have hle' : Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S1 := by
        rw [Ideal.map_le_iff_le_comap]
        exact le_of_eq (IsLocalRing.eq_maximalIdeal
          (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (IsLocalRing.maximalIdeal S1))).symm
      exact ((IsLocalRing.mem_maximalIdeal (algebraMap R S1 a)).mp (hle' (Ideal.mem_map_of_mem _ hmem))) ha
    have ⟨⟨eRes1⟩, _⟩ := residueField_equiv_of_finite (R := R) (S := S1)
    haveI : CharP (IsLocalRing.ResidueField S1) p :=
      ⟨fun m => by rw [← map_natCast eRes1, map_eq_zero_iff eRes1 eRes1.injective, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p]⟩
    haveI : IsAlgClosed (IsLocalRing.ResidueField S1) := isAlgClosed_of_ringEquiv eRes1
    haveI : IsAdicComplete (IsLocalRing.maximalIdeal S1) S1 := by
      haveI hcompJ : IsAdicComplete (Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R)) S1 :=
        (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal R) S1).mpr hS1_compR
      obtain ⟨ϖR, hϖR⟩ := IsDiscreteValuationRing.exists_irreducible R
      obtain ⟨π1, hπ1⟩ := IsDiscreteValuationRing.exists_irreducible S1
      have hϖR_ne : algebraMap R S1 ϖR ≠ 0 := by
        intro h0
        have h1 := congrArg (algebraMap S1 E1) h0
        simp only [← IsScalarTower.algebraMap_apply R S1 E1, IsScalarTower.algebraMap_apply R K E1,
          map_zero] at h1
        exact hϖR.ne_zero (IsFractionRing.injective R K ((algebraMap K E1).injective (by simpa using h1)))
      obtain ⟨e, hu_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖR_ne hπ1
      obtain ⟨u, hu⟩ := hu_assoc.symm
      have he_pos : 0 < e := by
        by_contra he0
        have he' : e = 0 := Nat.eq_zero_of_not_pos he0
        rw [he', pow_zero, one_mul] at hu
        exact hϖR.not_isUnit (isUnit_of_map_unit (algebraMap R S1) ϖR (hu ▸ u.isUnit))
      have hJeq : Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R) =
          IsLocalRing.maximalIdeal S1 ^ e := by
        rw [Irreducible.maximalIdeal_eq hϖR, Ideal.map_span,
          Set.image_singleton, Irreducible.maximalIdeal_eq hπ1,
          Ideal.span_singleton_pow, ← hu]
        exact Ideal.span_singleton_mul_right_unit u.isUnit _
      exact isAdicComplete_of_pow_le (IsLocalRing.maximalIdeal S1)
        (Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R)) e he_pos
        (le_of_eq hJeq.symm) (hJeq ▸ Ideal.pow_le_self (Nat.ne_of_gt he_pos))
    have hE1_le : ∀ j : Fin (m + 1), E1 ≤ chain j.succ := by
      intro j
      induction j using Fin.induction with
      | zero => exact le_rfl
      | succ k ihk => exact le_trans ihk (hle k.succ)
    let chain' : Fin (m + 1) → IntermediateField E1 L := fun j =>
      { (chain j.succ).toSubfield with
        algebraMap_mem' := fun x => hE1_le j x.2 }
    have hchain'0 : chain' 0 = ⊥ := by
      ext x
      rw [IntermediateField.mem_bot]
      change x ∈ E1 ↔ ∃ y : E1, (y : L) = x
      constructor
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩; exact y.2
    have hchain'_le : ∀ i : Fin m, chain' i.castSucc ≤ chain' i.succ :=
      fun i => hle i.succ
    have hchain'_step : ∀ j : Fin (m + 1),
        FiniteDimensional E1 (chain' j) ∧ IsGalois E1 (chain' j) ∧
        Module.finrank E1 (chain' j) = p ^ (j : ℕ) := by
      intro j
      haveI : FiniteDimensional K (chain' j) := (hstep j.succ).1
      haveI : IsGalois K (chain' j) := (hstep j.succ).2.1
      haveI : FiniteDimensional E1 (chain' j) := FiniteDimensional.right K E1 (chain' j)
      haveI : IsGalois E1 (chain' j) := IsGalois.tower_top_of_isGalois K E1 (chain' j)
      have hmul := Module.finrank_mul_finrank K E1 (chain' j)
      have hdegj : Module.finrank K (chain' j) = p ^ ((j : ℕ) + 1) := (hstep j.succ).2.2
      rw [hdeg_E1, hdegj, pow_succ'] at hmul
      exact ⟨inferInstance, inferInstance, Nat.eq_of_mul_eq_mul_left hp.out.pos hmul⟩
    obtain ⟨v2, hv2⟩ := ih L S1 E1 chain' hchain'0 hchain'_le hchain'_step v1
    refine ⟨v2, ?_⟩
    have htrans := Algebra.norm_norm (R := K) (S := E1) (a := (v2 : chain' (Fin.last m)))
    rw [hv2, hv1] at htrans
    exact htrans.symm

lemma norm_surjective_tower (p : ℕ) [hp : Fact p.Prime]
    (m : ℕ) (L : Type*) [Field L] (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    (chain : Fin (m + 2) → IntermediateField K L)
    (h0 : chain 0 = ⊥)
    (hle : ∀ i : Fin (m + 1), chain i.castSucc ≤ chain i.succ)
    (hstep : ∀ i : Fin (m + 2), FiniteDimensional K (chain i) ∧ IsGalois K (chain i) ∧
      Module.finrank K (chain i) = p ^ (i : ℕ)) :
    ∀ w : Kˣ, ∃ v : (chain (Fin.last (m + 1)))ˣ, Algebra.norm K (v : chain (Fin.last (m + 1))) = (w : K) := by
  intro w
  let E1 := chain 1
  haveI : FiniteDimensional K E1 := (hstep 1).1
  haveI : IsGalois K E1 := (hstep 1).2.1
  have hdeg_E1 : Module.finrank K E1 = p := by simpa using (hstep 1).2.2
  obtain ⟨v1, hv1⟩ := norm_surjective_prime_galois p R K E1 hdeg_E1 w
  letI : Algebra R E1 := RingHom.toAlgebra ((algebraMap K E1).comp (algebraMap R K))
  haveI : IsScalarTower R K E1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S1 := integralClosure R E1
  haveI : IsFractionRing S1 E1 := IsIntegralClosure.isFractionRing_of_finite_extension R K E1 S1
  haveI : Module.Finite R S1 := IsIntegralClosure.finite R K E1 S1
  have ⟨hS1_local, hS1_dvr, hS1_compR⟩ := isLocalRing_integralClosure (R := R) (K := K) (E := E1)
  haveI : IsLocalRing S1 := hS1_local
  haveI : IsDiscreteValuationRing S1 := hS1_dvr
  haveI : IsLocalHom (algebraMap R S1) := by
    constructor
    intro a ha
    haveI : Algebra.IsIntegral R S1 := ⟨fun x => integralClosure.isIntegral x⟩
    by_contra hna
    have hmem : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    have hle' : Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S1 := by
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (IsLocalRing.maximalIdeal S1))).symm
    exact ((IsLocalRing.mem_maximalIdeal (algebraMap R S1 a)).mp (hle' (Ideal.mem_map_of_mem _ hmem))) ha
  have ⟨⟨eRes1⟩, _⟩ := residueField_equiv_of_finite (R := R) (S := S1)
  haveI : CharP (IsLocalRing.ResidueField S1) p :=
    ⟨fun k => by rw [← map_natCast eRes1, map_eq_zero_iff eRes1 eRes1.injective, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p]⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField S1) := isAlgClosed_of_ringEquiv eRes1
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal S1) S1 := by
    haveI hcompJ : IsAdicComplete (Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R)) S1 :=
      (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal R) S1).mpr hS1_compR
    obtain ⟨ϖR, hϖR⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨π1, hπ1⟩ := IsDiscreteValuationRing.exists_irreducible S1
    have hϖR_ne : algebraMap R S1 ϖR ≠ 0 := by
      intro h0
      have h1 := congrArg (algebraMap S1 E1) h0
      simp only [← IsScalarTower.algebraMap_apply R S1 E1, IsScalarTower.algebraMap_apply R K E1,
        map_zero] at h1
      exact hϖR.ne_zero (IsFractionRing.injective R K ((algebraMap K E1).injective (by simpa using h1)))
    obtain ⟨e, hu_assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖR_ne hπ1
    obtain ⟨u, hu⟩ := hu_assoc.symm
    have he_pos : 0 < e := by
      by_contra he0
      have he' : e = 0 := Nat.eq_zero_of_not_pos he0
      rw [he', pow_zero, one_mul] at hu
      exact hϖR.not_isUnit (isUnit_of_map_unit (algebraMap R S1) ϖR (hu ▸ u.isUnit))
    have hJeq : Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R) =
        IsLocalRing.maximalIdeal S1 ^ e := by
      rw [Irreducible.maximalIdeal_eq hϖR, Ideal.map_span,
        Set.image_singleton, Irreducible.maximalIdeal_eq hπ1,
        Ideal.span_singleton_pow, ← hu]
      exact Ideal.span_singleton_mul_right_unit u.isUnit _
    exact isAdicComplete_of_pow_le (IsLocalRing.maximalIdeal S1)
      (Ideal.map (algebraMap R S1) (IsLocalRing.maximalIdeal R)) e he_pos
      (le_of_eq hJeq.symm) (hJeq ▸ Ideal.pow_le_self (Nat.ne_of_gt he_pos))
  have hE1_le : ∀ j : Fin (m + 1), E1 ≤ chain j.succ := by
    intro j
    induction j using Fin.induction with
    | zero => exact le_rfl
    | succ k ihk => exact le_trans ihk (hle k.succ)
  let chain' : Fin (m + 1) → IntermediateField E1 L := fun j =>
    { (chain j.succ).toSubfield with
      algebraMap_mem' := fun x => hE1_le j x.2 }
  have hchain'0 : chain' 0 = ⊥ := by
    ext x
    rw [IntermediateField.mem_bot]
    change x ∈ E1 ↔ ∃ y : E1, (y : L) = x
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact y.2
  have hchain'_le : ∀ i : Fin m, chain' i.castSucc ≤ chain' i.succ := fun i => hle i.succ
  have hchain'_step : ∀ j : Fin (m + 1),
      FiniteDimensional E1 (chain' j) ∧ IsGalois E1 (chain' j) ∧
      Module.finrank E1 (chain' j) = p ^ (j : ℕ) := by
    intro j
    haveI : FiniteDimensional K (chain' j) := (hstep j.succ).1
    haveI : IsGalois K (chain' j) := (hstep j.succ).2.1
    haveI : FiniteDimensional E1 (chain' j) := FiniteDimensional.right K E1 (chain' j)
    haveI : IsGalois E1 (chain' j) := IsGalois.tower_top_of_isGalois K E1 (chain' j)
    have hmul := Module.finrank_mul_finrank K E1 (chain' j)
    have hdegj : Module.finrank K (chain' j) = p ^ ((j : ℕ) + 1) := (hstep j.succ).2.2
    rw [hdeg_E1, hdegj, pow_succ'] at hmul
    exact ⟨inferInstance, inferInstance, Nat.eq_of_mul_eq_mul_left hp.out.pos hmul⟩
  obtain ⟨v2, hv2⟩ := norm_surjective_tower_same_univ p m L S1 E1 chain' hchain'0 hchain'_le hchain'_step v1
  refine ⟨v2, ?_⟩
  have htrans := Algebra.norm_norm (R := K) (S := E1) (a := (v2 : chain' (Fin.last m)))
  rw [hv2, hv1] at htrans
  exact htrans.symm

lemma norm_tower_step {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E F : IntermediateField K L) (hEF : E ≤ F) [FiniteDimensional K E] [FiniteDimensional K F]
    (x : E) :
    Algebra.norm K (⟨(x : L), hEF x.2⟩ : F) = (Algebra.norm K x) ^ (Module.finrank K F / Module.finrank K E) := by
  let F' : IntermediateField E L := { F.toSubfield with algebraMap_mem' := fun y => hEF y.2 }
  haveI : FiniteDimensional K F' := ‹FiniteDimensional K F›
  haveI : FiniteDimensional E F' := FiniteDimensional.right K E F'
  haveI : Module.Free E F' := Module.Free.of_divisionRing E F'
  haveI : Module.Free K E := Module.Free.of_divisionRing K E
  haveI : Module.Free K F' := Module.Free.of_divisionRing K F'
  have h1 := Algebra.norm_norm (R := K) (S := E) (a := algebraMap E F' x)
  have hmul := Module.finrank_mul_finrank K E F'
  have hFF' : Module.finrank K F' = Module.finrank K F := rfl
  rw [hFF'] at hmul
  have hfin : Module.finrank E F' = Module.finrank K F / Module.finrank K E := by
    rw [← hmul, Nat.mul_div_cancel_left _ Module.finrank_pos]
  rw [Algebra.norm_algebraMap, hfin, map_pow] at h1
  exact h1.symm

/-!
### Section 5: Galois theory and Krull topology glue
-/

lemma isGalois_cyclotomicTower (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    IsGalois K (cyclotomicTower p K) := by
  haveI : Normal K (cyclotomicTower p K) := by
    have heq : IntermediateField.normalClosure K (cyclotomicTower p K) (AlgebraicClosure K) =
        cyclotomicTower p K := by
      apply le_antisymm
      · rw [normalClosure_le_iff]
        intro f
        rintro y hy
        rw [AlgHom.mem_fieldRange] at hy
        obtain ⟨x, rfl⟩ := hy
        let M : IntermediateField K (AlgebraicClosure K) :=
          { carrier := {z : AlgebraicClosure K | ∃ hz : z ∈ cyclotomicTower p K, f ⟨z, hz⟩ ∈ cyclotomicTower p K}
            mul_mem' := fun {a b} ⟨ha, hfa⟩ ⟨hb, hfb⟩ =>
              ⟨(cyclotomicTower p K).mul_mem ha hb, by
                change f (⟨a, ha⟩ * ⟨b, hb⟩) ∈ cyclotomicTower p K
                rw [map_mul]; exact (cyclotomicTower p K).mul_mem hfa hfb⟩
            one_mem' := ⟨(cyclotomicTower p K).one_mem, by
              change f 1 ∈ cyclotomicTower p K; rw [map_one]; exact (cyclotomicTower p K).one_mem⟩
            add_mem' := fun {a b} ⟨ha, hfa⟩ ⟨hb, hfb⟩ =>
              ⟨(cyclotomicTower p K).add_mem ha hb, by
                change f (⟨a, ha⟩ + ⟨b, hb⟩) ∈ cyclotomicTower p K
                rw [map_add]; exact (cyclotomicTower p K).add_mem hfa hfb⟩
            zero_mem' := ⟨(cyclotomicTower p K).zero_mem, by
              change f 0 ∈ cyclotomicTower p K; rw [map_zero]; exact (cyclotomicTower p K).zero_mem⟩
            algebraMap_mem' := fun k => ⟨(cyclotomicTower p K).algebraMap_mem k, by
              change f (algebraMap K (cyclotomicTower p K) k) ∈ cyclotomicTower p K
              rw [AlgHom.commutes]; exact (cyclotomicTower p K).algebraMap_mem k⟩
            inv_mem' := fun {a} ⟨ha, hfa⟩ =>
              ⟨(cyclotomicTower p K).inv_mem ha, by
                change f (⟨a, ha⟩⁻¹) ∈ cyclotomicTower p K
                rw [map_inv₀]; exact (cyclotomicTower p K).inv_mem hfa⟩ }
        have hle : cyclotomicTower p K ≤ M := by
          rw [cyclotomicTower, IntermediateField.adjoin_le_iff]
          intro z ⟨n, hn⟩
          have hz : z ∈ cyclotomicTower p K := IntermediateField.subset_adjoin K _ ⟨n, hn⟩
          refine ⟨hz, IntermediateField.subset_adjoin K _ ⟨n, ?_⟩⟩
          rw [← map_pow]
          have h2 : (⟨z, hz⟩ : cyclotomicTower p K) ^ (p ^ n) = 1 := Subtype.ext (by simpa using hn)
          rw [h2, map_one]
        exact (hle x.2).2
      · exact IntermediateField.le_normalClosure (cyclotomicTower p K)
    exact Normal.of_algEquiv (IntermediateField.equivOfEq heq)
  exact ⟨⟩

lemma padicInt_pow_subgroup_open (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    let H : Subgroup (Multiplicative ℤ_[p]) :=
      (AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom).ker
    IsOpen (H : Set (Multiplicative ℤ_[p])) := by
  intro H
  have hset : (H : Set (Multiplicative ℤ_[p])) =
      {z : Multiplicative ℤ_[p] | ‖Multiplicative.toAdd z‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
    ext z
    change PadicInt.toZModPow n (Multiplicative.toAdd z) = 0 ↔
      ‖Multiplicative.toAdd z‖ ≤ (p : ℝ) ^ (-(n : ℤ))
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [hset]
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hball : IsOpen {z : ℤ_[p] | ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
    simpa [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (ne_of_gt hpos)
  exact hball

lemma commGroup_mul_div_cancel {G : Type*} [CommGroup G] (x y z : G) :
    (y / x) * (z / y) = z / x := by
  simp [div_eq_mul_inv, mul_left_comm, mul_comm]

lemma commGroup_div_inv {G : Type*} [CommGroup G] (x y : G) :
    x / y = (y / x)⁻¹ := by
  simp [div_eq_mul_inv, mul_comm]

lemma commGroup_eq_of_inv_mul_eq_one {G : Type*} [CommGroup G] (x y : G) (h : x⁻¹ * y = 1) :
    y = x := by
  have := congrArg (x * ·) h
  simpa using this

end OMA.P_mo_261680

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_261680.main := by
  intro p hp R K _ _ _ _ _ _ _ _ _ _ _ _ L ⟨Φ⟩ c hc hcocycle
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  haveI : IsGalois K L := OMA.P_mo_261680.isGalois_cyclotomicTower p K
  -- Topological generator γ = Φ⁻¹ (ofAdd 1)
  let γ : L ≃ₐ[K] L := Φ.symm (Multiplicative.ofAdd (1 : ℤ_[p]))
  -- Lift c γ to x : Lˣ
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (c γ)
  -- Stabilizer of x in Gal(L/K) is open
  let M : IntermediateField K L := IntermediateField.adjoin K {(x : L)}
  haveI : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (x : L))
  have hM_open : IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
    IntermediateField.fixingSubgroup_isOpen M
  -- Image under Φ is an open neighborhood of 1 in Multiplicative ℤ_[p]
  have hnhds : (Φ '' (M.fixingSubgroup : Set (L ≃ₐ[K] L))) ∈ nhds (1 : Multiplicative ℤ_[p]) := by
    have hopen : IsOpen (Φ '' (M.fixingSubgroup : Set (L ≃ₐ[K] L))) :=
      Φ.toHomeomorph.isOpenMap _ hM_open
    exact hopen.mem_nhds ⟨1, M.fixingSubgroup.one_mem, map_one Φ⟩
  -- Find n such that p^n ℤ_[p] ⊆ Φ(M.fixingSubgroup)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < ε := by
    have hlim : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt))
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
    refine ⟨n, ?_⟩
    have := hn n le_rfl
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ n),
      zpow_neg, zpow_natCast, inv_pow] using this
  -- Define open normal subgroups H_k = Φ⁻¹(p^k ℤ_[p]) and fixed fields K_k = fixedField H_k
  let H_padic : ℕ → Subgroup (Multiplicative ℤ_[p]) := fun k =>
    (AddMonoidHom.toMultiplicative (PadicInt.toZModPow k).toAddMonoidHom).ker
  let H : ℕ → Subgroup (L ≃ₐ[K] L) := fun k => (H_padic k).comap Φ.toMonoidHom
  have hH_open : ∀ k, IsOpen (H k : Set (L ≃ₐ[K] L)) := fun k =>
    (OMA.P_mo_261680.padicInt_pow_subgroup_open p k).preimage Φ.continuous
  have hH_closed : ∀ k, IsClosed (H k : Set (L ≃ₐ[K] L)) := fun k =>
    Subgroup.isClosed_of_isOpen _ (hH_open k)
  have hH_normal : ∀ k, (H k).Normal := fun k => by
    constructor
    intro g hg a
    have hcomm : a * g * a⁻¹ = g := by
      apply Φ.injective
      simp [map_mul, mul_comm, mul_left_comm]
    rwa [hcomm]
  let K_layer : ℕ → IntermediateField K L := fun k => IntermediateField.fixedField (H k)
  have hK_fin_gal : ∀ k, FiniteDimensional K (K_layer k) ∧ IsGalois K (K_layer k) := by
    intro k
    haveI : (H k).Normal := hH_normal k
    have hfix : (K_layer k).fixingSubgroup = H k :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H k, hH_closed k⟩
    rw [← InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois, hfix]
    exact ⟨hH_open k, hH_normal k⟩
  have hK_card : ∀ k, Module.finrank K (K_layer k) = p ^ k := by
    intro k
    haveI : FiniteDimensional K (K_layer k) := (hK_fin_gal k).1
    haveI : IsGalois K (K_layer k) := (hK_fin_gal k).2
    haveI : (H k).Normal := hH_normal k
    have heq1 : (L ≃ₐ[K] L) ⧸ H k ≃* (K_layer k ≃ₐ[K] K_layer k) :=
      InfiniteGalois.normalAutEquivQuotient ⟨H k, hH_closed k⟩
    have hsurj : Function.Surjective (AddMonoidHom.toMultiplicative (@PadicInt.toZModPow p hp k).toAddMonoidHom) := by
      intro z
      refine ⟨Multiplicative.ofAdd (z.toAdd.val : ℤ_[p]), ?_⟩
      change Multiplicative.ofAdd (@PadicInt.toZModPow p hp k (z.toAdd.val : ℤ_[p])) = z
      rw [map_natCast, ZMod.natCast_zmod_val]
      rfl
    have heq2 : (L ≃ₐ[K] L) ⧸ H k ≃* Multiplicative (ZMod (p ^ k)) := by
      let ψ : (L ≃ₐ[K] L) →* Multiplicative (ZMod (p ^ k)) :=
        (AddMonoidHom.toMultiplicative (PadicInt.toZModPow k).toAddMonoidHom).comp Φ.toMonoidHom
      have hker : ψ.ker = H k := rfl
      have hψ_surj : Function.Surjective ψ := hsurj.comp Φ.surjective
      exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr heq1.symm.toEquiv,
      Nat.card_congr heq2.toEquiv, Nat.card_eq_fintype_card]
    simp [ZMod.card]
  have hK_mono : ∀ {a b}, a ≤ b → K_layer a ≤ K_layer b := by
    intro a b hab
    apply IntermediateField.fixedField_antitone
    intro g hg
    change PadicInt.toZModPow a (Multiplicative.toAdd (Φ g)) = 0
    have hgb : PadicInt.toZModPow b (Multiplicative.toAdd (Φ g)) = 0 := hg
    rw [← PadicInt.cast_toZModPow a b hab, hgb, ZMod.cast_zero]
  -- x ∈ K_layer n
  have hx_mem : (x : L) ∈ K_layer n := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg_M : g ∈ M.fixingSubgroup := by
      have hnorm_le : ‖Multiplicative.toAdd (Φ g)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
        have hker : Multiplicative.toAdd (Φ g) ∈ RingHom.ker (@PadicInt.toZModPow p hp n) := hg
        rw [@PadicInt.ker_toZModPow p hp n] at hker
        exact (@PadicInt.norm_le_pow_iff_mem_span_pow p hp _ n).mpr hker
      have hΦg : Φ g ∈ Φ '' (M.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
        hball (lt_of_le_of_lt (by simpa [dist_zero_right] using hnorm_le) hn)
      obtain ⟨g', hg', hgg'⟩ := hΦg
      rwa [← Φ.injective hgg']
    exact hg_M ⟨(x : L), IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  -- Build chain K_layer 0 ≤ K_layer 1 ≤ ... ≤ K_layer (n + 1)
  let chain : Fin (n + 2) → IntermediateField K L := fun k => K_layer k.1
  have hchain0 : chain 0 = ⊥ := by
    haveI : FiniteDimensional K (K_layer 0) := (hK_fin_gal 0).1
    have h1 : Module.finrank K (K_layer 0) = 1 := by simpa using hK_card 0
    exact IntermediateField.finrank_eq_one_iff.mp h1
  have hchain_le : ∀ i : Fin (n + 1), chain i.castSucc ≤ chain i.succ :=
    fun i => hK_mono (Nat.le_succ i.1)
  have hchain_step : ∀ i : Fin (n + 2),
      FiniteDimensional K (chain i) ∧ IsGalois K (chain i) ∧
      Module.finrank K (chain i) = p ^ (i : ℕ) :=
    fun i => ⟨(hK_fin_gal i.1).1, (hK_fin_gal i.1).2, hK_card i.1⟩
  haveI : FiniteDimensional K (K_layer (n + 1)) := (hK_fin_gal (n + 1)).1
  haveI : IsGalois K (K_layer (n + 1)) := (hK_fin_gal (n + 1)).2
  haveI : FiniteDimensional K (K_layer n) := (hK_fin_gal n).1
  haveI : IsGalois K (K_layer n) := (hK_fin_gal n).2
  -- Let x_n : (K_layer n)ˣ and x_np1 : (K_layer (n + 1))ˣ
  let xn : K_layer n := ⟨(x : L), hx_mem⟩
  have hxn_ne : xn ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
  let w : K := Algebra.norm K xn
  have hw_ne : w ≠ 0 := by
    intro h0
    exact hxn_ne ((Algebra.norm_eq_zero_iff (R := K)).mp h0)
  -- Norm surjectivity on K_layer (n + 1) / K
  obtain ⟨v0, hv⟩ := OMA.P_mo_261680.norm_surjective_tower p n L R K chain hchain0
    hchain_le hchain_step (Units.mk0 w hw_ne)
  let v : (K_layer (n + 1))ˣ := v0
  -- Compute norm of x / v^p in K_layer (n + 1) / K
  let xnp1 : (K_layer (n + 1))ˣ := Units.mk0 ⟨(x : L), hK_mono (Nat.le_succ n) hx_mem⟩
    (fun h => x.ne_zero (congrArg Subtype.val h))
  have hnorm_xnp1 : Algebra.norm K (xnp1 : K_layer (n + 1)) = w ^ p := by
    have h1 := OMA.P_mo_261680.norm_tower_step (K_layer n) (K_layer (n + 1))
      (hK_mono (Nat.le_succ n)) xn
    rw [hK_card (n + 1), hK_card n, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos n)] at h1
    exact h1
  have hnorm_quot : Algebra.norm K ((xnp1 / v ^ p : (K_layer (n + 1))ˣ) : K_layer (n + 1)) = 1 := by
    have hv_ne : (v : K_layer (n + 1)) ^ p ≠ 0 := pow_ne_zero p v.ne_zero
    have hmul_eq : Algebra.norm K ((xnp1 / v ^ p : (K_layer (n + 1))ˣ) : K_layer (n + 1)) *
        Algebra.norm K ((v : K_layer (n + 1)) ^ p) = Algebra.norm K (xnp1 : K_layer (n + 1)) := by
      rw [← map_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, div_mul_cancel₀ _ hv_ne]
    rw [map_pow, hv, Units.val_mk0, hnorm_xnp1] at hmul_eq
    exact mul_right_cancel₀ (pow_ne_zero p hw_ne) (by rw [one_mul]; exact hmul_eq)
  -- Apply Hilbert 90 on K_layer (n + 1) / K with generator γ|_{K_layer (n + 1)}
  let σ : K_layer (n + 1) ≃ₐ[K] K_layer (n + 1) := γ.restrictNormal (K_layer (n + 1))
  have hσ_gen : ∀ g : K_layer (n + 1) ≃ₐ[K] K_layer (n + 1),
      ∃ k : Fin (Module.finrank K (K_layer (n + 1))), g = σ ^ (k : ℕ) := by
    intro g
    haveI : (H (n + 1)).Normal := hH_normal (n + 1)
    let heq1 := InfiniteGalois.normalAutEquivQuotient ⟨H (n + 1), hH_closed (n + 1)⟩
    obtain ⟨g0, hg0⟩ := QuotientGroup.mk_surjective (heq1.symm g)
    let z : ZMod (p ^ (n + 1)) := PadicInt.toZModPow (n + 1) (Multiplicative.toAdd (Φ g0))
    refine ⟨⟨z.val, by rw [hK_card (n + 1)]; exact ZMod.val_lt z⟩, ?_⟩
    have hrel : (g0 : L ≃ₐ[K] L) * (γ ^ z.val)⁻¹ ∈ H (n + 1) := by
      change PadicInt.toZModPow (n + 1) (Multiplicative.toAdd (Φ (g0 * (γ ^ z.val)⁻¹))) = 0
      rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow]
      simp only [γ, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd, nsmul_eq_mul, mul_one,
        map_add, map_neg, map_natCast, ZMod.natCast_zmod_val, z, add_neg_cancel]
    have hq_eq : (QuotientGroup.mk g0 : (L ≃ₐ[K] L) ⧸ H (n + 1)) =
        QuotientGroup.mk (γ ^ z.val) := by
      rw [QuotientGroup.eq]
      have hinv := (H (n + 1)).inv_mem hrel
      have hcomm : g0⁻¹ * γ ^ z.val = (g0 * (γ ^ z.val)⁻¹)⁻¹ := by
        apply Φ.injective
        simp [map_mul, map_inv, mul_comm]
      rwa [hcomm]
    have h1 := congrArg heq1 hq_eq
    rw [hg0, MulEquiv.apply_symm_apply] at h1
    rw [h1, QuotientGroup.mk_pow, map_pow]
    rfl
  obtain ⟨u, hu⟩ := OMA.P_mo_261680.hilbert90_cyclic σ hσ_gen (xnp1 / v ^ p) hnorm_quot
  -- Embed u into Lˣ and define a = [u] ∈ KummerQuotient p L
  let uL : Lˣ := Units.mk0 ((u : K_layer (n + 1)) : L) (fun h => u.ne_zero (Subtype.ext h))
  let vL : Lˣ := Units.mk0 ((v : K_layer (n + 1)) : L) (fun h => v.ne_zero (Subtype.ext h))
  let a : KummerQuotient p L := QuotientGroup.mk uL
  refine ⟨a, ?_⟩
  -- Check agreement at γ
  have hγ_eq : c γ = kummerMap p γ a / a := by
    rw [← hx]
    have hquot : x = Units.map γ.toRingEquiv.toMonoidHom uL / uL * vL ^ p := by
      apply Units.ext
      have huL := congrArg Subtype.val hu
      simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0,
        IntermediateField.coe_div, IntermediateField.coe_pow] at huL
      have hσu : ((σ (u : K_layer (n + 1))) : L) = γ ((u : K_layer (n + 1)) : L) :=
        AlgEquiv.restrictNormal_commutes γ (K_layer (n + 1)) (u : K_layer (n + 1))
      rw [hσu] at huL
      have hv_ne : ((v : K_layer (n + 1)) : L) ^ p ≠ 0 :=
        pow_ne_zero p (fun h => v.ne_zero (Subtype.ext h))
      simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Units.coe_map, MonoidHom.coe_coe, AlgEquiv.coe_ringEquiv,
        Units.val_mk0, uL, vL]
      exact (div_eq_iff hv_ne).mp huL
    have hmk_eq : (QuotientGroup.mk x : KummerQuotient p L) =
        QuotientGroup.mk (Units.map γ.toRingEquiv.toMonoidHom uL / uL) := by
      rw [QuotientGroup.eq]
      refine ⟨vL⁻¹, ?_⟩
      change (vL⁻¹) ^ p = x⁻¹ * (Units.map γ.toRingEquiv.toMonoidHom uL / uL)
      rw [hquot]
      group
    rw [hmk_eq]
    change QuotientGroup.mk' _ (Units.map γ.toRingEquiv.toMonoidHom uL / uL) = _
    rw [map_div]
    rfl
  -- Equalizer subgroup S = {g | c g = kummerMap p g a / a} is closed and contains γ
  let f_cob : (L ≃ₐ[K] L) → KummerQuotient p L := fun g => kummerMap p g a / a
  have hf_cont : @Continuous _ _ (krullTopology K L) ⊥ f_cob := by
    letI : TopologicalSpace (KummerQuotient p L) := ⊥
    haveI : DiscreteTopology (KummerQuotient p L) := ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro y
    refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
    have hcoset_open : IsOpen ((fun h => g * h) '' (H (n + 1) : Set (L ≃ₐ[K] L))) :=
      (Homeomorph.mulLeft g).isOpenMap _ (hH_open (n + 1))
    refine Filter.mem_of_superset (hcoset_open.mem_nhds ⟨1, (H (n + 1)).one_mem, mul_one g⟩) ?_
    rintro _ ⟨h, hh, rfl⟩
    change f_cob (g * h) = y
    rw [← hg]
    have hhu : h (uL : L) = (uL : L) := (IntermediateField.mem_fixedField_iff _ _).mp (u : K_layer (n + 1)).2 h hh
    have hgh : kummerMap p (g * h) a = kummerMap p g a := by
      change QuotientGroup.mk (Units.map (g * h).toRingEquiv.toMonoidHom uL) =
        QuotientGroup.mk (Units.map g.toRingEquiv.toMonoidHom uL)
      congr 1
      apply Units.ext
      simp [AlgEquiv.mul_apply, hhu]
    simp only [f_cob, hgh]
  let S_eq : Set (L ≃ₐ[K] L) := {g | c g = f_cob g}
  have hS_closed : IsClosed S_eq := by
    letI : TopologicalSpace (KummerQuotient p L) := ⊥
    haveI : DiscreteTopology (KummerQuotient p L) := ⟨rfl⟩
    exact isClosed_eq hc hf_cont
  have hS_pow : ∀ k : ℤ, γ ^ k ∈ S_eq := by
    have hmul : ∀ g h, g ∈ S_eq → h ∈ S_eq → g * h ∈ S_eq := by
      intro g h hg hh
      change c (g * h) = f_cob (g * h)
      rw [hcocycle, hg, hh]
      simp only [f_cob, map_div]
      have hcomp : kummerMap p g (kummerMap p h a) = kummerMap p (g * h) a := by
        change QuotientGroup.mk (Units.map g.toRingEquiv.toMonoidHom (Units.map h.toRingEquiv.toMonoidHom uL)) =
          QuotientGroup.mk (Units.map (g * h).toRingEquiv.toMonoidHom uL)
        rfl
      rw [hcomp]
      exact OMA.P_mo_261680.commGroup_mul_div_cancel a (kummerMap p g a) (kummerMap p (g * h) a)
    have hone : (1 : L ≃ₐ[K] L) ∈ S_eq := by
      have h1 := hcocycle 1 1
      simp only [mul_one] at h1
      have hc1 : c 1 = 1 := by
        have hk1 : kummerMap p (1 : L ≃ₐ[K] L) (c 1) = c 1 := by
          obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (c 1)
          rw [← hy]; change QuotientGroup.mk (Units.map (1 : L ≃ₐ[K] L).toRingEquiv.toMonoidHom y) = _
          rfl
        rw [hk1] at h1
        have h2 := congrArg ((c 1)⁻¹ * ·) h1
        simpa using h2.symm
      have hf1 : f_cob 1 = 1 := by
        simp only [f_cob]
        have : kummerMap p (1 : L ≃ₐ[K] L) a = a := rfl
        rw [this, div_self']
      exact hc1.trans hf1.symm
    have hinv : ∀ g, g ∈ S_eq → g⁻¹ ∈ S_eq := by
      intro g hg
      have h1 := hcocycle g g⁻¹
      rw [mul_inv_cancel, hone, hg] at h1
      have hk1 : f_cob 1 = 1 := by
        simp only [f_cob]
        have : kummerMap p (1 : L ≃ₐ[K] L) a = a := rfl
        rw [this, div_self']
      rw [hk1] at h1
      change c g⁻¹ = f_cob g⁻¹
      have h2 := congrArg (kummerMap p g⁻¹) h1
      rw [map_one, map_mul] at h2
      have hcomp_id : ∀ y : KummerQuotient p L, kummerMap p g⁻¹ (kummerMap p g y) = y := by
        intro y
        obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
        change QuotientGroup.mk (Units.map g⁻¹.toRingEquiv.toMonoidHom (Units.map g.toRingEquiv.toMonoidHom y')) = _
        congr 1; apply Units.ext; simp
      rw [hcomp_id] at h2
      have h3 : kummerMap p g⁻¹ (f_cob g) = (f_cob g⁻¹)⁻¹ := by
        simp only [f_cob, map_div, hcomp_id]
        exact OMA.P_mo_261680.commGroup_div_inv a (kummerMap p g⁻¹ a)
      rw [h3] at h2
      exact OMA.P_mo_261680.commGroup_eq_of_inv_mul_eq_one (f_cob g⁻¹) (c g⁻¹) h2.symm
    intro k
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [zpow_add_one]; exact hmul _ _ ih hγ_eq
    | pred k ih => rw [zpow_sub_one]; exact hmul _ _ ih (hinv γ hγ_eq)
  have hdense : DenseRange (fun k : ℤ => γ ^ k) := by
    have h1 : DenseRange (fun k : ℤ => Multiplicative.ofAdd (k : ℤ_[p])) :=
      PadicInt.denseRange_intCast
    have h2 : (fun k : ℤ => γ ^ k) = Φ.symm ∘ (fun k : ℤ => Multiplicative.ofAdd (k : ℤ_[p])) := by
      ext k
      simp only [Function.comp_apply, γ, ← map_zpow]
      congr 1
      rw [← ofAdd_zsmul, zsmul_one]
    rw [h2]
    exact Φ.symm.toHomeomorph.surjective.denseRange.comp h1 Φ.symm.continuous
  intro g
  exact hdense.induction_on g hS_closed hS_pow
