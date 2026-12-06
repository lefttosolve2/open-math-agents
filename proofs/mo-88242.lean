import OMAStatements.S_mo_88242

/-!
# Proof of OMA.S_mo_88242.main

For odd prime `p`, any element `x ∈ ℚ(μ_{p^∞})` lies in `L = ℚ(ζ_{p^N})` for some `N ≥ 1`.
If `x^p = p`, then the positive real `p`-th root `r = p^(1/p)` and `r * ω` (where `ω = ζ_p`) both
lie in `L`, with common irreducible minimal polynomial `X^p - p` over `ℚ` (by Eisenstein's
criterion). Since `L/ℚ` is normal and abelian, an automorphism `τ : L ≃ₐ[ℚ] L` sending `r ↦ r * ω`
commutes with complex conjugation on `L`, forcing `r * ω = r * conj ω` and `ω ∈ ℝ`, impossible
for `p ≥ 3`. For `p = 2`, `(ζ_8 - ζ_8^3)^2 = 2`.
-/

open Polynomial

private lemma prim_exp (m : ℕ) (hm : m ≠ 0) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) m :=
  Complex.isPrimitiveRoot_exp m hm

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by
  constructor
  · intro p hp hp2 ⟨x, hxK, hxp⟩
    let ζ : ℕ → ℂ := fun N => Complex.exp (2 * Real.pi * Complex.I / ((p ^ N : ℕ) : ℂ))
    let L : ℕ → IntermediateField ℚ ℂ := fun N => IntermediateField.adjoin ℚ {ζ N}
    have hζ_step : ∀ N, ζ (N + 1) ^ p = ζ N := fun N => by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hne : ((p ^ (N + 1) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      congr 1
      push_cast
      field_simp [hne, Nat.cast_ne_zero.mpr hp.ne_zero]
      ring
    have hL_mono : ∀ {M N : ℕ}, M ≤ N → L M ≤ L N := by
      intro M N hMN
      induction hMN with
      | refl => exact le_rfl
      | @step k hk ih =>
        refine ih.trans (IntermediateField.adjoin_le_iff.mpr ?_)
        intro w hw
        rcases Set.mem_singleton_iff.mp hw with rfl
        rw [← hζ_step k]
        exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) p
    let U : IntermediateField ℚ ℂ :=
      { carrier := ⋃ N : ℕ, (L N : Set ℂ)
        mul_mem' := fun ha hb => by
          rcases Set.mem_iUnion.mp ha with ⟨M, hM⟩
          rcases Set.mem_iUnion.mp hb with ⟨N, hN⟩
          exact Set.mem_iUnion.mpr ⟨max M N, (L (max M N)).mul_mem
            (hL_mono (le_max_left M N) hM) (hL_mono (le_max_right M N) hN)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, (L 0).one_mem⟩
        add_mem' := fun ha hb => by
          rcases Set.mem_iUnion.mp ha with ⟨M, hM⟩
          rcases Set.mem_iUnion.mp hb with ⟨N, hN⟩
          exact Set.mem_iUnion.mpr ⟨max M N, (L (max M N)).add_mem
            (hL_mono (le_max_left M N) hM) (hL_mono (le_max_right M N) hN)⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨0, (L 0).zero_mem⟩
        algebraMap_mem' := fun q => Set.mem_iUnion.mpr ⟨0, (L 0).algebraMap_mem q⟩
        inv_mem' := by
          intro a ha
          rcases Set.mem_iUnion.mp ha with ⟨N, hN⟩
          exact Set.mem_iUnion.mpr ⟨N, (L N).inv_mem hN⟩ }
    have hKU : OMA.S_mo_88242.K p ≤ U := by
      refine IntermediateField.adjoin_le_iff.mpr fun w hw => ?_
      rcases hw with ⟨k, hwk⟩
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have hprim := prim_exp (p ^ k) (pow_ne_zero k hp.ne_zero)
      rcases hprim.eq_pow_of_pow_eq_one hwk with ⟨m, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨k, pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) m⟩
    rcases Set.mem_iUnion.mp (hKU hxK) with ⟨N₀, hxN₀⟩
    let N : ℕ := max N₀ 1
    have h1N : 1 ≤ N := le_max_right N₀ 1
    have hxLN : x ∈ L N := hL_mono (le_max_left N₀ 1) hxN₀
    let z : ℂ := ζ N
    let ω : ℂ := ζ 1
    have hzL : z ∈ L N := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hωL : ω ∈ L N := hL_mono h1N (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    let rℝ : ℝ := (p : ℝ) ^ ((p : ℝ)⁻¹)
    let r : ℂ := (rℝ : ℂ)
    have hpℝ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hrℝ_pow : rℝ ^ p = (p : ℝ) := by
      dsimp [rℝ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpℝ.le, inv_mul_cancel₀ hpℝ.ne', Real.rpow_one]
    have hr_pow : r ^ p = (p : ℂ) := by
      dsimp [r]
      exact_mod_cast hrℝ_pow
    have hr_ne : r ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at hr_pow
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hr_pow.symm
    have hdiv_pow : (x / r) ^ p = 1 := by
      rw [div_pow, hxp, hr_pow, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have : NeZero p := ⟨hp.ne_zero⟩
    have hprim_p := prim_exp p hp.ne_zero
    rcases hprim_p.eq_pow_of_pow_eq_one hdiv_pow with ⟨m, _, hm⟩
    have hω_eq : ω = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
      simp [ω, ζ]
    rw [← hω_eq] at hm
    have hωmL : ω ^ m ∈ L N := pow_mem hωL m
    have hrL : r ∈ L N := by
      have hx0 : x ≠ 0 := fun h => by
        rw [h, zero_pow hp.ne_zero] at hxp
        exact (Nat.cast_ne_zero.mpr hp.ne_zero) hxp.symm
      have hxeq : x / (ω ^ m) = r := by
        rw [hm]
        field_simp [hr_ne, hx0]
      rw [← hxeq]
      exact (L N).div_mem hxLN hωmL
    have hrωL : r * ω ∈ L N := (L N).mul_mem hrL hωL
    let Pℤ : ℤ[X] := X ^ p - C (p : ℤ)
    let P : ℚ[X] := X ^ p - C (p : ℚ)
    have hPℤ_irred : Irreducible Pℤ := by
      have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp)
      have hmonic : Pℤ.Monic := monic_X_pow_sub_C _ hp.ne_zero
      refine irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hmonic.isPrimitive
      · rw [hmonic.leadingCoeff]
        intro hmem
        rw [Ideal.mem_span_singleton] at hmem
        have : p = 1 := Int.natCast_inj.mp (Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hmem)
        exact hp.ne_one this
      · intro k hk
        have hdeg : Pℤ.degree = p := by
          rw [degree_eq_natDegree hmonic.ne_zero, natDegree_X_pow_sub_C]
        rw [hdeg] at hk
        have hk' : k < p := WithBot.coe_lt_coe.mp hk
        simp only [Pℤ, coeff_sub, coeff_X_pow, coeff_C]
        by_cases hk0 : k = 0
        · subst hk0
          simp [hp.ne_zero.symm]
        · simp [hk'.ne, hk0]
      · rw [degree_eq_natDegree hmonic.ne_zero, natDegree_X_pow_sub_C]
        exact WithBot.coe_pos.mpr hp.pos
      · simp only [Pℤ, coeff_sub, coeff_X_pow, coeff_C, zero_sub,
          if_neg hp.ne_zero.symm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        intro hdvd
        have hdvd_nat : p ^ 2 ∣ p := by
          have := dvd_neg.mp hdvd
          exact_mod_cast this
        have hle := Nat.le_of_dvd hp.pos hdvd_nat
        nlinarith [hp.two_le]
    have hP_irred : Irreducible P := by
      have hcast : Polynomial.map (Int.castRingHom ℚ) Pℤ = P := by
        simp [Pℤ, P]
      rw [← hcast]
      exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (monic_X_pow_sub_C _ hp.ne_zero).isPrimitive).mp hPℤ_irred
    have hP_monic : P.Monic := monic_X_pow_sub_C _ hp.ne_zero
    let r₁ : L N := ⟨r, hrL⟩
    let r₂ : L N := ⟨r * ω, hrωL⟩
    have hωp : ω ^ p = 1 := by
      rw [hω_eq]
      exact hprim_p.pow_eq_one
    have hr₁_root : aeval r₁ P = 0 := by
      apply Subtype.ext
      simp [P, r₁, hr_pow]
    have hr₂_root : aeval r₂ P = 0 := by
      apply Subtype.ext
      simp [P, r₂, mul_pow, hr_pow, hωp]
    have hmin₁ : minpoly ℚ r₁ = P := (minpoly.eq_of_irreducible_of_monic hP_irred hr₁_root hP_monic).symm
    have hmin₂ : minpoly ℚ r₂ = P := (minpoly.eq_of_irreducible_of_monic hP_irred hr₂_root hP_monic).symm
    let zL : L N := ⟨z, hzL⟩
    have hzL_pow : zL ^ (p ^ N) = 1 := Subtype.ext (prim_exp (p ^ N) (pow_ne_zero N hp.ne_zero)).pow_eq_one
    let Q : ℚ[X] := X ^ (p ^ N) - 1
    have hQ_ne : Q ≠ 0 := X_pow_sub_C_ne_zero (pow_pos hp.pos N) 1
    have hz_int : IsIntegral ℚ z := by
      refine ⟨Q, monic_X_pow_sub_C _ (pow_ne_zero N hp.ne_zero), ?_⟩
      dsimp [Q, z, ζ]
      simp only [eval₂_sub, eval₂_X_pow, eval₂_one]
      rw [(prim_exp (p ^ N) (pow_ne_zero N hp.ne_zero)).pow_eq_one, sub_self]
    have hQ_splits : (Q.map (algebraMap ℚ (L N))).Splits := by
      have hC_splits : (Q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      rw [Polynomial.splits_iff_exists_multiset] at hC_splits ⊢
      rcases hC_splits with ⟨s, hs⟩
      have hs_mem : ∀ w ∈ s, w ∈ L N := by
        intro w hw
        have hroot : eval w (Q.map (algebraMap ℚ ℂ)) = 0 := by
          rw [hs, eval_mul, eval_multiset_prod, Multiset.map_map]
          refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero ?_)
          exact Multiset.mem_map.mpr ⟨w, hw, by simp⟩
        have hwp : w ^ (p ^ N) = 1 := by
          simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hroot
          exact hroot
        rcases (prim_exp (p ^ N) (pow_ne_zero N hp.ne_zero)).eq_pow_of_pow_eq_one hwp with
          ⟨j, _, rfl⟩
        exact pow_mem hzL j
      have hs_lift : ∃ s' : Multiset (L N), s'.map (fun a : L N => (a : ℂ)) = s := by
        have hlist : ∀ l : List ℂ, (∀ w ∈ (l : Multiset ℂ), w ∈ L N) →
            ∃ s' : Multiset (L N), s'.map (fun a : L N => (a : ℂ)) = (l : Multiset ℂ) := by
          intro l hl
          induction l with
          | nil => exact ⟨0, rfl⟩
          | cons a t ih =>
            have hat : a ∈ L N := hl a (by simp)
            have ht : ∀ w ∈ (t : Multiset ℂ), w ∈ L N :=
              fun w hw => hl w (by simp [Multiset.mem_coe.mp hw])
            rcases ih ht with ⟨t', ht'⟩
            refine ⟨⟨a, hat⟩ ::ₘ t', ?_⟩
            simp [ht']
        rcases Quotient.exists_rep s with ⟨l, hls⟩
        have hls' : (l : Multiset ℂ) = s := hls
        have hl : ∀ w ∈ (l : Multiset ℂ), w ∈ L N := fun w hw => hs_mem w (hls' ▸ hw)
        rcases hlist l hl with ⟨s', hs'⟩
        exact ⟨s', hs'.trans hls'⟩
      rcases hs_lift with ⟨s', hs'⟩
      refine ⟨s', ?_⟩
      let ι : L N →+* ℂ := (L N).val.toRingHom
      apply Polynomial.map_injective ι (RingHom.injective ι)
      have hLHS : (Q.map (algebraMap ℚ (L N))).map ι = Q.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]
        rfl
      have hRHS :
          (C (Q.map (algebraMap ℚ (L N))).leadingCoeff *
            (s'.map fun a => X - C a).prod).map ι =
          C (Q.map (algebraMap ℚ ℂ)).leadingCoeff * (s.map fun a => X - C a).prod := by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
        congr 1
        · have hlc1 : (Q.map (algebraMap ℚ (L N))).Monic :=
            (monic_X_pow_sub_C _ (pow_ne_zero N hp.ne_zero)).map _
          have hlc2 : (Q.map (algebraMap ℚ ℂ)).Monic :=
            (monic_X_pow_sub_C _ (pow_ne_zero N hp.ne_zero)).map _
          rw [hlc1.leadingCoeff, hlc2.leadingCoeff, map_one]
        · congr 1
          have hfun : (Polynomial.map ι ∘ fun a : L N => X - C a) =
              (fun b : ℂ => X - C b) ∘ (fun a : L N => (a : ℂ)) := by
            ext1 a
            simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rfl
          rw [hfun, ← Multiset.map_map, hs']
      rw [hLHS, hRHS]
      exact hs
    have : FiniteDimensional ℚ (L N) := IntermediateField.adjoin.finiteDimensional hz_int
    have : IsSplittingField ℚ (L N) Q := by
      refine ⟨hQ_splits, ?_⟩
      let A : Subalgebra ℚ (L N) := Algebra.adjoin ℚ (Q.rootSet (L N))
      have hzA : zL ∈ A := by
        refine Algebra.subset_adjoin ?_
        rw [mem_rootSet_of_ne hQ_ne]
        simp [Q, hzL_pow]
      have hA_inv : ∀ u : L N, u ∈ A → u⁻¹ ∈ A := by
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0; simp [A.zero_mem]
        have hint_u : IsIntegral ℚ u := Algebra.IsIntegral.isIntegral u
        let m := minpoly ℚ u
        have hm0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint_u hu0
        have hm_eq : m = C (m.coeff 0) + X * m.divX := by
          rw [add_comm, Polynomial.X_mul_divX_add]
        have heval : m.coeff 0 • (1 : L N) + u * aeval u m.divX = 0 := by
          have h0 : aeval u m = 0 := minpoly.aeval ℚ u
          rw [hm_eq, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one] at h0
          exact h0
        have hdivX_mem : aeval u m.divX ∈ A := by
          rw [aeval_eq_sum_range]
          exact A.sum_mem fun i _ => A.smul_mem (A.pow_mem hu i) _
        have hinv : u⁻¹ = -((m.coeff 0)⁻¹) • aeval u m.divX := by
          symm
          apply eq_inv_of_mul_eq_one_right
          have hsmul : u * (-(m.coeff 0)⁻¹ • aeval u m.divX) =
              -(m.coeff 0)⁻¹ • (u * aeval u m.divX) := by
            rw [mul_smul_comm]
          have hu_eq : u * aeval u m.divX = -(m.coeff 0 • (1 : L N)) :=
            eq_neg_of_add_eq_zero_right heval
          rw [hsmul, hu_eq, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        rw [hinv]
        exact A.smul_mem hdivX_mem _
      let B : IntermediateField ℚ ℂ :=
        { carrier := {w : ℂ | ∃ u : L N, u ∈ A ∧ (u : ℂ) = w}
          mul_mem' := by
            rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
            exact ⟨u * v, A.mul_mem hu hv, rfl⟩
          one_mem' := ⟨1, A.one_mem, rfl⟩
          add_mem' := by
            rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
            exact ⟨u + v, A.add_mem hu hv, rfl⟩
          zero_mem' := ⟨0, A.zero_mem, rfl⟩
          algebraMap_mem' := fun q => ⟨algebraMap ℚ (L N) q, A.algebraMap_mem q, rfl⟩
          inv_mem' := by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨u⁻¹, hA_inv u hu, rfl⟩ }
      have hLB : L N ≤ B := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw => ?_
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact ⟨zL, hzA, rfl⟩
      rw [eq_top_iff]
      intro u _
      rcases hLB u.2 with ⟨v, hvA, hvu⟩
      have heq : u = v := Subtype.ext hvu.symm
      rw [heq]
      exact hvA
    have : Normal ℚ (L N) := Normal.of_isSplittingField Q
    have hr₁_int : IsIntegral ℚ r₁ := Algebra.IsIntegral.isIntegral r₁
    let K₁ := IntermediateField.adjoin ℚ ({r₁} : Set (L N))
    let pb := IntermediateField.adjoin.powerBasis hr₁_int
    let φ : K₁ →ₐ[ℚ] L N := pb.lift r₂ (by
      have hgen_root : aeval pb.gen P = 0 := by
        apply Subtype.ext
        have hpb : ((pb.gen : K₁) : L N) = r₁ := by
          rw [IntermediateField.adjoin.powerBasis_gen hr₁_int]
          rfl
        change K₁.val (aeval pb.gen P) = 0
        rw [← Polynomial.aeval_algHom_apply]
        change aeval ((pb.gen : K₁) : L N) P = 0
        rw [hpb]
        exact hr₁_root
      erw [← minpoly.eq_of_irreducible_of_monic hP_irred hgen_root hP_monic]
      exact hr₂_root)
    let τ : L N →ₐ[ℚ] L N := φ.liftNormal (L N)
    have hτr : τ r₁ = r₂ := by
      have h1 : r₁ ∈ K₁ := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton r₁)
      have h2 := φ.liftNormal_commutes (L N) ⟨r₁, h1⟩
      have h3 : φ ⟨r₁, h1⟩ = r₂ := by
        have hgen : pb.gen = ⟨r₁, h1⟩ := by
          apply Subtype.ext
          rw [IntermediateField.adjoin.powerBasis_gen hr₁_int]
          rfl
        rw [← hgen]
        exact pb.lift_gen _ _
      exact h2.trans h3
    have hconj_mem : ∀ w ∈ L N, (starRingEnd ℂ) w ∈ L N := by
      intro w hw
      let B' : IntermediateField ℚ ℂ :=
        { carrier := {y : ℂ | (starRingEnd ℂ) y ∈ L N}
          mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact (L N).mul_mem ha hb
          one_mem' := by simp [(L N).one_mem]
          add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact (L N).add_mem ha hb
          zero_mem' := by simp [(L N).zero_mem]
          algebraMap_mem' := fun q => by
            simp only [Set.mem_ofPred_eq, eq_ratCast, map_ratCast]
            exact (L N).algebraMap_mem q
          inv_mem' := by
            intro a ha
            change (starRingEnd ℂ) a⁻¹ ∈ L N
            rw [map_inv₀]
            exact (L N).inv_mem ha }
      have hLB' : L N ≤ B' := by
        refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
        rcases Set.mem_singleton_iff.mp hy with rfl
        have hstarz : (starRingEnd ℂ) z = z⁻¹ := by
          dsimp [z, ζ]
          rw [← Complex.exp_conj]
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast, mul_neg]
          rw [show -(2 * (Real.pi : ℂ) * Complex.I) / ((p ^ N : ℕ) : ℂ) =
            -(2 * (Real.pi : ℂ) * Complex.I / ((p ^ N : ℕ) : ℂ)) by ring, Complex.exp_neg]
        change (starRingEnd ℂ) z ∈ L N
        rw [hstarz]
        exact (L N).inv_mem hzL
      exact hLB' hw
    let c : L N →ₐ[ℚ] L N :=
      { toFun := fun u => ⟨starRingEnd ℂ (u : ℂ), hconj_mem u u.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun u v => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun u v => Subtype.ext (map_add _ _ _)
        commutes' := fun q => Subtype.ext (by simp) }
    have hτz_pow : ((τ zL : L N) : ℂ) ^ (p ^ N) = 1 := by
      have h1 : τ (zL ^ (p ^ N)) = 1 := by rw [hzL_pow, map_one]
      have h2 := congrArg (fun u : L N => (u : ℂ)) h1
      simpa using h2
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
    rcases (prim_exp (p ^ N) (pow_ne_zero N hp.ne_zero)).eq_pow_of_pow_eq_one hτz_pow with
      ⟨a, _, ha⟩
    have hτz : τ zL = zL ^ a := Subtype.ext ha.symm
    have hcomm_z : τ (c zL) = c (τ zL) := by
      have hcz : c zL = zL⁻¹ := by
        apply Subtype.ext
        dsimp [c, zL, z, ζ]
        rw [← Complex.exp_conj]
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast, mul_neg]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I) / ((p ^ N : ℕ) : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I / ((p ^ N : ℕ) : ℂ)) by ring, Complex.exp_neg]
      rw [hcz, map_inv₀, hτz, map_pow, hcz, inv_pow]
    have hcomm : τ.comp c = c.comp τ := by
      let E : IntermediateField ℚ ℂ :=
        { carrier := {w : ℂ | ∃ u : L N, (u : ℂ) = w ∧ τ (c u) = c (τ u)}
          mul_mem' := by
            rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
            exact ⟨u * v, rfl, by simp only [map_mul, hu, hv]⟩
          one_mem' := ⟨1, rfl, by simp⟩
          add_mem' := by
            rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
            exact ⟨u + v, rfl, by simp only [map_add, hu, hv]⟩
          zero_mem' := ⟨0, rfl, by simp⟩
          algebraMap_mem' := fun q => ⟨algebraMap ℚ (L N) q, rfl, by
            simp only [AlgHom.commutes]⟩
          inv_mem' := by
            rintro _ ⟨u, rfl, hu⟩
            exact ⟨u⁻¹, rfl, by simp only [map_inv₀, hu]⟩ }
      have hLE : L N ≤ E := by
        refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact ⟨zL, rfl, hcomm_z⟩
      ext1 u
      dsimp only [AlgHom.comp_apply]
      rcases hLE u.2 with ⟨v, hvu, hv⟩
      have huv : u = v := Subtype.ext hvu.symm
      rw [huv]
      exact hv
    have hcr₁ : c r₁ = r₁ := by
      apply Subtype.ext
      dsimp [c, r₁, r]
      simp [Complex.conj_ofReal]
    have hcr₂ : c r₂ = r₂ := by
      have h := AlgHom.congr_fun hcomm r₁
      dsimp [AlgHom.comp_apply] at h
      rw [hcr₁, hτr] at h
      exact h.symm
    have hω_conj : (starRingEnd ℂ) ω = ω := by
      have hcoe := congrArg (fun u : L N => (u : ℂ)) hcr₂
      dsimp [c, r₂] at hcoe
      rw [map_mul, Complex.conj_ofReal] at hcoe
      exact mul_left_cancel₀ hr_ne hcoe
    have hω_im : ω.im = 0 := by
      have h1 := congrArg Complex.im hω_conj
      simp only [Complex.conj_im] at h1
      linarith
    have hω_sin : ω.im = Real.sin (2 * Real.pi / p) := by
      dsimp [ω, ζ]
      have harg : (2 * Real.pi * Complex.I / ((p ^ 1 : ℕ) : ℂ)) =
          ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    have hp3 : (3 : ℝ) ≤ p := by
      have h2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
      exact_mod_cast h2
    have hsin_pos : 0 < Real.sin (2 * Real.pi / p) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hpℝ]
      nlinarith [Real.pi_pos]
    linarith
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
    have hζ8 : ζ ^ (2 ^ 3) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (↑(8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ4 : ζ ^ 4 = -1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (↑(4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hζ_mem : ζ ∈ OMA.S_mo_88242.K 2 := IntermediateField.subset_adjoin ℚ _ ⟨3, hζ8⟩
    refine ⟨ζ - ζ ^ 3, sub_mem hζ_mem (pow_mem hζ_mem 3), ?_⟩
    calc (ζ - ζ ^ 3) ^ 2 = ζ ^ 2 - 2 * ζ ^ 4 + (ζ ^ 4) * ζ ^ 2 := by ring
      _ = ζ ^ 2 - 2 * (-1) + (-1) * ζ ^ 2 := by rw [hζ4]
      _ = (2 : ℂ) := by ring
