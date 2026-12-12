import OMAReductions.R_mo_514611_R1

-- Credit: @billylubanski
namespace OMA.R_mo_514611_R1_H2_R2

open Polynomial NumberField OMA.S_mo_514611
open scoped Classical NumberField

/-- A single simple discriminant prime suffices. Modulo q the polynomial
and its derivative have gcd X−t, and the value at t has q-adic order one.
All the certificate data and identities live over the integers. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let F : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
    ∃ q t u : ℤ, Prime q ∧ IsCoprime q u ∧ F.eval t = q*u ∧ q ∣ F.derivative.eval t ∧
      ∃ A B D : ℤ[X], A*F + B*F.derivative + C q*D = X - C t

/-- A double root modulo a prime over q with value divisible by q exactly once
forces nontrivial inertia in any Galois number field where the polynomial splits. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q u : ℤ),
    Prime q → IsCoprime q u →
    ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {q})]
      (F : (𝓞 K)[X]) (t : 𝓞 K),
      (∃ (I : Type) (_ : Fintype I) (a : I → 𝓞 K), F = ∏ i, (X - C (a i))) →
      F.eval t = (q : 𝓞 K) * (u : 𝓞 K) → F.derivative.eval t ∈ P →
      ∃ σ : K ≃ₐ[ℚ] K, σ ∈ P.inertia (K ≃ₐ[ℚ] K) ∧ σ ≠ 1



section

private lemma only_swap {I k : Type} [Fintype I] [DecidableEq I] [CommRing k] [IsDomain k]
    (r : I → k) (σ : Equiv.Perm I) (hne : σ ≠ 1) (hfix : ∀ i, r (σ i) = r i)
    (F A B : k[X]) (t : k) (hprod : F = ∏ i, (X - C (r i)))
    (hbez : A * F + B * F.derivative = X - C t) : σ.IsSwap := by
  have common (a : k) (n : ℕ) (hd : (X - C a)^(n+1) ∣ F) :
      (X - C a)^n ∣ X - C t := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow (X-C a) (Nat.le_succ n)).trans hd) A)
      (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd) B)
  have collides : ∀ i ∈ σ.support, r i = t := by
    intro i hi
    have hne' := Equiv.Perm.mem_support.mp hi
    have hd := Finset.prod_dvd_prod_of_subset ({σ i,i} : Finset I) Finset.univ
      (fun j => X - C (r j)) (Finset.subset_univ _)
    rw [← hprod, Finset.prod_insert (by simpa using hne'), Finset.prod_singleton, hfix, ← sq] at hd
    have hh := common (r i) 1 hd
    rw [pow_one, dvd_iff_isRoot] at hh
    simpa [IsRoot.def, sub_eq_zero] using hh
  apply Equiv.Perm.card_support_eq_two.mp
  refine le_antisymm ?_ (Equiv.Perm.two_le_card_support_of_ne_one hne)
  by_contra! hlarge
  have hd : (X - C t)^3 ∣ F := by
    have eq : (∏ i ∈ σ.support, (X - C (r i))) = (X - C t)^σ.support.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [collides i hi]
    rw [hprod]
    refine (pow_dvd_pow _ hlarge).trans ?_
    rw [← eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have hh := natDegree_le_of_dvd (common t 2 hd) (X_sub_C_ne_zero t)
  simp [natDegree_pow] at hh

private lemma lift_roots {E : Type} [Field E] [NumberField E]
    (F : ℤ[X]) (hm : F.Monic) (f : ℚ[X]) (hmap : F.map (algebraMap ℤ ℚ) = f)
    (hsep : f.Separable) (hsplit : (f.map (algebraMap ℚ E)).Splits) :
    ∃ a : f.rootSet E → 𝓞 E, (∀ i, (a i : E) = i.val) ∧
      F.map (algebraMap ℤ (𝓞 E)) = ∏ i, (X - C (a i)) := by
  let a : f.rootSet E → 𝓞 E := fun i =>
    ⟨i.val, F, hm, by change aeval i.val F = 0; rw [← aeval_map_algebraMap ℚ, hmap]; exact (mem_rootSet.mp i.property).2⟩
  refine ⟨a, fun _ => rfl, ?_⟩
  apply Polynomial.map_injective (algebraMap (𝓞 E) E) (IsFractionRing.injective _ _)
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap (𝓞 E) E).comp (algebraMap ℤ (𝓞 E))) ((algebraMap ℚ E).comp (algebraMap ℤ ℚ)),
    ← Polynomial.map_map, hmap, Polynomial.map_prod]
  have hmono : f.Monic := hmap ▸ hm.map (algebraMap ℤ ℚ)
  have hprod := hsplit.eq_prod_roots_of_monic (hmono.map _)
  have hnodup : (f.aroots E).Nodup := nodup_roots hsep.map
  let e : f.rootSet E ≃ ↥(f.aroots E).toFinset :=
    Equiv.setCongr (rootSet_def f E)
  calc
    _ = ∏ x ∈ (f.aroots E).toFinset, (X - C x) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      exact hprod
    _ = ∏ i : f.rootSet E, Polynomial.map (algebraMap (𝓞 E) E) (X - C (a i)) := by
      rw [← Finset.prod_attach, ← Finset.univ_eq_attach]
      symm
      apply Fintype.prod_equiv e
      intro i
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl

end

set_option maxHeartbeats 1500000 in
private lemma small_witness (p : ℕ) (hp : p.Prime) (hp' : p < 11) :
    let F : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
    ∃ q t u : ℤ, Prime q ∧ IsCoprime q u ∧ F.eval t = q*u ∧ q ∣ F.derivative.eval t ∧
      ∃ A B D : ℤ[X], A*F + B*F.derivative + C q*D = X - C t := by
  have hh : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> norm_num at *
  rcases hh with rfl | rfl | rfl | rfl
  · refine ⟨3,2,1,by norm_num,⟨0,1,by norm_num⟩,?_,?_,0,2,-1*X,?_⟩
    · norm_num [Finset.prod_range_succ]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
      ring
  · refine ⟨23,14,95,by norm_num,⟨62,-15,by norm_num⟩,?_,?_,10,11 + 12*X,-2 + 1*X + 3*X^2 - 2*X^3,?_⟩
    · norm_num [Finset.prod_range_succ]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
      ring
  · refine ⟨38569,23807,198199496281917409,by norm_num,⟨27554401178761211,-5362,by norm_num⟩,?_,?_,11618 + 14372*X + 35380*X^2,131 + 25291*X + 34419*X^2 + 31493*X^3,-1 - 23*X + 49*X^2 - 13*X^3 + 50*X^4 - 82*X^5 + 37*X^6 - 5*X^7,?_⟩
    · norm_num [Finset.prod_range_succ]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
      ring
  · refine ⟨17,9,10673,by norm_num,⟨3767,-6,by norm_num⟩,?_,?_,9 + 13*X + 4*X^2 + 3*X^3 + 4*X^4,14 + 10*X + 6*X^2 + 3*X^3 + 11*X^4 + 14*X^5,-594 + 2100*X - 1808*X^2 + 993*X^3 - 1119*X^4 + 1686*X^5 + 210*X^6 - 2502*X^7 + 2021*X^8 - 678*X^9 + 104*X^10 - 6*X^11,?_⟩
    · norm_num [Finset.prod_range_succ]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
    · norm_num [Finset.prod_range_succ, derivative_mul, derivative_sub]
      ring

theorem main : H1 → H2 → OMA.R_mo_514611_R1.H2 := by
  intro witness ramified p hp
  let F : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  -- Monicity follows the parent reduction by @wtho704.
  have hm : F.Monic := by
    have hprod : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hprod.add_of_left
    rw [degree_one, degree_eq_natDegree hprod.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hmap : F.map (algebraMap ℤ ℚ) = f p := by
    simp [F, f, Polynomial.map_prod]
  let E := (f p).SplittingField
  have hsep := (OMA.R_mo_514611_R1.f_irreducible p hp).separable
  have : IsSplittingField ℚ E (f p) := by
    convert! Polynomial.IsSplittingField.splittingField (f p) using 1
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hsep
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hs : ((f p).map (algebraMap ℚ E)).Splits := SplittingField.splits (f p)
  have : Fact (((f p).map (algebraMap ℚ E)).Splits) := ⟨hs⟩
  obtain ⟨a,ha,hprod⟩ := lift_roots F hm (f p) hmap hsep hs
  obtain ⟨q,t,u,hq,hu,he,hd,A,B,D,hbez⟩ :=
    if h : 11 ≤ p then witness p hp h else small_witness p hp (by omega)
  change F.eval t = q*u at he
  change q ∣ F.derivative.eval t at hd
  change A*F + B*F.derivative + C q*D = X - C t at hbez
  let J : Ideal ℤ := Ideal.span {q}
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  let ι := algebraMap ℤ (𝓞 E)
  obtain ⟨P, _, hP, hlie⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal (𝓞 E))
    (by rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]; exact bot_le)
  have : P.LiesOver J := ⟨hlie.symm⟩
  have hqP : ι q ∈ P := (Ideal.mem_of_liesOver P J q).mp (Ideal.subset_span (Set.mem_singleton q))
  have hder : (F.map ι).derivative.eval (ι t) ∈ P := by
    rw [derivative_map, eval_map_apply]
    exact (Ideal.mem_of_liesOver P J _).mp (Ideal.mem_span_singleton.mpr hd)
  have hval : (F.map ι).eval (ι t) = (q : 𝓞 E) * (u : 𝓞 E) := by
    rw [eval_map_apply, he, map_mul]
    rfl
  obtain ⟨σ,hσ,hne⟩ := ramified E q u hq hu P (F.map ι) (ι t)
    ⟨(f p).rootSet E, inferInstance, a, hprod⟩ hval hder
  let τ := Gal.restrict (f p) E σ
  let ρ := Gal.galActionHom (f p) E
  have hτ : ρ τ ≠ 1 := by
    intro heq
    have hres := (Gal.galActionHom_injective (f p) E) (heq.trans (map_one ρ).symm)
    have hinj : Function.Injective (Gal.restrict (f p) E) :=
      Finite.injective_iff_surjective.mpr (Gal.restrict_surjective (f p) E)
    exact hne (hinj (hres.trans (map_one (Gal.restrict (f p) E)).symm))
  let π := Ideal.Quotient.mk P
  let φ := π.comp ι
  have hfix (i : (f p).rootSet E) : π (a (ρ τ i)) = π (a i) := by
    have heq : a (ρ τ i) = σ • a i := by
      apply RingOfIntegers.ext
      rw [ha, show (ρ τ i).val = σ i.val from Gal.galActionHom_restrict (f p) E σ i]
      change σ i.val = σ (a i : E)
      rw [ha]
    rw [heq]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hσ (a i))
  refine ⟨τ, only_swap (fun i => π (a i)) (ρ τ) hτ hfix
    (F.map φ) (A.map φ) (B.map φ) (φ t) ?_ ?_⟩
  · change F.map (π.comp (algebraMap ℤ (𝓞 E))) = _
    rw [← Polynomial.map_map, hprod, Polynomial.map_prod]
    simp
  · have hz : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqP
    have h := congrArg (Polynomial.map φ) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hz, map_zero, zero_mul, add_zero, ← derivative_map] at h
    exact h

end OMA.R_mo_514611_R1_H2_R2



