import OMAStatements.S_mo_370169

/-!
Counterexample to MO 370169:
Take `X = A^1_C`, `Y = A^2_C`, `x = 0`, and the cusp map `f(u) = (u^2, u^3)`.
Then `Q = 2 * y_2 * z_4 - 3 * y_3 * z_3` lies in `ker(f_{infinity, 0}^#)`,
but `Q ∉ I_{0, infinity}` as detected by a homomorphism `ArcRing C[y, z] → C[T]/(T^7)`
coming from the perturbed arc `(y(t), z(t)) = ((T*t)^2, (T*t)^3 + (T*t)^4)`.
-/

namespace OMA.P_mo_370169

open OMA.S_mo_370169

private lemma arcCoord_aeval_lift {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (γ : B →ₐ[ℂ] PowerSeries R) :
    ∀ x ∈ arcRel B,
      MvPolynomial.aeval (fun p : B × ℕ => PowerSeries.coeff p.2 (γ p.1)) x = 0 := by
  intro x hx
  change x ∈ Submodule.span (MvPolynomial (B × ℕ) ℂ) _ at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y hy
    rcases hy with ((⟨c, rfl⟩ | ⟨c, n, rfl⟩) | ⟨a, b, n, rfl⟩) | ⟨a, b, n, rfl⟩
    · simp only [map_sub, MvPolynomial.aeval_X, AlgHom.commutes, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ R (PowerSeries R), ← PowerSeries.C_eq_algebraMap,
        PowerSeries.coeff_zero_C, sub_self]
    · simp only [MvPolynomial.aeval_X, AlgHom.commutes]
      rw [IsScalarTower.algebraMap_apply ℂ R (PowerSeries R), ← PowerSeries.C_eq_algebraMap,
        PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    · simp [map_sub, map_add]
    · simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_self]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]

private noncomputable def arcLift {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (γ : B →ₐ[ℂ] PowerSeries R) : ArcRing B →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (arcRel B)
    (MvPolynomial.aeval (fun p : B × ℕ => PowerSeries.coeff p.2 (γ p.1)))
    (arcCoord_aeval_lift γ)

private lemma arcLift_arcCoord {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (γ : B →ₐ[ℂ] PowerSeries R) (b : B) (n : ℕ) :
    arcLift γ (arcCoord b n) = PowerSeries.coeff n (γ b) := by
  change Ideal.Quotient.lift (arcRel B)
      (MvPolynomial.aeval (fun p : B × ℕ => PowerSeries.coeff p.2 (γ p.1))).toRingHom _
      (Ideal.Quotient.mk (arcRel B) (MvPolynomial.X (b, n))) = _
  rw [Ideal.Quotient.lift_mk]
  simp

private lemma arcDeriv_arcCoord {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (n : ℕ) :
    arcDeriv B (arcCoord b n) = ((n + 1 : ℕ) : ℂ) • arcCoord b (n + 1) := by
  have h1 : arcDeriv B (arcCoord b n) =
      (Ideal.Quotient.mkₐ ℂ (arcRel B))
        ((MvPolynomial.mkDerivation ℂ
          (fun p : B × ℕ =>
            ((p.2 + 1 : ℕ) : MvPolynomial (B × ℕ) ℂ) * MvPolynomial.X (p.1, p.2 + 1)))
          (MvPolynomial.X (b, n))) :=
    Submodule.liftQ_apply _ _ _
  rw [h1, MvPolynomial.mkDerivation_X, map_mul, map_natCast]
  change ((n + 1 : ℕ) : ArcRing B) * arcCoord b (n + 1) = ((n + 1 : ℕ) : ℂ) • arcCoord b (n + 1)
  rw [← nsmul_eq_mul]
  exact (Nat.cast_smul_eq_nsmul ℂ (n + 1) (arcCoord b (n + 1))).symm

private lemma arcDeriv_iterate_arcIncl {B : Type} [CommRing B] [Algebra ℂ B] (b : B) :
    ∀ i : ℕ, ((arcDeriv B)^[i]) (arcIncl B b) = ((i.factorial : ℕ) : ℂ) • arcCoord b i
  | 0 => by simp [arcIncl]; rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', arcDeriv_iterate_arcIncl b i, Derivation.map_smul,
      arcDeriv_arcCoord, smul_smul, ← Nat.cast_mul, mul_comm (i.factorial) (i + 1),
      ← Nat.factorial_succ]

private lemma polynomial_aeval_coeff_mul_X {R : Type} [CommRing R] [Algebra ℂ R]
    (T : R) (p : Polynomial ℂ) (i : ℕ) :
    PowerSeries.coeff i
      (Polynomial.aeval (PowerSeries.C T * PowerSeries.X) p) =
      (p.coeff i) • T ^ i := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n c => ?_)
  · rw [map_add, map_add, hp, hq, Polynomial.coeff_add, add_smul]
  · conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      mul_pow, ← map_pow PowerSeries.C, IsScalarTower.algebraMap_apply ℂ R (PowerSeries R),
      ← PowerSeries.C_eq_algebraMap, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_monomial_same, Algebra.smul_def]
    · rw [Polynomial.coeff_monomial, if_neg (Ne.symm h), zero_smul]

private lemma coeff_X_pow_mul_dvd {p : Polynomial ℂ} {k n : ℕ}
    (hk : k < n) (hdvd : Polynomial.X ^ n ∣ p) : p.coeff k = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Polynomial.coeff_X_pow_mul']
  simp [hk]

private lemma polynomial_X_pow_seven_not_dvd_two_X_pow_six :
    ¬ (Polynomial.X ^ 7 : Polynomial ℂ) ∣ (2 * Polynomial.X ^ 6) := by
  intro hdvd
  have h := Polynomial.natDegree_le_of_dvd hdvd (by
    intro h0
    have := congr_arg (fun p : Polynomial ℂ => p.coeff 6) h0
    simp at this)
  have h2 : (2 * Polynomial.X ^ 6 : Polynomial ℂ) = Polynomial.C 2 * Polynomial.X ^ 6 := by
    rw [map_ofNat]
  have hdeg : (2 * Polynomial.X ^ 6 : Polynomial ℂ).natDegree = 6 := by
    rw [h2, Polynomial.natDegree_mul (by simp) (by simp), Polynomial.natDegree_C,
      Polynomial.natDegree_X_pow, zero_add]
  have hdeg7 : (Polynomial.X ^ 7 : Polynomial ℂ).natDegree = 7 := Polynomial.natDegree_X_pow 7
  omega

private lemma coeff_aeval_trunc_six (P : MvPolynomial (Fin 2) ℂ)
    (h0 h1 : Polynomial ℂ) (hh0 : Polynomial.X ^ 2 ∣ h0) (hh1 : Polynomial.X ^ 3 ∣ h1)
    {k : ℕ} (hk : k ≤ 6) :
    (MvPolynomial.aeval ![h0, h1] P).coeff k =
      ∑ ab ∈ Finset.range 4 ×ˢ Finset.range 3,
        P.coeff (Finsupp.equivFunOnFinite.symm ![ab.1, ab.2]) *
          (h0 ^ ab.1 * h1 ^ ab.2).coeff k := by
  let e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun ab => Finsupp.equivFunOnFinite.symm ![ab.1, ab.2]
  have he_inj : Function.Injective e := by
    intro a b hab
    have h0' := congr_arg (fun f => f 0) hab
    have h1' := congr_arg (fun f => f 1) hab
    have h0'' : a.1 = b.1 := by simpa [e] using h0'
    have h1'' : a.2 = b.2 := by simpa [e] using h1'
    exact Prod.ext h0'' h1''
  let S : Finset (Fin 2 →₀ ℕ) := (Finset.range 4 ×ˢ Finset.range 3).image e
  have hgt : ∀ d : Fin 2 →₀ ℕ, d ∉ S →
      (h0 ^ d 0 * h1 ^ d 1).coeff k = 0 := by
    intro d hd
    have h6 : 6 < 2 * d 0 + 3 * d 1 := by
      by_contra hle
      rw [not_lt] at hle
      apply hd
      refine Finset.mem_image.mpr ⟨(d 0, d 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
      · ext j; fin_cases j <;> simp [e]
    apply coeff_X_pow_mul_dvd (n := 2 * d 0 + 3 * d 1) (by omega)
    rw [pow_add]
    exact mul_dvd_mul
      (by simpa [← pow_mul, mul_comm 2 (d 0)] using pow_dvd_pow_of_dvd hh0 (d 0))
      (by simpa [← pow_mul, mul_comm 3 (d 1)] using pow_dvd_pow_of_dvd hh1 (d 1))
  have hsum_P : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) :=
    MvPolynomial.as_sum P
  let F : (Fin 2 →₀ ℕ) → ℂ := fun d => P.coeff d * (h0 ^ d 0 * h1 ^ d 1).coeff k
  have hF_eval : (MvPolynomial.aeval ![h0, h1] P).coeff k = ∑ d ∈ P.support, F d := by
    conv_lhs => rw [hsum_P, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    rfl
  rw [hF_eval]
  have hzero_out : ∀ d ∈ P.support, d ∉ S → F d = 0 := fun d _ hd => by
    simp [F, hgt d hd]
  have hzero_not_supp : ∀ d ∈ S, d ∉ P.support → F d = 0 := fun d _ hd => by
    simp [F, MvPolynomial.notMem_support_iff.mp hd]
  have h1' : ∑ d ∈ P.support, F d = ∑ d ∈ P.support ∩ S, F d := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := P.support) (s₂ := S))]
    have : ∑ d ∈ P.support \ (P.support ∩ S), F d = 0 :=
      Finset.sum_eq_zero fun d hd => by
        rw [Finset.mem_sdiff, Finset.mem_inter] at hd
        exact hzero_out d hd.1 (fun hs => hd.2 ⟨hd.1, hs⟩)
    rw [this, zero_add]
  have h2' : ∑ d ∈ S, F d = ∑ d ∈ P.support ∩ S, F d := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := P.support) (s₂ := S))]
    have : ∑ d ∈ S \ (P.support ∩ S), F d = 0 :=
      Finset.sum_eq_zero fun d hd => by
        rw [Finset.mem_sdiff, Finset.mem_inter] at hd
        exact hzero_not_supp d hd.1 (fun hp => hd.2 ⟨hp, hd.1⟩)
    rw [this, zero_add]
  rw [h1', ← h2']
  simp only [S]
  rw [Finset.sum_image (fun a _ b _ hab => he_inj hab)]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp [F, e]

private lemma cusp_vanishing_le_six {P : MvPolynomial (Fin 2) ℂ} {i : ℕ} (hi : i ≤ 6)
    (hf : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3] P ∈
      (Ideal.span {(Polynomial.X : Polynomial ℂ)}) ^ (i + 1)) :
    (MvPolynomial.aeval
      ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3 + Polynomial.X ^ 4] P).coeff i = 0 := by
  have hdvd : (Polynomial.X : Polynomial ℂ) ^ (i + 1) ∣
      MvPolynomial.aeval ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3] P := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
    exact hf
  have hcoeff_f : ∀ k ≤ i,
      (MvPolynomial.aeval
        ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3] P).coeff k = 0 := fun k hk =>
    coeff_X_pow_mul_dvd (Nat.lt_succ_of_le hk) hdvd
  let c : ℕ → ℕ → ℂ := fun a b =>
    P.coeff (Finsupp.equivFunOnFinite.symm ![a, b])
  have hx2 : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ Polynomial.X ^ 2 := dvd_rfl
  have hx3 : (Polynomial.X : Polynomial ℂ) ^ 3 ∣ Polynomial.X ^ 3 := dvd_rfl
  have hx34 : (Polynomial.X : Polynomial ℂ) ^ 3 ∣ Polynomial.X ^ 3 + Polynomial.X ^ 4 :=
    ⟨1 + Polynomial.X, by ring⟩
  have hf_k : ∀ k ≤ 6,
      (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3] P).coeff k =
        ∑ ab ∈ Finset.range 4 ×ˢ Finset.range 3,
          c ab.1 ab.2 *
            (((Polynomial.X : Polynomial ℂ) ^ 2) ^ ab.1 *
              ((Polynomial.X : Polynomial ℂ) ^ 3) ^ ab.2).coeff k :=
    fun k hk => coeff_aeval_trunc_six P (Polynomial.X ^ 2) (Polynomial.X ^ 3) hx2 hx3 hk
  have hg_i :
      (MvPolynomial.aeval
        ![(Polynomial.X : Polynomial ℂ) ^ 2, Polynomial.X ^ 3 + Polynomial.X ^ 4] P).coeff i =
        ∑ ab ∈ Finset.range 4 ×ˢ Finset.range 3,
          c ab.1 ab.2 *
            (((Polynomial.X : Polynomial ℂ) ^ 2) ^ ab.1 *
              ((Polynomial.X : Polynomial ℂ) ^ 3 + Polynomial.X ^ 4) ^ ab.2).coeff i :=
    coeff_aeval_trunc_six P (Polynomial.X ^ 2) (Polynomial.X ^ 3 + Polynomial.X ^ 4) hx2 hx34 hi
  rw [hg_i]
  have hmon_f : ∀ (a b k : ℕ),
      (((Polynomial.X : Polynomial ℂ) ^ 2) ^ a *
        ((Polynomial.X : Polynomial ℂ) ^ 3) ^ b).coeff k =
        if 2 * a + 3 * b = k then 1 else 0 := by
    intro a b k
    rw [← pow_mul, ← pow_mul, ← pow_add, Polynomial.coeff_X_pow]
    simp [eq_comm]
  have h34_pow : ∀ (a b k : ℕ),
      (((Polynomial.X : Polynomial ℂ) ^ 2) ^ a *
        ((Polynomial.X : Polynomial ℂ) ^ 3 + Polynomial.X ^ 4) ^ b).coeff k =
        ∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℂ) * (if 2 * a + 3 * b + j = k then 1 else 0) := by
    intro a b k
    have hpow : (Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℂ) ^ b =
        ∑ j ∈ Finset.range (b + 1),
          (b.choose j : Polynomial ℂ) * Polynomial.X ^ (3 * b + j) := by
      have hfactor : (Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℂ) =
          Polynomial.X ^ 3 * (Polynomial.X + 1) := by ring
      rw [hfactor, mul_pow, ← pow_mul, mul_comm 3 b, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_pow, mul_one]
      rw [pow_add]
      ring
    have hxa : ((Polynomial.X : Polynomial ℂ) ^ 2) ^ a = Polynomial.X ^ (2 * a) := by
      rw [← pow_mul, mul_comm]
    rw [hpow, hxa, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (Polynomial.X ^ (2 * a)) _, mul_assoc, Polynomial.coeff_natCast_mul,
      ← pow_add, Polynomial.coeff_X_pow]
    have hidx : 2 * a + (3 * b + j) = 2 * a + 3 * b + j := by omega
    rw [hidx]
    simp only [eq_comm]
  interval_cases i
  · have h0 := hcoeff_f 0 (by omega)
    rw [hf_k 0 (by omega)] at h0
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h0 ⊢
    norm_num at h0 ⊢
    exact h0
  · simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, h34_pow]
    norm_num
  · have h2 := hcoeff_f 2 (by omega)
    rw [hf_k 2 (by omega)] at h2
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h2 ⊢
    norm_num at h2 ⊢
    exact h2
  · have h3 := hcoeff_f 3 (by omega)
    rw [hf_k 3 (by omega)] at h3
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h3 ⊢
    norm_num at h3 ⊢
    exact h3
  · have h3 := hcoeff_f 3 (by omega)
    have h4 := hcoeff_f 4 (by omega)
    rw [hf_k 3 (by omega)] at h3
    rw [hf_k 4 (by omega)] at h4
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h3 h4 ⊢
    norm_num at h3 h4 ⊢
    linear_combination h3 + h4
  · have h5 := hcoeff_f 5 (by omega)
    rw [hf_k 5 (by omega)] at h5
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h5 ⊢
    norm_num at h5 ⊢
    exact h5
  · have h5 := hcoeff_f 5 (by omega)
    have h6 := hcoeff_f 6 (by omega)
    rw [hf_k 5 (by omega)] at h5
    rw [hf_k 6 (by omega)] at h6
    simp only [Finset.sum_product, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hmon_f, h34_pow] at h5 h6 ⊢
    norm_num at h5 h6 ⊢
    linear_combination h5 + h6

private lemma arcMap_arcCoord {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (f : B →ₐ[ℂ] A) (b : B) (n : ℕ) :
    arcMap f (arcCoord b n) = arcCoord (f b) n := by
  unfold arcMap arcCoord
  erw [Ideal.Quotient.lift_mk]
  simp

private lemma arcMapBased_arcCoord {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (f : B →ₐ[ℂ] A) (m : Ideal A) (b : B) (n : ℕ) :
    arcMapBased f m (arcCoord b n) =
      Ideal.Quotient.mk (Ideal.span {arcIncl A a | a ∈ m}) (arcCoord (f b) n) := by
  simp only [arcMapBased, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, arcMap_arcCoord]

private lemma arcCoord_mul_based {A : Type} [CommRing A] [Algebra ℂ A] (m : Ideal A)
    (a b : A) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {arcIncl A x | x ∈ m}) (arcCoord (a * b) n) =
      ∑ i ∈ Finset.range (n + 1),
        Ideal.Quotient.mk (Ideal.span {arcIncl A x | x ∈ m}) (arcCoord a i) *
        Ideal.Quotient.mk (Ideal.span {arcIncl A x | x ∈ m}) (arcCoord b (n - i)) := by
  have h : MvPolynomial.X (a * b, n) -
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.X (a, i) * MvPolynomial.X (b, n - i) ∈
      arcRel A :=
    Ideal.subset_span (Or.inr ⟨a, b, n, rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum] at h
  have h' : arcCoord (a * b) n =
      ∑ i ∈ Finset.range (n + 1), arcCoord a i * arcCoord b (n - i) := by
    simpa [arcCoord, sub_eq_zero] using h
  rw [h', map_sum]
  simp only [map_mul]

end OMA.P_mo_370169

section
open OMA.S_mo_370169 OMA.P_mo_370169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370169.main) := by
  intro hmain
  let A := Polynomial ℂ
  let B := MvPolynomial (Fin 2) ℂ
  let f : B →ₐ[ℂ] A := MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]
  let m : Ideal A := Ideal.span {Polynomial.X}
  have hm : m.IsMaximal := by
    have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) = m := by
      ext p
      simp [m, Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : ℂ)) :=
      fun c => ⟨Polynomial.C c, Polynomial.eval_C⟩
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hEq : RingHom.ker (arcMapBased f m).toRingHom = arcOrderIdeal f m :=
    @hmain A B _ _ _ _ f m hm
  let y : B := MvPolynomial.X 0
  let z : B := MvPolynomial.X 1
  let Q : ArcRing B :=
    2 * (arcCoord y 2 * arcCoord z 4) - 3 * (arcCoord y 3 * arcCoord z 3)
  have hQ_ker : Q ∈ RingHom.ker (arcMapBased f m).toRingHom := by
    rw [RingHom.mem_ker]
    let u : ℕ → ArcRingBased A m := fun n =>
      Ideal.Quotient.mk (Ideal.span {arcIncl A a | a ∈ m}) (arcCoord (Polynomial.X : A) n)
    have hu0 : u 0 = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.subset_span
      exact ⟨Polynomial.X, Ideal.subset_span rfl, rfl⟩
    have hy_map : ∀ n, arcMapBased f m (arcCoord y n) =
        ∑ i ∈ Finset.range (n + 1), u i * u (n - i) := by
      intro n
      rw [arcMapBased_arcCoord]
      have hfy : f y = Polynomial.X * Polynomial.X := by
        dsimp only [f, y]
        rw [MvPolynomial.aeval_X]
        simp [sq]
      rw [hfy, arcCoord_mul_based]
    have hz_map : ∀ n, arcMapBased f m (arcCoord z n) =
        ∑ i ∈ Finset.range (n + 1),
          u i * ∑ j ∈ Finset.range (n - i + 1), u j * u (n - i - j) := by
      intro n
      rw [arcMapBased_arcCoord]
      have hfz : f z = Polynomial.X * (Polynomial.X * Polynomial.X) := by
        dsimp only [f, z]
        rw [MvPolynomial.aeval_X]
        simp [pow_three]
      rw [hfz, arcCoord_mul_based]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [arcCoord_mul_based]
    have hy2 : arcMapBased f m (arcCoord y 2) = u 1 * u 1 := by
      rw [hy_map 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp [hu0]
      ring
    have hy3 : arcMapBased f m (arcCoord y 3) = u 1 * u 2 + u 2 * u 1 := by
      rw [hy_map 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [hu0]
      ring
    have hz3 : arcMapBased f m (arcCoord z 3) = u 1 * (u 1 * u 1) := by
      rw [hz_map 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [Finset.sum_range_succ, hu0]
      ring
    have hz4 : arcMapBased f m (arcCoord z 4) =
        u 1 * (u 1 * u 2 + u 2 * u 1) + u 2 * (u 1 * u 1) := by
      rw [hz_map 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [Finset.sum_range_succ, hu0]
      ring
    change (arcMapBased f m) (2 * (arcCoord y 2 * arcCoord z 4) -
      3 * (arcCoord y 3 * arcCoord z 3)) = 0
    simp only [map_sub, map_mul, map_ofNat, hy2, hy3, hz3, hz4]
    ring
  rw [hEq] at hQ_ker
  let I7 : Ideal (Polynomial ℂ) := Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 7}
  let R := Polynomial ℂ ⧸ I7
  let T : R := Ideal.Quotient.mk I7 Polynomial.X
  have hT7 : T ^ 7 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let S : PowerSeries R := PowerSeries.C T * PowerSeries.X
  let γ : B →ₐ[ℂ] PowerSeries R := MvPolynomial.aeval ![S ^ 2, S ^ 3 + S ^ 4]
  let Φ : ArcRing B →ₐ[ℂ] R := arcLift γ
  have hΦ_order : arcOrderIdeal f m ≤ RingHom.ker Φ.toRingHom := by
    rw [arcOrderIdeal, Ideal.span_le]
    rintro _ ⟨i, P, hP, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      arcDeriv_iterate_arcIncl, map_smul, arcLift_arcCoord]
    let g : B →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3 + Polynomial.X ^ 4]
    have hγ_eq : γ P = Polynomial.aeval S (g P) := by
      have hcomp : γ = (Polynomial.aeval S).comp g := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j <;> simp [γ, g]
      rw [hcomp, AlgHom.comp_apply]
    rw [hγ_eq, polynomial_aeval_coeff_mul_X]
    by_cases hi : i ≤ 6
    · have hcoeff : (g P).coeff i = 0 := cusp_vanishing_le_six hi hP
      rw [hcoeff, zero_smul, smul_zero]
    · have h7 : 7 ≤ i := by omega
      have hTi : T ^ i = 0 := by
        rw [← Nat.add_sub_cancel' h7, pow_add, hT7, zero_mul]
      rw [hTi, smul_zero, smul_zero]
  have hΦQ : Φ Q = 0 := hΦ_order hQ_ker
  have hγy : ∀ n, PowerSeries.coeff n (γ y) = if n = 2 then T ^ 2 else 0 := by
    intro n
    have hy' : γ y = S ^ 2 := by
      dsimp only [γ, y]
      rw [MvPolynomial.aeval_X]
      rfl
    rw [hy']
    have hS2 : S ^ 2 = PowerSeries.C (T ^ 2) * PowerSeries.X ^ 2 := by
      simp only [S, mul_pow, ← map_pow]
    rw [hS2, PowerSeries.coeff_C_mul_X_pow]
  have hγz : ∀ n, PowerSeries.coeff n (γ z) =
      (if n = 3 then T ^ 3 else 0) + (if n = 4 then T ^ 4 else 0) := by
    intro n
    have hz' : γ z = S ^ 3 + S ^ 4 := by
      dsimp only [γ, z]
      rw [MvPolynomial.aeval_X]
      rfl
    rw [hz', map_add]
    have hS3 : S ^ 3 = PowerSeries.C (T ^ 3) * PowerSeries.X ^ 3 := by
      simp only [S, mul_pow, ← map_pow]
    have hS4 : S ^ 4 = PowerSeries.C (T ^ 4) * PowerSeries.X ^ 4 := by
      simp only [S, mul_pow, ← map_pow]
    rw [hS3, hS4, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  have hΦy2 : Φ (arcCoord y 2) = T ^ 2 := by
    change arcLift γ (arcCoord y 2) = T ^ 2
    rw [arcLift_arcCoord, hγy 2]; simp
  have hΦy3 : Φ (arcCoord y 3) = 0 := by
    change arcLift γ (arcCoord y 3) = 0
    rw [arcLift_arcCoord, hγy 3]; simp
  have hΦz3 : Φ (arcCoord z 3) = T ^ 3 := by
    change arcLift γ (arcCoord z 3) = T ^ 3
    rw [arcLift_arcCoord, hγz 3]; simp
  have hΦz4 : Φ (arcCoord z 4) = T ^ 4 := by
    change arcLift γ (arcCoord z 4) = T ^ 4
    rw [arcLift_arcCoord, hγz 4]; simp
  have hΦQ_val : Φ Q = 2 * T ^ 6 := by
    simp only [Q, map_sub, map_mul, map_ofNat, hΦy2, hΦy3, hΦz3, hΦz4, zero_mul, mul_zero,
      sub_zero]
    rw [← pow_add]
  rw [hΦQ_val] at hΦQ
  have hmk : 2 * T ^ 6 = Ideal.Quotient.mk I7 (2 * Polynomial.X ^ 6) := by
    change 2 * (Ideal.Quotient.mk I7 Polynomial.X) ^ 6 = Ideal.Quotient.mk I7 (2 * Polynomial.X ^ 6)
    rw [map_mul, map_pow, map_ofNat]
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hΦQ
  exact polynomial_X_pow_seven_not_dvd_two_X_pow_six hΦQ

end
