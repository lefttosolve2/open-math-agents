import OMAStatements.S_mo_177153

open OMA.S_mo_177153
open scoped Polynomial BigOperators
open MvPolynomial

namespace SmoothCone

noncomputable def ray {ι : Type*} (v : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ[X] :=
  aeval fun i ↦ Polynomial.C (v i) * Polynomial.X

lemma eval_ray {ι : Type*} (v : ι → ℂ) (p : MvPolynomial ι ℂ) (t : ℂ) :
    (ray v p).eval t = aeval (t • v) p := by
  change (Polynomial.aeval t : ℂ[X] →ₐ[ℂ] ℂ) (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hv : (fun i ↦ (Polynomial.aeval t : ℂ[X] →ₐ[ℂ] ℂ)
      (Polynomial.C (v i) * Polynomial.X)) = t • v := by
    funext i
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [hv]

lemma coeff_zero_ray {ι : Type*} (v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (ray v p).coeff 0 = aeval (0 : ι → ℂ) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_ray, zero_smul]

lemma coeff_one_ray_add {ι : Type*} (v w : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (ray (v + w) p).coeff 1 = (ray v p).coeff 1 + (ray w p).coeff 1 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [ray]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; abel
  | mul_X p i ih =>
    have hc (x : ι → ℂ) :
        (ray x (p * X i)).coeff 1 = aeval (0 : ι → ℂ) p * x i := by
      simp only [map_mul, ray, aeval_X]
      rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      rw [← ray, coeff_zero_ray]
    rw [hc, hc, hc, Pi.add_apply, mul_add]

lemma aeval_scale_homogeneous {ι A : Type*} [CommRing A] [Algebra ℂ A] (x : ι → A) (t : A)
    {p : MvPolynomial ι ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    aeval (fun i ↦ x i * t) p = aeval x p * t ^ d := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [aeval_monomial, aeval_monomial]
  have hdeg : a.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp ha)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply, hdeg, mul_assoc]

lemma ray_homogeneous {ι : Type*} (v : ι → ℂ) {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    ray v p = Polynomial.C (aeval v p) * Polynomial.X ^ d := by
  rw [ray, aeval_scale_homogeneous _ _ hp]
  congr 1
  change aeval (fun i ↦ Polynomial.C (v i)) p =
    (IsScalarTower.toAlgHom ℂ ℂ ℂ[X]) (aeval v p)
  rw [MvPolynomial.comp_aeval_apply]
  rfl

lemma coeff_ray {ι : Type*} (v : ι → ℂ) (p : MvPolynomial ι ℂ) (d : ℕ) :
    (ray v p).coeff d = aeval v (homogeneousComponent d p) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [ray_homogeneous v (homogeneousComponent_isHomogeneous _ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

lemma vanish_homogeneous_component {ι : Type*} {V : Set (ι → ℂ)}
    (hscale : ∀ v ∈ V, ∀ t : ℂ, t • v ∈ V) {p : MvPolynomial ι ℂ}
    (hp : p ∈ vanishingIdeal ℂ V) (d : ℕ) :
    homogeneousComponent d p ∈ vanishingIdeal ℂ V := by
  intro v hv
  have hz : ray v p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_ray, Polynomial.eval_zero]
    exact hp _ (hscale v hv t)
  rw [← coeff_ray, hz, Polynomial.coeff_zero]

noncomputable def powersOfX : Ideal ℂ[X] := Ideal.span {(Polynomial.X : ℂ[X])}

lemma mod_X_power {q : ℂ[X]} {n : ℕ} :
    Ideal.Quotient.mk (powersOfX ^ n) q = 0 ↔ ∀ k < n, q.coeff k = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, powersOfX, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

lemma factor_pow_nilpotent {R : Type*} [CommRing R] (J : Ideal R)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn : J ^ n ≤ J ^ m))) := by
  refine ⟨n, ?_⟩
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  change ((J ^ m) ^ n).map (Ideal.Quotient.mk (J ^ n)) = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← pow_mul]
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n hm)

set_option maxHeartbeats 1500000 in
lemma tangent_vanish {ι : Type*} (I : Ideal (MvPolynomial ι ℂ))
    [Algebra.FormallySmooth ℂ (MvPolynomial ι ℂ ⧸ I)]
    (v : ι → ℂ) (hv : ∀ q ∈ I, Ideal.Quotient.mk (powersOfX ^ 2) (ray v q) = 0)
    {p : MvPolynomial ι ℂ} (hp : p ∈ I) {d : ℕ} (hd : p.IsHomogeneous d) :
    aeval v p = 0 := by
  have hle : powersOfX ^ (d + 2) ≤ powersOfX ^ 2 := Ideal.pow_le_pow_right (by omega)
  let red : (ℂ[X] ⧸ powersOfX ^ (d + 2)) →ₐ[ℂ] (ℂ[X] ⧸ powersOfX ^ 2) :=
    Ideal.Quotient.factorₐ ℂ hle
  have hsurj : Function.Surjective red :=
    Ideal.Quotient.factor_surjective hle
  have hnil : IsNilpotent (RingHom.ker red.toRingHom) := by
    change IsNilpotent (RingHom.ker (Ideal.Quotient.factor hle))
    exact factor_pow_nilpotent powersOfX (by omega : 0 < 2) (by omega : 2 ≤ d + 2)
  let first : (MvPolynomial ι ℂ ⧸ I) →ₐ[ℂ] (ℂ[X] ⧸ powersOfX ^ 2) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ ℂ _).comp (ray v)) hv
  let lift := Algebra.FormallySmooth.liftOfSurjective first red hsurj hnil
  have hex (i : ι) : ∃ q : ℂ[X],
      Ideal.Quotient.mk (powersOfX ^ (d + 2)) q = lift (Ideal.Quotient.mk I (X i)) :=
    Ideal.Quotient.mk_surjective _
  choose q hq using hex
  have hfirst (i : ι) : Ideal.Quotient.mk (powersOfX ^ 2) (q i) =
      Ideal.Quotient.mk (powersOfX ^ 2) (Polynomial.C (v i) * Polynomial.X) := by
    change red (Ideal.Quotient.mk (powersOfX ^ (d + 2)) (q i)) = _
    rw [hq]
    refine (Algebra.FormallySmooth.liftOfSurjective_apply first red hsurj hnil _).trans ?_
    have hc := AlgHom.congr_fun
      (Ideal.Quotient.liftₐ_comp I ((Ideal.Quotient.mkₐ ℂ _).comp (ray v)) hv) (X i)
    simp only [AlgHom.comp_apply, ray, aeval_X] at hc
    exact hc
  have hdiff (i : ι) :
      ∃ b : ℂ[X], q i = (Polynomial.C (v i) + b * Polynomial.X) * Polynomial.X := by
    have hm : q i - Polynomial.C (v i) * Polynomial.X ∈ powersOfX ^ 2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hfirst, sub_self]
    rw [powersOfX, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
    obtain ⟨b, hb⟩ := hm
    refine ⟨b, ?_⟩
    calc
      q i = (q i - Polynomial.C (v i) * Polynomial.X) + Polynomial.C (v i) * Polynomial.X := by ring
      _ = _ := by rw [hb]; ring
  choose b hb using hdiff
  let w : ι → ℂ[X] := fun i ↦ Polynomial.C (v i) + b i * Polynomial.X
  have hcomp : (Ideal.Quotient.mkₐ ℂ (powersOfX ^ (d + 2))).comp (aeval q) =
      lift.comp (Ideal.Quotient.mkₐ ℂ I) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    change Ideal.Quotient.mk (powersOfX ^ (d + 2)) (q i) = lift (Ideal.Quotient.mk I (X i))
    exact hq i
  have hrel : Ideal.Quotient.mk (powersOfX ^ (d + 2)) (aeval q p) = 0 := by
    change ((Ideal.Quotient.mkₐ ℂ _).comp (aeval q)) p = 0
    rw [hcomp, AlgHom.comp_apply]
    have h : Ideal.Quotient.mkₐ ℂ I p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [h, map_zero]
  have hcoef := mod_X_power.mp hrel d (by omega)
  rw [show q = fun i ↦ w i * Polynomial.X from funext hb, aeval_scale_homogeneous _ _ hd] at hcoef
  have hshift := Polynomial.coeff_mul_X_pow (aeval w p) d 0
  simp only [zero_add] at hshift
  rw [hshift] at hcoef
  -- The coefficient of degree d is the evaluation at the tangent vector.
  have heval : (aeval w p : ℂ[X]).eval 0 = aeval v p := by
    change (Polynomial.aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) (aeval w p) = _
    rw [MvPolynomial.comp_aeval_apply]
    have h : (fun i ↦ (Polynomial.aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) (w i)) = v := by
      funext i
      simp [w, Polynomial.aeval_def]
    rw [h]
  simpa [Polynomial.coeff_zero_eq_eval_zero, heval] using hcoef

end SmoothCone

open SmoothCone

theorem OMA.solution : type_of% @OMA.S_mo_177153.main := by
  intro n V hclosed hlines hsmooth
  let : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ V) := hsmooth
  obtain ⟨D, hd, _, he⟩ := hlines
  have hz : (0 : Fin n → ℂ) ∈ V := by
    obtain ⟨a, ha⟩ := hd
    rw [he]
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, 0, zero_smul _ _⟩⟩
  have hscale (v : Fin n → ℂ) (hv : v ∈ V) (t : ℂ) : t • v ∈ V := by
    rw [he] at hv ⊢
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
    obtain ⟨haD, s, rfl⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨haD, t * s, mul_smul _ _ _⟩⟩
  let I := vanishingIdeal ℂ V
  have add_closed (v w : Fin n → ℂ) (hv : v ∈ V) (hw : w ∈ V) : v + w ∈ V := by
    have hvw : ∀ q ∈ I, Ideal.Quotient.mk (powersOfX ^ 2) (ray (v + w) q) = 0 := by
      intro q hq
      apply mod_X_power.mpr
      intro i hi
      have hzv (x : Fin n → ℂ) (hx : x ∈ V) : ray x q = 0 := by
        apply Polynomial.funext
        intro t
        rw [eval_ray, Polynomial.eval_zero]
        exact hq _ (hscale x hx t)
      interval_cases i
      · rw [coeff_zero_ray]
        exact hq _ hz
      · rw [coeff_one_ray_add, hzv v hv, hzv w hw]
        simp
    rw [hclosed]
    apply mem_zeroLocus_iff.mpr
    intro p hp
    change p ∈ I at hp
    rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    exact tangent_vanish I (v + w) hvw (vanish_homogeneous_component hscale hp d)
      (homogeneousComponent_isHomogeneous d p)
  let W : Submodule ℂ (Fin n → ℂ) :=
    { carrier := V
      add_mem' := fun hv hw ↦ add_closed _ _ hv hw
      zero_mem' := hz
      smul_mem' := fun t v hv ↦ hscale v hv t }
  exact ⟨W, rfl⟩
