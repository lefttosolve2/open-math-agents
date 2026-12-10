import OMAStatements.S_mo_250851
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.MvPolynomial.PDeriv

open OMA.S_mo_250851

namespace OMA.P_mo_250851

section PowerSeriesHelpers

private theorem eq_C_of_derivative_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : PowerSeries A) (hf : PowerSeries.derivative A f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have hk := congrArg (PowerSeries.coeff k) hf
    rw [PowerSeries.coeff_derivative, map_zero] at hk
    have hq : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hinv : ((k : A) + 1) * algebraMap ℚ A (((k : ℚ) + 1)⁻¹) = 1 := by
      have : ((k : ℚ) + 1) * ((k : ℚ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hq
      have hmap := congrArg (algebraMap ℚ A) this
      simpa [map_mul, map_add, map_natCast, map_one] using hmap
    have h0 : PowerSeries.coeff (k + 1) f = 0 := by
      calc
        PowerSeries.coeff (k + 1) f
            = PowerSeries.coeff (k + 1) f * (((k : A) + 1) * algebraMap ℚ A (((k : ℚ) + 1)⁻¹)) := by
              rw [hinv, mul_one]
        _ = (PowerSeries.coeff (k + 1) f * ((k : A) + 1)) * algebraMap ℚ A (((k : ℚ) + 1)⁻¹) := by
              ring
        _ = 0 := by rw [hk, zero_mul]
    simpa [PowerSeries.coeff_C] using h0

private theorem constantCoeff_subst_zero {A : Type*} [CommRing A]
    {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) (f : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.subst u f) = PowerSeries.constantCoeff f := by
  have hhs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  change MvPowerSeries.constantCoeff (PowerSeries.subst u f) = PowerSeries.constantCoeff f
  rw [PowerSeries.constantCoeff_subst hhs f]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (u ^ d) = 0 := by
      rw [map_pow]
      change (PowerSeries.constantCoeff u) ^ d = 0
      rw [hu, zero_pow hd]
    rw [hpow, smul_zero]

private theorem subst_exp_mul_neg {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst (-u) (PowerSeries.exp A) = 1 := by
  have h1 : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have h2 : PowerSeries.HasSubst (-u) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hu])
  have hderiv : PowerSeries.derivative A
      (PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst (-u) (PowerSeries.exp A)) = 0 := by
    rw [Derivation.leibniz, PowerSeries.derivative_subst h1, PowerSeries.derivative_subst h2,
      PowerSeries.derivative_exp, map_neg]
    simp only [smul_eq_mul]
    ring
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst (-u) (PowerSeries.exp A)) = 1 := by
    rw [map_mul, constantCoeff_subst_zero hu, constantCoeff_subst_zero (by simp [hu]),
      PowerSeries.constantCoeff_exp, one_mul]
  rw [eq_C_of_derivative_eq_zero _ hderiv, hconst, map_one]

private theorem subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A]
    {u v : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.subst (u + v) (PowerSeries.exp A) =
      PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst v (PowerSeries.exp A) := by
  have huv : PowerSeries.constantCoeff (u + v) = 0 := by simp [hu, hv]
  have h1 : PowerSeries.HasSubst (u + v) := PowerSeries.HasSubst.of_constantCoeff_zero' huv
  have h2 : PowerSeries.HasSubst (-u) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hu])
  have h3 : PowerSeries.HasSubst (-v) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hv])
  let P := PowerSeries.subst (u + v) (PowerSeries.exp A) *
    (PowerSeries.subst (-u) (PowerSeries.exp A) * PowerSeries.subst (-v) (PowerSeries.exp A))
  have hderiv : PowerSeries.derivative A P = 0 := by
    dsimp only [P]
    rw [Derivation.leibniz, Derivation.leibniz,
      PowerSeries.derivative_subst h1, PowerSeries.derivative_subst h2,
      PowerSeries.derivative_subst h3, PowerSeries.derivative_exp,
      map_add, map_neg, map_neg]
    simp only [smul_eq_mul]
    ring
  have hconst : PowerSeries.constantCoeff P = 1 := by
    dsimp only [P]
    rw [map_mul, map_mul, constantCoeff_subst_zero huv,
      constantCoeff_subst_zero (by simp [hu]), constantCoeff_subst_zero (by simp [hv]),
      PowerSeries.constantCoeff_exp, one_mul, one_mul]
  have hP : P = 1 := by
    rw [eq_C_of_derivative_eq_zero P hderiv, hconst, map_one]
  have hinvu := subst_exp_mul_neg hu
  have hinvv := subst_exp_mul_neg hv
  calc
    PowerSeries.subst (u + v) (PowerSeries.exp A)
        = PowerSeries.subst (u + v) (PowerSeries.exp A) *
            ((PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst (-u) (PowerSeries.exp A)) *
             (PowerSeries.subst v (PowerSeries.exp A) * PowerSeries.subst (-v) (PowerSeries.exp A))) := by
          rw [hinvu, hinvv, one_mul, mul_one]
    _ = P * (PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst v (PowerSeries.exp A)) := by
          dsimp only [P]; ring
    _ = PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst v (PowerSeries.exp A) := by
          rw [hP, one_mul]

private theorem map_exp {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) :
    PowerSeries.map φ.toRingHom (PowerSeries.exp A) = PowerSeries.exp B := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  exact φ.commutes _

private theorem ogfSeries_const : PowerSeries.constantCoeff ogfSeries = 0 := by
  simp [ogfSeries]

end PowerSeriesHelpers

section Part1HopfAndBinomial

private theorem coprod_counit_right (f : MvPolynomial ℕ ℚ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : MvPolynomial ℕ ℚ)))
      (polyCoprod f) = f := by
  let lhs : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : MvPolynomial ℕ ℚ)))).comp polyCoprod
  have h : lhs = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [lhs, polyCoprod]
  exact congrArg (fun φ => φ f) h

private theorem coprod_counit_left (f : MvPolynomial ℕ ℚ) :
    MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial ℕ ℚ)) MvPolynomial.X)
      (polyCoprod f) = f := by
  let lhs : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    (MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial ℕ ℚ)) MvPolynomial.X)).comp polyCoprod
  have h : lhs = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [lhs, polyCoprod]
  exact congrArg (fun φ => φ f) h

private theorem coprod_antipode (f : MvPolynomial ℕ ℚ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun m => polyAntipode (MvPolynomial.X m)))
      (polyCoprod f) = MvPolynomial.C (polyCounit f) := by
  let lhs : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun m => polyAntipode (MvPolynomial.X m)))).comp
      polyCoprod
  let rhs : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    (Algebra.ofId ℚ (MvPolynomial ℕ ℚ)).comp polyCounit
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [lhs, rhs, polyCoprod, polyAntipode, polyCounit]
  exact congrArg (fun φ => φ f) h

private theorem antipode_invol (f : MvPolynomial ℕ ℚ) :
    polyAntipode (polyAntipode f) = f := by
  have h : polyAntipode.comp polyAntipode = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [polyAntipode]
  exact congrArg (fun φ => φ f) h

private theorem coprod_lahPoly (n : ℕ) :
    polyCoprod (lahPoly n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) • (polyInl (lahPoly k) * polyInr (lahPoly (n - k))) := by
  have hhs : PowerSeries.HasSubst ogfSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ogfSeries_const
  have hmap_ogf : PowerSeries.map polyCoprod.toRingHom ogfSeries =
      PowerSeries.map polyInl.toRingHom ogfSeries +
      PowerSeries.map polyInr.toRingHom ogfSeries := by
    ext m
    cases m with
    | zero => rw [map_add, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]; simp [ogfSeries]
    | succ k => simp [ogfSeries, polyCoprod, polyInl, polyInr]
  have hconst_inl : PowerSeries.constantCoeff (PowerSeries.map polyInl.toRingHom ogfSeries) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ogfSeries_const, map_zero]
  have hconst_inr : PowerSeries.constantCoeff (PowerSeries.map polyInr.toRingHom ogfSeries) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ogfSeries_const, map_zero]
  have hseries : PowerSeries.map polyCoprod.toRingHom lahGenSeries =
      PowerSeries.map polyInl.toRingHom lahGenSeries *
      PowerSeries.map polyInr.toRingHom lahGenSeries := by
    unfold lahGenSeries
    have h1 := PowerSeries.map_subst (h := polyCoprod.toRingHom) hhs (PowerSeries.exp (MvPolynomial ℕ ℚ))
    have h2 := PowerSeries.map_subst (h := polyInl.toRingHom) hhs (PowerSeries.exp (MvPolynomial ℕ ℚ))
    have h3 := PowerSeries.map_subst (h := polyInr.toRingHom) hhs (PowerSeries.exp (MvPolynomial ℕ ℚ))
    change PowerSeries.map polyCoprod.toRingHom _ =
      PowerSeries.subst (PowerSeries.map polyCoprod.toRingHom ogfSeries)
        (PowerSeries.map polyCoprod.toRingHom (PowerSeries.exp (MvPolynomial ℕ ℚ))) at h1
    change PowerSeries.map polyInl.toRingHom _ =
      PowerSeries.subst (PowerSeries.map polyInl.toRingHom ogfSeries)
        (PowerSeries.map polyInl.toRingHom (PowerSeries.exp (MvPolynomial ℕ ℚ))) at h2
    change PowerSeries.map polyInr.toRingHom _ =
      PowerSeries.subst (PowerSeries.map polyInr.toRingHom ogfSeries)
        (PowerSeries.map polyInr.toRingHom (PowerSeries.exp (MvPolynomial ℕ ℚ))) at h3
    rw [h1, h2, h3, map_exp polyCoprod, map_exp polyInl, map_exp polyInr, hmap_ogf]
    exact subst_exp_add hconst_inl hconst_inr
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.map polyInl.toRingHom lahGenSeries) *
      PowerSeries.coeff j (PowerSeries.map polyInr.toRingHom lahGenSeries))] at hcoeff
  unfold lahPoly
  rw [map_smul]
  change (n.factorial : ℚ) • polyCoprod.toRingHom (PowerSeries.coeff n lahGenSeries) = _
  rw [hcoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp hk
  have hfac : (n.factorial : ℚ) =
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_smul, map_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, hfac]
  rfl

private theorem coprod_scale (c : ℕ → ℚ) (f : MvPolynomial ℕ ℚ) :
    let sc : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval fun m => c m • MvPolynomial.X m
    let sc2 : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun m => c m • MvPolynomial.X (Sum.inl m))
        (fun m => c m • MvPolynomial.X (Sum.inr m)))
    polyCoprod (sc f) = sc2 (polyCoprod f) := by
  intro sc sc2
  have h : polyCoprod.comp sc = sc2.comp polyCoprod := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [sc, sc2, polyCoprod, smul_add]
  exact congrArg (fun φ => φ f) h

private theorem scale_inl (c : ℕ → ℚ) (f : MvPolynomial ℕ ℚ) :
    let sc : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval fun m => c m • MvPolynomial.X m
    let sc2 : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun m => c m • MvPolynomial.X (Sum.inl m))
        (fun m => c m • MvPolynomial.X (Sum.inr m)))
    sc2 (polyInl f) = polyInl (sc f) := by
  intro sc sc2
  have h : sc2.comp polyInl = polyInl.comp sc := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [sc, sc2, polyInl]
  exact congrArg (fun φ => φ f) h

private theorem scale_inr (c : ℕ → ℚ) (f : MvPolynomial ℕ ℚ) :
    let sc : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval fun m => c m • MvPolynomial.X m
    let sc2 : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun m => c m • MvPolynomial.X (Sum.inl m))
        (fun m => c m • MvPolynomial.X (Sum.inr m)))
    sc2 (polyInr f) = polyInr (sc f) := by
  intro sc sc2
  have h : sc2.comp polyInr = polyInr.comp sc := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [sc, sc2, polyInr]
  exact congrArg (fun φ => φ f) h

private theorem coprod_bellPoly (n : ℕ) :
    polyCoprod (bellPoly n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) • (polyInl (bellPoly k) * polyInr (bellPoly (n - k))) := by
  let c : ℕ → ℚ := fun m => (m.factorial : ℚ)⁻¹
  let sc2 : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
    MvPolynomial.aeval (Sum.elim (fun m => c m • MvPolynomial.X (Sum.inl m))
      (fun m => c m • MvPolynomial.X (Sum.inr m)))
  have h1 := coprod_scale c (lahPoly n)
  dsimp only at h1
  change polyCoprod (bellPoly n) = sc2 (polyCoprod (lahPoly n)) at h1
  rw [h1, coprod_lahPoly n, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_mul, scale_inl c (lahPoly k), scale_inr c (lahPoly (n - k))]
  rfl

private theorem coprod_cipPoly (n : ℕ) :
    polyCoprod (cipPoly n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) • (polyInl (cipPoly k) * polyInr (cipPoly (n - k))) := by
  let c : ℕ → ℚ := fun m => (m : ℚ)⁻¹
  let sc2 : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
    MvPolynomial.aeval (Sum.elim (fun m => c m • MvPolynomial.X (Sum.inl m))
      (fun m => c m • MvPolynomial.X (Sum.inr m)))
  have h1 := coprod_scale c (lahPoly n)
  dsimp only at h1
  change polyCoprod (cipPoly n) = sc2 (polyCoprod (lahPoly n)) at h1
  rw [h1, coprod_lahPoly n, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_mul, scale_inl c (lahPoly k), scale_inr c (lahPoly (n - k))]
  rfl

end Part1HopfAndBinomial

section Part2LoweringOperators

private theorem hopfContract_eq_pderiv (m : ℕ) (f : MvPolynomial ℕ ℚ) :
    hopfContract m f = MvPolynomial.pderiv m f := by
  let evL : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval (Sum.elim (fun k => MvPolynomial.X k) (fun _ => (0 : MvPolynomial ℕ ℚ)))
  change evL (MvPolynomial.pderiv (Sum.inr m) (polyCoprod f)) = MvPolynomial.pderiv m f
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [polyCoprod, evL]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hL : evL (polyCoprod f) = f := coprod_counit_right f
    have hXk : evL (polyCoprod (MvPolynomial.X k)) = MvPolynomial.X k :=
      coprod_counit_right (MvPolynomial.X k)
    have hdx : MvPolynomial.pderiv (Sum.inr m) (polyCoprod (MvPolynomial.X k)) =
        if k = m then 1 else 0 := by
      simp only [polyCoprod, MvPolynomial.aeval_X, map_add, MvPolynomial.pderiv_X]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    have hdx' : MvPolynomial.pderiv m (MvPolynomial.X k : MvPolynomial ℕ ℚ) =
        if k = m then 1 else 0 := by
      rw [MvPolynomial.pderiv_X]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    rw [hL, hXk, hf, hdx, hdx']
    by_cases hkm : k = m <;> simp [hkm]

private theorem evSingle_coeff_zero (m : ℕ) (f : MvPolynomial ℕ ℚ) :
    let ev : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval fun j => if j = m then Polynomial.X else 0
    Polynomial.coeff (ev f) 0 = polyCounit f := by
  intro ev
  induction f using MvPolynomial.induction_on with
  | C r => simp [ev, polyCounit]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, Polynomial.mul_coeff_zero, hf]
    by_cases hkm : k = m <;> simp [ev, polyCounit, hkm]

private theorem evSingle_coeff_one (m : ℕ) (f : MvPolynomial ℕ ℚ) :
    let ev : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval fun j => if j = m then Polynomial.X else 0
    Polynomial.coeff (ev f) 1 = dualPrim m f := by
  intro ev
  induction f using MvPolynomial.induction_on with
  | C r => simp [ev, dualPrim, polyCounit]
  | add f g hf hg =>
    simp only [dualPrim, map_add, Polynomial.coeff_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f k hf =>
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Polynomial.coeff (ev f) i * Polynomial.coeff (ev (MvPolynomial.X k)) j),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self]
    rw [evSingle_coeff_zero m f, hf]
    unfold dualPrim
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    have hXk0 : polyCounit (MvPolynomial.X k) = 0 := by simp [polyCounit]
    rw [hXk0, zero_mul, add_zero, MvPolynomial.pderiv_X]
    by_cases hkm : k = m
    · subst hkm
      simp [ev]
    · simp [ev, hkm]

private theorem dualPrim_lahPoly (m k : ℕ) (hm : 1 ≤ m) :
    dualPrim m (lahPoly k) = if k = m then (m.factorial : ℚ) else 0 := by
  let ev : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval fun j => if j = m then Polynomial.X else 0
  have hhs : PowerSeries.HasSubst ogfSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ogfSeries_const
  let F : PowerSeries (Polynomial ℚ) := PowerSeries.map ev.toRingHom lahGenSeries
  let u : PowerSeries (Polynomial ℚ) := PowerSeries.map ev.toRingHom ogfSeries
  have hu_coeff : ∀ j : ℕ, PowerSeries.coeff j u = if j = m then Polynomial.X else 0 := by
    intro j
    rw [PowerSeries.coeff_map]
    simp only [ogfSeries, PowerSeries.coeff_mk]
    by_cases hj0 : j = 0
    · subst hj0
      have hm0 : (0 : ℕ) ≠ m := by omega
      simp [hm0]
    · simp [hj0, ev, MvPolynomial.aeval_X]
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hu_coeff 0]
    have hm0 : (0 : ℕ) ≠ m := by omega
    simp [hm0]
  have hF_subst : F = PowerSeries.subst u (PowerSeries.exp (Polynomial ℚ)) := by
    dsimp only [F, u]
    unfold lahGenSeries
    have h := PowerSeries.map_subst (h := ev.toRingHom) hhs (PowerSeries.exp (MvPolynomial ℕ ℚ))
    change PowerSeries.map ev.toRingHom _ =
      PowerSeries.subst (PowerSeries.map ev.toRingHom ogfSeries)
        (PowerSeries.map ev.toRingHom (PowerSeries.exp (MvPolynomial ℕ ℚ))) at h
    rw [h, map_exp ev]
  have hF_const : PowerSeries.constantCoeff F = 1 := by
    rw [hF_subst, constantCoeff_subst_zero hu0, PowerSeries.constantCoeff_exp]
  have hF_c0 : ∀ j : ℕ, Polynomial.coeff (PowerSeries.coeff j F) 0 = if j = 0 then 1 else 0 := by
    let ev0 : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
    have hmapF : PowerSeries.map ev0.toRingHom F = 1 := by
      rw [hF_subst]
      have hhs_u : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
      have h := PowerSeries.map_subst (h := ev0.toRingHom) hhs_u (PowerSeries.exp (Polynomial ℚ))
      change PowerSeries.map ev0.toRingHom _ =
        PowerSeries.subst (PowerSeries.map ev0.toRingHom u)
          (PowerSeries.map ev0.toRingHom (PowerSeries.exp (Polynomial ℚ))) at h
      have hu_zero : PowerSeries.map ev0.toRingHom u = 0 := by
        ext j
        rw [PowerSeries.coeff_map, hu_coeff j]
        by_cases hjm : j = m <;> simp [hjm, ev0]
      rw [h, hu_zero, map_exp ev0]
      have hhs0 : PowerSeries.HasSubst (0 : PowerSeries ℚ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (map_zero _)
      have hderiv0 : PowerSeries.derivative ℚ (PowerSeries.subst (0 : PowerSeries ℚ) (PowerSeries.exp ℚ)) = 0 := by
        rw [PowerSeries.derivative_subst hhs0, map_zero, mul_zero]
      rw [eq_C_of_derivative_eq_zero _ hderiv0, constantCoeff_subst_zero (map_zero _),
        PowerSeries.constantCoeff_exp, map_one]
    intro j
    have hj := congrArg (PowerSeries.coeff j) hmapF
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one] at hj
    have hev0 : ∀ p : Polynomial ℚ, ev0.toRingHom p = Polynomial.coeff p 0 := fun p => by
      change Polynomial.eval 0 p = Polynomial.coeff p 0
      exact (Polynomial.coeff_zero_eq_eval_zero p).symm
    rw [hev0] at hj
    exact hj
  have hF_deriv : PowerSeries.derivative (Polynomial ℚ) F = F * PowerSeries.derivative (Polynomial ℚ) u := by
    rw [hF_subst, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hu0),
      PowerSeries.derivative_exp]
  have hdu_coeff : ∀ j : ℕ, PowerSeries.coeff j (PowerSeries.derivative (Polynomial ℚ) u) =
      if j + 1 = m then Polynomial.X * ((j : Polynomial ℚ) + 1) else 0 := by
    intro j
    rw [PowerSeries.coeff_derivative, hu_coeff (j + 1)]
    by_cases hjm : j + 1 = m <;> simp [hjm]
  have hF_c1 : ∀ j : ℕ, Polynomial.coeff (PowerSeries.coeff j F) 1 = if j = m then 1 else 0 := by
    intro j
    cases j with
    | zero =>
      have hm0 : (0 : ℕ) ≠ m := by omega
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hF_const, hm0, Polynomial.coeff_one]
    | succ r =>
      have hr := congrArg (fun S => Polynomial.coeff (PowerSeries.coeff r S) 1) hF_deriv
      have hlhs : Polynomial.coeff (PowerSeries.coeff r (PowerSeries.derivative (Polynomial ℚ) F)) 1 =
          Polynomial.coeff (PowerSeries.coeff (r + 1) F) 1 * ((r : ℚ) + 1) := by
        rw [PowerSeries.coeff_derivative]
        have hC : ((r : Polynomial ℚ) + 1) = Polynomial.C ((r : ℚ) + 1) := by simp
        rw [hC, Polynomial.coeff_mul_C]
      have hrhs : Polynomial.coeff (PowerSeries.coeff r (F * PowerSeries.derivative (Polynomial ℚ) u)) 1 =
          if r + 1 = m then ((r : ℚ) + 1) else 0 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i F * PowerSeries.coeff j (PowerSeries.derivative (Polynomial ℚ) u)),
          Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, hdu_coeff r]
          by_cases hrm : r + 1 = m
          · simp only [hrm, ↓reduceIte]
            have hC : ((r : Polynomial ℚ) + 1) = Polynomial.C ((r : ℚ) + 1) := by simp
            rw [← mul_assoc, hC, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, hF_c0 0, if_pos rfl, one_mul]
          · simp [hrm]
        · intro i hi hi0
          rw [hdu_coeff (r - i)]
          by_cases hrim : r - i + 1 = m
          · simp only [hrim, ↓reduceIte]
            have hC : (((r - i : ℕ) : Polynomial ℚ) + 1) = Polynomial.C (((r - i : ℕ) : ℚ) + 1) := by simp
            rw [← mul_assoc, hC, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, hF_c0 i, if_neg hi0, zero_mul]
          · simp [hrim]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
      rw [hlhs, hrhs] at hr
      have hr0 : ((r : ℚ) + 1) ≠ 0 := by positivity
      by_cases hrm : r + 1 = m
      · simp only [hrm, ↓reduceIte] at hr ⊢
        exact mul_right_cancel₀ hr0 (by simpa using hr)
      · simp only [hrm, ↓reduceIte] at hr ⊢
        exact (mul_eq_zero.mp hr).resolve_right hr0
  have hrel : dualPrim m (lahPoly k) = (k.factorial : ℚ) * Polynomial.coeff (PowerSeries.coeff k F) 1 := by
    rw [← evSingle_coeff_one m (lahPoly k)]
    unfold lahPoly
    rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    congr 2
  rw [hrel, hF_c1 k]
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [hkm]

private theorem pderiv_lahPoly (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    MvPolynomial.pderiv m (lahPoly n) =
      ((n.factorial : ℚ) / ((n - m).factorial : ℚ)) • lahPoly (n - m) := by
  rw [← hopfContract_eq_pderiv]
  unfold hopfContract
  rw [coprod_lahPoly n, map_sum, map_sum]
  let evL : MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval (Sum.elim (fun k => MvPolynomial.X k) (fun _ => (0 : MvPolynomial ℕ ℚ)))
  have hterm : ∀ k : ℕ,
      evL (MvPolynomial.pderiv (Sum.inr m)
        ((n.choose k : ℚ) • (polyInl (lahPoly k) * polyInr (lahPoly (n - k))))) =
      ((n.choose k : ℚ) * dualPrim m (lahPoly (n - k))) • lahPoly k := by
    intro k
    rw [Derivation.map_smul, map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    have hpd_inl : ∀ g : MvPolynomial ℕ ℚ,
        MvPolynomial.pderiv (Sum.inr m) (polyInl g) = 0 := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp [polyInl]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | mul_X a j ha =>
        rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
        have hne : (Sum.inl j : ℕ ⊕ ℕ) ≠ Sum.inr m := Sum.inl_ne_inr
        simp [polyInl, MvPolynomial.pderiv_X, hne]
    have hpd_inr : ∀ g : MvPolynomial ℕ ℚ,
        MvPolynomial.pderiv (Sum.inr m) (polyInr g) = polyInr (MvPolynomial.pderiv m g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp [polyInr]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha]
        simp only [polyInr, MvPolynomial.rename_X, MvPolynomial.pderiv_X]
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm]
    have hev_inl : ∀ g : MvPolynomial ℕ ℚ, evL (polyInl g) = g := by
      intro g
      have h : evL.comp polyInl = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [evL, polyInl]
      exact congrArg (fun φ => φ g) h
    have hev_inr : ∀ g : MvPolynomial ℕ ℚ, evL (polyInr g) = MvPolynomial.C (polyCounit g) := by
      intro g
      have h : evL.comp polyInr = (Algebra.ofId ℚ (MvPolynomial ℕ ℚ)).comp polyCounit := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [evL, polyInr, polyCounit]
      exact congrArg (fun φ => φ g) h
    rw [hpd_inl, map_zero, mul_zero, add_zero, hpd_inr, hev_inl, hev_inr]
    unfold dualPrim
    rw [mul_comm, MvPolynomial.C_mul', smul_smul]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      evL (MvPolynomial.pderiv (Sum.inr m)
        ((n.choose k : ℚ) • (polyInl (lahPoly k) * polyInr (lahPoly (n - k))))) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℚ) * dualPrim m (lahPoly (n - k))) • lahPoly k :=
    Finset.sum_congr rfl fun k _ => hterm k
  change ∑ k ∈ Finset.range (n + 1),
      evL (MvPolynomial.pderiv (Sum.inr m)
        ((n.choose k : ℚ) • (polyInl (lahPoly k) * polyInr (lahPoly (n - k))))) = _
  rw [hsum]
  rw [Finset.sum_eq_single (n - m)]
  · rw [Nat.sub_sub_self hmn, dualPrim_lahPoly m m hm, if_pos rfl]
    have hfac : ((n.choose (n - m) : ℚ) * (m.factorial : ℚ)) =
        (n.factorial : ℚ) / ((n - m).factorial : ℚ) := by
      have h1 : (n.choose (n - m) : ℚ) * ((n - m).factorial : ℚ) * (m.factorial : ℚ) =
          (n.factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n m)
        rw [Nat.sub_sub_self hmn] at h
        exact_mod_cast h
      have hne : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      linarith
    rw [hfac]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [dualPrim_lahPoly m (n - k) hm]
    have hne2 : n - k ≠ m := by omega
    simp [hne2]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private theorem pderiv_scale (c : ℕ → ℚ) (m : ℕ) (f : MvPolynomial ℕ ℚ) :
    let sc : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval fun j => c j • MvPolynomial.X j
    MvPolynomial.pderiv m (sc f) = c m • sc (MvPolynomial.pderiv m f) := by
  intro sc
  induction f using MvPolynomial.induction_on with
  | C r => simp [sc]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, smul_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, smul_add, ha]
    simp only [sc, MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
    by_cases hjm : j = m
    · subst hjm
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    · simp [hjm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private theorem pderiv_bellPoly (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    MvPolynomial.pderiv m (bellPoly n) = (n.choose m : ℚ) • bellPoly (n - m) := by
  unfold bellPoly bellScale
  rw [pderiv_scale (fun j => (j.factorial : ℚ)⁻¹) m (lahPoly n),
    pderiv_lahPoly n m hm hmn, map_smul, smul_smul]
  have hq : (m.factorial : ℚ)⁻¹ * ((n.factorial : ℚ) / ((n - m).factorial : ℚ)) =
      (n.choose m : ℚ) := by
    have hfac : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm0 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    field_simp
    linarith
  rw [hq]

private theorem pderiv_cipPoly (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    MvPolynomial.pderiv m (cipPoly n) =
      ((n.factorial : ℚ) / ((m : ℚ) * ((n - m).factorial : ℚ))) • cipPoly (n - m) := by
  unfold cipPoly cipScale
  rw [pderiv_scale (fun j => (j : ℚ)⁻¹) m (lahPoly n),
    pderiv_lahPoly n m hm hmn, map_smul, smul_smul]
  have hq : (m : ℚ)⁻¹ * ((n.factorial : ℚ) / ((n - m).factorial : ℚ)) =
      (n.factorial : ℚ) / ((m : ℚ) * ((n - m).factorial : ℚ)) := by
    ring
  rw [hq]

end Part2LoweringOperators

section Part3FormalDiffAndAntipode

private theorem coeff_pow_eq_zero_of_lt {g : PowerSeries ℚ}
    (hg : PowerSeries.constantCoeff g = 0) :
    ∀ (d k : ℕ), k < d → PowerSeries.coeff k (g ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g * PowerSeries.coeff j (g ^ d))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg, zero_mul]
    · rw [ih (k - i) (by omega), mul_zero]

private theorem coeff_pow_congr_lt {g₁ g₂ : PowerSeries ℚ}
    (n : ℕ) (heq : ∀ k < n, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ (d k : ℕ), k < n → PowerSeries.coeff k (g₁ ^ d) = PowerSeries.coeff k (g₂ ^ d) := by
  intro d
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g₁ * PowerSeries.coeff j (g₁ ^ d)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g₂ * PowerSeries.coeff j (g₂ ^ d))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [heq i (by omega), ih (k - i) (by omega)]

private theorem coeff_pow_congr_eq_of_ge_two {g₁ g₂ : PowerSeries ℚ}
    (h1 : PowerSeries.constantCoeff g₁ = 0) (h2 : PowerSeries.constantCoeff g₂ = 0)
    (n : ℕ) (heq : ∀ k < n, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂)
    (d : ℕ) (hd : 2 ≤ d) :
    PowerSeries.coeff n (g₁ ^ d) = PowerSeries.coeff n (g₂ ^ d) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hd' : 1 ≤ d' := by omega
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g₁ * PowerSeries.coeff j (g₁ ^ d')),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g₂ * PowerSeries.coeff j (g₂ ^ d'))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        h1, h2, zero_mul, zero_mul]
    · by_cases hin : i = n
      · subst hin
        rw [Nat.sub_self, coeff_pow_eq_zero_of_lt h1 d' 0 (by omega),
          coeff_pow_eq_zero_of_lt h2 d' 0 (by omega), mul_zero, mul_zero]
      · rw [heq i (by omega), coeff_pow_congr_lt n heq d' (n - i) (by omega)]

private theorem coeff_subst_eq_sum {g : PowerSeries ℚ}
    (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst g f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) := by
  have hhs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hhs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    apply hd
    rw [coeff_pow_eq_zero_of_lt hg d n (by omega), smul_zero]

private theorem coeff_subst_diff {f g₁ g₂ : PowerSeries ℚ}
    (hf : IsFormalDiff f)
    (h1 : PowerSeries.constantCoeff g₁ = 0) (h2 : PowerSeries.constantCoeff g₂ = 0)
    (n : ℕ) (hn : 2 ≤ n)
    (heq : ∀ k < n, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    PowerSeries.coeff n (PowerSeries.subst g₁ f) -
      PowerSeries.coeff n (PowerSeries.subst g₂ f) =
      PowerSeries.coeff n g₁ - PowerSeries.coeff n g₂ := by
  rw [coeff_subst_eq_sum h1 f n, coeff_subst_eq_sum h2 f n, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · rw [hf.2, one_mul, one_mul, pow_one, pow_one]
  · intro d hd hd1
    rw [Finset.mem_range] at hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hf.1, zero_mul, zero_mul, sub_self]
    · rw [coeff_pow_congr_eq_of_ge_two h1 h2 n heq d (by omega), sub_self]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private noncomputable def formalRightInvCoeff (f : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let gprev : PowerSeries ℚ :=
      PowerSeries.mk fun k => if _ : k < n + 2 then formalRightInvCoeff f k else 0
    (-(PowerSeries.coeff (n + 2) (PowerSeries.subst gprev f)))

private theorem formalRightInv_exists (f : PowerSeries ℚ) (hf : IsFormalDiff f) :
    ∃ finv : PowerSeries ℚ, IsFormalDiff finv ∧ PowerSeries.subst finv f = PowerSeries.X := by
  let b := formalRightInvCoeff f
  let finv : PowerSeries ℚ := PowerSeries.mk b
  have hb0 : b 0 = 0 := by simp [b, formalRightInvCoeff]
  have hb1 : b 1 = 1 := by simp [b, formalRightInvCoeff]
  have hfinv_const : PowerSeries.constantCoeff finv = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [finv] using hb0
  have hfinv_c1 : PowerSeries.coeff 1 finv = 1 := by
    simpa [finv] using hb1
  refine ⟨finv, ⟨hfinv_const, hfinv_c1⟩, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_zero hfinv_const f, hf.1]
    simp
  | succ m =>
    cases m with
    | zero =>
      rw [coeff_subst_eq_sum hfinv_const f 1, Finset.sum_range_succ, Finset.sum_range_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hf.1, zero_mul, zero_add,
        hf.2, one_mul, pow_one, hfinv_c1]
      simp
    | succ r =>
      let n := r + 2
      have hn : 2 ≤ n := by omega
      let gprev : PowerSeries ℚ := PowerSeries.mk fun k => if k < n then b k else 0
      have hgprev_const : PowerSeries.constantCoeff gprev = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [gprev, hb0]
      have heq : ∀ k < n, PowerSeries.coeff k finv = PowerSeries.coeff k gprev := by
        intro k hk
        simp [finv, gprev, hk]
      have hdiff := coeff_subst_diff hf hfinv_const hgprev_const n hn heq
      have hgn : PowerSeries.coeff n gprev = 0 := by simp [gprev]
      have hbn : PowerSeries.coeff n finv = -PowerSeries.coeff n (PowerSeries.subst gprev f) := by
        simp only [finv, PowerSeries.coeff_mk]
        change formalRightInvCoeff f (r + 2) = _
        rw [formalRightInvCoeff]
        rfl
      rw [hgn, hbn, sub_zero] at hdiff
      have h0 : PowerSeries.coeff n (PowerSeries.subst finv f) = 0 := by linarith
      simpa [n, PowerSeries.coeff_X] using h0

private theorem formalInv_exists_unique (f : PowerSeries ℚ) (hf : IsFormalDiff f) :
    ∃! finv : PowerSeries ℚ,
      IsFormalDiff finv ∧
      PowerSeries.subst finv f = PowerSeries.X ∧
      PowerSeries.subst f finv = PowerSeries.X := by
  obtain ⟨finv, hfinv, hright⟩ := formalRightInv_exists f hf
  obtain ⟨finv2, hfinv2, hright2⟩ := formalRightInv_exists finv hfinv
  have hhs_f : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf.1
  have hhs_finv : PowerSeries.HasSubst finv := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv.1
  have hhs_finv2 : PowerSeries.HasSubst finv2 := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv2.1
  have hf_eq : f = finv2 := by
    calc
      f = PowerSeries.subst PowerSeries.X f := (PowerSeries.X_subst f).symm
      _ = PowerSeries.subst (PowerSeries.subst finv2 finv) f := by rw [hright2]
      _ = PowerSeries.subst finv2 (PowerSeries.subst finv f) := by
            exact (congrFun (PowerSeries.subst_comp_subst hhs_finv hhs_finv2) f).symm
      _ = PowerSeries.subst finv2 PowerSeries.X := by rw [hright]
      _ = finv2 := PowerSeries.subst_X hhs_finv2
  have hleft : PowerSeries.subst f finv = PowerSeries.X := by
    rw [hf_eq]
    exact hright2
  refine ⟨finv, ⟨hfinv, hright, hleft⟩, ?_⟩
  intro finv' ⟨hfinv', hright', _⟩
  have hhs_finv' : PowerSeries.HasSubst finv' := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv'.1
  calc
    finv' = PowerSeries.subst finv' PowerSeries.X := (PowerSeries.subst_X hhs_finv').symm
    _ = PowerSeries.subst finv' (PowerSeries.subst f finv) := by rw [hleft]
    _ = PowerSeries.subst (PowerSeries.subst finv' f) finv := by
          exact congrFun (PowerSeries.subst_comp_subst hhs_f hhs_finv') finv
    _ = PowerSeries.subst PowerSeries.X finv := by rw [hright']
    _ = finv := PowerSeries.X_subst finv

private theorem subst_iter_derivative {f finv g : PowerSeries ℚ}
    (hf : IsFormalDiff f) (hfinv : IsFormalDiff finv)
    (hleft : PowerSeries.subst f finv = PowerSeries.X)
    (hg : g * PowerSeries.derivative ℚ f = 1)
    (u : PowerSeries ℚ) :
    ∀ n : ℕ,
      PowerSeries.subst f ((PowerSeries.derivative ℚ)^[n] (PowerSeries.subst finv u)) =
        (lieDeriv g)^[n] u := by
  have hhs_f : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf.1
  have hhs_finv : PowerSeries.HasSubst finv := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv.1
  intro n
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hcomp := congrFun (PowerSeries.subst_comp_subst hhs_finv hhs_f) u
    change PowerSeries.subst f (PowerSeries.subst finv u) =
      PowerSeries.subst (PowerSeries.subst f finv) u at hcomp
    rw [hcomp, hleft, PowerSeries.X_subst]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hderiv := congrArg (PowerSeries.derivative ℚ) ih
    rw [PowerSeries.derivative_subst hhs_f] at hderiv
    have hmul := congrArg (g * ·) hderiv
    calc
      PowerSeries.subst f ((PowerSeries.derivative ℚ)
            ((PowerSeries.derivative ℚ)^[k] (PowerSeries.subst finv u)))
          = (g * PowerSeries.derivative ℚ f) *
              PowerSeries.subst f ((PowerSeries.derivative ℚ)
                ((PowerSeries.derivative ℚ)^[k] (PowerSeries.subst finv u))) := by
            rw [hg, one_mul]
      _ = g * (PowerSeries.subst f ((PowerSeries.derivative ℚ)
              ((PowerSeries.derivative ℚ)^[k] (PowerSeries.subst finv u))) *
            PowerSeries.derivative ℚ f) := by ring
      _ = g * PowerSeries.derivative ℚ ((lieDeriv g)^[k] u) := hmul
      _ = lieDeriv g ((lieDeriv g)^[k] u) := rfl

private theorem coeff_iter_derivative (n : ℕ) :
    ∀ (k : ℕ) (w : PowerSeries ℚ),
      (k.factorial : ℚ) * PowerSeries.coeff k ((PowerSeries.derivative ℚ)^[n] w) =
        ((k + n).factorial : ℚ) * PowerSeries.coeff (k + n) w := by
  induction n with
  | zero => intro k w; simp
  | succ m ih =>
    intro k w
    rw [Function.iterate_succ_apply']
    rw [PowerSeries.coeff_derivative]
    have h1 := ih (k + 1) w
    have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hadd : k + 1 + m = k + (m + 1) := by omega
    rw [hadd] at h1
    calc
      (k.factorial : ℚ) * (PowerSeries.coeff (k + 1) ((PowerSeries.derivative ℚ)^[m] w) * ((k : ℚ) + 1))
          = (((k : ℚ) + 1) * (k.factorial : ℚ)) *
              PowerSeries.coeff (k + 1) ((PowerSeries.derivative ℚ)^[m] w) := by ring
      _ = ((k + 1).factorial : ℚ) *
            PowerSeries.coeff (k + 1) ((PowerSeries.derivative ℚ)^[m] w) := by rw [← hfac]
      _ = ((k + (m + 1)).factorial : ℚ) * PowerSeries.coeff (k + (m + 1)) w := h1

private theorem lieDeriv_iter_constantCoeff {f finv g : PowerSeries ℚ}
    (hf : IsFormalDiff f) (hfinv : IsFormalDiff finv)
    (hleft : PowerSeries.subst f finv = PowerSeries.X)
    (hg : g * PowerSeries.derivative ℚ f = 1)
    (u : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.constantCoeff ((lieDeriv g)^[n] u) =
      (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.subst finv u) := by
  rw [← subst_iter_derivative hf hfinv hleft hg u n, constantCoeff_subst_zero hf.1]
  have h := coeff_iter_derivative n 0 (PowerSeries.subst finv u)
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h

private theorem formalGroupLaw_props {f finv : PowerSeries ℚ}
    (hf : IsFormalDiff f) (hfinv : IsFormalDiff finv)
    (hright : PowerSeries.subst finv f = PowerSeries.X)
    (hleft : PowerSeries.subst f finv = PowerSeries.X)
    {x y z : PowerSeries ℚ}
    (hx : PowerSeries.constantCoeff x = 0)
    (hy : PowerSeries.constantCoeff y = 0)
    (hz : PowerSeries.constantCoeff z = 0) :
    formalGroupLaw f finv (formalGroupLaw f finv x y) z =
      formalGroupLaw f finv x (formalGroupLaw f finv y z) ∧
    formalGroupLaw f finv x 0 = x ∧
    formalGroupLaw f finv 0 y = y ∧
    PowerSeries.subst (formalGroupLaw f finv x y) f =
      PowerSeries.subst x f + PowerSeries.subst y f := by
  have hhs_f : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf.1
  have hhs_finv : PowerSeries.HasSubst finv := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv.1
  have hfx0 : PowerSeries.constantCoeff (PowerSeries.subst x f) = 0 := by
    rw [constantCoeff_subst_zero hx, hf.1]
  have hfy0 : PowerSeries.constantCoeff (PowerSeries.subst y f) = 0 := by
    rw [constantCoeff_subst_zero hy, hf.1]
  have hfz0 : PowerSeries.constantCoeff (PowerSeries.subst z f) = 0 := by
    rw [constantCoeff_subst_zero hz, hf.1]
  have hlin : ∀ a b : PowerSeries ℚ,
      PowerSeries.constantCoeff a = 0 → PowerSeries.constantCoeff b = 0 →
      PowerSeries.subst (formalGroupLaw f finv a b) f =
        PowerSeries.subst a f + PowerSeries.subst b f := by
    intro a b ha hb
    unfold formalGroupLaw
    have hsum0 : PowerSeries.constantCoeff (PowerSeries.subst a f + PowerSeries.subst b f) = 0 := by
      rw [map_add, constantCoeff_subst_zero ha, constantCoeff_subst_zero hb, hf.1, add_zero]
    have hhs_s : PowerSeries.HasSubst (PowerSeries.subst a f + PowerSeries.subst b f) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' hsum0
    have hcomp := congrFun (PowerSeries.subst_comp_subst hhs_finv hhs_s) f
    change PowerSeries.subst (PowerSeries.subst a f + PowerSeries.subst b f)
      (PowerSeries.subst finv f) =
      PowerSeries.subst (PowerSeries.subst (PowerSeries.subst a f + PowerSeries.subst b f) finv) f at hcomp
    rw [← hcomp, hright, PowerSeries.subst_X hhs_s]
  have h0f : PowerSeries.subst (0 : PowerSeries ℚ) f = 0 := by
    have hhs0 : PowerSeries.HasSubst (0 : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (map_zero _)
    ext n
    rw [coeff_subst_eq_sum (map_zero _) f n]
    refine Finset.sum_eq_zero fun d _ => ?_
    cases d with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hf.1, zero_mul]
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), map_zero, mul_zero]
  have hlin_xy := hlin x y hx hy
  have hlin_yz := hlin y z hy hz
  refine ⟨?_, ?_, ?_, hlin_xy⟩
  · change PowerSeries.subst (PowerSeries.subst (formalGroupLaw f finv x y) f + PowerSeries.subst z f) finv =
      PowerSeries.subst (PowerSeries.subst x f + PowerSeries.subst (formalGroupLaw f finv y z) f) finv
    rw [hlin_xy, hlin_yz, add_assoc]
  · unfold formalGroupLaw
    rw [h0f, add_zero]
    have hhs_x : PowerSeries.HasSubst x := PowerSeries.HasSubst.of_constantCoeff_zero' hx
    have hcomp := congrFun (PowerSeries.subst_comp_subst hhs_f hhs_x) finv
    change PowerSeries.subst x (PowerSeries.subst f finv) =
      PowerSeries.subst (PowerSeries.subst x f) finv at hcomp
    rw [← hcomp, hleft, PowerSeries.subst_X hhs_x]
  · unfold formalGroupLaw
    rw [h0f, zero_add]
    have hhs_y : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero' hy
    have hcomp := congrFun (PowerSeries.subst_comp_subst hhs_f hhs_y) finv
    change PowerSeries.subst y (PowerSeries.subst f finv) =
      PowerSeries.subst (PowerSeries.subst y f) finv at hcomp
    rw [← hcomp, hleft, PowerSeries.subst_X hhs_y]

end Part3FormalDiffAndAntipode

end OMA.P_mo_250851

theorem OMA.solution : type_of% @OMA.S_mo_250851.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨OMA.P_mo_250851.coprod_counit_right,
      OMA.P_mo_250851.coprod_counit_left,
      OMA.P_mo_250851.coprod_antipode,
      OMA.P_mo_250851.antipode_invol,
      OMA.P_mo_250851.coprod_lahPoly,
      OMA.P_mo_250851.coprod_bellPoly,
      OMA.P_mo_250851.coprod_cipPoly⟩
  · exact ⟨OMA.P_mo_250851.hopfContract_eq_pderiv,
      OMA.P_mo_250851.dualPrim_lahPoly,
      OMA.P_mo_250851.pderiv_lahPoly,
      OMA.P_mo_250851.pderiv_bellPoly,
      OMA.P_mo_250851.pderiv_cipPoly⟩
  · intro f hf
    refine ⟨OMA.P_mo_250851.formalInv_exists_unique f hf, ?_⟩
    intro finv g hfinv hright hleft hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      unfold OMA.S_mo_250851.lieDeriv
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    · unfold OMA.S_mo_250851.lieDeriv
      exact hg
    · intro u n
      exact OMA.P_mo_250851.lieDeriv_iter_constantCoeff hf hfinv hleft hg u n
    · intro n
      have h := OMA.P_mo_250851.lieDeriv_iter_constantCoeff hf hfinv hleft hg PowerSeries.X n
      have hhs : PowerSeries.HasSubst finv := PowerSeries.HasSubst.of_constantCoeff_zero' hfinv.1
      rw [PowerSeries.subst_X hhs] at h
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [h, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    · intro x y z hx hy hz
      exact OMA.P_mo_250851.formalGroupLaw_props hf hfinv hright hleft hx hy hz
