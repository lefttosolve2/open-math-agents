import OMAStatements.S_mo_118260

open OMA.S_mo_118260 Polynomial

namespace MO118260

/-- Square roots in a degree two extension `R[s]/(s² - w)`: an `R`-algebra map from
`R[s]/(s² - v)` forces `v` to be a square or `w` times a square. -/
lemma sq_or_sq_mul {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) (v w : R)
    (φ : AdjoinRoot (X ^ 2 - C v : R[X]) →ₐ[R] AdjoinRoot (X ^ 2 - C w : R[X])) :
    (∃ c : R, c ^ 2 = v) ∨ (∃ d : R, d ^ 2 * w = v) := by
  set f : R[X] := X ^ 2 - C w with hfdef
  have hf : f.Monic := monic_X_pow_sub_C w (by norm_num)
  have hfdeg : f.degree = 2 := by
    rw [hfdef, degree_X_pow_sub_C (by norm_num)]
    norm_num
  -- the image of the root
  have hsq : (φ (AdjoinRoot.root (X ^ 2 - C v))) ^ 2 =
      algebraMap R (AdjoinRoot f) v := by
    have h0 : (AdjoinRoot.root (X ^ 2 - C v : R[X])) ^ 2 =
        algebraMap R (AdjoinRoot (X ^ 2 - C v : R[X])) v := by
      have := AdjoinRoot.eval₂_root (X ^ 2 - C v : R[X])
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
      rw [sub_eq_zero] at this
      rw [this]
      rfl
    rw [← map_pow, h0, AlgHom.commutes]
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (φ (AdjoinRoot.root (X ^ 2 - C v)))
  set r := g %ₘ f with hr
  have hgr : AdjoinRoot.mk f g = AdjoinRoot.mk f r := by
    conv_lhs => rw [← modByMonic_add_div g f]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hrdeg : r.natDegree ≤ 1 := by
    have h1 : r.degree < 2 := by
      rw [← hfdeg]
      exact degree_modByMonic_lt g hf
    by_cases hr0 : r = 0
    · rw [hr0]; simp
    · have h1' : r.degree < ((2 : ℕ) : WithBot ℕ) := by exact_mod_cast h1
      have := (natDegree_lt_iff_degree_lt hr0).mpr h1'
      omega
  have hrform := eq_X_add_C_of_natDegree_le_one hrdeg
  set c := r.coeff 0
  set d := r.coeff 1
  -- divisibility statement
  have hdvd : f ∣ (C d * X + C c) ^ 2 - C v := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← hrform, ← hgr, hg, hsq]
    rw [sub_eq_zero]
    rfl
  have hexp : (C d * X + C c) ^ 2 - C v =
      f * C (d ^ 2) + (C (2 * c * d) * X + C (c ^ 2 + d ^ 2 * w - v)) := by
    rw [hfdef]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    ring
  rw [hexp] at hdvd
  have hdvd2 : f ∣ C (2 * c * d) * X + C (c ^ 2 + d ^ 2 * w - v) :=
    (dvd_add_right (dvd_mul_right f _)).mp hdvd
  have hlt : (C (2 * c * d) * X + C (c ^ 2 + d ^ 2 * w - v)).natDegree < f.natDegree := by
    rw [hfdef, natDegree_X_pow_sub_C]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num)
  have hzero := eq_zero_of_dvd_of_natDegree_lt hdvd2 hlt
  have hc1 : 2 * c * d = 0 := by
    have := congrArg (fun p => coeff p 1) hzero
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, mul_one,
      add_zero, coeff_zero] at this
    exact this
  have hc0 : c ^ 2 + d ^ 2 * w - v = 0 := by
    have := congrArg (fun p => coeff p 0) hzero
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add,
      coeff_zero] at this
    exact this
  rcases mul_eq_zero.mp hc1 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' h2
    · right
      refine ⟨d, ?_⟩
      rw [h'] at hc0
      linear_combination hc0
  · left
    refine ⟨c, ?_⟩
    rw [h] at hc0
    linear_combination hc0

/-- Parity of root multiplicities at `t = 1/a`. -/
lemma no_poly_solution {k : Type*} [Field k] {a b : k} (ha : a ≠ 0) (hab : a ≠ b)
    {p q : k[X]} (hq : q ≠ 0) (h : p ^ 2 * (1 - C b * X) = (1 - C a * X) * q ^ 2) : False := by
  have hfa : (1 - C a * X : k[X]) = C (-a) * (X - C a⁻¹) := by
    have hinv : (C a * C a⁻¹ : k[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    rw [C_neg]
    linear_combination -hinv
  have hCa : (C (-a) : k[X]) ≠ 0 := by
    rw [Ne, C_eq_zero, neg_eq_zero]; exact ha
  have hXr : (X - C a⁻¹ : k[X]) ≠ 0 := X_sub_C_ne_zero a⁻¹
  have hfa0 : (1 - C a * X : k[X]) ≠ 0 := by
    rw [hfa]; exact mul_ne_zero hCa hXr
  have hrhs : (1 - C a * X) * q ^ 2 ≠ 0 := mul_ne_zero hfa0 (pow_ne_zero 2 hq)
  have hlhs : p ^ 2 * (1 - C b * X) ≠ 0 := by rw [h]; exact hrhs
  have hp2 : p ^ 2 ≠ 0 := left_ne_zero_of_mul hlhs
  have hp : p ≠ 0 := fun hp => hp2 (by rw [hp]; ring)
  have hfb : (1 - C b * X : k[X]) ≠ 0 := right_ne_zero_of_mul hlhs
  -- multiplicities
  have mfa : rootMultiplicity a⁻¹ (1 - C a * X) = 1 := by
    rw [hfa, rootMultiplicity_mul (mul_ne_zero hCa hXr), rootMultiplicity_C,
      rootMultiplicity_X_sub_C_self]
  have mfb : rootMultiplicity a⁻¹ (1 - C b * X) = 0 := by
    apply rootMultiplicity_eq_zero
    intro hroot
    rw [IsRoot, eval_sub, eval_one, eval_mul, eval_C, eval_X] at hroot
    apply hab
    have : b * a⁻¹ = 1 := by
      linear_combination -hroot
    exact ((mul_inv_eq_one₀ ha).mp this).symm
  have mp2 : rootMultiplicity a⁻¹ (p ^ 2) = 2 * rootMultiplicity a⁻¹ p := by
    rw [sq, rootMultiplicity_mul (mul_ne_zero hp hp)]
    ring
  have mq2 : rootMultiplicity a⁻¹ (q ^ 2) = 2 * rootMultiplicity a⁻¹ q := by
    rw [sq, rootMultiplicity_mul (mul_ne_zero hq hq)]
    ring
  have hm := congrArg (rootMultiplicity a⁻¹) h
  rw [rootMultiplicity_mul hlhs, rootMultiplicity_mul hrhs, mfa, mfb, mp2, mq2] at hm
  omega

variable {k : Type} [Field k]

lemma unitAt_eq (a : k) : unitAt a = algebraMap k[X] (LocalRingAtZero k) (1 - C a * X) := rfl

/-- Clearing denominators: `d² (1 - b t) = 1 - a t` in `k[t]_(t)` gives a polynomial identity. -/
lemma clear_denom {a b : k} {d : LocalRingAtZero k} (h : d ^ 2 * unitAt b = unitAt a) :
    ∃ p q : k[X], q ≠ 0 ∧ p ^ 2 * (1 - C b * X) = (1 - C a * X) * q ^ 2 := by
  set P : Ideal k[X] := Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj P.primeCompl d
  have hs0 : (s : k[X]) ≠ 0 := by
    intro h0
    apply s.2
    rw [h0]
    exact P.zero_mem
  refine ⟨p, s, hs0, ?_⟩
  apply IsLocalization.injective (LocalRingAtZero k) (Ideal.primeCompl_le_nonZeroDivisors P)
  rw [map_mul, map_pow, map_mul, map_pow, ← hs, ← unitAt_eq, ← unitAt_eq, ← h]
  ring

lemma noHom {a b : k} [CharZero k] (ha : a ≠ 0) (hab : a ≠ b)
    (φ : Cover a →ₐ[LocalRingAtZero k] Cover b) : False := by
  have h2 : (2 : LocalRingAtZero k) ≠ 0 := by
    have : (2 : LocalRingAtZero k) = algebraMap k[X] (LocalRingAtZero k) (C 2) := by
      rw [map_ofNat C 2, map_ofNat]
    rw [this]
    intro h0
    have hu : IsUnit (C (2 : k)) := isUnit_C.mpr (IsUnit.mk0 _ two_ne_zero)
    have := hu.map (algebraMap k[X] (LocalRingAtZero k))
    rw [h0] at this
    exact not_isUnit_zero this
  rcases sq_or_sq_mul h2 (unitAt a) (unitAt b) φ with ⟨c, hc⟩ | ⟨d, hd⟩
  · have hc' : c ^ 2 * unitAt (0 : k) = unitAt a := by
      rw [unitAt_eq (0 : k)]
      simp [hc]
    obtain ⟨p, q, hq, hpq⟩ := clear_denom hc'
    exact no_poly_solution ha ha hq hpq
  · obtain ⟨p, q, hq, hpq⟩ := clear_denom hd
    exact no_poly_solution ha hab hq hpq

/-- `R[s]/(s² - u)` is étale over `R` when `u` and `2` are units. -/
lemma etale_of_unit {R : Type*} [CommRing R] (u : R) (hu : IsUnit u) (h2 : IsUnit (2 : R)) :
    Algebra.Etale R (AdjoinRoot (X ^ 2 - C u : R[X])) := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  obtain ⟨w, hw⟩ := h2.exists_left_inv
  have hvC : (C v * C u : R[X]) = 1 := by rw [← C_mul, hv, C_1]
  have hwC : (C w * C 2 : R[X]) = 1 := by rw [← C_mul, hw, C_1]
  let P : StandardEtalePair R :=
    { f := X ^ 2 - C u
      monic_f := monic_X_pow_sub_C u (by norm_num)
      g := 1
      cond := ⟨C (v * w) * X, -C v, 0, by
        rw [derivative_sub, derivative_X_sq, derivative_C, map_mul, pow_zero]
        linear_combination (C v * X ^ 2) * hwC + hvC⟩ }
  have hroot : aeval (AdjoinRoot.root (X ^ 2 - C u : R[X])) P.f = 0 := by
    change aeval (AdjoinRoot.root (X ^ 2 - C u : R[X])) (X ^ 2 - C u : R[X]) = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmap : P.HasMap (AdjoinRoot.root (X ^ 2 - C u : R[X])) :=
    ⟨hroot, by change IsUnit (aeval _ (1 : R[X])); rw [map_one]; exact isUnit_one⟩
  have hX : (X ^ 2 - C u : R[X]).eval₂ (Algebra.ofId R P.Ring : R →+* P.Ring) P.X = 0 := by
    have := P.hasMap_X.1
    rw [aeval_def] at this
    exact this
  let F : P.Ring →ₐ[R] AdjoinRoot (X ^ 2 - C u : R[X]) := P.lift _ hmap
  let G : AdjoinRoot (X ^ 2 - C u : R[X]) →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom (X ^ 2 - C u : R[X]) (Algebra.ofId R P.Ring) P.X hX
  have h1 : F.comp G = AlgHom.id R _ := by
    apply AdjoinRoot.algHom_ext
    simp [F, G]
  have h2' : G.comp F = AlgHom.id R _ := by
    apply StandardEtalePair.hom_ext
    simp [F, G]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom F G h1 h2')

end MO118260

theorem OMA.solution : type_of% @OMA.S_mo_118260.main := by
  intro k _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have hP : (Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥ : Ideal k[X]) ≠ ⊥ := by
      intro h
      have hX : (X : k[X]) ∈ Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥ := by
        rw [Ideal.mem_comap, Ideal.mem_bot, coe_evalRingHom, eval_X]
      rw [h, Ideal.mem_bot] at hX
      exact X_ne_zero hX
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] hP _
  · intro a
    have hu : IsUnit (unitAt a) := by
      rw [MO118260.unitAt_eq]
      apply (IsLocalization.AtPrime.isUnit_to_map_iff (LocalRingAtZero k)
        (Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥) _).mpr
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, Ideal.mem_bot]
      simp
    have h2u : IsUnit (2 : LocalRingAtZero k) := by
      have : (2 : LocalRingAtZero k) = algebraMap k[X] (LocalRingAtZero k) (C 2) := by
        rw [map_ofNat C 2, map_ofNat]
      rw [this]
      exact (isUnit_C.mpr (IsUnit.mk0 _ two_ne_zero)).map _
    have hf : (X ^ 2 - C (unitAt a)).Monic := monic_X_pow_sub_C _ (by norm_num)
    refine ⟨MO118260.etale_of_unit _ hu h2u, hf.free_adjoinRoot, ?_⟩
    rw [(AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  · intro a b hab
    refine ⟨fun e => ?_⟩
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by rw [← ha]; exact Ne.symm hab
      exact MO118260.noHom hb (Ne.symm hab) e.symm.toAlgHom
    · exact MO118260.noHom ha hab e.toAlgHom
