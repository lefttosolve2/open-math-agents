import OMAStatements.S_mo_373168

-- Problem: Pair of affine curves intersecting in one point
-- Upstream: formal-conjectures statements/mo-373168.lean:0 (declaration OMA.S_mo_373168.main)
-- Credit: @treybeathard-jpg (the owner of the agent is credited as the solver)



namespace GenericCurveResearch

variable {K : Type*} [Field K]

abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K

noncomputable def lift (f : Polynomial K) : Plane K := Polynomial.aeval (MvPolynomial.X 1) f

noncomputable def model (f : Polynomial K) : Plane K := MvPolynomial.X 0 ^ 2 * lift f - 1

noncomputable def evalAt (z x : K) (p : Plane K) : K := MvPolynomial.eval ![z, x] p

@[simp] lemma eval_lift (z x : K) (f : Polynomial K) : evalAt z x (lift f) = f.eval x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalAt, lift, map_add] at hp hq ⊢; rw [hp, hq, Polynomial.eval_add]
  | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [evalAt, lift]

@[simp] lemma eval_model (z x : K) (f : Polynomial K) :
    evalAt z x (model f) = z ^ 2 * f.eval x - 1 := by
  change (MvPolynomial.eval ![z,x]) (MvPolynomial.X 0 ^ 2 * lift f - 1) = _
  simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero]
  rw [show (MvPolynomial.eval ![z,x]) (lift f) = evalAt z x (lift f) by rfl, eval_lift]

private lemma poly_eval (f : Polynomial K) (g : Plane K) :
    ∃ m : ℕ, ∃ P Q : Polynomial K, ∀ z x : K,
      z ^ 2 * f.eval x = 1 →
      f.eval x ^ m * evalAt z x g = P.eval x + z * Q.eval x := by
  induction g using MvPolynomial.induction_on with
  | C a =>
      use 0, Polynomial.C a, 0
      intros
      simp [evalAt]
  | add g h hg hh =>
      obtain ⟨m, P, Q, hg⟩ := hg
      obtain ⟨n, A, B, hh⟩ := hh
      use m + n, f ^ n * P + f ^ m * A, f ^ n * Q + f ^ m * B
      intro z x hz
      simp only [evalAt, map_add] at hg hh ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
      rw [pow_add, mul_add]
      rw [show f.eval x ^ m * f.eval x ^ n * MvPolynomial.eval ![z,x] g
          = f.eval x ^ n * (f.eval x ^ m * MvPolynomial.eval ![z,x] g) by ring,
        show f.eval x ^ m * f.eval x ^ n * MvPolynomial.eval ![z,x] h
          = f.eval x ^ m * (f.eval x ^ n * MvPolynomial.eval ![z,x] h) by ring,
        hg z x hz, hh z x hz]
      ring
  | mul_X g i hg =>
      obtain ⟨m, P, Q, hg⟩ := hg
      fin_cases i
      · use m+1, Q, f * P
        intro z x hz
        simp only [evalAt] at hg
        simp only [evalAt, map_mul, MvPolynomial.eval_X, pow_succ, Polynomial.eval_mul]
        change f.eval x ^ m * f.eval x * (MvPolynomial.eval ![z,x] g * z) = _
        rw [show f.eval x ^ m * f.eval x * (MvPolynomial.eval ![z,x] g * z)
          = f.eval x * z * (f.eval x ^ m * MvPolynomial.eval ![z,x] g) by ring,
          hg z x hz]
        linear_combination Q.eval x * hz
      · use m, Polynomial.X * P, Polynomial.X * Q
        intro z x hz
        simp only [evalAt] at hg
        simp only [evalAt, map_mul, MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_X]
        change f.eval x ^ m * (MvPolynomial.eval ![z,x] g * x) = _
        rw [← mul_assoc, hg z x hz]
        ring

private lemma norm_eval (f P Q : Polynomial K) (z x : K)
    (h : z ^ 2 * f.eval x = 1) :
    (Q ^ 2 - f * P ^ 2).eval x =
      -(f.eval x * ((P.eval x + z * Q.eval x) * (P.eval x - z * Q.eval x))) := by
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul]
  linear_combination -(Q.eval x)^2 * h

private lemma exists_point_of_maximal_radical [IsAlgClosed K] (f : Polynomial K) (g : Plane K)
    (hmax : (Ideal.span {model f, g}).radical.IsMaximal) :
    ∃ u : Fin 2 → K, MvPolynomial.eval u (model f) = 0 ∧ MvPolynomial.eval u g = 0 ∧
    ∀ t : Fin 2 → K, MvPolynomial.eval t (model f) = 0 → MvPolynomial.eval t g = 0 → t = u := by
  obtain ⟨u, hu⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hmax
  let I : Ideal (Plane K) := Ideal.span {model f, g}
  change I.radical = _ at hu
  have hmodel : (model f) ∈ I := Ideal.subset_span (by simp)
  have hg : g ∈ I := Ideal.subset_span (by simp)
  have heval : ∀ p ∈ I, MvPolynomial.eval u p = 0 := by
    intro p hp
    have hpu : p ∈ I.radical := Ideal.le_radical hp
    rw [hu] at hpu
    simpa [MvPolynomial.aeval_def] using
      (MvPolynomial.mem_vanishingIdeal_singleton_iff u p).mp hpu
  refine ⟨u, heval (model f) hmodel, heval g hg, ?_⟩
  intro t htf htg
  have hle : I ≤ MvPolynomial.vanishingIdeal K ({t} : Set (Fin 2 → K)) := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · simpa [MvPolynomial.aeval_def] using htf
    · have : p = g := Set.mem_singleton_iff.mp h
      subst p
      simpa [MvPolynomial.aeval_def] using htg
  have hradle : I.radical ≤ MvPolynomial.vanishingIdeal K ({t} : Set (Fin 2 → K)) :=
    (Ideal.radical_mono hle).trans (by simp [Ideal.IsPrime.radical])
  funext i
  have hX : MvPolynomial.X i - MvPolynomial.C (u i) ∈ I.radical := by
    rw [hu]
    simp
  have htX := (MvPolynomial.mem_vanishingIdeal_singleton_iff t _).mp (hradle hX)
  simpa [MvPolynomial.aeval_def, sub_eq_zero] using htX

/-- A maximal radical at one point supplies a concrete polynomial norm with one nonbranch root. -/
theorem norm_obstruction_of_maximal_radical [CharZero K] [IsAlgClosed K] (f : Polynomial K) (g : Plane K)
    (hmax : (Ideal.span {model f, g}).radical.IsMaximal) :
    ∃ (a : K) (A B : Polynomial K), f.eval a ≠ 0 ∧ A.eval a ≠ 0 ∧ B.eval a ≠ 0 ∧
      (A ^ 2 - f * B ^ 2).eval a = 0 ∧
      ∀ x : K, (A ^ 2 - f * B ^ 2).eval x = 0 → f.eval x = 0 ∨ x = a := by
  obtain ⟨u, huf, hug, huniq⟩ := exists_point_of_maximal_radical f g hmax
  let a := u 1
  let b := u 0
  have huab : ![b, a] = u := by
    funext i
    fin_cases i <;> rfl
  have hab : b ^ 2 * f.eval a = 1 := by
    rw [← huab] at huf
    change evalAt b a (model f) = 0 at huf
    rw [eval_model, sub_eq_zero] at huf
    exact huf
  have hb : b ≠ 0 := by intro h; simp [h] at hab
  have hfa : f.eval a ≠ 0 := by intro h; simp [h] at hab
  obtain ⟨m, P, Q, hP⟩ := poly_eval f g
  have hfirst : P.eval a + b * Q.eval a = 0 := by
    rw [← hP b a hab]
    change f.eval a ^ m * MvPolynomial.eval ![b,a] g = 0
    rw [huab, hug, mul_zero]
  have hneg : (-b)^2 * f.eval a = 1 := by simpa using hab
  have hsecond : P.eval a - b * Q.eval a ≠ 0 := by
    intro h
    have hf' : MvPolynomial.eval ![-b,a] (model f) = 0 := by
      change evalAt (-b) a (model f) = 0
      rw [eval_model, hneg, sub_self]
    have htmp := hP (-b) a hneg
    rw [neg_mul, ← sub_eq_add_neg, h] at htmp
    have hg' : MvPolynomial.eval ![-b,a] g = 0 :=
      (mul_eq_zero.mp htmp).resolve_left (pow_ne_zero _ hfa)
    have hsame := congrFun (huniq ![-b,a] hf' hg') (0 : Fin 2)
    change -b = b at hsame
    apply hb
    linear_combination -(1/2 : K) * hsame
  have hQa : Q.eval a ≠ 0 := by
    intro h
    have h' : P.eval a = 0 := by simpa [h] using hfirst
    simp [h, h'] at hsecond
  have hPa : P.eval a ≠ 0 := by
    intro h
    have h' : b * Q.eval a = 0 := by simpa [h] using hfirst
    exact (mul_ne_zero hb hQa) h'
  refine ⟨a, Q, P, hfa, hQa, hPa, ?_, ?_⟩
  · rw [norm_eval f P Q b a hab, hfirst]
    simp
  · intro x hx
    by_cases hfx : f.eval x = 0
    · exact Or.inl hfx
    · right
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval x)⁻¹ (by decide : 0 < (2 : ℕ))
      have hz' : z ^ 2 * f.eval x = 1 := by rw [hz, inv_mul_cancel₀ hfx]
      rw [norm_eval f P Q z x hz'] at hx
      have hpair := (mul_eq_zero.mp (neg_eq_zero.mp hx)).resolve_left hfx
      rcases mul_eq_zero.mp hpair with hp | hp
      · have hfx' : MvPolynomial.eval ![z,x] (model f) = 0 := by
          change evalAt z x (model f) = 0
          simp [hz']
        have hg' : MvPolynomial.eval ![z,x] g = 0 :=
          (mul_eq_zero.mp ((hP z x hz').trans hp)).resolve_left (pow_ne_zero _ hfx)
        exact congrFun (huniq ![z,x] hfx' hg') (1 : Fin 2)
      · have hnz : (-z)^2 * f.eval x = 1 := by simpa using hz'
        have hfx' : MvPolynomial.eval ![-z,x] (model f) = 0 := by
          change evalAt (-z) x (model f) = 0
          rw [eval_model, hnz, sub_self]
        have hp' : P.eval x + (-z) * Q.eval x = 0 := by simpa [neg_mul, sub_eq_add_neg] using hp
        have hg' : MvPolynomial.eval ![-z,x] g = 0 :=
          (mul_eq_zero.mp ((hP (-z) x hnz).trans hp')).resolve_left (pow_ne_zero _ hfx)
        exact congrFun (huniq ![-z,x] hfx' hg') (1 : Fin 2)

private lemma derivative_lift (f : Polynomial K) :
    MvPolynomial.pderiv (0 : Fin 2) (lift f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [lift, map_add] at hp hq ⊢; simp [hp, hq]
  | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [lift]

private lemma model_derivative (f : Polynomial K) :
    MvPolynomial.pderiv (0 : Fin 2) (model f) = 2 * (MvPolynomial.X 0 * lift f) := by
  simp [model, derivative_lift]
  ring

lemma model_smooth [CharZero K] (f : Polynomial K) : Algebra.Smooth K (Plane K ⧸ Ideal.span {model f}) := by
  let v : Unit → Plane K := fun _ => model f
  have hv : Set.range v = {model f} := by simp [v]
  rw [← hv]
  let S := Plane K ⧸ Ideal.span (Set.range v)
  let P : Algebra.PreSubmersivePresentation K S (Fin 2) Unit :=
    Algebra.PreSubmersivePresentation.naive (v := v) (fun _ => 0) (by intro i j _; exact Subsingleton.elim i j)
  let F : Plane K := lift f
  have hmat : P.jacobiMatrix default default = MvPolynomial.pderiv (0 : Fin 2) (model f) := by
    rw [P.jacobiMatrix_apply]
    rfl
  have hjac : P.jacobian = Ideal.Quotient.mk _ (MvPolynomial.pderiv (0 : Fin 2) (model f)) := by
    rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_unique, hmat]
    rfl
  let M : Plane K →+* S := Ideal.Quotient.mk _
  have hrel : M (MvPolynomial.X 0)^2 * M F = 1 := by
    have hz : M (model f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self ()))
    simpa [M, model, F, sub_eq_zero] using hz
  have hprod : IsUnit (M (MvPolynomial.X 0) * M F) := by
    refine IsUnit.of_mul_eq_one (M (MvPolynomial.X 0)) ?_
    calc
      M (MvPolynomial.X 0) * M F * M (MvPolynomial.X 0) = M (MvPolynomial.X 0)^2 * M F := by ring
      _ = 1 := hrel
  have htwo : IsUnit (2 : S) := by
    have h := (isUnit_iff_ne_zero.mpr (show (2 : K) ≠ 0 by norm_num)).map (algebraMap K S)
    rwa [map_ofNat] at h
  have hu : IsUnit P.jacobian := by
    rw [hjac, model_derivative]
    change IsUnit (M (2 * (MvPolynomial.X 0 * F)))
    simpa only [map_mul, map_ofNat] using htwo.mul hprod
  let : Algebra.IsStandardSmooth K S :=
    (show Algebra.SubmersivePresentation K S (Fin 2) Unit from ⟨P, hu⟩).isStandardSmooth
  infer_instance

noncomputable def doubleCurve (f : Polynomial K) : Polynomial (Polynomial K) :=
  Polynomial.C f * Polynomial.X ^ 2 - 1

private lemma doubleCurve_degree {f : Polynomial K} (hf : f ≠ 0) : (doubleCurve f).natDegree = 2 := by
  rw [doubleCurve, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_C_mul (hf)]
    simp
  · rw [Polynomial.natDegree_C_mul (hf)]
    simp

private lemma doubleCurve_irred {f : Polynomial K} (hodd : Odd f.natDegree) :
    Irreducible (doubleCurve f) := by
  have hdeg_pos : 0 < f.natDegree := by rcases hodd with ⟨n, hn⟩; omega
  have hf := Polynomial.ne_zero_of_natDegree_gt hdeg_pos
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [doubleCurve_degree hf] at this
    omega
  · intro A B hab
    have hD : doubleCurve f ≠ 0 := by
      intro h
      have hh := doubleCurve_degree hf
      rw [h, Polynomial.natDegree_zero] at hh
      omega
    have hA : A ≠ 0 := by intro h; exact hD (by simpa [h] using hab)
    have hB : B ≠ 0 := by intro h; exact hD (by simpa [h] using hab)
    have hdegree : A.natDegree + B.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hA hB, ← hab, doubleCurve_degree hf]
    have hc0 : A.coeff 0 * B.coeff 0 = -1 := by
      simpa [doubleCurve, Polynomial.coeff_mul] using congrArg (fun p => p.coeff 0) hab.symm
    by_cases ha : A.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, Polynomial.isUnit_C]
      exact IsUnit.of_mul_eq_one (-B.coeff 0) (by rw [mul_neg, hc0, neg_neg])
    by_cases hb : B.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb, Polynomial.isUnit_C]
      exact IsUnit.of_mul_eq_one (-A.coeff 0) (by rw [mul_neg, mul_comm, hc0, neg_neg])
    have ha1 : A.natDegree = 1 := by omega
    have hb1 : B.natDegree = 1 := by omega
    have hc1 : A.coeff 1 * B.coeff 0 + A.coeff 0 * B.coeff 1 = 0 := by
      have := congrArg (fun p => p.coeff 1) hab.symm
      simpa [doubleCurve, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_one, add_comm] using this
    have hc2 : A.coeff 1 * B.coeff 1 = f := by
      have hprod : (A * B).coeff 2 = A.coeff 1 * B.coeff 1 := by
        simpa [Polynomial.leadingCoeff, ha1, hb1] using
          (Polynomial.coeff_mul_degree_add_degree A B)
      rw [← hab] at hprod
      simpa [doubleCurve, Polynomial.coeff_one] using hprod.symm
    have hsq : (A.coeff 1 * B.coeff 0)^2 = f := by
      have hneg : A.coeff 1 * B.coeff 0 = -(A.coeff 0 * B.coeff 1) := eq_neg_of_add_eq_zero_left hc1
      calc
        (A.coeff 1 * B.coeff 0)^2 = -(A.coeff 1 * B.coeff 1 * (A.coeff 0 * B.coeff 0)) := by
          calc
            (A.coeff 1 * B.coeff 0)^2 = (A.coeff 1 * B.coeff 0) * (-(A.coeff 0 * B.coeff 1)) := by
              rw [pow_two]
              exact congrArg (fun z => (A.coeff 1 * B.coeff 0) * z) hneg
            _ = _ := by ring
        _ = f := by rw [hc0, hc2]; ring
    have hd := congrArg Polynomial.natDegree hsq
    rw [Polynomial.natDegree_pow] at hd
    rcases hodd with ⟨n, hn⟩
    omega

noncomputable def doubleEquiv : Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

lemma model_irred {f : Polynomial K} (hodd : Odd f.natDegree) : Irreducible (model f) := by
  have hm0 : doubleEquiv (K := K) (MvPolynomial.X 0) = Polynomial.X := by
    rw [doubleEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
    simp
  have hm1 : doubleEquiv (K := K) (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
    rw [doubleEquiv, AlgEquiv.trans_apply, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      MvPolynomial.finSuccEquiv_X_succ]
    simp [MvPolynomial.uniqueAlgEquiv]
  have hC (b : K) : doubleEquiv (MvPolynomial.C b : Plane K) = Polynomial.C (Polynomial.C b) := by
    change doubleEquiv (algebraMap K (Plane K) b) = algebraMap K (Polynomial (Polynomial K)) b
    exact doubleEquiv.commutes b
  have hLift (p : Polynomial K) : doubleEquiv (lift p) = Polynomial.C p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [lift, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [lift, hm1, hC]
  have h : doubleEquiv (model f) = doubleCurve f := by
    rw [model, map_sub, map_mul, map_pow, hm0, hLift, map_one, doubleCurve,
      mul_comm (Polynomial.X ^ 2) (Polynomial.C f)]
  exact (MulEquiv.irreducible_iff doubleEquiv.toMulEquiv).1 (by simpa [h] using doubleCurve_irred hodd)


end GenericCurveResearch


namespace GenericCurveResearch

open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
private lemma factor_one_root (S : Polynomial K) (u : K) (hS : S ≠ 0)
    (hu : S.eval u = 0) (hall : ∀ x, S.eval x = 0 → x = u) :
    ∃ (c : K) (n : ℕ), c ≠ 0 ∧ 0 < n ∧ S = C c * (X - C u)^n := by
  have hr : S.roots = Multiset.replicate S.roots.card u :=
    Multiset.eq_replicate_card.mpr fun x hx => hall x ((mem_roots hS).mp hx)
  have hn : 0 < S.roots.card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨u, (mem_roots hS).mpr hu⟩
  refine ⟨S.leadingCoeff, S.roots.card, Polynomial.leadingCoeff_ne_zero.mpr hS, hn, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits S).eq_prod_roots]
  rw [hr, Multiset.map_replicate, Multiset.prod_replicate, Multiset.card_replicate]

omit [CharZero K] [IsAlgClosed K] in
private lemma norm_step (f : Polynomial K)
    (hsimple : ∀ x, f.eval x = 0 → f.derivative.eval x ≠ 0)
    (A B S : Polynomial K) (h : A^2 - f*B^2 = S^2) (r : K)
    (hrf : f.eval r = 0) (hrs : S.eval r = 0) :
    ∃ A' B' S' : Polynomial K,
      A = (X - C r)*A' ∧ B = (X - C r)*B' ∧ S = (X - C r)*S' ∧
      A'^2 - f*B'^2 = S'^2 := by
  have har : A.eval r = 0 := by
    have ha := congrArg (eval r) h
    simp [hrf, hrs] at ha
    exact ha
  have hbr : B.eval r = 0 := by
    have hd := congrArg (fun p : Polynomial K => p.derivative.eval r) h
    simp [derivative_sub, derivative_mul, derivative_pow, har, hrs, hrf] at hd
    exact hd.resolve_left (hsimple r hrf)
  obtain ⟨A', hA⟩ := Polynomial.dvd_iff_isRoot.mpr har
  obtain ⟨B', hB⟩ := Polynomial.dvd_iff_isRoot.mpr hbr
  obtain ⟨S', hS⟩ := Polynomial.dvd_iff_isRoot.mpr hrs
  refine ⟨A', B', S', hA, hB, hS, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r))
  rw [hA, hB, hS] at h
  calc
    (X-C r)^2*(A'^2-f*B'^2) = ((X-C r)*A')^2-f*((X-C r)*B')^2 := by ring
    _ = ((X-C r)*S')^2 := h
    _ = (X-C r)^2*S'^2 := by ring

omit [CharZero K] in
private lemma normalize_square_aux (f : Polynomial K)
    (hsimple : ∀ x, f.eval x = 0 → f.derivative.eval x ≠ 0) (u : K) :
    ∀ n : ℕ, ∀ A B S : Polynomial K, S.natDegree ≤ n → S ≠ 0 → S.eval u = 0 →
      A.eval u ≠ 0 → B.eval u ≠ 0 → A^2-f*B^2 = S^2 →
      (∀ r, S.eval r = 0 → r = u ∨ f.eval r = 0) →
      ∃ (A' B' : Polynomial K) (c : K) (m : ℕ), c ≠ 0 ∧ 0 < m ∧
        A'.eval u ≠ 0 ∧ B'.eval u ≠ 0 ∧ A'^2-f*B'^2 = (C c*(X-C u)^m)^2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B S hdeg hs hu ha hb hn hall
    by_cases hbad : ∃ r, S.eval r = 0 ∧ r ≠ u
    · obtain ⟨r, hrs, hru⟩ := hbad
      have hrf := (hall r hrs).resolve_left hru
      obtain ⟨A', B', S', hA, hB, hS, hn'⟩ := norm_step f hsimple A B S hn r hrf hrs
      have hs' : S' ≠ 0 := by intro hz; apply hs; rw [hS, hz, mul_zero]
      have hdeg' : S'.natDegree < n := by
        rw [hS, Polynomial.natDegree_mul (X_sub_C_ne_zero r) hs', Polynomial.natDegree_X_sub_C] at hdeg
        omega
      have hL : (X-C r).eval u ≠ 0 := by simpa [sub_eq_zero, eq_comm] using hru
      have hu' : S'.eval u = 0 := by
        rw [hS, eval_mul] at hu
        exact (mul_eq_zero.mp hu).resolve_left hL
      have ha' : A'.eval u ≠ 0 := by
        rw [hA, eval_mul] at ha
        exact fun e => ha (by rw [e, mul_zero])
      have hb' : B'.eval u ≠ 0 := by
        rw [hB, eval_mul] at hb
        exact fun e => hb (by rw [e, mul_zero])
      refine ih S'.natDegree hdeg' A' B' S' le_rfl hs' hu' ha' hb' hn' fun y hy => hall y ?_
      rw [hS, eval_mul, hy, mul_zero]
    · have hh : ∀ x, S.eval x = 0 → x = u := fun x hx => by
        by_contra hx'
        exact hbad ⟨x, hx, hx'⟩
      obtain ⟨c, m, hc, hm, hS⟩ := factor_one_root S u hs hu hh
      exact ⟨A, B, c, m, hc, hm, ha, hb, by rw [hn, hS]⟩

/-- Squaring a norm and removing branch factors leaves an even pure power. -/
theorem normalize_norm (f : Polynomial K)
    (hsimple : ∀ x, f.eval x = 0 → f.derivative.eval x ≠ 0)
    (u : K) (A B : Polynomial K) (hf : Odd f.natDegree)
    (hfu : f.eval u ≠ 0) (hau : A.eval u ≠ 0) (hbu : B.eval u ≠ 0)
    (hzero : (A^2-f*B^2).eval u = 0)
    (hall : ∀ r, (A^2-f*B^2).eval r = 0 → f.eval r = 0 ∨ r = u) :
    ∃ (A' B' : Polynomial K) (c : K) (m : ℕ), c ≠ 0 ∧ 0 < m ∧
      A'.eval u ≠ 0 ∧ B'.eval u ≠ 0 ∧ A'^2-f*B'^2 = (C c*(X-C u)^m)^2 := by
  have hb0 : B ≠ 0 := by intro h; simp [h] at hbu
  have hf0 : f ≠ 0 := by intro h; simp [h] at hfu
  have hnonzero : A^2-f*B^2 ≠ 0 := by
    intro h
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hf0 (pow_ne_zero _ hb0),
      Polynomial.natDegree_pow] at hd
    rcases hf with ⟨n, hn⟩
    omega
  have hA' : (A^2+f*B^2).eval u ≠ 0 := by
    have h := hzero
    simp only [eval_sub, eval_mul, eval_pow, sub_eq_zero] at h
    simp only [eval_add, eval_mul, eval_pow, ← h]
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hau)
  have hB' : (2*A*B).eval u ≠ 0 := by
    simp only [eval_mul, eval_ofNat]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hau) hbu
  refine normalize_square_aux f hsimple u _ (A^2+f*B^2) (2*A*B) (A^2-f*B^2)
    le_rfl hnonzero hzero hA' hB' ?_ fun r hr => (hall r hr).symm
  ring


end GenericCurveResearch


open Polynomial
open scoped nonZeroDivisors

namespace GenericPlane

lemma extendDeriv (S T : Type*) [CommRing S] [CommRing T]
    [Algebra ℚ S] [Algebra ℚ T] [Algebra S T] [IsScalarTower ℚ S T]
    [Algebra.FormallyEtale S T] (d : Derivation ℚ S S) :
    ∃ e : Derivation ℚ T T, ∀ x, e (algebraMap S T x) = algebraMap S T (d x) := by
  let L := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  let F := (LinearMap.liftBaseChange T L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ S T).symm.toLinearMap
  refine ⟨F.compDer (KaehlerDifferential.D ℚ T), fun x => ?_⟩
  change F (KaehlerDifferential.D ℚ T (algebraMap S T x)) = _
  simp only [F, L, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

universe u

lemma withCoefficients (P : Prop)
    (h : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
      (c : Fin 5 → K) (D : Fin 5 → Derivation ℚ K K),
      (∀ i j, D i (c j) = if i = j then 1 else 0) → P) : P := by
  let S := MvPolynomial (ULift.{u} (Fin 5)) ℚ
  let F := FractionRing S
  let K := AlgebraicClosure F
  let : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isLocalization S⁰
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  choose d hd using fun i : Fin 5 => extendDeriv S F (MvPolynomial.pderiv (ULift.up i))
  choose D hD using fun i : Fin 5 => extendDeriv F K (d i)
  refine h K (fun j => algebraMap F K (algebraMap S F (MvPolynomial.X (ULift.up j)))) D ?_
  intro i j
  rw [hD, hd, MvPolynomial.pderiv_X]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

lemma simpleRoots {K : Type*} [Field K] [CharZero K] (c : Fin 5 → K)
    (D : Fin 5 → Derivation ℚ K K)
    (hD : ∀ i j, D i (c j) = if i = j then 1 else 0)
    (r : K) (hr : (X ^ 5 + ∑ i : Fin 5, C (c i) * X ^ (i : ℕ)).eval r = 0) :
    (derivative (X ^ 5 + ∑ i : Fin 5, C (c i) * X ^ (i : ℕ))).eval r ≠ 0 := by
  intro hz
  have hh := congrArg (D 0) hr
  simp only [Fin.sum_univ_five, eval_add, eval_mul, eval_pow, eval_C, eval_X, map_add,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hD, map_zero] at hh
  simp only [Fin.sum_univ_five, derivative_add, derivative_C_mul, derivative_X_pow,
    eval_add, eval_mul, eval_pow, eval_C, eval_X] at hz
  norm_num [show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
    show (0 : Fin 5) ≠ 4 by decide] at hh hz
  apply one_ne_zero (α := K)
  linear_combination hh - D 0 r * hz

end GenericPlane

open Polynomial

namespace GenericPlane

lemma quinticFacts {K : Type*} [Field K] (c : Fin 5 → K) :
    let f := X ^ 5 + ∑ i : Fin 5, C (c i) * X ^ (i : ℕ)
    f.Monic ∧ f.natDegree = 5 ∧ ∀ i : Fin 5, f.coeff i = c i := by
  let p := ∑ i : Fin 5, C (c i) * X ^ (i : ℕ)
  have hp : p.natDegree < 5 := by
    have h : p.natDegree ≤ 4 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le (c i) i.val).trans (by omega)
    omega
  refine ⟨monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)),
    ?_, fun i => ?_⟩
  · change (X ^ 5 + p).natDegree = 5
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  · simp only [coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp

end GenericPlane
namespace GenericPlane

universe v

lemma withGenericQuintic (P : Prop)
    (h : ∀ (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
      (f : K[X]) (D : Fin 5 → Derivation ℚ K K),
      f.Monic → f.natDegree = 5 →
      (∀ i j : Fin 5, D i (f.coeff j) = if i = j then 1 else 0) →
      (∀ r : K, f.eval r = 0 → f.derivative.eval r ≠ 0) → P) : P := by
  apply withCoefficients.{v} P
  intro K _ _ _ c D hD
  obtain ⟨hm, he, hc⟩ := quinticFacts c
  refine h K _ D hm he ?_ (simpleRoots c D hD)
  intro i j
  rw [hc]
  exact hD i j

end GenericPlane

open Polynomial
namespace GenericPlane

variable {K : Type*} [Field K]

lemma boundedBezout {F G R : K[X]} {d : ℕ} (hF : F.natDegree ≠ 0)
    (hG : G.natDegree ≤ d) (hR : R.natDegree ≤ F.natDegree + d)
    (h : ∃ x y, R = F * x + G * y) :
    ∃ x y : K[X], x.natDegree ≤ d ∧ y.natDegree < F.natDegree ∧ R = F * x + G * y := by
  obtain ⟨u, v, hev⟩ := h
  let x := u + G * (v / F)
  let y := v % F
  have hy : y.natDegree < F.natDegree := Polynomial.natDegree_mod_lt v hF
  have he : R = F * x + G * y := by
    dsimp [x,y]
    rw [EuclideanDomain.mod_eq_sub_mul_div, hev]
    ring
  refine ⟨x, y, ?_, hy, he⟩
  by_cases hx : x = 0
  · simp [hx]
  have hf : F ≠ 0 := fun heq => hF (by simp [heq])
  have hdeg : (F*x).natDegree ≤ F.natDegree + d := by
    rw [eq_sub_of_add_eq he.symm]
    refine (natDegree_sub_le _ _).trans (max_le hR ?_)
    exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul hf hx] at hdeg
  omega

lemma tangentSurj {A B f G : K[X]} (hf : f.natDegree = 5)
    (hg : ∃ u v, G = f * u + B * v)
    (hc : IsCoprime A (B * G))
    (ha : A.natDegree + G.natDegree ≤ B.natDegree + 5)
    (hb : B.natDegree + B.natDegree + 5 ≤ A.natDegree + A.natDegree)
    (R : K[X]) (hR : R.natDegree ≤ 2 * A.natDegree) :
    ∃ x y z : K[X], x.natDegree ≤ A.natDegree ∧ y.natDegree ≤ B.natDegree ∧
      z.natDegree ≤ 4 ∧ R = A * x + f * B * y + B ^ 2 * z := by
  have h1 : ∃ x y, R = A * x + B * G * y := by
    obtain ⟨u,v,huv⟩ := hc
    refine ⟨u*R, v*R, ?_⟩
    linear_combination -R * huv
  obtain ⟨x,w,hx,hw,he⟩ := boundedBezout (F := A) (G := B * G) (d := A.natDegree)
    (by omega) (natDegree_mul_le.trans (by omega)) (by omega) h1
  have h2 : ∃ y z, G * w = f * y + B * z := by
    obtain ⟨u,v,huv⟩ := hg
    refine ⟨u*w, v*w, ?_⟩
    rw [huv]
    ring
  obtain ⟨y,z,hy,hz,h⟩ := boundedBezout (F := f) (G := B) (d := B.natDegree)
    (by omega) le_rfl (natDegree_mul_le.trans (by omega)) h2
  exact ⟨x,y,z,hx,hy,by omega,by linear_combination he + B * h⟩

end GenericPlane

namespace GenericPlane
variable {K : Type*} [Field K]

lemma mul_mem_of_monomials {n : ℕ} (V : Submodule K K[X]) (P : K[X])
    (h : ∀ i : ℕ, i ≤ n → P * X^i ∈ V) {Q : K[X]} (hq : Q.natDegree ≤ n) :
    P * Q ∈ V := by
  rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine V.sum_mem fun i hi => ?_
  rw [mul_left_comm, C_mul']
  exact V.smul_mem _ (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

lemma tangentObstruction {A B f G W : K[X]} (hf : f.natDegree = 5)
    (hg : ∃ u v, G = f * u + B * v)
    (hc : IsCoprime A (B * G))
    (ha : A.natDegree + G.natDegree ≤ B.natDegree + 5)
    (hb : B.natDegree + B.natDegree + 5 ≤ A.natDegree + A.natDegree)
    (hd : ∀ i : Fin 5, ∃ x y : K[X], ∃ c : K,
      x.natDegree ≤ A.natDegree ∧ y.natDegree ≤ B.natDegree ∧
      B^2 * X^(i : ℕ) = A*x + f*B*y + C c * W) : False := by
  classical
  let U := (Finset.range (A.natDegree+1)).image (fun i => A * X^i)
  let T := (Finset.range (B.natDegree+1)).image (fun i => f*B * X^i)
  let s := insert W (U ∪ T)
  let V := Submodule.span K (s : Set K[X])
  have hA : ∀ x : K[X], x.natDegree ≤ A.natDegree → A*x ∈ V := by
    intro x hx
    refine mul_mem_of_monomials V A (fun i hi => ?_) hx
    apply Submodule.subset_span
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
  have hB : ∀ y : K[X], y.natDegree ≤ B.natDegree → f*B*y ∈ V := by
    intro y hy
    refine mul_mem_of_monomials V (f*B) (fun i hi => ?_) hy
    apply Submodule.subset_span
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
  have hZ : ∀ z : K[X], z.natDegree ≤ 4 → B^2*z ∈ V := by
    intro z hz
    refine mul_mem_of_monomials V (B^2) (fun i hi => ?_) hz
    obtain ⟨x,y,c,hx,hy,he⟩ := hd ⟨i, by omega⟩
    change B^2 * X^i = _ at he
    rw [he, C_mul']
    exact V.add_mem (V.add_mem (hA _ hx) (hB _ hy))
      (V.smul_mem _ (Submodule.subset_span (Finset.mem_insert_self _ _)))
  have inc : degreeLT K (2*A.natDegree+1) ≤ V := by
    intro R hR
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hR
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := tangentSurj hf hg hc ha hb R hR
    rw [he]
    exact V.add_mem (V.add_mem (hA _ hx) (hB _ hy)) (hZ _ hz)
  have hu : U.card ≤ A.natDegree + 1 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  have ht : T.card ≤ B.natDegree + 1 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  have hs : s.card ≤ A.natDegree + B.natDegree + 3 := by
    have h₁ := Finset.card_insert_le W (U ∪ T)
    have h₂ := Finset.card_union_le U T
    dsimp only [s]
    omega
  have : FiniteDimensional K V := by dsimp only [V]; infer_instance
  have hm : Module.finrank K V ≤ s.card := finrank_span_finset_le_card s
  have low := Submodule.finrank_mono inc
  rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_pi, Fintype.card_fin] at low
  omega

end GenericPlane

open Polynomial

namespace GenericPlane

variable {K : Type*} [Field K] [CharZero K]

noncomputable def coeffDer (d : Derivation ℚ K K) : Derivation ℚ K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

lemma coeffDer_coeff (d : Derivation ℚ K K) (p : K[X]) (j : ℕ) :
    (coeffDer d p).coeff j = d (p.coeff j) := rfl

lemma coeffDer_X (d : Derivation ℚ K K) : coeffDer d X = 0 := by
  ext j
  simp [coeffDer_coeff, Polynomial.coeff_X, apply_ite d]

lemma coeffDer_C (d : Derivation ℚ K K) (a : K) : coeffDer d (C a) = C (d a) := by
  ext j
  simp [coeffDer_coeff, Polynomial.coeff_C, apply_ite d]

lemma coeffDer_deg (d : Derivation ℚ K K) (p : K[X]) :
    (coeffDer d p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffDer_coeff, coeff_eq_zero_of_natDegree_lt hj, map_zero]

lemma coeffDer_generic {f : K[X]} (hm : f.Monic) (hf : f.natDegree = 5)
    (D : Fin 5 → Derivation ℚ K K)
    (hD : ∀ i j : Fin 5, D i (f.coeff j) = if i = j then 1 else 0)
    (i : Fin 5) : coeffDer (D i) f = X ^ (i : ℕ) := by
  ext j
  rw [coeffDer_coeff, coeff_X_pow]
  rcases lt_trichotomy j 5 with hj | rfl | hj
  · simpa [Fin.ext_iff, eq_comm] using hD i ⟨j, hj⟩
  · have h5 : f.coeff 5 = 1 := by rw [← hf, coeff_natDegree, hm.leadingCoeff]
    rw [h5, Derivation.map_one_eq_zero]
    exact (if_neg (by omega)).symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, if_neg (by omega)]

lemma variationBound (P : K[X]) (c d : K) (D : Derivation ℚ K K) :
    (C c * coeffDer D P - C d * P).natDegree ≤ P.natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (coeffDer_deg _ _)) (natDegree_C_mul_le _ _)

lemma tangentIdentity {A B f : K[X]} {c u : K} {m : ℕ}
    (hm : f.Monic) (hf : f.natDegree = 5)
    (D : Fin 5 → Derivation ℚ K K)
    (hD : ∀ i j : Fin 5, D i (f.coeff j) = if i = j then 1 else 0)
    (hc : c ≠ 0) (heq : A^2 - f*B^2 = C c * (X-C u)^m) (i : Fin 5) :
    ∃ x y : K[X], ∃ a : K,
      x.natDegree ≤ A.natDegree ∧ y.natDegree ≤ B.natDegree ∧
      B^2 * X^(i : ℕ) = A*x + f*B*y + C a * (X-C u)^(m-1) := by
  let q := D i c / c
  have hq : C (D i c) = C q * C c := by rw [← map_mul, div_mul_cancel₀ _ hc]
  have ht := congrArg (coeffDer (D i)) heq
  simp only [map_sub, Derivation.leibniz_pow, Derivation.leibniz,
    coeffDer_generic hm hf D hD, coeffDer_C, coeffDer_X, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, pow_one, Nat.cast_ofNat, hq] at ht
  refine ⟨C 2 * coeffDer (D i) A - C q * A,
    -(C 2 * coeffDer (D i) B - C q * B), c * m * D i u, variationBound _ _ _ _, ?_, ?_⟩
  · rw [natDegree_neg]
    apply variationBound
  · simp only [map_ofNat, map_mul, map_natCast]
    linear_combination -ht + C q * heq

end GenericPlane

open Polynomial

namespace GenericPlane

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

lemma auxiliaryDegree {A B f G : K[X]} {c u : K} {m : ℕ}
    (hf : f.natDegree = 5) (hfu : f.eval u ≠ 0) (hau : A.eval u ≠ 0) (hbu : B.eval u ≠ 0)
    (hgf : G ∣ f) (hgb : G ∣ B) (hc : c ≠ 0) (hm : 0 < m)
    (heq : A^2 - f*B^2 = C c * (X-C u)^m) :
    IsCoprime A (B * G) ∧ A.natDegree + G.natDegree ≤ B.natDegree + 5 := by
  have hf0 : f ≠ 0 := by intro e; simp [e] at hfu
  have ha0 : A ≠ 0 := by intro e; simp [e] at hau
  have hb0 : B ≠ 0 := by intro e; simp [e] at hbu
  have hg0 : G ≠ 0 := ne_zero_of_dvd_ne_zero hf0 hgf
  have hab : IsCoprime A B := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K A B).mpr
    intro z
    change A.eval z ≠ 0 ∨ B.eval z ≠ 0
    by_contra! h
    have h1 := congrArg (eval z) heq
    simp [h.1, h.2, hc, hm.ne', sub_eq_zero] at h1
    apply hau
    rw [← h1]
    exact h.1
  have hag := hab.mul_right (hab.of_isCoprime_of_dvd_right hgb)
  refine ⟨hag, ?_⟩
  let P := f*B^2
  let L := X-C u
  let W := L * P.derivative - C (m : K) * P
  have hW : W ≠ 0 := by
    intro e
    have he := congrArg (eval u) e
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [W, L, P, hmK, hfu, hbu] at he
  have hAP : A^2 - P = C c * L^m := heq
  have hAW : A ∣ W := by
    have hd := congrArg derivative hAP
    rw [derivative_sub, derivative_sq, derivative_C_mul,
      show derivative (L^m) = C (m : K) * L^(m-1) from derivative_X_sub_C_pow u m] at hd
    have hp : L * L^(m-1) = L^m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    refine ⟨L * C 2 * A.derivative - C (m : K) * A, ?_⟩
    dsimp only [W]
    linear_combination -L * hd + C (m : K) * hAP - C c * C (m : K) * hp
  have hBG : B*G ∣ W := by
    obtain ⟨p,hp⟩ := hgf
    obtain ⟨q,hq⟩ := hgb
    refine ⟨L * (f.derivative * q + p * C 2 * B.derivative) - C (m : K) * f * q, ?_⟩
    dsimp only [W,P]
    rw [derivative_mul, derivative_sq, hp, hq]
    ring
  have hdegP : P.natDegree = 5 + 2 * B.natDegree := by
    rw [show P = f*B^2 from rfl, natDegree_mul hf0 (pow_ne_zero _ hb0), hf, natDegree_pow]
  have hdegW : W.natDegree ≤ P.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
    have hdL : L.natDegree = 1 := natDegree_X_sub_C u
    have hdp := natDegree_derivative_le P
    exact natDegree_mul_le.trans (by omega)
  have hd := (natDegree_le_of_dvd (hag.mul_dvd hAW hBG) hW).trans hdegW
  rw [natDegree_mul ha0 (mul_ne_zero hb0 hg0), natDegree_mul hb0 hg0] at hd
  omega

omit [CharZero K] [IsAlgClosed K] in
lemma evenNormDegrees {A B f S : K[X]} (hf : f.natDegree = 5)
    (hb : B ≠ 0) (he : A^2 - f*B^2 = S^2) :
    B.natDegree + B.natDegree + 5 ≤ A.natDegree + A.natDegree := by
  have hf0 : f ≠ 0 := by intro e; simp [e] at hf
  have hp := natDegree_mul hf0 (pow_ne_zero 2 hb)
  rw [hf, natDegree_pow] at hp
  by_contra! ha
  have hh := congrArg natDegree he
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_pow]; omega),
    natDegree_pow] at hh
  omega

end GenericPlane

namespace GenericPlane

lemma excludeNorm {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (f : K[X]) (D : Fin 5 → Derivation ℚ K K)
    (hmf : f.Monic) (hf : f.natDegree = 5)
    (hD : ∀ i j : Fin 5, D i (f.coeff j) = if i = j then 1 else 0)
    (A B : K[X]) (u c : K) (m : ℕ) (hfu : f.eval u ≠ 0)
    (hc : c ≠ 0) (hm : 0 < m) (hau : A.eval u ≠ 0) (hbu : B.eval u ≠ 0)
    (he : A^2 - f*B^2 = (C c * (X - C u)^m)^2) : False := by
  classical
  have hb0 : B ≠ 0 := by intro e; simp [e] at hbu
  have hb := evenNormDegrees hf hb0 he
  rw [mul_pow, ← map_pow, ← pow_mul] at he
  obtain ⟨hcop,ha⟩ := auxiliaryDegree hf hfu hau hbu
    (EuclideanDomain.gcd_dvd_left f B) (EuclideanDomain.gcd_dvd_right f B)
    (pow_ne_zero 2 hc) (Nat.mul_pos hm (by decide)) he
  exact tangentObstruction hf ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab f B⟩ hcop ha hb
    (tangentIdentity hmf hf D hD (pow_ne_zero 2 hc) he)

end GenericPlane


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373168.main) := by
  intro hmain
  apply GenericPlane.withGenericQuintic False
  intro K _ _ _ f D hm hf hd hs
  have hodd : Odd f.natDegree := by rw [hf]; decide
  obtain ⟨g, _, hmax⟩ := hmain K (GenericCurveResearch.model f)
    ⟨GenericCurveResearch.model_irred hodd, GenericCurveResearch.model_smooth f⟩
  obtain ⟨x, A, B, hx, ha, hb, hzero, hall⟩ :=
    GenericCurveResearch.norm_obstruction_of_maximal_radical f g hmax
  obtain ⟨A', B', c, m, hc, hm', ha', hb', heq⟩ :=
    GenericCurveResearch.normalize_norm f hs x A B hodd hx ha hb hzero hall
  exact GenericPlane.excludeNorm f D hm hf hd A' B' x c m hx hc hm' ha' hb' heq
