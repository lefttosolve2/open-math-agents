import OMAStatements.S_mo_403284
import Mathlib

/-- Evaluating `p(X_i)` at a constant point gives `p` at that constant. -/
theorem OMA.ev403284 {L : Type} [Field L] {n : ℕ} (i0 : Fin n) (p : Polynomial L) (t : L) :
    MvPolynomial.aeval (fun _ : Fin n => t)
      (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) p) = p.eval t := by
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]

/-- A univariate polynomial of degree at least two, read in one variable of a polynomial ring over an
algebraically closed field, is nonzero, not a unit and not irreducible. -/
theorem OMA.red403284 {L : Type} [Field L] [IsAlgClosed L] [CharZero L] {n : ℕ} (i0 : Fin n)
    (P : Polynomial L) (hP : 2 ≤ P.natDegree) :
    Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) P ≠ 0 ∧
    ¬ IsUnit (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) P) ∧
    ¬ Irreducible (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) P) := by
  have hdeg : P.degree ≠ 0 := by
    intro h
    have h2 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hfac : (Polynomial.X - Polynomial.C r) * (P /ₘ (Polynomial.X - Polynomial.C r)) = P :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
  have hq : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = P.natDegree - 1 := by
    rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), Polynomial.natDegree_X_sub_C]
  have hqdeg : (P /ₘ (Polynomial.X - Polynomial.C r)).degree ≠ 0 := by
    intro h
    have h2 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h)
    omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (P /ₘ (Polynomial.X - Polynomial.C r)) hqdeg
  have hunit : ∀ (p : Polynomial L) (t : L), p.eval t = 0 →
      ¬ IsUnit (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) p) := by
    intro p t ht hu
    have h3 := hu.map (MvPolynomial.aeval (fun _ : Fin n => t))
    rw [OMA.ev403284, ht] at h3
    exact not_isUnit_zero h3
  refine ⟨?_, hunit P r hr, ?_⟩
  · intro h0
    have hPne : P ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hP
      omega
    apply hPne
    apply Polynomial.funext
    intro t
    have h4 := OMA.ev403284 (n := n) i0 P t
    rw [h0, map_zero] at h4
    rw [Polynomial.eval_zero]
    exact h4.symm
  · intro hirr
    have hprod : Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L) P
        = Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L)
            (Polynomial.X - Polynomial.C r)
          * Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) L)
            (P /ₘ (Polynomial.X - Polynomial.C r)) := by
      rw [← map_mul, hfac]
    rcases hirr.isUnit_or_isUnit hprod with h | h
    · exact hunit _ r (by simp) h
    · exact hunit _ s hs h

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  -- a point where `f` differs from its value at the origin
  have hx : ∃ x : Fin n → K, MvPolynomial.eval x f ≠ MvPolynomial.eval 0 f := by
    by_contra hcon
    have hcon' : ∀ y : Fin n → K, MvPolynomial.eval y f = MvPolynomial.eval 0 f :=
      fun y => by_contra fun h => hcon ⟨y, h⟩
    apply hf (MvPolynomial.eval 0 f)
    apply MvPolynomial.funext
    intro y
    rw [hcon' y, MvPolynomial.eval_C]
  obtain ⟨x, hx⟩ := hx
  let i0 : Fin n := ⟨0, by omega⟩
  let Q : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) f
  have hQev : ∀ t : K, Q.eval t = MvPolynomial.eval (fun i => x i * t) f := by
    intro t
    have h1 : (Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X))
        = MvPolynomial.eval (fun i => x i * t) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro i
        simp
    exact RingHom.congr_fun h1 f
  have hQdeg : 1 ≤ Q.natDegree := by
    by_contra hlt
    have h0 : Q.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h0
    have e1 := hQev 1
    have e0 := hQev 0
    rw [← hc, Polynomial.eval_C] at e1 e0
    apply hx
    have a1 : (fun i => x i * (1 : K)) = x := by
      funext i
      rw [mul_one]
    have a0 : (fun i => x i * (0 : K)) = 0 := by
      funext i
      rw [mul_zero]
      rfl
    rw [a1] at e1
    rw [a0] at e0
    rw [← e1, ← e0]
  refine ⟨fun i => MvPolynomial.C (x i) * MvPolynomial.X i0 ^ 2, ?_⟩
  -- the substituted polynomial is `Q(X_0^2)`
  have key1 : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.C (x i) * MvPolynomial.X i0 ^ 2) f
      = Polynomial.aeval (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) K) Q := by
    have h1 : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (x i) * (MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ 2)
        = ((Polynomial.aeval (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) K)).toRingHom).comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [MvPolynomial.algebraMap_eq]
      · intro i
        simp [MvPolynomial.algebraMap_eq]
    exact RingHom.congr_fun h1 f
  have key2 : MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (Polynomial.aeval (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) K) Q)
      = Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin n) (AlgebraicClosure K))
          ((Q.map (algebraMap K (AlgebraicClosure K))).comp (Polynomial.X ^ 2)) := by
    rw [Polynomial.aeval_comp]
    have h1 : (MvPolynomial.map (algebraMap K (AlgebraicClosure K))).comp
        ((Polynomial.aeval (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) K)).toRingHom)
        = ((Polynomial.aeval
            (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K))).toRingHom).comp
          (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K))) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [MvPolynomial.algebraMap_eq]
      · simp
    have h2 := RingHom.congr_fun h1 Q
    simpa using h2
  have hdeg2 : 2 ≤ ((Q.map (algebraMap K (AlgebraicClosure K))).comp
      (Polynomial.X ^ 2)).natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_map, Polynomial.natDegree_X_pow]
    omega
  have hres := OMA.red403284 (n := n) i0 _ hdeg2
  show MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (x i) * MvPolynomial.X i0 ^ 2) f) ≠ 0 ∧
    ¬ IsUnit (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (x i) * MvPolynomial.X i0 ^ 2) f)) ∧
    ¬ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (x i) * MvPolynomial.X i0 ^ 2) f))
  rw [key1, key2]
  exact hres
