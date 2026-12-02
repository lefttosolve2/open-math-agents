import OMAStatements.S_mo_236504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  have hpart1 : ∀ P : MvPolynomial (Fin 2) ℝ,
      (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) → P = 0 := by
    intro P hP
    let Q : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 P
    have heval : ∀ x y : ℝ,
        MvPolynomial.eval ![x, y] P = (Q.map (MvPolynomial.eval ![y])).eval x := by
      intro x y
      have hvec : ![x, y] = Fin.cons x ![y] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, MvPolynomial.eval_eq_eval_mv_eval']
    have hq_zero : ∀ θ : ℝ, Q.map (MvPolynomial.eval ![Real.cos θ]) = 0 := by
      intro θ
      by_contra hne
      have hfin : {x : ℝ | (Q.map (MvPolynomial.eval ![Real.cos θ])).IsRoot x}.Finite :=
        Polynomial.finite_setOfPred_isRoot hne
      have hinj : Function.Injective (fun k : ℕ => θ + (k : ℝ) * (2 * Real.pi)) := by
        intro a b hab
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have : ((a : ℝ) - (b : ℝ)) * (2 * Real.pi) = 0 := by linarith
        have hab' : (a : ℝ) = (b : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hpi)
        exact Nat.cast_injective hab'
      have hsub : Set.range (fun k : ℕ => θ + (k : ℝ) * (2 * Real.pi)) ⊆
          {x : ℝ | (Q.map (MvPolynomial.eval ![Real.cos θ])).IsRoot x} := by
        rintro _ ⟨k, rfl⟩
        change (Q.map (MvPolynomial.eval ![Real.cos θ])).eval (θ + (k : ℝ) * (2 * Real.pi)) = 0
        have hcos : Real.cos (θ + (k : ℝ) * (2 * Real.pi)) = Real.cos θ :=
          Real.cos_add_nat_mul_two_pi θ k
        rw [← hcos, ← heval]
        exact hP _
      exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
    let e1 : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
      (MvPolynomial.finSuccEquiv ℝ 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)))
    have he1_eval : ∀ (p : MvPolynomial (Fin 1) ℝ) (y : ℝ),
        (e1 p).eval y = MvPolynomial.eval ![y] p := by
      intro p y
      let φ1 : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ := (Polynomial.aeval y).comp e1.toAlgHom
      let φ2 : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval ![y]
      have hφ : φ1 = φ2 := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        simp [φ1, φ2, e1, MvPolynomial.finSuccEquiv_X_zero]
      exact DFunLike.congr_fun hφ p
    have hcoeff_zero : ∀ m : ℕ, Q.coeff m = 0 := by
      intro m
      apply e1.injective
      rw [map_zero]
      by_contra hne
      have hfin : {y : ℝ | (e1 (Q.coeff m)).IsRoot y}.Finite :=
        Polynomial.finite_setOfPred_isRoot hne
      have hinj : Function.Injective (fun k : ℕ => Real.cos (Real.pi / ((k : ℝ) + 2))) := by
        intro a b hab
        have hmem : ∀ k : ℕ, Real.pi / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) Real.pi := fun k => by
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
        have heq := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hab
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
        have hb2 : (b : ℝ) + 2 ≠ 0 := by positivity
        rw [div_eq_div_iff ha2 hb2] at heq
        have h1 : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ hpi (by linarith)
        exact Nat.cast_injective h1
      have hsub : Set.range (fun k : ℕ => Real.cos (Real.pi / ((k : ℝ) + 2))) ⊆
          {y : ℝ | (e1 (Q.coeff m)).IsRoot y} := by
        rintro _ ⟨k, rfl⟩
        change (e1 (Q.coeff m)).eval (Real.cos (Real.pi / ((k : ℝ) + 2))) = 0
        rw [he1_eval]
        have h0 := congrArg (fun p : Polynomial ℝ => p.coeff m)
          (hq_zero (Real.pi / ((k : ℝ) + 2)))
        simpa [Polynomial.coeff_map] using h0
      exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
    have hQ0 : Q = 0 := Polynomial.ext fun m => by simpa using hcoeff_zero m
    exact (MvPolynomial.finSuccEquiv ℝ 1).injective (by simpa [Q] using hQ0)
  refine ⟨hpart1, ?_⟩
  rintro ⟨P, hP⟩
  have hP0 : P = 0 := hpart1 P (fun x => (hP x (Real.cos x)).mpr rfl)
  have h00 : (0 : ℝ) = Real.cos 0 := (hP 0 0).mp (by rw [hP0, map_zero])
  rw [Real.cos_zero] at h00
  norm_num at h00
