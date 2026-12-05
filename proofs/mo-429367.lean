import OMAStatements.S_mo_429367

/-!
# Proof for mo-429367: Polynomial tangent form of Jacobi's formula

We prove `OMA.S_mo_429367.main` explicitly via the Leibniz polynomial
`P(u) = ∑ σ, sign σ • ∏ i, (A t (σ i) i + B (σ i) i * u)`:
1. Evaluating `P` at `u` matches `(A t + u • B).det` by `Matrix.det_apply`.
2. Setting `u = 0` gives `P.coeff 0 = (A t).det`.
3. Induction on `Finset` shows each summand product has `natDegree ≤ n` and `u^n` coefficient
   `∏ i, B (σ i) i`, so `P.coeff n = B.det`.
4. Differentiating `s ↦ (A s).det` at `t` and `u ↦ P.eval u = (A t + u • B).det` at `0`
   via the Leibniz product rule yields `P.coeff 1 = deriv (fun s => (A s).det) t`.
-/

namespace OMA.P_mo_429367

open Polynomial OMA.S_mo_429367

private noncomputable def detTangentPoly {n : ℕ} (M N : Mat n) : Polynomial ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) •
      ∏ i : Fin n, (Polynomial.C (M (σ i) i) + Polynomial.C (N (σ i) i) * Polynomial.X)

private lemma detTangentPoly_eval {n : ℕ} (M N : Mat n) (u : ℝ) :
    (detTangentPoly M N).eval u = (M + u • N).det := by
  rw [detTangentPoly, Matrix.det_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, eval_smul]
  congr 1
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma prod_affine_degree_and_coeff {n : ℕ} (a b : Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).natDegree ≤ S.card ∧
      (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff S.card =
        ∏ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    set Q := ∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)
    have hdegL : (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp only [natDegree_C, zero_le, max_eq_right]
      exact natDegree_mul_le.trans (by simp)
    refine ⟨natDegree_mul_le.trans (by omega), ?_⟩
    have hQ_zero : Q.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hQ_zero, ih.2]
    ring

private lemma detTangentPoly_coeff_n {n : ℕ} (M N : Mat n) :
    (detTangentPoly M N).coeff n = N.det := by
  rw [detTangentPoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_smul]
  congr 1
  have h := (prod_affine_degree_and_coeff (fun i => M (σ i) i) (fun i => N (σ i) i)
    Finset.univ).2
  simpa using h

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ) (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s => ∏ i ∈ S, f i s)
      (∑ i ∈ S, f' i * ∏ j ∈ S.erase i, f j t) t := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a S ha ih =>
    have hfn : (fun s => ∏ i ∈ insert a S, f i s) = fun s => f a s * ∏ i ∈ S, f i s :=
      funext fun s => Finset.prod_insert ha
    rw [hfn]
    have ha_d : HasDerivAt (f a) (f' a) t := hf a (Finset.mem_insert_self a S)
    have hS_d := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha_d.mul hS_d
    have hsum : f' a * ∏ i ∈ S, f i t + f a t * ∑ i ∈ S, f' i * ∏ j ∈ S.erase i, f j t =
        ∑ i ∈ insert a S, f' i * ∏ j ∈ (insert a S).erase i, f j t := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have her : (insert a S).erase i = insert a (S.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxS⟩
        · rintro (rfl | ⟨hxi, hxS⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxS⟩
      have ha_n : a ∉ S.erase i := fun hmem => ha (Finset.mem_of_mem_erase hmem)
      rw [her, Finset.prod_insert ha_n]
      ring
    rwa [hsum] at hmul

private noncomputable def detDerivSum {n : ℕ} (M N : Mat n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : Fin n, N (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j

private lemma hasDerivAt_det {n : ℕ} (A : ℝ → Mat n) (B : Mat n) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det) (detDerivSum (A t) B) t := by
  have hfn : (fun s => (A s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A s (σ i) i := by
    ext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  exact (hasDerivAt_finset_prod Finset.univ (fun i s => A s (σ i) i)
    (fun i => B (σ i) i) t fun i _ => hA (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)

end OMA.P_mo_429367

open Polynomial OMA.S_mo_429367 OMA.P_mo_429367

/-- Full proof of `OMA.S_mo_429367.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  refine ⟨detTangentPoly (A t) B, detTangentPoly_eval (A t) B, ?_, ?_, detTangentPoly_coeff_n (A t) B⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, detTangentPoly_eval, zero_smul, add_zero]
  · have hAt : HasDerivAt (fun s => (A s).det) (detDerivSum (A t) B) t := hasDerivAt_det A B t hA
    have hline : HasDerivAt (fun u : ℝ => (A t + u • B).det) (detDerivSum (A t) B) 0 := by
      have hlin_entry : ∀ i j, HasDerivAt (fun u : ℝ => (A t + u • B) i j) (B i j) 0 := by
        intro i j
        have h1 : HasDerivAt (fun u : ℝ => A t i j + u * B i j) (B i j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1
      simpa using hasDerivAt_det (fun u : ℝ => A t + u • B) B 0 hlin_entry
    have hP_eval : (fun u : ℝ => (detTangentPoly (A t) B).eval u) =
        fun u : ℝ => (A t + u • B).det :=
      funext (detTangentPoly_eval (A t) B)
    have hP_deriv : HasDerivAt (fun u : ℝ => (A t + u • B).det)
        ((detTangentPoly (A t) B).derivative.eval 0) 0 := by
      rw [← hP_eval]
      exact (detTangentPoly (A t) B).hasDerivAt 0
    have hcoeff1 : (detTangentPoly (A t) B).derivative.eval 0 = (detTangentPoly (A t) B).coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    rw [← hcoeff1, hP_deriv.unique hline, hAt.deriv]
