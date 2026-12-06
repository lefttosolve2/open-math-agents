import OMAStatements.S_mo_429367
import Mathlib

open Polynomial Matrix

private lemma prod_coeff_card {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, (C (a i) + C (b i) * X)).natDegree ≤ s.card ∧
      (∏ i ∈ s, (C (a i) + C (b i) * X)).coeff s.card = ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set h := ∏ i ∈ s, (C (a i) + C (b i) * X)
    have hdeg1 : (C (a x) * h).natDegree ≤ s.card :=
      (natDegree_C_mul_le (a x) h).trans ih.1
    have hdeg2 : (C (b x) * (X * h)).natDegree ≤ s.card + 1 := by
      refine (natDegree_C_mul_le (b x) (X * h)).trans ?_
      refine (natDegree_mul_le (p := (X : ℝ[X])) (q := h)).trans ?_
      simpa using (Nat.add_le_add (natDegree_X_le (R := ℝ)) ih.1).trans_eq (Nat.add_comm 1 s.card)
    have hadd : (C (a x) + C (b x) * X) * h = C (a x) * h + C (b x) * (X * h) := by ring
    refine ⟨?_, ?_⟩
    · rw [hadd]
      exact (natDegree_add_le _ _).trans (max_le (hdeg1.trans (Nat.le_succ _)) hdeg2)
    · rw [hadd, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]
      have hz : h.coeff (s.card + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (Nat.lt_succ_self s.card))
      rw [hz, ih.2]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hderiv
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.of fun i j => C (A t i j) + C (B i j) * X
  refine ⟨M.det, ?_, ?_, ?_, ?_⟩
  · intro u
    change (evalRingHom u) M.det = (A t + u • B).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M, mul_comm u (B i j)]
  · have h0 : M.det.coeff 0 = M.det.eval 0 := by rw [coeff_zero_eq_eval_zero]
    rw [h0]
    change (evalRingHom 0) M.det = (A t).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
  · let D : ℝ := ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ i ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i
    have hd1 : HasDerivAt (fun s => (A s).det) D t := by
      have hdet : (fun s => (A s).det) = fun s =>
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A s (σ i) i := by
        ext s
        simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      apply HasDerivAt.fun_sum
      intro σ _
      apply HasDerivAt.const_mul
      convert HasDerivAt.finset_prod (u := Finset.univ) fun i _ => hderiv (σ i) i using 1
      · ext s
        simp
      · simp
    have hd2 : HasDerivAt (fun u : ℝ => (A t + u • B).det) D 0 := by
      have hdet : (fun u : ℝ => (A t + u • B).det) = fun u : ℝ =>
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, (A t (σ i) i + u * B (σ i) i) := by
        ext u
        simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      apply HasDerivAt.fun_sum
      intro σ _
      apply HasDerivAt.const_mul
      have hprod := HasDerivAt.finset_prod (u := Finset.univ)
        (f := fun i u => A t (σ i) i + u * B (σ i) i)
        (f' := fun i => B (σ i) i) (x := (0 : ℝ)) (fun i _ => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B (σ i) i)).const_add (A t (σ i) i))
      convert hprod using 1
      · ext u
        simp
      · simp
    have hpoly : HasDerivAt (fun u : ℝ => M.det.eval u) (M.det.derivative.eval 0) 0 :=
      M.det.hasDerivAt 0
    have heq : (fun u : ℝ => M.det.eval u) = (fun u : ℝ => (A t + u • B).det) := by
      ext u
      change (evalRingHom u) M.det = (A t + u • B).det
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, mul_comm u (B i j)]
    rw [heq] at hpoly
    have hD1 : M.det.derivative.eval 0 = D := hpoly.unique hd2
    have hD2 : deriv (fun s => (A s).det) t = D := hd1.deriv
    have hc1 : M.det.coeff 1 = M.det.derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [hc1, hD1, hD2]
  · rw [Matrix.det_apply, finset_sum_coeff]
    have hb : B.det = ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i := Matrix.det_apply B
    rw [hb]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, coeff_intCast_mul]
    congr 1
    have h := (prod_coeff_card (Finset.univ : Finset (Fin n))
      (fun i => A t (σ i) i) (fun i => B (σ i) i)).2
    simpa [M] using h
