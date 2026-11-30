import OMAStatements.S_mo_244453

namespace Symplectic244453

open OMA.S_mo_244453
open scoped Matrix.Norms.Operator ContDiff

noncomputable def traceL (n : ℕ) : BoundedMap (Mat n) ℝ :=
  (Matrix.traceLinearMap (Fin (2 * n)) ℝ ℝ).toContinuousLinearMap

def traceSquare {n : ℕ} (A : Mat n) : ℝ := Matrix.trace (A * A)

lemma traceL_apply {n : ℕ} (A : Mat n) : traceL n A = A.trace := rfl

lemma trace_invariant (n : ℕ) : Invariant (traceL n) :=
  ⟨(traceL n).contDiff, Matrix.trace_mul_comm⟩

lemma traceSquare_invariant (n : ℕ) : Invariant (@traceSquare n) := by
  constructor
  · change ContDiff ℝ ∞ (fun A : Mat n => traceL n (A * A))
    fun_prop
  · intro A B
    unfold traceSquare
    calc
      _ = Matrix.trace (A * (B * A * B)) := by simp only [mul_assoc]
      _ = Matrix.trace ((B * A * B) * A) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]

lemma fderiv_traceSquare {n : ℕ} (A H : Mat n) :
    fderiv ℝ traceSquare A H = 2 * (A * H).trace := by
  have h := (traceL n).hasFDerivAt.comp A ((hasFDerivAt_id A).fun_mul' (hasFDerivAt_id A))
  change HasFDerivAt traceSquare _ A at h
  rw [h.fderiv]
  change (A * H + H * A).trace = _
  rw [Matrix.trace_add, Matrix.trace_mul_comm H A]
  ring

lemma differentiable_hamiltonian {n : ℕ} (form : SymplecticForm n) (L : BoundedMap (Mat n) ℝ) :
    Differentiable ℝ (fun A : Mat n => (form.equiv A).symm L) := by
  intro A
  -- Use inversion of endomorphisms after identifying the dual with the matrix space.
  let e := (form.equiv A).symm
  let F : Mat n → BoundedMap (Mat n) (Mat n) := fun x =>
    e.toContinuousLinearMap.comp (form.flat x)
  have hF : DifferentiableAt ℝ F A :=
    (differentiableAt_const e.toContinuousLinearMap).clm_comp (form.smooth.differentiable (by simp) A)
  let units (x : Mat n) : (BoundedMap (Mat n) (Mat n))ˣ := ((form.equiv x).trans e).toUnit
  have unit_eq (x : Mat n) : (↑(units x) : BoundedMap (Mat n) (Mat n)) = F x := by
    ext y
    rfl
  have hunit : IsUnit (F A) := ⟨units A, unit_eq A⟩
  have hdiff := hF.inverse hunit
  have happ := hdiff.clm_apply (differentiableAt_const (e L))
  have heq : (fun x : Mat n => (form.equiv x).symm L) =
      fun x => (Ring.inverse (F x)) (e L) := by
    funext x
    rw [← unit_eq x, Ring.inverse_unit]
    change (form.equiv x).symm L = (form.equiv x).symm (e.symm (e L))
    rw [e.symm_apply_apply]
  rw [heq]
  exact happ

lemma invariance_at_zero {V : Type} [NormedRing V] [NormedAlgebra ℝ V]
    {g : V → ℝ} {L : V →L[ℝ] ℝ}
    (hg : ∀ A B, g (A * B) = g (B * A)) (hd : HasFDerivAt g L 0)
    (A B : V) : L (A * B) = L (B * A) := by
  let left := ContinuousLinearMap.mul ℝ V B
  let right := (ContinuousLinearMap.mul ℝ V).flip B
  have hl : HasFDerivAt (fun X => g (B * X)) (L.comp left) 0 := by
    apply HasFDerivAt.comp 0 _ left.hasFDerivAt
    simpa using hd
  have hr : HasFDerivAt (fun X => g (X * B)) (L.comp right) 0 := by
    apply HasFDerivAt.comp 0 _ right.hasFDerivAt
    simpa using hd
  have he : (fun X => g (X * B)) = (fun X => g (B * X)) := funext (fun X => hg X B)
  rw [he] at hr
  exact DFunLike.congr_fun (hr.fderiv.symm.trans hl.fderiv) A

lemma scalar_from_trace {n : ℕ} [Nonempty (Fin (2 * n))]
    (W : Mat n) (h : ∀ A B : Mat n, ((A * B) * W).trace = ((B * A) * W).trace) :
    ∃ r : ℝ, W = r • (1 : Mat n) := by
  classical
  have commutes (B : Mat n) : B * W = W * B := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro A
    simpa only [← mul_assoc, Matrix.trace_mul_cycle A W B] using h A B
  have diag_eq (i j : Fin (2 * n)) : W i i = W j j := by
    have key := congrArg (fun X : Mat n => X i j) (commutes (Matrix.single i j 1))
    simpa using key.symm
  have off (i j : Fin (2 * n)) (hij : i ≠ j) : W i j = 0 := by
    have key := congrArg (fun X : Mat n => X i j) (commutes (Matrix.single i i 1))
    simpa [Matrix.mul_single_apply_of_ne 1 i i i j hij.symm W] using key
  obtain ⟨i⟩ := ‹Nonempty (Fin (2 * n))›
  refine ⟨W i i, ?_⟩
  ext j k
  by_cases he : j = k
  · subst k
    simpa using diag_eq j i
  · simp [off j k he, Matrix.one_apply_ne he]

lemma no_closed_brackets {n : ℕ} (hn : 0 < n) (form : SymplecticForm n)
    (h : ∀ f g : Mat n → ℝ, Invariant f → Invariant g → Invariant (poissonBracket form f g)) :
    False := by
  let X : Mat n → Mat n := fun A => (form.equiv A).symm (traceL n)
  let G : Mat n → ℝ := fun A => (A * X A).trace
  have hX : Differentiable ℝ X := differentiable_hamiltonian form (traceL n)
  have hbr := (h traceSquare (traceL n) (traceSquare_invariant n) (trace_invariant n)).2
  have hformula (A : Mat n) : poissonBracket form traceSquare (traceL n) A = 2 * G A := by
    unfold poissonBracket
    rw [(traceL n).hasFDerivAt.fderiv, fderiv_traceSquare]
  have hg (A B : Mat n) : G (A * B) = G (B * A) := by
    have hh := hbr A B
    rw [hformula, hformula] at hh
    linarith
  let L := (traceL n).comp ((ContinuousLinearMap.mul ℝ (Mat n)).flip (X 0))
  have hD : HasFDerivAt G L 0 := by
    have hd := (traceL n).hasFDerivAt.comp (0 : Mat n)
      ((hasFDerivAt_id (0 : Mat n)).fun_mul' (hX 0).hasFDerivAt)
    apply hd.congr_fderiv
    ext H
    change (0 * fderiv ℝ X 0 H + H * X 0).trace = (H * X 0).trace
    simp
  have htrace (A B : Mat n) : ((A * B) * X 0).trace = ((B * A) * X 0).trace :=
    invariance_at_zero hg hD A B
  have hn' : 0 < 2 * n := by omega
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, hn'⟩⟩
  obtain ⟨r, hr⟩ := scalar_from_trace (X 0) htrace
  have hflat : form.flat 0 (X 0) = traceL n := (form.equiv 0).apply_symm_apply (traceL n)
  have htr : (X 0).trace = 0 := by
    rw [← traceL_apply, ← hflat]
    exact form.alternating _ _
  have hr0 : r = 0 := by
    rw [hr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    exact (mul_eq_zero.mp htr).resolve_right (by exact_mod_cast hn'.ne')
  have hX0 : X 0 = 0 := by simp [hr, hr0]
  have hv := DFunLike.congr_fun hflat (1 : Mat n)
  rw [hX0, map_zero, zero_apply, traceL_apply,
    Matrix.trace_one, Fintype.card_fin] at hv
  exact (by exact_mod_cast hn'.ne' : ((2 * n : ℕ) : ℝ) ≠ 0) hv.symm

end Symplectic244453

open OMA.S_mo_244453 Symplectic244453

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244453.main) := by
  intro h
  obtain ⟨form, hform⟩ := h 1 (by decide)
  exact no_closed_brackets (by decide) form hform
