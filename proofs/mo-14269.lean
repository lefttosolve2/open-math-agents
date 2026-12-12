import OMAStatements.S_mo_14269
import Mathlib.Tactic

/-
Crux. For all f g : ℝ → ℝ, k₁ k₂ : ℤ, u : ℝ → Fin 2 → ℂ, du : Fin 2 → ℂ,
and x : Fin 3 → ℝ, suppose that for every a : Fin 2,
  HasDerivAt (fun t : ℝ => u t a) (du a) (x 0).
With
  E (y : Fin 3 → ℝ) := Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) +
    (k₂ : ℂ) * (y 2 : ℂ)))
  p := (k₁ : ℂ) + (f (x 0) : ℂ)
  q := (k₂ : ℂ) + (g (x 0) : ℂ),
the identity is
  spinCDirac (fun y => ![0, f (y 0), g (y 0)]) (fun y => E y • u (y 0)) x =
    E x • ![-Complex.I * du 1 + (-Complex.I * p) * u (x 0) 1 + q * u (x 0) 0,
             -Complex.I * du 0 + (Complex.I * p) * u (x 0) 0 - q * u (x 0) 1].
-/

open scoped BigOperators Matrix
open OMA.S_mo_14269

namespace OMA

private theorem I_cube : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]
  ring

private noncomputable def phase (b : Fin 3 → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, b j * (x j : ℂ))

private theorem phase_slice (b : Fin 3 → ℂ) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => phase b (Function.update x j t))
      (phase b x * (Complex.I * b j)) (x j) := by
  let c := ∑ i ∈ Finset.univ.erase j, b i * (x i : ℂ)
  have hsum (t : ℝ) :
      (∑ i : Fin 3, b i * (Function.update x j t i : ℂ)) = c + b j * (t : ℂ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hx : c + b j * (x j : ℂ) = ∑ i : Fin 3, b i * (x i : ℂ) := by
    simpa only [Function.update_eq_self] using (hsum (x j)).symm
  have h := (hasDerivAt_id (x j)).ofReal_comp.const_mul (b j)
  have hexp := ((h.const_add c).const_mul Complex.I).cexp
  have heq : (fun t : ℝ => phase b (Function.update x j t)) =
      (fun t : ℝ => Complex.exp (Complex.I * (c + b j * (t : ℂ)))) := by
    funext t
    rw [phase, hsum]
  rw [heq]
  simpa only [id_eq, mul_one, Complex.ofReal_one, hx, phase] using hexp

private theorem pauli_vec_zero (v : Fin 2 → ℂ) :
    Matrix.mulVec (pauli 0) v = ![v 1, v 0] := by
  funext a
  fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem pauli_vec_one (v : Fin 2 → ℂ) :
    Matrix.mulVec (pauli 1) v = ![-Complex.I * v 1, Complex.I * v 0] := by
  funext a
  fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem pauli_vec_two (v : Fin 2 → ℂ) :
    Matrix.mulVec (pauli 2) v = ![v 0, -v 1] := by
  funext a
  fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def modeCoeff (k₁ k₂ : ℤ) : Fin 3 → ℂ := ![0, (k₁ : ℂ), (k₂ : ℂ)]

private theorem phase_mode (k₁ k₂ : ℤ) (x : Fin 3 → ℝ) :
    phase (modeCoeff k₁ k₂) x =
      Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) := by
  simp [phase, modeCoeff, Fin.sum_univ_three]

private noncomputable def mode (k₁ k₂ : ℤ) (u : ℝ → Fin 2 → ℂ)
    (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  phase (modeCoeff k₁ k₂) x • u (x 0)

private noncomputable def reduced (p q : ℂ) (u du : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-Complex.I * du 1 + (-Complex.I * p) * u 1 + q * u 0,
    -Complex.I * du 0 + (Complex.I * p) * u 0 - q * u 1]

private theorem mode_partial (k₁ k₂ : ℤ) (u : ℝ → Fin 2 → ℂ)
    (du : Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hu : ∀ a, HasDerivAt (fun t => u t a) (du a) (x 0))
    (j : Fin 3) (a : Fin 2) :
    partialDeriv j (mode k₁ k₂ u) x a =
      phase (modeCoeff k₁ k₂) x *
        (Complex.I * modeCoeff k₁ k₂ j * u (x 0) a + if j = 0 then du a else 0) := by
  have huj : HasDerivAt (fun t : ℝ => u (Function.update x j t 0) a)
      (if j = 0 then du a else 0) (x j) := by
    by_cases hj : j = 0
    · subst j
      simpa only [Function.update_self, if_pos rfl, if_true] using hu a
    · simpa only [Function.update_of_ne (Ne.symm hj), if_neg hj] using
        (hasDerivAt_const (x := x j) (c := u (x 0) a))
  have h := ((phase_slice (modeCoeff k₁ k₂) x j).fun_mul huj).deriv
  unfold partialDeriv
  simp only [mode, Pi.smul_apply, smul_eq_mul]
  rw [h, Function.update_eq_self]
  ring

private theorem mode_action (f g : ℝ → ℝ) (k₁ k₂ : ℤ)
    (u : ℝ → Fin 2 → ℂ) (du : Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hu : ∀ a, HasDerivAt (fun t => u t a) (du a) (x 0)) :
    spinCDirac (fun y => ![0, f (y 0), g (y 0)]) (mode k₁ k₂ u) x =
      phase (modeCoeff k₁ k₂) x •
        reduced ((k₁ : ℂ) + (f (x 0) : ℂ)) ((k₂ : ℂ) + (g (x 0) : ℂ)) (u (x 0)) du := by
  funext a
  unfold spinCDirac
  rw [Fin.sum_univ_three, pauli_vec_zero, pauli_vec_one, pauli_vec_two]
  fin_cases a <;>
    simp [mode, reduced, mode_partial k₁ k₂ u du x hu, modeCoeff] <;>
    ring_nf <;> simp only [Complex.I_sq, I_cube] <;> ring

private theorem pauli_basic (j : Fin 3) :
    Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1 := by
  fin_cases j <;> constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [pauli, Matrix.conjTranspose_apply, Complex.star_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.I_sq]

private theorem pauli_cyclic :
    pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
    pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
    pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
    pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
    pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
    pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private theorem symbol_entries (ξ : Fin 3 → ℝ) :
    diracSymbol ξ =
      Matrix.of ![![(ξ 2 : ℂ), (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)],
        ![(ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ), -(ξ 2 : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracSymbol, Fin.sum_univ_three, pauli] <;> ring

private theorem symbol_hermitian (ξ : Fin 3 → ℝ) :
    Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ := by
  rw [symbol_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, Complex.star_def] <;> ring

private theorem symbol_sq (ξ : Fin 3 → ℝ) :
    diracSymbol ξ * diracSymbol ξ =
      ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [symbol_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem norm_sq_nonneg (ξ : Fin 3 → ℝ) :
    0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem symbol_eigenvalue (ξ : Fin 3 → ℝ) (c : ℂ) (v : Fin 2 → ℂ)
    (hv : v ≠ 0) (he : Matrix.mulVec (diracSymbol ξ) v = c • v) :
    let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    c = (r : ℂ) ∨ c = -(r : ℂ) := by
  intro r
  have hr : (r : ℂ)^2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (norm_sq_nonneg ξ)
  have h : c • (c • v) = (r : ℂ)^2 • v := calc
    c • (c • v) = (diracSymbol ξ).mulVec ((diracSymbol ξ).mulVec v) := by
      rw [he, Matrix.mulVec_smul, he]
    _ = (r : ℂ)^2 • v := by
      rw [Matrix.mulVec_mulVec, symbol_sq, Matrix.smul_mulVec, Matrix.one_mulVec, ← hr]
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    contrapose! hv
    exact funext hv
  have hca := congrFun h a
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] at hca
  have hc : c * c = (r : ℂ)^2 := mul_right_cancel₀ ha hca
  have hfactor : (c - (r : ℂ)) * (c + (r : ℂ)) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hfactor with hzero | hzero
  · exact Or.inl (sub_eq_zero.mp hzero)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hzero)

private theorem symbol_eigenvectors (ξ : Fin 3 → ℝ) :
    let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    ∃ (vp vm : Fin 2 → ℂ), vp ≠ 0 ∧ vm ≠ 0 ∧
      star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
      Matrix.mulVec (diracSymbol ξ) vp = (r : ℂ) • vp ∧
      Matrix.mulVec (diracSymbol ξ) vm = -(r : ℂ) • vm := by
  intro r
  let z : ℂ := (ξ 2 : ℂ)
  let w : ℂ := (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)
  have hz : star z = z := by simp [z, Complex.star_def]
  have hw : star w = (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ) := by
    simp [w, Complex.star_def]
    ring
  have hr : star (r : ℂ) = (r : ℂ) := by simp [Complex.star_def]
  have hmatrix : diracSymbol ξ = Matrix.of ![![z, star w], ![w, -z]] := by
    rw [symbol_entries, hw]
  have hrel : z^2 + star w * w = (r : ℂ)^2 := by
    have hr2 : (r : ℂ)^2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (norm_sq_nonneg ξ)
    rw [hw, hr2]
    dsimp [z, w]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [Complex.star_def] at hrel
  rw [hmatrix]
  by_cases hzero : (r : ℂ) + z = 0 ∧ w = 0
  · have hn : z = -(r : ℂ) := by linear_combination hzero.1
    rw [hn, hzero.2, star_zero]
    refine ⟨![0, 1], ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrFun h (1 : Fin 2)
      simpa using h1
    · intro h
      have h0 := congrFun h (0 : Fin 2)
      simpa using h0
    · simp
    · funext a
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · funext a
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![(r : ℂ) + z, w], ![-star w, (r : ℂ) + z], ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hzero
      exact ⟨by simpa using congrFun h (0 : Fin 2), by simpa using congrFun h (1 : Fin 2)⟩
    · intro h
      have h0 : -star w = 0 := by simpa using congrFun h (0 : Fin 2)
      have h1 : (r : ℂ) + z = 0 := by simpa using congrFun h (1 : Fin 2)
      exact hzero ⟨h1, by simpa using h0⟩
    · simp [star_add, hz, hr]
      ring
    · funext a
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        first | (ring; done) | linear_combination hrel
    · funext a
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        first | (ring; done) | linear_combination -hrel

private theorem reduced_deriv (p q : ℝ → ℂ)
    (u du : ℝ → Fin 2 → ℂ) (ddu : Fin 2 → ℂ) (p' q' : ℂ) (t : ℝ)
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t)
    (hu : ∀ a, HasDerivAt (fun s => u s a) (du t a) t)
    (hdu : ∀ a, HasDerivAt (fun s => du s a) (ddu a) t) (a : Fin 2) :
    HasDerivAt (fun s => reduced (p s) (q s) (u s) (du s) a)
      ((reduced (p t) (q t) (du t) ddu +
        p' • Matrix.mulVec (pauli 1) (u t) + q' • Matrix.mulVec (pauli 2) (u t)) a) t := by
  fin_cases a
  · have h := (((hdu 1).const_mul (-Complex.I)).fun_add
        ((hp.const_mul (-Complex.I)).fun_mul (hu 1))).fun_add (hq.fun_mul (hu 0))
    apply h.congr_deriv
    simp [reduced, pauli_vec_one, pauli_vec_two] <;> ring
  · have h := (((hdu 0).const_mul (-Complex.I)).fun_add
        ((hp.const_mul Complex.I).fun_mul (hu 0))).fun_sub (hq.fun_mul (hu 1))
    apply h.congr_deriv
    simp [reduced, pauli_vec_one, pauli_vec_two] <;> ring

private theorem reduced_twice (p q p' q' : ℂ) (u du ddu : Fin 2 → ℂ) :
    reduced p q (reduced p q u du)
        (reduced p q du ddu + p' • Matrix.mulVec (pauli 1) u + q' • Matrix.mulVec (pauli 2) u) =
      -ddu + Matrix.mulVec
        ((p ^ 2 + q ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + p' • pauli 2 - q' • pauli 1) u := by
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, pauli_vec_one, pauli_vec_two]
  funext a
  fin_cases a <;> simp [reduced, Matrix.vecHead, Matrix.vecTail] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem potential_hermitian (c p q : ℝ) :
    Matrix.conjTranspose
      ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (p : ℂ) • pauli 2 - (q : ℂ) • pauli 1) =
      (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (p : ℂ) • pauli 2 - (q : ℂ) • pauli 1 := by
  simp [Matrix.conjTranspose_smul, (pauli_basic 1).1, (pauli_basic 2).1, Complex.star_def]

private theorem potential_zero (p q : ℝ) :
    ((p : ℂ) • pauli 2 - (q : ℂ) • pauli 1 = 0) ↔ (p = 0 ∧ q = 0) := by
  constructor
  · intro h
    have hp : (p : ℂ) = 0 := by
      simpa [pauli] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    have hq : (q : ℂ) * Complex.I = 0 := by
      simpa [pauli] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    exact ⟨Complex.ofReal_eq_zero.mp hp,
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right Complex.I_ne_zero)⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem mode_squared (f g : ℝ → ℝ) (f' g' : ℝ) (k₁ k₂ : ℤ)
    (u u' u'' : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 0))
    (hu : ∀ (t : ℝ) (a : Fin 2), HasDerivAt (fun s => u s a) (u' t a) t)
    (hu' : ∀ a : Fin 2, HasDerivAt (fun s => u' s a) (u'' (x 0) a) (x 0)) :
    let α : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![0, f (y 0), g (y 0)]
    let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y =>
        Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
    Matrix.conjTranspose A = A ∧
      (((f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1 = 0) ↔ (f' = 0 ∧ g' = 0)) ∧
      spinCDirac α (spinCDirac α ψ) x =
        Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) •
          (-u'' (x 0) + Matrix.mulVec A (u (x 0))) := by
  dsimp only
  refine ⟨potential_hermitian _ _ _, potential_zero _ _, ?_⟩
  let p (t : ℝ) : ℂ := (k₁ : ℂ) + (f t : ℂ)
  let q (t : ℝ) : ℂ := (k₂ : ℂ) + (g t : ℂ)
  let U (t : ℝ) := reduced (p t) (q t) (u t) (u' t)
  let dU := reduced (p (x 0)) (q (x 0)) (u' (x 0)) (u'' (x 0)) +
    (f' : ℂ) • Matrix.mulVec (pauli 1) (u (x 0)) +
    (g' : ℂ) • Matrix.mulVec (pauli 2) (u (x 0))
  have hψ : (fun y : Fin 3 → ℝ =>
      Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)) =
      mode k₁ k₂ u := by
    funext y
    rw [mode, phase_mode]
  have hU : spinCDirac (fun y => ![0, f (y 0), g (y 0)]) (mode k₁ k₂ u) = mode k₁ k₂ U := by
    funext y
    exact mode_action f g k₁ k₂ u (u' (y 0)) y (hu (y 0))
  have hdU (a : Fin 2) : HasDerivAt (fun t => U t a) (dU a) (x 0) :=
    reduced_deriv p q u u' (u'' (x 0)) (f' : ℂ) (g' : ℂ) (x 0)
      (hf.ofReal_comp.const_add _) (hg.ofReal_comp.const_add _) (hu (x 0)) hu' a
  rw [hψ, hU, mode_action f g k₁ k₂ U dU x hdU, ← phase_mode k₁ k₂ x]
  change phase (modeCoeff k₁ k₂) x • reduced (p (x 0)) (q (x 0)) (U (x 0)) dU = _
  rw [show U (x 0) = reduced (p (x 0)) (q (x 0)) (u (x 0)) (u' (x 0)) from rfl]
  dsimp only [dU]
  rw [reduced_twice]
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast, p, q]

private theorem fourier_eq (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) :
    fourierSpinor k v = fun x => phase (fun j => (k j : ℂ)) x • v := by
  funext x
  simp [fourierSpinor, phase, Complex.ofReal_mul]

private theorem fourier_action (a : Fin 3 → ℝ) (k : Fin 3 → ℤ)
    (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    spinCDirac (fun _ => a) (fourierSpinor k v) x =
      fourierSpinor k (Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v) x := by
  rw [fourier_eq, fourier_eq]
  let e := phase (fun j => (k j : ℂ))
  change spinCDirac (fun _ => a) (fun y => e y • v) x =
    e x • Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v
  have hinner (j : Fin 3) :
      (-Complex.I) • partialDeriv j (fun y => e y • v) x + (a j : ℂ) • (e x • v) =
        e x • (((k j : ℂ) + (a j : ℂ)) • v) := by
    funext i
    have hd := ((phase_slice (fun j => (k j : ℂ)) x j).mul_const (v i)).deriv
    change deriv (fun t : ℝ => e (Function.update x j t) * v i) (x j) =
      e x * (Complex.I * (k j : ℂ)) * v i at hd
    simp only [partialDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd]
    ring_nf
    simp only [Complex.I_sq]
    ring
  unfold spinCDirac diracSymbol
  rw [Matrix.sum_mulVec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hinner, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec]
  simp only [Complex.ofReal_add, Complex.ofReal_intCast]

private theorem gauge_action (α : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ)
    (hφ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
    (hψ : ∀ (j : Fin 3) (a : Fin 2),
      DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
    spinCDirac (fun y j => α y j + dφ j)
      (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
      Complex.exp (-Complex.I * (φ x : ℂ)) • spinCDirac α ψ x := by
  let e : (Fin 3 → ℝ) → ℂ := fun y => Complex.exp (-Complex.I * (φ y : ℂ))
  change spinCDirac (fun y j => α y j + dφ j) (fun y => e y • ψ y) x =
    e x • spinCDirac α ψ x
  have hinner (j : Fin 3) :
      (-Complex.I) • partialDeriv j (fun y => e y • ψ y) x +
        ((α x j + dφ j : ℝ) : ℂ) • (e x • ψ x) =
        e x • ((-Complex.I) • partialDeriv j ψ x + (α x j : ℂ) • ψ x) := by
    funext i
    have he : HasDerivAt (fun t : ℝ => e (Function.update x j t))
        (e x * (-Complex.I * (dφ j : ℂ))) (x j) := by
      simpa only [Function.update_eq_self, e] using
        (((hφ j).ofReal_comp.const_mul (-Complex.I)).cexp)
    have hd := (he.fun_mul (hψ j i).hasDerivAt).deriv
    simp only [Function.update_eq_self] at hd
    simp only [partialDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, Complex.ofReal_add]
    ring_nf
    simp only [Complex.I_sq]
    ring
  unfold spinCDirac
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hinner, Matrix.mulVec_smul]

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_14269.main := by
  obtain ⟨h01, h12, h20, h01', h12', h20'⟩ := pauli_cyclic
  refine ⟨⟨pauli_basic, h01, h12, h20, h01', h12', h20',
    fun ξ => ⟨symbol_hermitian ξ, symbol_sq ξ⟩⟩, ⟨fourier_action, ?_⟩,
    gauge_action, mode_squared⟩
  intro ξ
  dsimp only
  exact ⟨symbol_eigenvalue ξ, symbol_eigenvectors ξ⟩
