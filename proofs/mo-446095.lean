import OMAStatements.S_mo_446095

open scoped BigOperators Matrix

namespace OMA.Mo446095

open OMA.S_mo_446095 Polynomial

/-- In any finite-dimensional algebra, a nonzero adjoint weight forces a
nilpotent operator. -/
private lemma root_nilpotent {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (H E : A) (hE : H * E - E * H = (2 : ℂ) • E) :
    ∃ n : ℕ, E ^ n = 0 := by
  let ad : Module.End ℂ A :=
    { toFun := fun X => H * X - X * H
      map_add' := fun X Y => by simp only [mul_add, add_mul]; abel
      map_smul' := fun c X => by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }
  have weight (n : ℕ) : H * E ^ n - E ^ n * H = (2 * (n : ℂ)) • E ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (H * E - E * H) * E ^ n + E * (H * E ^ n - E ^ n * H) := by
          rw [pow_succ']; noncomm_ring
        _ = _ := by
          rw [hE, ih, pow_succ']
          simp only [smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
          module
  by_contra! hp
  have hinj : Function.Injective (fun n : ℕ => 2 * (n : ℂ)) := by
    intro n m hm
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hm
  have independent := ad.eigenvectors_linearIndependent' _ hinj (fun n => E ^ n)
    (fun n => ⟨by
      rw [Module.End.mem_eigenspace_iff]
      change H * E ^ n - E ^ n * H = _
      exact weight n, hp n⟩)
  exact independent.finite.false

section

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (E F H : A)
variable (hE : H * E - E * H = (2 : ℂ) • E)
variable (hF : H * F - F * H = -((2 : ℂ) • F))
variable (eF : E * F - F * E = H)

include hF in
private lemma cartan_lowering (n : ℕ) :
    H * F ^ n = F ^ n * H + (-2 * (n : ℂ)) • F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show F ^ (n + 1) = F * F ^ n by rw [pow_succ']]
    have hx : H * F = F * H - (2 : ℂ) • F := by
      exact sub_eq_iff_eq_add.mp hF |>.trans (by abel)
    rw [← mul_assoc, hx, sub_mul, mul_assoc, ih]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, Nat.cast_succ, mul_assoc]
    module

include hF eF in
private lemma reorder (n : ℕ) :
    E * F ^ (n + 1) - F ^ (n + 1) * E =
      (n + 1 : ℂ) • (F ^ n * (H - algebraMap ℂ A (n : ℂ))) := by
  induction n with
  | zero => simpa using eF
  | succ n ih =>
    calc
      _ = (E * F - F * E) * F ^ (n + 1) +
          F * (E * F ^ (n + 1) - F ^ (n + 1) * E) := by
        rw [pow_succ']; noncomm_ring
      _ = _ := by
        rw [eF, cartan_lowering F H hF, ih]
        have hc (a : ℂ) (x : A) : x * algebraMap ℂ A a = a • x :=
          (Algebra.commutes a x).symm.trans (Algebra.smul_def a x).symm
        have hpow : F * F ^ n = F ^ (n + 1) := (pow_succ' F n).symm
        simp only [mul_sub, hc, smul_sub, smul_smul, mul_smul_comm, ← mul_assoc,
          hpow, Nat.cast_succ]
        module

private noncomputable def shift (p : Polynomial ℂ) : Polynomial ℂ := p.comp (X - C 2)

include hE in
private lemma shift_eval (p : Polynomial ℂ) :
    E * aeval H p = aeval H (shift p) * E := by
  have hx : E * H = (H - algebraMap ℂ A 2) * E := by
    rw [sub_mul, ← Algebra.smul_def]
    exact (sub_eq_iff_eq_add.mp hE).symm ▸ (by abel)
  have hp (n : ℕ) : E * H ^ n = (H - algebraMap ℂ A 2) ^ n * E := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hx, ← mul_assoc, ← pow_succ]
  rw [shift, aeval_comp]
  simp only [map_sub, aeval_X, aeval_C]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, hp]

variable (L : A →ₗ[ℂ] ℂ)

private noncomputable def moment (m n : ℕ) (p : Polynomial ℂ) (k : ℕ) : ℂ :=
  L (E ^ m * F ^ n * aeval H p * E ^ k)

include hE hF eF in
private lemma moment_step (m n : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    moment E F H L (m + 1) (n + 1) p k =
      moment E F H L m n (C (n + 1 : ℂ) * (X - C (n : ℂ)) * p) k +
      moment E F H L m (n + 1) (shift p) (k + 1) := by
  have h := sub_eq_iff_eq_add.mp (reorder E F H hF eF n)
  have hmove := shift_eval E H hE p
  unfold moment
  simp only [map_mul, map_sub, aeval_C, aeval_X]
  rw [pow_succ E m]
  rw [mul_assoc (E ^ m) E, h]
  simp only [mul_add, add_mul, map_add, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hmove, pow_succ' E k, add_smul, one_smul, map_smul, smul_eq_mul]

private noncomputable def diagonal : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => diagonal n * (C (n + 1 : ℂ) * (X - C (n : ℂ)))

private noncomputable def aboveDiagonal : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => diagonal (n + 1) +
      aboveDiagonal n * (C (n + 1 : ℂ) * (X - C (n + 2 : ℂ)))

private lemma shift_step (n : ℕ) (p : Polynomial ℂ) :
    shift (C (n + 1 : ℂ) * (X - C (n : ℂ)) * p) =
      C (n + 1 : ℂ) * (X - C (n + 2 : ℂ)) * shift p := by
  simp only [shift, mul_comp, sub_comp, C_comp, X_comp]
  rw [show C ((n : ℂ) + 2) = C 2 + C (n : ℂ) by rw [add_comm, C_add]]
  ring

variable (vanish : ∀ (n s k : ℕ), 0 < n → L (F ^ n * H ^ s * E ^ k) = 0)

include vanish in
private lemma base_vanish {n : ℕ} (hn : 0 < n) (p : Polynomial ℂ) (k : ℕ) :
    moment E F H L 0 n p k = 0 := by
  unfold moment
  simp only [pow_zero, one_mul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq, add_zero]
  | monomial n' c =>
    simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
      map_smul, vanish n n' k hn, smul_zero]

include hE hF eF vanish in
private lemma below_zero (m n : ℕ) (hmn : m < n) (p : Polynomial ℂ) (k : ℕ) :
    moment E F H L m n p k = 0 := by
  induction m generalizing n p k with
  | zero => exact base_vanish E F H L vanish hmn p k
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [moment_step E F H hE hF eF, ih n (by omega), ih (n + 1) (by omega), add_zero]

include hE hF eF vanish in
private lemma on_diagonal (n : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    moment E F H L n n p k = moment E F H L 0 0 (diagonal n * p) k := by
  induction n generalizing p k with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [moment_step E F H hE hF eF, below_zero E F H hE hF eF L vanish n (n + 1)
      (by omega), add_zero, ih, diagonal]
    simp only [mul_assoc]

include hE hF eF vanish in
private lemma above_diagonal (n : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    moment E F H L (n + 1) n p k =
      moment E F H L 0 0 (aboveDiagonal n * shift p) (k + 1) := by
  induction n generalizing p k with
  | zero =>
    simp only [moment, aboveDiagonal, zero_add, pow_one, pow_zero, one_mul, mul_one]
    rw [shift_eval E H hE, mul_assoc, ← pow_succ' E k]
  | succ n ih =>
    rw [moment_step E F H hE hF eF, ih, on_diagonal E F H hE hF eF L vanish
      (n + 1) (shift p) (k + 1), shift_step]
    simp only [aboveDiagonal, moment, pow_zero, one_mul, add_mul, map_add, mul_assoc]
    exact add_comm _ _

end

private lemma diagonal_const (n : ℕ) : (diagonal (n + 1)).coeff 0 = 0 := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih => rw [diagonal, mul_coeff_zero, ih, zero_mul]

private lemma diagonal_linear (n : ℕ) : (diagonal (n + 1)).coeff 1 ≠ 0 := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [diagonal, ← mul_assoc, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_mul_C,
      diagonal_const, zero_mul, zero_sub, neg_ne_zero]
    have h₁ : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h₂ : (n : ℂ) + 1 + 1 ≠ 0 := by
      simpa only [Nat.cast_succ] using (Nat.cast_add_one_ne_zero (R := ℂ) (n + 1))
    simp only [coeff_mul_C, Nat.cast_succ]
    exact mul_ne_zero (mul_ne_zero ih h₂) h₁

private lemma above_const (n : ℕ) : (aboveDiagonal n).coeff 0 ≠ 0 := by
  induction n with
  | zero => simp [aboveDiagonal]
  | succ n ih =>
    simp only [aboveDiagonal, coeff_add, diagonal_const, zero_add, mul_coeff_zero, coeff_C_zero,
      coeff_sub, coeff_X_zero, zero_sub]
    exact mul_ne_zero ih (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (n + 1))))

/-- A functional specified on the monomials `H ^ s` acts by a coefficient
on every polynomial in `H`. -/
private lemma eval_coeff {A : Type*} [Ring A] [Algebra ℂ A]
    (T H : A) (L : A →ₗ[ℂ] ℂ) (j : ℕ)
    (h : ∀ s : ℕ, L (H ^ s * T) = if s = j then 1 else 0)
    (p : Polynomial ℂ) : L (aeval H p * T) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, coeff_add]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, map_smul, h,
      coeff_monomial, smul_eq_mul]
    by_cases hs : n = j <;> simp_all [eq_comm]

private lemma forbid_upper {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (E F H : A) (L : A →ₗ[ℂ] ℂ) (j k : ℕ)
    (hE : H * E - E * H = (2 : ℂ) • E)
    (hF : H * F - F * H = -((2 : ℂ) • F))
    (eF : E * F - F * E = H)
    (hm : ∀ r s t : ℕ, L (F ^ r * H ^ s * E ^ t) =
      if r = 0 ∧ s = j ∧ t = k then 1 else 0)
    (hjk : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) : False := by
  have vanish (n s t : ℕ) (hn : 0 < n) : L (F ^ n * H ^ s * E ^ t) = 0 := by
    simp [hm, Nat.ne_of_gt hn]
  have hl (s : ℕ) : L (H ^ s * E ^ k) = if s = j then 1 else 0 := by
    simpa using hm 0 s k
  obtain ⟨n, hn⟩ := root_nilpotent H E hE
  have hn' : E ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := above_diagonal E F H hE hF eF L vanish n 1 0
    simp only [moment, hn', zero_mul, map_zero, pow_zero, one_mul, shift, one_comp, zero_add,
      mul_one, pow_one] at h hl
    exact above_const n ((eval_coeff E H L 0 (by simpa using hl) _).symm.trans h.symm)
  · have h := on_diagonal E F H hE hF eF L vanish (n + 1) 1 0
    simp only [moment, hn', zero_mul, map_zero, pow_zero, one_mul, mul_one] at h hl
    exact diagonal_linear n
      ((eval_coeff (1 : A) H L 1 (by simpa using hl) _).symm.trans (by simpa using h.symm))

private lemma classical_model (r₀ s₀ t₀ : ℕ) (a : InFiniteDual (pbwCoordinate r₀ s₀ t₀)) :
    ∃ (d : ℕ) (E F H : Square d ℂ) (L : Square d ℂ →ₗ[ℂ] ℂ),
      H * E - E * H = (2 : ℂ) • E ∧ H * F - F * H = -((2 : ℂ) • F) ∧
      E * F - F * E = H ∧ ∀ r s t : ℕ, L (F ^ r * H ^ s * E ^ t) =
        if r = r₀ ∧ s = s₀ ∧ t = t₀ then 1 else 0 := by
  classical
  obtain ⟨d, ρ, B, hb⟩ := a 1
  let f : Square d Series →+* Square d ℂ := PowerSeries.constantCoeff.mapMatrix
  let L : Square d ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => ∑ i, ∑ j, PowerSeries.constantCoeff (B i j) * M i j
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c M
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        congr 1
        funext i
        congr 1
        funext j
        ring }
  refine ⟨d, f ρ.E, f ρ.F, f ρ.H, L, ?_, ?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul, map_add, two_nsmul, two_smul] using congrArg f ρ.hE
  · simpa only [map_neg, map_sub, map_mul, map_add, two_nsmul, two_smul] using congrArg f ρ.hF
  · have h : f (quantumBracket ρ.H) = f ρ.H := by
      ext i j
      simp [f, quantumBracket, sinhDenominator, RingHom.mapMatrix_apply, Matrix.map_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    simpa only [map_sub, map_mul, h] using congrArg f ρ.eF
  · intro r s t
    have h := hb r s t 0 (by decide)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      at h
    have hf : f (ρ.F ^ r * ρ.H ^ s * ρ.E ^ t) = f ρ.F ^ r * f ρ.H ^ s * f ρ.E ^ t := by
      simp only [map_mul, map_pow]
    rw [← hf]
    change (∑ i, ∑ j, PowerSeries.constantCoeff (B i j) *
      (f (ρ.F ^ r * ρ.H ^ s * ρ.E ^ t)) i j) = _
    simp only [coefficient, map_sum, map_mul] at h
    simpa only [pbwCoordinate, map_one, map_zero, f,
      RingHom.mapMatrix_apply, Matrix.map_apply, apply_ite] using h

end OMA.Mo446095

open OMA.Mo446095

theorem OMA.solution : type_of% @OMA.S_mo_446095.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    obtain ⟨d, E, F, H, L, hE, hF, eF, hm⟩ := classical_model 0 0 1 ha
    exact forbid_upper E F H L 0 1 hE hF eF hm (Or.inl ⟨rfl, rfl⟩)
  · intro ha
    obtain ⟨d, E, F, H, L, hE, hF, eF, hm⟩ := classical_model 1 0 0 ha
    let L' := L.comp (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap
    apply forbid_upper Fᵀ Eᵀ Hᵀ L' 0 1
    · simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul, neg_sub] using
        congrArg Neg.neg (congrArg Matrix.transpose hF)
    · simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul, neg_sub] using
        congrArg Neg.neg (congrArg Matrix.transpose hE)
    · simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose eF
    · intro r s t
      simpa [L', Matrix.transpose_mul, Matrix.transpose_pow, mul_assoc,
        and_comm, and_left_comm, and_assoc]
        using hm t s r
    · exact Or.inl ⟨rfl, rfl⟩
  · intro ha
    obtain ⟨d, E, F, H, L, hE, hF, eF, hm⟩ := classical_model 0 1 0 ha
    exact forbid_upper E F H L 1 0 hE hF eF hm (Or.inr ⟨rfl, rfl⟩)

