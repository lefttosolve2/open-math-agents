import OMAStatements.S_mo_430662
import Mathlib

-- Problem: mo-430662, commutative Banach algebras with zero-dimensional maximal ideal space and disjoint supports of Gelfand transforms
-- Upstream: formal-conjectures statements/mo-430662.lean:0 (declaration OMA.S_mo_430662.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a counterexample. Let A be the algebra of complex sequences
-- x n = c + f n / (n + 1) with f bounded (the Lipschitz functions on {0} u {1/(n+1)}), written
-- as pairs (c, f) with the norm |c| + sup |f| and the product
-- (c, f) (d, g) = (c d, c g + d f + w f g), w n = 1 / (n + 1). It is a commutative unital
-- Banach algebra.
-- Characters: e_oo (c, f) = c and e_n (c, f) = c + w n f n. Every character is one of them:
-- with the idempotents d_n = (0, (n + 1) 1_n) one has x d_n = e_n (x) d_n, so a character with
-- chi (d_n) = 1 is e_n; if chi (d_n) = 0 for all n, then chi kills every (0, g) with g finitely
-- supported, hence (norm of a character is at most 1, and (0, f)^2 = (0, w f^2) is within
-- |f|^2 / (N + 1) of such elements) chi (0, f)^2 = 0 and chi = e_oo. So A is semisimple, the
-- sets {chi (d_n) = 1} are clopen, and by compactness of the character space the clopen sets
-- form a basis.
-- Take a = b = (0, 1) (the sequence 1 / (n + 1)) and eps = 1/2. If a b = a' b' and a', b' have
-- no common zero, then at e_oo exactly one of them vanishes, say a' = (0, f), b' = (m, g) with
-- m /= 0. Then f n (m + w n g n) = w n for all n, and |1 - f n| < 1/2 gives |f n| > 1/2, so
-- |m| <= (2 + |g|) / (n + 1) for every n, a contradiction.
-- The MathOverflow question 430662 had no answer when read through the Stack Exchange API on
-- 2026-11-30. The statement file says that its formaliser also has a negative answer; this
-- counterexample was found independently, without looking at it. No literature search was
-- made, so no claim of priority is made.

namespace OMA.Mo430662

open BoundedContinuousFunction

abbrev B : Type := BoundedContinuousFunction ℕ ℂ

theorem wbound (n : ℕ) : ‖(((n : ℝ) + 1)⁻¹ : ℂ)‖ ≤ 1 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (((n : ℝ) + 1)⁻¹ : ℂ) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h.le)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

-- the weight 1 / (n + 1)
noncomputable def w : B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℂ)) 1 wbound

theorem w_apply (n : ℕ) : w n = (((n : ℝ) + 1)⁻¹ : ℂ) := rfl

theorem w_norm : ‖w‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun n => wbound n

theorem w_mul (n : ℕ) : w n * ((n : ℂ) + 1) = 1 := by
  rw [w_apply]
  have h : ((n : ℂ) + 1) ≠ 0 := by
    have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  push_cast
  field_simp

theorem w_ne (n : ℕ) : w n ≠ 0 := fun h => by
  have := w_mul n
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem w_norm_apply (n : ℕ) : ‖w n‖ = ((n : ℝ) + 1)⁻¹ := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : w n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by rw [w_apply]; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h.le)]

-- The algebra: pairs (c, f) standing for the sequence c + f n / (n + 1), with the sum norm.
def A : Type := WithLp 1 (ℂ × B)

noncomputable instance : NormedAddCommGroup A :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (ℂ × B)))

noncomputable def modA : Module ℂ A :=
  inferInstanceAs (Module ℂ (WithLp 1 (ℂ × B)))

instance : CompleteSpace A := inferInstanceAs (CompleteSpace (WithLp 1 (ℂ × B)))

noncomputable def mk (c : ℂ) (f : B) : A := WithLp.toLp 1 (c, f)
noncomputable def p1 (x : A) : ℂ := (WithLp.ofLp x).1
noncomputable def p2 (x : A) : B := (WithLp.ofLp x).2

theorem p1_mk (c : ℂ) (f : B) : p1 (mk c f) = c := rfl
theorem p2_mk (c : ℂ) (f : B) : p2 (mk c f) = f := rfl
theorem p1_add (x y : A) : p1 (x + y) = p1 x + p1 y := rfl
theorem p2_add (x y : A) : p2 (x + y) = p2 x + p2 y := rfl
theorem p1_sub (x y : A) : p1 (x - y) = p1 x - p1 y := rfl
theorem p2_sub (x y : A) : p2 (x - y) = p2 x - p2 y := rfl
theorem p1_zero : p1 (0 : A) = 0 := rfl
theorem p2_zero : p2 (0 : A) = 0 := rfl

theorem ext' {x y : A} (h1 : p1 x = p1 y) (h2 : p2 x = p2 y) : x = y := by
  cases x with
  | toLp a =>
    cases y with
    | toLp b => exact congrArg (WithLp.toLp 1) (Prod.ext h1 h2)

theorem norm_def (x : A) : ‖x‖ = ‖p1 x‖ + ‖p2 x‖ := WithLp.prod_norm_eq_of_L1 x

noncomputable instance : Mul A :=
  ⟨fun x y => mk (p1 x * p1 y) (p1 x • p2 y + p1 y • p2 x + w * p2 x * p2 y)⟩

noncomputable instance : One A := ⟨mk 1 0⟩

theorem p1_mul (x y : A) : p1 (x * y) = p1 x * p1 y := rfl
theorem p2_mul (x y : A) : p2 (x * y) = p1 x • p2 y + p1 y • p2 x + w * p2 x * p2 y := rfl
theorem p1_one : p1 (1 : A) = 1 := rfl
theorem p2_one : p2 (1 : A) = 0 := rfl

theorem p2_mul_apply (x y : A) (n : ℕ) :
    p2 (x * y) n = p1 x * p2 y n + p1 y * p2 x n + w n * p2 x n * p2 y n := rfl

theorem norm_mul_le' (x y : A) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_def, norm_def x, norm_def y, p1_mul, p2_mul, norm_mul]
  have h1 : ‖p1 x • p2 y + p1 y • p2 x + w * p2 x * p2 y‖
      ≤ ‖p1 x‖ * ‖p2 y‖ + ‖p1 y‖ * ‖p2 x‖ + ‖p2 x‖ * ‖p2 y‖ := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_
    · rw [norm_smul, norm_smul]
    · refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_mul_le _ _).trans ?_
      calc ‖w‖ * ‖p2 x‖ ≤ 1 * ‖p2 x‖ := mul_le_mul_of_nonneg_right w_norm (norm_nonneg _)
        _ = ‖p2 x‖ := one_mul _
  nlinarith [norm_nonneg (p1 x), norm_nonneg (p1 y), norm_nonneg (p2 x), norm_nonneg (p2 y)]

noncomputable instance : NormedCommRing A :=
  { (inferInstance : NormedAddCommGroup A) with
    mul := (· * ·)
    one := 1
    mul_assoc := by
      intro x y z
      refine ext' (by simp only [p1_mul]; ring) ?_
      ext n
      simp only [p2_mul_apply, p1_mul]
      ring
    one_mul := by
      intro x
      refine ext' (by simp only [p1_mul, p1_one, one_mul]) ?_
      ext n
      simp only [p2_mul_apply, p1_one, p2_one, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      ring
    mul_one := by
      intro x
      refine ext' (by simp only [p1_mul, p1_one, mul_one]) ?_
      ext n
      simp only [p2_mul_apply, p1_one, p2_one, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      ring
    left_distrib := by
      intro x y z
      refine ext' (by simp only [p1_mul, p1_add]; ring) ?_
      ext n
      simp only [p2_mul_apply, p1_add, p2_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
      ring
    right_distrib := by
      intro x y z
      refine ext' (by simp only [p1_mul, p1_add]; ring) ?_
      ext n
      simp only [p2_mul_apply, p1_add, p2_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
      ring
    zero_mul := by
      intro x
      refine ext' (by simp only [p1_mul, p1_zero, zero_mul]) ?_
      ext n
      simp only [p2_mul_apply, p1_zero, p2_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      ring
    mul_zero := by
      intro x
      refine ext' (by simp only [p1_mul, p1_zero, mul_zero]) ?_
      ext n
      simp only [p2_mul_apply, p1_zero, p2_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      ring
    mul_comm := by
      intro x y
      refine ext' (by simp only [p1_mul]; ring) ?_
      ext n
      simp only [p2_mul_apply]
      ring
    norm_mul_le := norm_mul_le'
    dist_eq := fun x y => by
      rw [dist_eq_norm x y, ← norm_neg (x - y), neg_sub, sub_eq_neg_add] }

noncomputable instance : Algebra ℂ A :=
  @Algebra.ofModule ℂ A _ _ modA
    (by
      intro r x y
      refine ext' ?_ ?_
      · show r * p1 x * p1 y = r * (p1 x * p1 y)
        ring
      · ext n
        show (r * p1 x) * p2 y n + p1 y * (r * p2 x n) + w n * (r * p2 x n) * p2 y n
          = r * (p1 x * p2 y n + p1 y * p2 x n + w n * p2 x n * p2 y n)
        ring)
    (by
      intro r x y
      refine ext' ?_ ?_
      · show p1 x * (r * p1 y) = r * (p1 x * p1 y)
        ring
      · ext n
        show p1 x * (r * p2 y n) + (r * p1 y) * p2 x n + w n * p2 x n * (r * p2 y n)
          = r * (p1 x * p2 y n + p1 y * p2 x n + w n * p2 x n * p2 y n)
        ring)

theorem p1_smul (c : ℂ) (x : A) : p1 (c • x) = c * p1 x := rfl
theorem p2_smul (c : ℂ) (x : A) : p2 (c • x) = c • p2 x := rfl
theorem p2_smul_apply (c : ℂ) (x : A) (n : ℕ) : p2 (c • x) n = c * p2 x n := rfl

theorem smul_norm (c : ℂ) (x : A) : ‖c • x‖ ≤ ‖c‖ * ‖x‖ :=
  norm_smul_le (α := ℂ) (β := WithLp 1 (ℂ × B)) c x

noncomputable instance : NormedAlgebra ℂ A :=
  { (inferInstance : Algebra ℂ A) with
    norm_smul_le := smul_norm }

end OMA.Mo430662

namespace OMA.Mo430662

open BoundedContinuousFunction WeakDual

theorem p2_add_apply (x y : A) (n : ℕ) : p2 (x + y) n = p2 x n + p2 y n := rfl
theorem p2_sub_apply (x y : A) (n : ℕ) : p2 (x - y) n = p2 x n - p2 y n := rfl

noncomputable def phiInf : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := p1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (by
      intro x
      rw [one_mul, norm_def]
      exact le_add_of_nonneg_right (norm_nonneg _))

noncomputable def phiN (n : ℕ) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => p1 x + w n * p2 x n
      map_add' := fun x y => by
        show p1 (x + y) + w n * p2 (x + y) n = p1 x + w n * p2 x n + (p1 y + w n * p2 y n)
        rw [p1_add, p2_add_apply]; ring
      map_smul' := fun c x => by
        show p1 (c • x) + w n * p2 (c • x) n = c * (p1 x + w n * p2 x n)
        rw [p1_smul, p2_smul_apply]; ring } 1
    (by
      intro x
      rw [one_mul, norm_def]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      calc ‖w n‖ * ‖p2 x n‖ ≤ 1 * ‖p2 x‖ :=
            mul_le_mul (wbound n) (norm_coe_le_norm _ n) (norm_nonneg _) zero_le_one
        _ = ‖p2 x‖ := one_mul _)

theorem phiInf_apply (x : A) : phiInf x = p1 x := rfl
theorem phiN_apply (n : ℕ) (x : A) : phiN n x = p1 x + w n * p2 x n := rfl

noncomputable def chiInf : characterSpace ℂ A :=
  ⟨StrongDual.toWeakDual phiInf,
    ⟨fun h => by
        have h1 : phiInf (1 : A) = 0 := congrArg (fun ψ : WeakDual ℂ A => ψ (1 : A)) h
        rw [phiInf_apply, p1_one] at h1
        exact one_ne_zero h1,
     fun x y => by
        show phiInf (x * y) = phiInf x * phiInf y
        simp only [phiInf_apply, p1_mul]⟩⟩

noncomputable def chiN (n : ℕ) : characterSpace ℂ A :=
  ⟨StrongDual.toWeakDual (phiN n),
    ⟨fun h => by
        have h1 : phiN n (1 : A) = 0 := congrArg (fun ψ : WeakDual ℂ A => ψ (1 : A)) h
        rw [phiN_apply, p1_one, p2_one] at h1
        simp at h1,
     fun x y => by
        show phiN n (x * y) = phiN n x * phiN n y
        simp only [phiN_apply, p1_mul, p2_mul_apply]
        ring⟩⟩

theorem chiInf_apply (x : A) : chiInf x = p1 x := rfl
theorem chiN_apply (n : ℕ) (x : A) : chiN n x = p1 x + w n * p2 x n := rfl

-- the idempotent supported at n
noncomputable def dfun (n : ℕ) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ => if m = n then ((n : ℂ) + 1) else 0) ‖((n : ℂ) + 1)‖
    (by
      intro m
      split_ifs
      · exact le_rfl
      · simp)

theorem dfun_apply (n m : ℕ) : dfun n m = if m = n then ((n : ℂ) + 1) else 0 := rfl

noncomputable def dl (n : ℕ) : A := mk 0 (dfun n)

theorem mul_dl (x : A) (n : ℕ) : x * dl n = (p1 x + w n * p2 x n) • dl n := by
  refine ext' ?_ ?_
  · rw [p1_mul, p1_smul]
    show p1 x * 0 = (p1 x + w n * p2 x n) * 0
    ring
  · ext m
    rw [p2_mul_apply, p2_smul_apply]
    show p1 x * dfun n m + 0 * p2 x m + w m * p2 x m * dfun n m
      = (p1 x + w n * p2 x n) * dfun n m
    rw [dfun_apply]
    by_cases h : m = n
    · subst h
      rw [if_pos rfl]
      ring
    · rw [if_neg h]
      ring

theorem dl_idem (n : ℕ) : dl n * dl n = dl n := by
  rw [mul_dl]
  have h : p1 (dl n) + w n * p2 (dl n) n = 1 := by
    show (0 : ℂ) + w n * dfun n n = 1
    rw [dfun_apply, if_pos rfl, zero_add, w_mul]
  rw [h, one_smul]

theorem chi_dl (χ : characterSpace ℂ A) (n : ℕ) : χ (dl n) = 0 ∨ χ (dl n) = 1 := by
  have h : χ (dl n) * χ (dl n) = χ (dl n) := by rw [← map_mul, dl_idem]
  by_cases h0 : χ (dl n) = 0
  · exact Or.inl h0
  · exact Or.inr (mul_left_cancel₀ h0 (by rw [h, mul_one]))

theorem eval_cont (y : A) : Continuous fun χ : characterSpace ℂ A => χ y :=
  (WeakDual.eval_continuous y).comp continuous_subtype_val

theorem clopen (n : ℕ) : IsClopen {χ : characterSpace ℂ A | χ (dl n) = 1} := by
  constructor
  · exact isClosed_eq (eval_cont (dl n)) continuous_const
  · have h : {χ : characterSpace ℂ A | χ (dl n) = 1} = {χ : characterSpace ℂ A | χ (dl n) ≠ 0} := by
      ext χ
      constructor
      · intro h1 h0
        rw [Set.mem_setOf_eq] at h1
        rw [h1] at h0
        exact one_ne_zero h0
      · intro h1
        exact (chi_dl χ n).resolve_left h1
    rw [h]
    exact isOpen_ne_fun (eval_cont (dl n)) continuous_const

theorem claim1 (χ : characterSpace ℂ A) (n : ℕ) (hχ : χ (dl n) = 1) (x : A) :
    χ x = p1 x + w n * p2 x n := by
  have h := congrArg χ (mul_dl x n)
  rw [map_mul, map_smul, hχ, mul_one, smul_eq_mul, mul_one] at h
  exact h

noncomputable def trunc (g : B) (N : ℕ) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ => if m < N then g m else 0) ‖g‖
    (by
      intro m
      split_ifs
      · exact norm_coe_le_norm g m
      · simp)

theorem trunc_apply (g : B) (N m : ℕ) : trunc g N m = if m < N then g m else 0 := rfl

theorem chi_trunc (χ : characterSpace ℂ A) (h0 : ∀ n, χ (dl n) = 0) (g : B) (N : ℕ) :
    χ (mk 0 (trunc g N)) = 0 := by
  induction N with
  | zero =>
    have h : mk 0 (trunc g 0) = (0 : A) := by
      refine ext' rfl ?_
      ext m
      show trunc g 0 m = 0
      rw [trunc_apply, if_neg (Nat.not_lt_zero m)]
    rw [h, map_zero]
  | succ N ih =>
    have h : mk 0 (trunc g (N + 1)) = mk 0 (trunc g N) + (g N * w N) • dl N := by
      refine ext' ?_ ?_
      · rw [p1_add, p1_smul]
        show (0 : ℂ) = 0 + g N * w N * 0
        ring
      · ext m
        rw [p2_add_apply, p2_smul_apply]
        show trunc g (N + 1) m = trunc g N m + g N * w N * dfun N m
        rw [trunc_apply, trunc_apply, dfun_apply]
        rcases lt_trichotomy m N with h | h | h
        · rw [if_pos (by omega), if_pos h, if_neg (by omega)]
          ring
        · subst h
          rw [if_pos (by omega), if_neg (lt_irrefl m), if_pos rfl, mul_assoc, w_mul]
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
    rw [h, map_add, map_smul, ih, h0, smul_zero, add_zero]

theorem chi_norm (χ : characterSpace ℂ A) (y : A) : ‖χ y‖ ≤ ‖y‖ := by
  have h1 := WeakDual.CharacterSpace.norm_le_norm_one χ
  have h2 : ‖(1 : A)‖ = 1 := by
    rw [norm_def, p1_one, p2_one, norm_one, norm_zero, add_zero]
  have h3 := (WeakDual.toStrongDual (χ : WeakDual ℂ A)).le_opNorm y
  calc ‖χ y‖ ≤ ‖WeakDual.toStrongDual (χ : WeakDual ℂ A)‖ * ‖y‖ := h3
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (h1.trans h2.le) (norm_nonneg _)
    _ = ‖y‖ := one_mul _

theorem tail_bound (f : B) (N : ℕ) :
    ‖mk 0 (w * f * f - trunc (w * f * f) N)‖ ≤ ‖f‖ ^ 2 / ((N : ℝ) + 1) := by
  rw [norm_def, p1_mk, p2_mk, norm_zero, zero_add]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun m => ?_
  show ‖w m * f m * f m - trunc (w * f * f) N m‖ ≤ ‖f‖ ^ 2 / ((N : ℝ) + 1)
  rw [trunc_apply]
  by_cases h : m < N
  · rw [if_pos h]
    show ‖w m * f m * f m - w m * f m * f m‖ ≤ ‖f‖ ^ 2 / ((N : ℝ) + 1)
    rw [sub_self, norm_zero]
    positivity
  · rw [if_neg h, sub_zero, norm_mul, norm_mul, w_norm_apply]
    have hf := norm_coe_le_norm f m
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast not_lt.1 h
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h1 : ((m : ℝ) + 1)⁻¹ * ‖f m‖ ≤ ((N : ℝ) + 1)⁻¹ * ‖f‖ :=
      mul_le_mul hinv hf (norm_nonneg _) (by positivity)
    have h2 : ((m : ℝ) + 1)⁻¹ * ‖f m‖ * ‖f m‖ ≤ ((N : ℝ) + 1)⁻¹ * ‖f‖ * ‖f‖ :=
      mul_le_mul h1 hf (norm_nonneg _) (by positivity)
    have h3 : ((N : ℝ) + 1)⁻¹ * ‖f‖ * ‖f‖ = ‖f‖ ^ 2 / ((N : ℝ) + 1) := by
      rw [div_eq_mul_inv]; ring
    linarith

theorem chi_zero (χ : characterSpace ℂ A) (h0 : ∀ n, χ (dl n) = 0) (f : B) :
    χ (mk 0 f) = 0 := by
  have hsq : χ (mk 0 f) * χ (mk 0 f) = χ (mk 0 (w * f * f)) := by
    rw [← map_mul]
    congr 1
    refine ext' ?_ ?_
    · rw [p1_mul]
      show (0 : ℂ) * 0 = 0
      ring
    · ext m
      rw [p2_mul_apply]
      show (0 : ℂ) * f m + 0 * f m + w m * f m * f m = w m * f m * f m
      ring
  have hz : χ (mk 0 (w * f * f)) = 0 := by
    by_contra hne
    have hpos : 0 < ‖χ (mk 0 (w * f * f))‖ := norm_pos_iff.2 hne
    obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ ^ 2 / ‖χ (mk 0 (w * f * f))‖)
    have hsplit : mk 0 (w * f * f)
        = mk 0 (trunc (w * f * f) N) + mk 0 (w * f * f - trunc (w * f * f) N) := by
      refine ext' ?_ ?_
      · rw [p1_add]
        show (0 : ℂ) = 0 + 0
        ring
      · rw [p2_add]
        show w * f * f = trunc (w * f * f) N + (w * f * f - trunc (w * f * f) N)
        abel
    have h1 : χ (mk 0 (w * f * f)) = χ (mk 0 (w * f * f - trunc (w * f * f) N)) := by
      conv_lhs => rw [hsplit]
      rw [map_add, chi_trunc χ h0, zero_add]
    have h2 := chi_norm χ (mk 0 (w * f * f - trunc (w * f * f) N))
    have h3 := tail_bound f N
    rw [← h1] at h2
    have h4 := h2.trans h3
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hN1] at h4
    rw [div_lt_iff₀ hpos] at hN
    nlinarith
  rw [hz] at hsq
  exact mul_self_eq_zero.1 hsq

theorem chi_eq_p1 (χ : characterSpace ℂ A) (h : ∀ n, χ (dl n) ≠ 1) (x : A) : χ x = p1 x := by
  have h0 : ∀ n, χ (dl n) = 0 := fun n => (chi_dl χ n).resolve_right (h n)
  have hx : x = p1 x • (1 : A) + mk 0 (p2 x) := by
    refine ext' ?_ ?_
    · rw [p1_add, p1_smul]
      show p1 x = p1 x * 1 + 0
      ring
    · rw [p2_add, p2_smul]
      show p2 x = p1 x • (0 : B) + p2 x
      rw [smul_zero, zero_add]
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_one, chi_zero χ h0, add_zero, smul_eq_mul, mul_one]

theorem hyp1 (x : A) (hx : ∀ χ : characterSpace ℂ A, χ x = 0) : x = 0 := by
  have h1 : p1 x = 0 := hx chiInf
  refine ext' h1 ?_
  ext n
  have h2 : p1 x + w n * p2 x n = 0 := hx (chiN n)
  rw [h1, zero_add] at h2
  show p2 x n = 0
  exact (mul_eq_zero.1 h2).resolve_left (w_ne n)

theorem hyp2 : TopologicalSpace.IsTopologicalBasis {V : Set (characterSpace ℂ A) | IsClopen V} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen) ?_
  intro a u ha hu
  by_cases h : ∃ n, a (dl n) = 1
  · obtain ⟨n, hn⟩ := h
    refine ⟨{χ : characterSpace ℂ A | χ (dl n) = 1}, clopen n, hn, ?_⟩
    intro χ hχ
    have e : χ = a := DFunLike.ext _ _ fun x => by rw [claim1 χ n hχ x, claim1 a n hn x]
    rw [e]
    exact ha
  · have h' : ∀ n, a (dl n) ≠ 1 := fun n hn => h ⟨n, hn⟩
    have hK : IsCompact uᶜ := hu.isClosed_compl.isCompact
    have hcov : uᶜ ⊆ ⋃ n : ℕ, {χ : characterSpace ℂ A | χ (dl n) = 1} := by
      intro χ hχ
      by_contra hno
      have hχ' : ∀ n, χ (dl n) ≠ 1 := fun n hn => hno (Set.mem_iUnion.2 ⟨n, hn⟩)
      have e : χ = a := DFunLike.ext _ _ fun x => by rw [chi_eq_p1 χ hχ' x, chi_eq_p1 a h' x]
      rw [e] at hχ
      exact hχ ha
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun n => (clopen n).isOpen) hcov
    refine ⟨⋂ n ∈ t, {χ : characterSpace ℂ A | χ (dl n) = 1}ᶜ,
      isClopen_biInter_finset (fun n _ => (clopen n).compl), ?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
      intro n _
      exact h' n
    · intro χ hχ
      by_contra hχu
      have := ht hχu
      simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
      obtain ⟨n, hn, hχn⟩ := this
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq] at hχ
      exact hχ n hn hχn

theorem key (a' b' : A) (h1 : p1 a' = 0) (h2 : p1 b' ≠ 0) (hn : ‖mk 0 (1 : B) - a'‖ < 1 / 2)
    (heq : mk 0 (1 : B) * mk 0 (1 : B) = a' * b') : False := by
  have hf : ∀ n, 1 / 2 < ‖p2 a' n‖ := by
    intro n
    have e1 : ‖mk 0 (1 : B) - a'‖ = ‖p1 (mk 0 (1 : B) - a')‖ + ‖p2 (mk 0 (1 : B) - a')‖ :=
      norm_def _
    have e2 : ‖(1 : ℂ) - p2 a' n‖ ≤ ‖p2 (mk 0 (1 : B) - a')‖ :=
      norm_coe_le_norm (p2 (mk 0 (1 : B) - a')) n
    have e3 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - p2 a' n‖ + ‖p2 a' n‖ := by
      have := norm_add_le ((1 : ℂ) - p2 a' n) (p2 a' n)
      rwa [sub_add_cancel] at this
    rw [norm_one] at e3
    have e4 := norm_nonneg (p1 (mk 0 (1 : B) - a'))
    linarith
  have hpt : ∀ n, p2 a' n * (p1 b' + w n * p2 b' n) = w n := by
    intro n
    have h3 : p2 (mk 0 (1 : B) * mk 0 (1 : B)) n = p2 (a' * b') n := by rw [heq]
    rw [p2_mul_apply, p2_mul_apply, h1] at h3
    have h4 : (0 : ℂ) * 1 + 0 * 1 + w n * 1 * 1
        = 0 * p2 b' n + p1 b' * p2 a' n + w n * p2 a' n * p2 b' n := h3
    linear_combination (-1 : ℂ) * h4
  have hμ : 0 < ‖p1 b'‖ := norm_pos_iff.2 h2
  obtain ⟨n, hn'⟩ := exists_nat_gt ((2 + ‖p2 b'‖) / ‖p1 b'‖)
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have e1 : ‖p2 a' n‖ * ‖p1 b' + w n * p2 b' n‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [← norm_mul, hpt n, w_norm_apply]
  have e2 : ‖p1 b'‖ ≤ ‖p1 b' + w n * p2 b' n‖ + ‖w n * p2 b' n‖ := by
    have := norm_sub_le (p1 b' + w n * p2 b' n) (w n * p2 b' n)
    rwa [add_sub_cancel_right] at this
  have e3 : ‖w n * p2 b' n‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖p2 b'‖ := by
    rw [norm_mul, w_norm_apply]
    exact mul_le_mul_of_nonneg_left (norm_coe_le_norm _ n) ht.le
  have e4 : ‖p1 b' + w n * p2 b' n‖ ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
    nlinarith [hf n, norm_nonneg (p1 b' + w n * p2 b' n)]
  have e5 : ‖p1 b'‖ ≤ ((n : ℝ) + 1)⁻¹ * (2 + ‖p2 b'‖) := by linarith
  rw [div_lt_iff₀ hμ] at hn'
  have e6 : (2 + ‖p2 b'‖) < ((n : ℝ) + 1) * ‖p1 b'‖ := by nlinarith
  have e7 : ((n : ℝ) + 1)⁻¹ * (2 + ‖p2 b'‖) < ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * ‖p1 b'‖) :=
    mul_lt_mul_of_pos_left e6 ht
  have e8 : ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * ‖p1 b'‖) = ‖p1 b'‖ := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  linarith

end OMA.Mo430662

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430662.main) := by
  intro h
  obtain ⟨a', b', ha, hb, hab, hz⟩ := h OMA.Mo430662.A OMA.Mo430662.hyp1 OMA.Mo430662.hyp2
    (OMA.Mo430662.mk 0 1) (OMA.Mo430662.mk 0 1) (1 / 2) (by norm_num)
  have hz' : OMA.Mo430662.p1 a' ≠ 0 ∨ OMA.Mo430662.p1 b' ≠ 0 := hz OMA.Mo430662.chiInf
  have hp : OMA.Mo430662.p1 a' * OMA.Mo430662.p1 b' = 0 := by
    have h3 : OMA.Mo430662.p1 (OMA.Mo430662.mk 0 1 * OMA.Mo430662.mk 0 1)
        = OMA.Mo430662.p1 (a' * b') := by rw [hab]
    rw [OMA.Mo430662.p1_mul, OMA.Mo430662.p1_mul, OMA.Mo430662.p1_mk, zero_mul] at h3
    exact h3.symm
  rcases mul_eq_zero.1 hp with h1 | h1
  · rcases hz' with h2 | h2
    · exact h2 h1
    · exact OMA.Mo430662.key a' b' h1 h2 ha hab
  · rcases hz' with h2 | h2
    · exact OMA.Mo430662.key b' a' h1 h2 hb (by rw [hab, mul_comm])
    · exact h2 h1
