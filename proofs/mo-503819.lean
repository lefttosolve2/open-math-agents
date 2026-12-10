import OMAStatements.S_mo_503819
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
namespace OMA.S_mo_503819

open Polynomial
open scoped BigOperators

private instance : Infinite ℚ :=
  Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

private def q0 (z w v : Arc L) : ℕ → Arc L
  | 0 => w
  | k + 1 => ((k + 1 : ℚ)⁻¹) •
      (arcBracket z (q0 z w v k) + if k = 0 then v else 0)

private theorem q1 (z w v : Arc L) (k n : ℕ) :
    (k + 1 : ℚ) • q0 z w v (k+1) n =
      arcBracket z (q0 z w v k) n + (if k = 0 then v else 0) n := by
  simp only [q0, Pi.smul_apply, Pi.add_apply, smul_smul]
  have hk : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hk, one_smul]

private theorem q2 (z w v : Arc L) (k n : ℕ) (h : n + 1 < k) :
    q0 z w v k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hk : k ≠ 0 := by omega
    simp only [q0, if_neg hk, add_zero, Pi.smul_apply]
    suffices arcBracket z (q0 z w v k) n = 0 by rw [this, smul_zero]
    cases n with
    | zero => rfl
    | succ n =>
      apply Finset.sum_eq_zero
      intro p hp
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.2 (by omega), lie_zero]

private def q3 (f : L →ₗ[ℚ] ℚ) (z : L) : L →ₗ[ℚ] ℚ where
  toFun w := f ⁅z, w⁆
  map_add' a b := by simp [lie_add]
  map_smul' s a := by simp [lie_smul]

private theorem q4 (p : ℚ[X]) (s : ℚ) :
    (p.comp (X + C s)).coeff 1 = p.derivative.eval s := by
  calc
    _ = (p.comp (X + C s)).derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    _ = p.derivative.eval s := by simp [derivative_comp, eval_comp]

private theorem q5 (z w v : Arc L) (F : ℚ → Arc L) (h0 : F 0 = w)
    (h : ∀ (n : ℕ) (f : L →ₗ[ℚ] ℚ), ∃ p : ℚ[X],
      (∀ s, p.eval s = f (F s n)) ∧
      (∀ s, p.derivative.eval s = f (v n + arcBracket z (F s) n))) :
    ∀ s n, F s n = ∑ k ∈ Finset.range (n + 2), (s ^ k) • q0 z w v k n := by
  classical
  choose p hp hd using h
  have he (n) (f : L →ₗ[ℚ] ℚ) :
      (p n f).derivative = C (f (v n)) +
        match n with
        | 0 => 0
        | n+1 => ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, p a.2 (q3 f (z a.1)) := by
    apply Polynomial.funext
    intro s
    cases n <;>
      simp [hd, hp, arcBracket, q3, map_sum, Polynomial.eval_finsetSum]
  have hc (k n : ℕ) (f : L →ₗ[ℚ] ℚ) :
      (p n f).coeff k = f (q0 z w v k n) := by
    induction k generalizing n f with
    | zero => simpa [coeff_zero_eq_eval_zero, q0, h0] using hp n f 0
    | succ k ih =>
      have heq := congrArg (fun q : ℚ[X] => q.coeff k) (he n f)
      have hs := congrArg f (q1 z w v k n)
      simp only [map_smul, smul_eq_mul, map_add] at hs
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hk
      rw [← coeff_derivative, heq]
      rw [mul_comm, hs]
      cases n with
      | zero =>
        simp [arcBracket, coeff_C]
        split <;> simp_all
      | succ n =>
        simp only [coeff_add, finsetSum_coeff, ih, arcBracket, map_sum, coeff_C]
        rw [add_comm]
        congr 1
        split <;> simp_all
  intro s n
  apply Module.eval_apply_injective ℚ
  ext f
  change f (F s n) = f (∑ k ∈ Finset.range (n + 2), (s ^ k) • q0 z w v k n)
  have heq : p n f =
      ∑ k ∈ Finset.range (n + 2), monomial k (f (q0 z w v k n)) := by
    ext k
    rw [hc, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · rw [q2 z w v k n (by omega), map_zero]
  rw [← hp, heq]
  simp [Polynomial.eval_finsetSum, map_sum, mul_comm]

variable {G : Type*} [Group G] (c : ArcCalculus L G)

private theorem q6 (z w : Arc L) (s : ℚ) (n : ℕ) :
    c.adjoint (c.exp (s • z)) w n =
      ∑ k ∈ Finset.range (n+2), (s ^ k) • q0 z w 0 k n := by
  apply q5 z w 0 (fun s => c.adjoint (c.exp (s • z)) w)
  · simp [c.exp_zero, c.adjoint_one]
  intro n f
  obtain ⟨p, hp, _⟩ := c.adjoint_scalar_jet z w n f
  refine ⟨p, hp, fun t => ?_⟩
  obtain ⟨q, hq, hq1⟩ := c.adjoint_scalar_jet z (c.adjoint (c.exp (t • z)) w) n f
  have heq : p.comp (X + C t) = q := by
    apply Polynomial.funext
    intro r
    simp [eval_comp, hp, hq, c.exp_add_line, c.adjoint_mul]
  simpa [← q4, heq] using hq1

private theorem q7 (z : Arc L) (s : ℚ) (n : ℕ) :
    c.velocity (c.exp (s • z)) n =
      ∑ k ∈ Finset.range (n+2), (s ^ k) • q0 z 0 (euler z) k n := by
  apply q5 z 0 (euler z) (fun s => c.velocity (c.exp (s • z)))
  · have h := c.velocity_mul 1 1
    simp only [one_mul, c.adjoint_one] at h
    have hv : c.velocity 1 = 0 := by
      apply add_left_cancel (a := c.velocity 1)
      simpa using h.symm
    simp [c.exp_zero, hv]
  intro n f
  obtain ⟨p, hp, hp1⟩ := c.velocity_scalar_jet z n f
  refine ⟨p, hp, fun t => ?_⟩
  obtain ⟨q, hq, hq1⟩ := c.adjoint_scalar_jet z (c.velocity (c.exp (t • z))) n f
  have heq : p.comp (X + C t) = p + q := by
    apply Polynomial.funext
    intro r
    simp [eval_comp, hp, hq, c.exp_add_line, c.velocity_mul]
  rw [← q4, heq, coeff_add, hp1, hq1, map_add]

private def q8 (z w : Arc L) : Arc L :=
  fun n => ∑ k ∈ Finset.range (n+2), q0 z w 0 k n

private def q9 (z : Arc L) : Arc L :=
  fun n => ∑ k ∈ Finset.range (n+2), q0 z 0 (euler z) k n

private def qa (x y : L) : Arc L :=
  q9 (linearArc x) + q8 (linearArc x) (q9 (linearArc y))

private def qb (z : Arc L) (n : ℕ) : L :=
  ∑ k ∈ Finset.range n, q0 z 0 (euler z) (k+2) n

private theorem qc (z : Arc L) (n : ℕ) :
    q9 z n = (n + 1 : ℚ) • z n + qb z n := by
  unfold q9 qb
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [q0, euler, arcBracket, lie_zero, Finset.sum_const_zero, add_comm]
  cases n <;> rfl

private theorem qd (z w v z' w' v' : Arc L) (k n : ℕ)
    (hz : ∀ i ≤ n, z i = z' i) (hw : ∀ i ≤ n, w i = w' i)
    (hv : ∀ i ≤ n, v i = v' i) : q0 z w v k n = q0 z' w' v' k n := by
  induction k generalizing n with
  | zero => exact hw n le_rfl
  | succ k ih =>
    simp only [q0, Pi.smul_apply, Pi.add_apply]
    congr 1
    have hif : (if k = 0 then v else 0) n = (if k = 0 then v' else 0) n := by
      split <;> simp [hv]
    rw [hif]
    congr 1
    cases n with
    | zero => rfl
    | succ n =>
      apply Finset.sum_congr rfl
      intro p hp
      have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h₁ : p.1 ≤ n + 1 := by omega
      have h₂ : p.2 ≤ n + 1 := by omega
      rw [hz p.1 h₁, ih p.2
        (fun i hi => hz i (hi.trans h₂))
        (fun i hi => hw i (hi.trans h₂))
        (fun i hi => hv i (hi.trans h₂))]

private theorem qe {z z' : Arc L} {n : ℕ} (h : ∀ i < n, z i = z' i) :
    qb z n = qb z' n := by
  apply Finset.sum_congr rfl
  intro k _
  have step (v : Arc L) :
      q0 v 0 (euler v) (k+2) n =
        ((↑(k+1) + 1 : ℚ)⁻¹) • arcBracket v (q0 v 0 (euler v) (k+1)) n := by
    rw [q0]
    simp
  rw [step, step]
  congr 1
  cases n with
  | zero => rfl
  | succ n =>
    apply Finset.sum_congr rfl
    intro p hp
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h₁ : p.1 < n + 1 := by omega
    have h₂ : p.2 < n + 1 := by omega
    rw [h p.1 h₁, qd z 0 (euler z) z' 0 (euler z') (k+1) p.2
      (fun i hi => h i (hi.trans_lt h₂)) (fun _ _ => rfl)
      (fun i hi => by simp [euler, h i (hi.trans_lt h₂)])]

private def solve (b : Arc L) (n : ℕ) : L :=
  ((n + 1 : ℚ)⁻¹) • (b n - qb (fun i => if _hi : i < n then solve b i else 0) n)
termination_by n

private theorem qf {b z : Arc L} (h : q9 z = b) : z = solve b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve]
    have hc : qb (fun i => if _hi : i < n then solve b i else 0) n = qb z n := by
      apply qe
      intro i hi
      simp [hi, ih i hi]
    rw [hc, ← h, qc, add_sub_cancel_right, smul_smul]
    rw [inv_mul_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0), one_smul]

private theorem log_eq (x y : L) :
    c.exp.symm (c.exp (linearArc x) * c.exp (linearArc y)) = solve (qa x y) := by
  apply qf
  funext n
  have hv (z : Arc L) : c.velocity (c.exp z) = q9 z := by
    funext i
    simpa [q9] using q7 c z 1 i
  rw [← hv, Equiv.apply_symm_apply, c.velocity_mul, hv, hv]
  simp only [qa, Pi.add_apply]
  congr 1
  simpa [q8] using q6 c (linearArc x) (q9 (linearArc y)) 1 n

variable {K : Type*} [LieRing K] [LieAlgebra ℚ K] (f : K →ₗ⁅ℚ⁆ L)

private theorem qg (x : K) (n : ℕ) : f (linearArc x n) = linearArc (f x) n := by
  cases n <;> simp [linearArc]

private theorem qh (z w : Arc K) (n : ℕ) :
    f (arcBracket z w n) = arcBracket (fun i => f (z i)) (fun i => f (w i)) n := by
  cases n <;> simp [arcBracket, map_sum]

private theorem qi (z w v : Arc K) (k n : ℕ) :
    f (q0 z w v k n) = q0 (fun i => f (z i)) (fun i => f (w i))
      (fun i => f (v i)) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [q0, Pi.smul_apply, Pi.add_apply, map_smul, map_add, qh, ih]
    split <;> simp_all

private theorem qj (z : Arc K) (n : ℕ) :
    f (qb z n) = qb (fun i => f (z i)) n := by
  unfold qb
  simp [map_sum, qi, euler]; rfl

private theorem qk (x y : K) (n : ℕ) :
    f (qa x y n) = qa (f x) (f y) n := by
  simp [qa, q8, q9, map_sum, qi, qg, euler]; rfl

private theorem ql (b : Arc K) (n : ℕ) :
    f (solve b n) = solve (fun i => f (b i)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve, solve]
    simp only [map_smul, map_sub, qj]
    congr 2
    apply qe
    intro i hi
    simp [hi, ih i hi]

omit [LieAlgebra ℚ L] in
private theorem qm (z : Arc L) : arcBracket z 0 = 0 := by
  funext n
  cases n <;> simp [arcBracket]

private theorem qn (x : L) : euler (linearArc x) = linearArc x := by
  funext n
  cases n <;> simp [euler, linearArc]

omit [LieAlgebra ℚ L] in
private theorem qo (x : L) :
    arcBracket (linearArc x) (linearArc x) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ _
    cases a <;> cases b <;> simp [linearArc]

private theorem qp (x : L) : q9 (linearArc x) = linearArc x := by
  have h (k : ℕ) : q0 (linearArc x) 0 (linearArc x) (k + 2) = 0 := by
    induction k with
    | zero =>
      simp [q0, qm, qo]
    | succ k ih =>
      rw [q0, ih]
      simp [qm]
  funext n
  rw [qc]
  change euler (linearArc x) n + qb (linearArc x) n = linearArc x n
  simp [qb, qn, h]

private theorem qq (x y : L) : qa x y 0 = x+y := by
  norm_num [qa, q8, qp, Finset.sum_range_succ,
    q0, arcBracket, linearArc]

private theorem qr (x y : L) : qa x y 1 = ⁅x,y⁆ := by
  norm_num [qa, q8, qp, Finset.sum_range_succ,
    q0, arcBracket, linearArc]

private theorem qs (x y : L) :
    qa x y 2 = (1 / 2 : ℚ) • ⁅x,⁅x,y⁆⁆ := by
  norm_num [qa, q8, qp, Finset.sum_range_succ,
    q0, arcBracket, Finset.Nat.antidiagonal_succ, linearArc, lie_smul]

private theorem qt (z : Arc L) : qb z 1 = 0 := by
  norm_num [qb, q0, euler, arcBracket, Finset.sum_range_succ]

private theorem qu (z : Arc L) : qb z 2 = (1 / 2 : ℚ) • ⁅z 0,z 1⁆ := by
  norm_num [qb, q0, euler, arcBracket, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_succ, lie_smul]
  rw [← lie_skew (z 1) (z 0)]
  module

private theorem qv (x y : L) : solve (qa x y) 0 = x+y := by
  rw [solve, qq]
  norm_num [qb]

private theorem qw (x y : L) : solve (qa x y) 1 = (1 / 2 : ℚ) • ⁅x,y⁆ := by
  rw [solve, qt, qr]
  norm_num

private theorem qx (x y : L) : solve (qa x y) 2 =
    (1 / 12 : ℚ) • ⁅x,⁅x,y⁆⁆ - (1 / 12 : ℚ) • ⁅y,⁅x,y⁆⁆ := by
  rw [solve, qs, qu]
  norm_num [qv, qw, add_lie, lie_smul]
  module

end OMA.S_mo_503819

open OMA.S_mo_503819 in
theorem OMA.solution : type_of% @OMA.S_mo_503819.main := by
  let x := FreeLieAlgebra.of ℚ false
  let y := FreeLieAlgebra.of ℚ true
  refine ⟨solve (qa x y), qv x y, qw x y, qx x y, ?_⟩
  intro L G _ _ _ c a b
  let f := evaluate a b
  have hx : f x = a := by simp [f, x, evaluate]
  have hy : f y = b := by simp [f, y, evaluate]
  rw [log_eq]
  funext n
  change solve (qa a b) n = f (solve (qa x y) n)
  rw [ql]
  congr 1
  funext i
  rw [qk, hx, hy]
