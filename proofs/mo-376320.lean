import OMAStatements.S_mo_376320
import Mathlib

open Finset OMA.S_mo_376320
namespace Ladder
abbrev V (P : DifferentialGraph) (n : ℕ) := Fin (P.width n) → ℝ
private def A (P : DifferentialGraph) (n : ℕ) (x : Fin (P.width n)) (y : Fin (P.width (n+1))) : ℝ := if P.edge n x y then 1 else 0
private def U (P : DifferentialGraph) (n : ℕ) (v : V P n) : V P (n+1) := fun y => ∑ x, A P n x y * v x
private def D (P : DifferentialGraph) (n : ℕ) (v : V P (n+1)) : V P n := fun x => ∑ y, A P n x y * v y
private def dot {P : DifferentialGraph} {n : ℕ} (u v : V P n) := ∑ x, u x * v x
private theorem adj {P : DifferentialGraph} {n : ℕ} (u : V P n) (v : V P (n+1)) : dot (U P n u) v = dot u (D P n v) := by
  unfold dot U D
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
private theorem gram (P : DifferentialGraph) (n : ℕ) (x y : Fin (P.width (n+1))) : (∑ z, A P _ x z * A P _ y z) = (∑ z, A P n z x * A P n z y) + if x=y then 1 else 0 := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) (P.differential (n+1) x y)
  simpa only [A, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h
private theorem comm (P : DifferentialGraph) (n : ℕ) (v : V P (n+1)) (x) : D P _ (U P _ v) x = U P n (D P n v) x + v x := by
  unfold D U
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (P.width n))))]
  simp only [← sum_mul, gram, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
private def liftV (P : DifferentialGraph) (n : ℕ) (v : V P n) : (k : ℕ) → V P (n+k)
  | 0 => v
  | k+1 => U P _ (liftV P n v k)
private theorem downLift (P : DifferentialGraph) (n : ℕ) (v : V P (n+1)) (hv : ∀ x, D P n v x = 0) (k : ℕ) (x) : D P _ (liftV P (n+1) v (k+1)) x = (k+1 : ℝ) * liftV P (n+1) v k x := by
  induction k with
  | zero => change D P (n+1) (U P (n+1) v) x = _; rw [comm]; simp [U, hv, liftV]
  | succ k ih =>
    change D P ((n+1+k)+1) (U P _ (liftV P (n+1) v (k+1))) x = _
    rw [comm P (n+1+k)]; change (∑ i, A P _ i x * D P _ (liftV P (n+1) v (k+1)) i) + U P _ (liftV P (n+1) v k) x = _
    simp_rw [ih, mul_left_comm (A P _ _ x), ← mul_sum]; change (k+1 : ℝ) * U P _ _ x + U P _ _ x = (↑(k+1)+1 : ℝ) * U P _ _ x
    push_cast; ring
private theorem normLift (P : DifferentialGraph) (n : ℕ) (v : V P (n+1)) (hv : ∀ x, D P n v x = 0) (k : ℕ) : dot (liftV P (n+1) v k) (liftV P (n+1) v k) = k.factorial * dot v v := by
  induction k with
  | zero => simp [liftV]
  | succ k ih =>
    change dot (U P _ _) (liftV P (n+1) v (k+1)) = _
    rw [adj]; unfold dot at *; simp only [downLift P n v hv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp_rw [mul_left_comm (liftV P (n+1) v k _)]; rw [← mul_sum, mul_assoc]; exact congrArg ((↑k + 1 : ℝ) * ·) ih
private theorem pairLift (P : DifferentialGraph) (h : (n : ℕ) → V P n) (hh : ∀ n, D P n (h (n+1)) = h n) (n : ℕ) (v : V P n) (k : ℕ) : dot (liftV P n v k) (h (n+k)) = dot v (h n) := by
  induction k with
  | zero => rfl
  | succ k ih => change dot (U P _ _) (h ((n+k)+1)) = _; rw [adj, hh, ih]
private theorem downH {P : DifferentialGraph} {f} (hh : Harmonic P f) (n : ℕ) : D P n (f (n+1)) = f n := by
  funext x; rw [hh n x]; simp [D, A, ite_mul]
private noncomputable def dimV (P : DifferentialGraph) (n : ℕ) : V P n := fun x => dimension P n x
private theorem mass {P : DifferentialGraph} {f} (hh : Harmonic P f) (hn : normalized P f) (n : ℕ) : dot (dimV P n) (f n) = 1 := by
  induction n with
  | zero => have h : ∀ x, f 0 x = 1 := hn; simp [dot, dimV, dimension, h, P.root]
  | succ n ih =>
    have e : dimV P (n+1) = U P n (dimV P n) := by funext x; simp [dimV, dimension, U, A, ite_mul, Nat.cast_ite]
    rw [e, adj, downH hh, ih]
private theorem vanish {P : DifferentialGraph} (h : (n : ℕ) → V P n) (hh : ∀ n, D P n (h (n+1)) = h n) (hz : ∀ x, h 0 x = 0) (C : ℝ) (bound : ∀ m, (m.factorial : ℝ) * dot (h m) (h m) ≤ C) : ∀ n x, h n x = 0 := by
  intro n; induction n with
  | zero => exact hz
  | succ n ih =>
    let v := h (n+1)
    have hv : ∀ x, D P n v x = 0 := by intro x; change D P n (h (n+1)) x = 0; rw [hh, ih]
    let q := dot v v
    have hq : 0 ≤ q := sum_nonneg fun i _ => mul_self_nonneg _
    have cs (k : ℕ) : q^2 ≤ (k.factorial * q) * dot (h (n+1+k)) (h (n+1+k)) := by
      have hc := sum_mul_sq_le_sq_mul_sq univ (liftV P (n+1) v k) (h (n+1+k))
      simp only [sq (liftV P _ _ _ _), sq (h _ _)] at hc
      change dot (liftV P (n+1) v k) (h (n+1+k)) ^ 2 ≤ dot (liftV P (n+1) v k) (liftV P (n+1) v k) * _ at hc
      rwa [pairLift P h hh, normLift P n v hv] at hc
    have z : q = 0 := by
      by_contra ne
      have pos : 0 < q := lt_of_le_of_ne hq (Ne.symm ne)
      obtain ⟨k,hk⟩ := exists_nat_gt (C / q)
      have h1 := cs k
      have h2 : q ≤ k.factorial * dot (h (n+1+k)) (h (n+1+k)) := by
        apply le_of_mul_le_mul_left (a := q) _ pos
        nlinarith only [h1]
      have fac : ((k+1 : ℕ).factorial : ℝ) ≤ ((n+1+k).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (show k+1 ≤ n+1+k by omega)
      have hn : 0 ≤ dot (h (n+1+k)) (h (n+1+k)) := sum_nonneg fun i _ => mul_self_nonneg _
      have b := (mul_le_mul_of_nonneg_right fac hn).trans (bound _)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at b
      have b' := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ k+1 by positivity)
      have hk' := (div_lt_iff₀ pos).mp hk
      nlinarith only [hk', b', b, pos]
    intro x
    have hx : v x * v x ≤ q := single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (mem_univ x)
    change v x = 0; rw [z] at hx; nlinarith
private theorem energy {P : DifferentialGraph} {f} (hh : Harmonic P f) (hn : normalized P f) (hp : nonnegative P f) {a : ℝ} (ha : 0 < a) (dom : ∀ n x, a * f n x ≤ plancherel P n x) (m : ℕ) : m.factorial * dot (f m) (f m) ≤ 1/a := by
  apply (le_div_iff₀ ha).mpr
  rw [← mass hh hn m]; unfold dot; rw [mul_sum, sum_mul]; apply sum_le_sum; intro x _
  have d := (le_div_iff₀ (show (0:ℝ) < m.factorial by positivity)).mp (dom m x)
  have := mul_le_mul_of_nonneg_right d (hp m x)
  unfold dimV; nlinarith only [this]
end Ladder
open Ladder

theorem OMA.solution : type_of% @OMA.S_mo_376320.main := by
  intro P f g s hs hs' hf hg hfp hgp hfh hgh mix
  let h : (n : ℕ) → V P n := fun n x => f n x - g n x
  have hh : ∀ n, D P n (h (n+1)) = h n := by
    intro n; funext x; change (∑ y, A P n x y * (f _ y - g _ y)) = f n x - g n x
    simp only [mul_sub, sum_sub_distrib]; exact congrArg₂ (·-·) (congrFun (downH hfh n) x) (congrFun (downH hgh n) x)
  have hz : ∀ x, h 0 x = 0 := by intro x; simp [h, hf x, hg x]
  have h0 : 0 < 1-s := by linarith
  have b1 := energy hfh hf hfp hs (fun n x => by rw [mix]; linarith [mul_nonneg h0.le (hgp n x)])
  have b2 := energy hgh hg hgp h0 (fun n x => by rw [mix]; linarith [mul_nonneg hs.le (hfp n x)])
  have z := vanish h hh hz (1/s+1/(1-s)) (fun m => by
    apply le_trans _ (add_le_add (b1 m) (b2 m)); rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold dot; rw [← sum_add_distrib]; apply sum_le_sum; intro i _; dsimp [h]; nlinarith only [mul_nonneg (hfp m i) (hgp m i)])
  intro n x; have e := sub_eq_zero.mp (z n x); rw [mix n x, e]; constructor <;> ring
