import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic
namespace BooleanTensor
open Finset
open scoped BigOperators
noncomputable section

/-- A fourth-moment mixed-norm interchange, with column bounds already supplied. -/
theorem mixed {X Y : Type*} [Fintype X] [Fintype Y] (v : X → Y → ℝ) (B : X → ℝ)
    (pos : ∀ a, 0 ≤ B a) (bound : ∀ a, ∑ y, (v a y)^4 ≤ (B a)^2) :
    ∑ y, (∑ a, (v a y)^2)^2 ≤ (∑ a, B a)^2 := by
  have cross (a b : X) : ∑ y, (v a y)^2*(v b y)^2 ≤ B a*B b := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => (v a y)^2) (fun y => (v b y)^2)
    simp_rw [← pow_mul] at cs
    have posB : 0 ≤ ∑ y, (v b y)^4 := sum_nonneg fun y _ => by positivity
    have h := cs.trans (mul_le_mul (bound a) (bound b) posB (sq_nonneg _))
    rw [← mul_pow] at h
    exact le_of_sq_le_sq h (mul_nonneg (pos a) (pos b))
  calc
    _ = ∑ a, ∑ b, ∑ y, (v a y)^2*(v b y)^2 := by
      simp_rw [sq (∑ _, _), sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a, ∑ b, B a * B b := sum_le_sum fun _ _ => sum_le_sum fun _ _ => cross _ _
    _ = _ := by simp_rw [sq, sum_mul, mul_sum]

abbrev Word (q n : ℕ) := Fin n → Fin q

private theorem split {q n : ℕ} (u : Word q (n+1) → ℝ) :
    ∑ x, u x = ∑ a, ∑ x : Word q n, u (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp u, Fintype.sum_prod_type]
  rfl

def kernel {q n : ℕ} (A : Fin n → Fin q → Fin q → ℝ) (x z : Word q n) :=
  ∏ i, A i (x i) (z i)

def applyK {q n : ℕ} (A : Fin n → Fin q → Fin q → ℝ) (u : Word q n → ℝ) (x : Word q n) :=
  ∑ z, kernel A x z * u z

/-- Tensorization of arbitrary real (and coordinate-dependent) 2-to-4 contractions
in counting measure, including the zero-coordinate base case. -/
theorem tensor {q n : ℕ} (A : Fin n → Fin q → Fin q → ℝ)
    (h : ∀ i (u : Fin q → ℝ), ∑ b, (∑ a, A i b a*u a)^4 ≤ (∑ a, (u a)^2)^2)
    (u : Word q n → ℝ) : ∑ x, (applyK A u x)^4 ≤ (∑ x, (u x)^2)^2 := by
  induction n with
  | zero =>
    simp [applyK,kernel, ← pow_mul]
  | succ n ih =>
    let B (a : Fin q) := ∑ z : Word q n, (u (Fin.cons a z))^2
    let v (a : Fin q) (x : Word q n) := applyK (fun i => A i.succ) (fun z => u (Fin.cons a z)) x
    have col (a : Fin q) : ∑ x, (v a x)^4 ≤ (B a)^2 := ih _ (fun i => h i.succ) _
    have expand (b : Fin q) (x : Word q n) :
        applyK A u (Fin.cons b x) = ∑ a, A 0 b a*v a x := by
      unfold applyK
      rw [split]
      apply sum_congr rfl
      intro a _
      dsimp only [v, applyK, kernel]
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ, mul_assoc]
    rw [split (fun x => (applyK A u x)^4), split (fun x => (u x)^2)]
    simp_rw [expand]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ => h 0 (fun a => v a x))).trans
      (mixed v B (fun _ => by dsimp [B]; positivity) col)

/-- Counting-measure duality and Boolean Hölder on every subset. The
quartic energy on the left is bounded by the cube of its cardinality. -/
theorem fiber {q n : ℕ} (S : Finset (Word q n)) (A : Fin n → Fin q → Fin q → ℝ)
    (h : ∀ i (u : Fin q → ℝ), ∑ b, (∑ a, A i b a*u a)^4 ≤ (∑ a, (u a)^2)^2) :
    (∑ z, (∑ y ∈ S, kernel A y z)^2)^2 ≤ (S.card:ℝ)^3 := by
  classical
  let g (z : Word q n) := ∑ y ∈ S, kernel A y z
  let E := ∑ z, (g z)^2
  let v := applyK A g
  have dual : ∑ y ∈ S, v y = E := by
    dsimp [v, applyK, E]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z _
    rw [←sum_mul, sq]
  have cs (f : Word q n → ℝ) : (∑ y ∈ S, f y)^2 ≤ (S.card:ℝ)*∑ y ∈ S, (f y)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  have a := cs v
  rw [dual] at a
  have b := cs (fun y => (v y)^2)
  simp_rw [←pow_mul] at b
  have sub : ∑ y ∈ S, (v y)^4 ≤ ∑ y, (v y)^4 := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => by positivity)
  have c := sub.trans (tensor A h g)
  have finish : (E^2)^2 ≤ (S.card:ℝ)^3 * E^2 := calc
    _ ≤ ((S.card:ℝ)*∑ y ∈ S, (v y)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) a 2
    _ ≤ (S.card:ℝ)^2*((S.card:ℝ)*∑ y ∈ S, (v y)^4) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ ≤ (S.card:ℝ)^3*E^2 := by
      rw [←mul_assoc, ←pow_succ]; exact mul_le_mul_of_nonneg_left c (by positivity)
  change E^2 ≤ (S.card:ℝ)^3
  by_cases pos : 0 < E^2
  · rw [sq (E^2)] at finish
    exact le_of_mul_le_mul_right finish pos
  · exact (le_of_not_gt pos).trans (by positivity)

end
end BooleanTensor

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n S A h
  exact BooleanTensor.fiber S A h
