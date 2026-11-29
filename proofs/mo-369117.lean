import OMAStatements.S_mo_369117
import Mathlib

-- Problem: Matrix groups with two generators (MathOverflow 369117)
-- Credit: @yhay81
--
-- Let T t be the unitriangular matrix with top right entry t, so T s * T t = T (s + t),
-- A = T 1 and B = T √2. By induction T (m + n √2) lies in the generated subgroup for all
-- integers m, n. Dirichlet's approximation theorem gives k > 0 and j with |k √2 - j| small,
-- and k √2 - j ≠ 0 since √2 is irrational, so T (k √2 - j) is a non-identity element close
-- to the identity.

namespace OMA.P369117

open Matrix

def T (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by norm_num [Matrix.det_fin_two]⟩

theorem T_add (s t : ℝ) : T s * T t = T (s + t) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

def G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  Subgroup.closure
    ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
      ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℝ))

theorem T_one_mem : T 1 ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)

theorem T_sqrt_mem : T √2 ∈ G :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem step (c : ℝ) (hc : T c ∈ G) (s : ℝ) (hs : T s ∈ G) :
    T (s + c) ∈ G ∧ T (s - c) ∈ G := by
  constructor
  · rw [← T_add]; exact G.mul_mem hs hc
  · have : T (s - c) = T s * (T c)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, T_add, sub_add_cancel]
    rw [this]; exact G.mul_mem hs (G.inv_mem hc)

theorem T_mem (m n : ℤ) : T (m + n * √2) ∈ G := by
  have hn : ∀ n : ℤ, T (n * √2) ∈ G := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      have h0 : T (((0 : ℤ) : ℝ) * √2) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [T]
      rw [h0]
      exact G.one_mem
    | succ k ih =>
      have := (step _ T_sqrt_mem _ ih).1
      simpa [add_mul] using this
    | pred k ih =>
      have := (step _ T_sqrt_mem _ ih).2
      simpa [sub_mul] using this
  induction m using Int.induction_on with
  | zero => simpa using hn n
  | succ k ih =>
    have := (step _ T_one_mem _ ih).1
    convert this using 2; push_cast; ring
  | pred k ih =>
    have := (step _ T_one_mem _ ih).2
    convert this using 2; push_cast; ring

theorem main_true :
    ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ Subgroup.closure
          ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
            ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)),
        g ≠ 1 ∧ ∀ i j : Fin 2,
          |(g : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le √2 (Nat.succ_pos n)
  have hne : (k : ℝ) * √2 - j ≠ 0 := by
    intro h0
    exact (irrational_sqrt_two.intCast_mul hk.ne').ne_int j (by linarith)
  have hsmall : |(k : ℝ) * √2 - j| < ε := by
    refine lt_of_le_of_lt hjk (lt_of_le_of_lt ?_ hn)
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  refine ⟨T ((-j : ℤ) + k * √2), T_mem (-j) k, ?_, ?_⟩
  · intro h1
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1
    simp [T] at this
    apply hne
    linarith
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [T, hε]
    rw [show -(j : ℝ) + k * √2 = k * √2 - j by ring]
    exact hsmall

end OMA.P369117

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := OMA.P369117.main_true
