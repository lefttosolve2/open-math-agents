import OMAStatements.S_mo_26365

-- Credit: @Oceanswave

/-!
# Counterexample to projected Jacobi convergence (MathOverflow 26365)

Consider `n = 3`, `b = 0`, and the matrix `A = I - J` where
`J = [[0, 2, 2], [2, 0, 0], [-2, 0, 0]]`.
Then `A` has all diagonal entries equal to `1` and `J^3 = 0`, so ordinary Jacobi
iteration `x ↦ J x` reaches `0` in at most `3` steps from every starting vector.
However, with coordinatewise nonnegative projection `x ↦ max (J x) 0`, starting from
`x₀ = (1, 1, 0)` clamps the negative third coordinate to `0` at every step, yielding
`(projection ∘ jacobi A 0)^[k] (1, 1, 0) = (2^k, 2^k, 0)`, which diverges.
-/

namespace OMA.P_mo_26365

open Filter Topology OMA.S_mo_26365

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private def A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => -2
  | 0, 2 => -2
  | 1, 0 => -2
  | 1, 1 => 1
  | 1, 2 => 0
  | 2, 0 => 2
  | 2, 1 => 0
  | 2, 2 => 1
  | _, _ => 0

private def vec (u v w : ℝ) : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => u
  | 1 => v
  | 2 => w
  | _ => 0

private lemma A_diag : ∀ i : Fin 3, A i i ≠ 0 :=
  forall_fin3 one_ne_zero one_ne_zero one_ne_zero

private lemma vec_nonneg : ∀ i : Fin 3, 0 ≤ vec 1 1 0 i :=
  forall_fin3 zero_le_one zero_le_one le_rfl

private lemma jacobi_apply (x : Fin 3 → ℝ) :
    jacobi A 0 x = vec (2 * x 1 + 2 * x 2) (2 * x 0) (-(2 * x 0)) := by
  refine funext (forall_fin3 ?_ ?_ ?_)
  · dsimp only [jacobi]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
    change (0 - ((1 * x 0 + (-2) * x 1 + (-2) * x 2) - 1 * x 0)) / 1 = 2 * x 1 + 2 * x 2
    ring
  · dsimp only [jacobi]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 3)), Fin.sum_univ_three]
    change (0 - (((-2) * x 0 + 1 * x 1 + 0 * x 2) - 1 * x 1)) / 1 = 2 * x 0
    ring
  · dsimp only [jacobi]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (2 : Fin 3)), Fin.sum_univ_three]
    change (0 - ((2 * x 0 + 0 * x 1 + 1 * x 2) - 1 * x 2)) / 1 = -(2 * x 0)
    ring

private lemma jacobi_zero : jacobi A 0 0 = 0 := by
  rw [jacobi_apply]
  refine funext (forall_fin3 ?_ ?_ ?_)
  · change 2 * (0 : ℝ) + 2 * 0 = 0; ring
  · change 2 * (0 : ℝ) = 0; ring
  · change -(2 * (0 : ℝ)) = 0; ring

private lemma jacobi_iter_three (x : Fin 3 → ℝ) : (jacobi A 0)^[3] x = 0 := by
  change jacobi A 0 (jacobi A 0 (jacobi A 0 x)) = 0
  rw [jacobi_apply, jacobi_apply, jacobi_apply]
  refine funext (forall_fin3 ?_ ?_ ?_)
  · change 2 * (2 * (2 * x 1 + 2 * x 2)) + 2 * -(2 * (2 * x 1 + 2 * x 2)) = 0; ring
  · change 2 * (2 * (2 * x 0) + 2 * -(2 * x 0)) = 0; ring
  · change -(2 * (2 * (2 * x 0) + 2 * -(2 * x 0))) = 0; ring

private lemma jacobi_converges (x : Fin 3 → ℝ) : convergesFrom (jacobi A 0) x := by
  refine ⟨0, tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk => ?_⟩
  have hk' : k = (k - 3) + 3 := by omega
  rw [hk', Function.iterate_add_apply, jacobi_iter_three, Function.iterate_fixed jacobi_zero]

private lemma proj_iter (k : ℕ) :
    (projection ∘ jacobi A 0)^[k] (vec 1 1 0) = vec ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) 0 := by
  induction k with
  | zero =>
    refine funext (forall_fin3 ?_ ?_ ?_)
    · change (1 : ℝ) = (2 : ℝ) ^ 0; norm_num
    · change (1 : ℝ) = (2 : ℝ) ^ 0; norm_num
    · rfl
  | succ k ih =>
    change (projection ∘ jacobi A 0)^[k.succ] (vec 1 1 0) = _
    rw [Function.iterate_succ_apply', ih, Function.comp_apply, jacobi_apply]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
    refine funext (forall_fin3 ?_ ?_ ?_)
    · change max (2 * (2 : ℝ) ^ k + 2 * 0) 0 = (2 : ℝ) ^ (k + 1)
      rw [show 2 * (2 : ℝ) ^ k + 2 * 0 = (2 : ℝ) ^ (k + 1) by ring, max_eq_left hpos]
    · change max (2 * (2 : ℝ) ^ k) 0 = (2 : ℝ) ^ (k + 1)
      rw [show 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring, max_eq_left hpos]
    · change max (-(2 * (2 : ℝ) ^ k)) 0 = 0
      rw [max_eq_right (by linarith [show 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring])]

end OMA.P_mo_26365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 3 OMA.P_mo_26365.A 0 OMA.P_mo_26365.A_diag
    OMA.P_mo_26365.jacobi_converges (OMA.P_mo_26365.vec 1 1 0) OMA.P_mo_26365.vec_nonneg
  have h0 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k) Filter.atTop (nhds (y 0)) := by
    refine ((tendsto_pi_nhds.mp hy) 0).congr fun k => ?_
    rw [OMA.P_mo_26365.proj_iter]
    rfl
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨K, hK⟩ := h0 1 one_pos
  have h1 := hK K le_rfl
  have h2 := hK (K + 2) (by omega)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hstep : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
  linarith
