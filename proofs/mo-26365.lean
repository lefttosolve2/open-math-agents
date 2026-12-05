import OMAStatements.S_mo_26365
open OMA.S_mo_26365
open Filter Topology
namespace OMAAux_S_mo_26365
open Filter Topology
theorem main_aux : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ x, convergesFrom (jacobi A b) x) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1,-2,-4;-2,1,0;1,0,1]
  have hj : ∀ x : Fin 3 → ℝ, jacobi A 0 x = ![2 * x 1 + 4 * x 2, 2 * x 0, -(x 0)] := by
    intro x
    funext i
    have e : ∀ i, jacobi A 0 x i = (0 - ((∑ j, A i j * x j) - A i i * x i)) / A i i := by
      intro i
      unfold jacobi
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      rfl
    rw [e]
    fin_cases i <;> simp [A, Fin.sum_univ_three] <;> ring
  have h1 := h 3 A 0 (fun i => by fin_cases i <;> simp [A]) (fun x => ⟨0, ?_⟩) ![1,0,0]
      (fun i => by fin_cases i <;> simp)
  · obtain ⟨y, hy⟩ := h1
    have h2 : ∀ c : ℝ, 0 ≤ c → (projection ∘ jacobi A 0) ((projection ∘ jacobi A 0) ![c,0,0]) = ![4*c,0,0] := by
      intro c hc
      have s1 : (projection ∘ jacobi A 0) ![c,0,0] = ![0, 2*c, 0] := by
        funext i
        rw [Function.comp_apply, hj]
        unfold projection
        fin_cases i
        · simp
        · simp [hc]
        · simp [hc]
      rw [s1]
      funext i
      rw [Function.comp_apply, hj]
      unfold projection
      fin_cases i
      · simp
        rw [max_eq_left (by linarith)]
        ring
      · simp
      · simp
    have h3 : ∀ k : ℕ, (projection ∘ jacobi A 0)^[2*k] ![1,0,0] = ![4^k,0,0] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1) = (2*k+1)+1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          h2 _ (by positivity), pow_succ']
    have h4 : Tendsto (fun k : ℕ => (projection ∘ jacobi A 0)^[2*k] ![1,0,0] 0) atTop (𝓝 (y 0)) := by
      have := (tendsto_pi_nhds.1 hy) 0
      exact this.comp (tendsto_id.const_mul_atTop' two_pos)
    simp only [h3, Matrix.cons_val_zero] at h4
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)) _ h4
  · have h3 : ∀ x : Fin 3 → ℝ, jacobi A 0 (jacobi A 0 (jacobi A 0 x)) = 0 := by
      intro x
      rw [hj, hj, hj]
      funext i
      fin_cases i <;> simp <;> ring
    have h0 : jacobi A 0 0 = 0 := by
      rw [hj]; funext i; fin_cases i <;> simp
    have h5 : ∀ k, (jacobi A 0)^[k+3] x = 0 := by
      intro k
      induction k with
      | zero => exact h3 x
      | succ k ih => rw [show k+1+3 = (k+3)+1 by ring, Function.iterate_succ_apply', ih, h0]
    refine (tendsto_add_atTop_iff_nat 3).1 ?_
    simp only [h5]
    exact tendsto_const_nhds
end OMAAux_S_mo_26365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by exact @OMAAux_S_mo_26365.main_aux
