import OMAStatements.S_mo_26365

open Filter Function Topology
open OMA.S_mo_26365

private def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -1; -1, 1, 0; 1, 0, 1]

private noncomputable def J (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 + x 2, x 0, -x 0]

private lemma jacobi_eq : jacobi A 0 = J := by
  funext x i
  fin_cases i
  · change (0 - ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, A 0 j * x j) /
        A 0 0 = x 1 + x 2
    rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide]
    rw [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton]
    change (0 - ((-1) * x 1 + (-1) * x 2)) / 1 = x 1 + x 2
    ring
  · change (0 - ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 1, A 1 j * x j) /
        A 1 1 = x 0
    rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]
    rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton]
    change (0 - ((-1) * x 0 + 0 * x 2)) / 1 = x 0
    ring
  · change (0 - ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 2, A 2 j * x j) /
        A 2 2 = -x 0
    rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
    rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton]
    change (0 - (1 * x 0 + 0 * x 1)) / 1 = -x 0
    ring

private lemma ordinary_converges (x : Fin 3 → ℝ) : convergesFrom J x := by
  have cube (v : Fin 3 → ℝ) : (J^[3]) v = 0 := by
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', iterate_zero_apply]
    funext i
    fin_cases i <;> simp [J]
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ((iterate_add_apply J 3 d x).trans (cube _)).symm

private lemma two_cycle_fails {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (a b : X) (hab : f a = b) (hba : f b = a) (hne : a ≠ b)
    (y : X) : ¬ Tendsto (fun k : ℕ => (f^[k]) a) atTop (𝓝 y) := by
  intro h
  have even (k : ℕ) : (f^[2 * k]) a = a := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, iterate_add_apply, ih]
        simp [iterate_succ_apply', hab, hba]
  have odd (k : ℕ) : (f^[2 * k + 1]) a = b := by
    rw [iterate_succ_apply', even, hab]
  have evenTop : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro k; simp only [id_eq]; omega) tendsto_id
  have oddTop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro k; simp only [id_eq]; omega) tendsto_id
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 y) :=
    (h.comp evenTop).congr' (Eventually.of_forall even)
  have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 y) :=
    (h.comp oddTop).congr' (Eventually.of_forall odd)
  exact hne ((tendsto_nhds_unique tendsto_const_nhds ha).trans
    (tendsto_nhds_unique hb tendsto_const_nhds))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  let a : Fin 3 → ℝ := ![1, 0, 0]
  let b : Fin 3 → ℝ := ![0, 1, 0]
  have diag (i : Fin 3) : A i i ≠ 0 := by
    fin_cases i <;> norm_num [A]
  have nonneg (i : Fin 3) : 0 ≤ a i := by
    fin_cases i <;> norm_num [a]
  specialize h 3 A 0 diag (by rw [jacobi_eq]; exact ordinary_converges) a nonneg
  rw [jacobi_eq] at h
  obtain ⟨y, hy⟩ := h
  have hab : (projection ∘ J) a = b := by
    funext i
    fin_cases i
    · change max ((0 : ℝ) + 0) 0 = 0
      norm_num
    · change max (1 : ℝ) 0 = 1
      norm_num
    · change max (-1 : ℝ) 0 = 0
      norm_num
  have hba : (projection ∘ J) b = a := by
    funext i
    fin_cases i
    · change max ((1 : ℝ) + 0) 0 = 1
      norm_num
    · change max (0 : ℝ) 0 = 0
      norm_num
    · change max (-(0 : ℝ)) 0 = 0
      norm_num
  have hne : a ≠ b := by
    intro eq
    have hzero := congrFun eq (0 : Fin 3)
    norm_num [a, b] at hzero
  exact two_cycle_fails (projection ∘ J) a b hab hba hne y hy