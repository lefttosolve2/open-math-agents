import OMAStatements.S_mo_109563

open Filter Topology OMA.S_mo_109563

theorem OMA.solution : type_of% @OMA.S_mo_109563.main := by
  intro S _ _ K hK _ hlim
  constructor
  · have hx (x : S) : ∀ᶠ n in atTop, survival K n x < 1 / 2 :=
      (hlim x).eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_all.mpr hx)
    exact ⟨b + 1, by omega, fun x => (hb _ (by omega) x).le⟩
  · intro b hb
    have nonneg (n : ℕ) (x y : S) : 0 ≤ (K ^ n) x y := by
      induction n generalizing x y with
      | zero => by_cases h : x = y <;> simp [h]
      | succ n ih =>
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (hK _ _)
    intro k
    induction k with
    | zero => intro x; simp [survival, Matrix.one_apply]
    | succ k ih =>
      intro x
      rw [Nat.succ_mul, survival, pow_add]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      calc
        _ ≤ ∑ y, (K ^ (k * b)) x y * (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y) (nonneg _ _ _)
        _ = survival K (k * b) x * (1 / 2 : ℝ) := by
          rw [survival, Finset.sum_mul]
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (ih x) (by norm_num)
