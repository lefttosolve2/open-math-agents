import OMAStatements.S_mo_489709

namespace OMA.S_mo_489709_Proof

private lemma main_proof : ∀ (X : Type) [MetricSpace X] (k : ℕ), 0 < k →
    ∀ (u : Fin k → X), Function.Injective u → ∀ D : ℝ, 1 < D →
    ∃ (N : ℕ), 0 < N ∧ N ≤ max 1 (k - 1) ∧
      ∃ φ : Fin k → (Fin N → ℝ), Function.Injective φ ∧
        ∀ x y, dist (u x) (u y) ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ D * dist (u x) (u y) := by
  intro X _ k hk u hu D hD
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, by omega, by simp, fun _ _ => 0, fun x y _ => Subsingleton.elim x y, fun x y => ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  · have hk2 : 2 ≤ k := by omega
    refine ⟨k - 1, by omega, le_max_right 1 (k - 1),
      fun x j => dist (u x) (u ⟨j.1, by omega⟩), ?_, ?_⟩
    · intro x y hxy
      have hdist : dist (u x) (u y) ≤ dist (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
          (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) := by
        by_cases h : x = y
        · subst h; simp
        · by_cases hx : x.1 < k - 1
          · let j : Fin (k - 1) := ⟨x.1, hx⟩
            have hle := dist_le_pi_dist
              (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
              (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) j
            have hj : (⟨j.1, by omega⟩ : Fin k) = x := Fin.ext rfl
            rw [Real.dist_eq, hj, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
                dist_comm] at hle
            exact hle
          · have hy : y.1 < k - 1 := by
              by_contra hny
              apply h
              exact Fin.ext (by omega)
            let j : Fin (k - 1) := ⟨y.1, hy⟩
            have hle := dist_le_pi_dist
              (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
              (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) j
            have hj : (⟨j.1, by omega⟩ : Fin k) = y := Fin.ext rfl
            rw [Real.dist_eq, hj, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hle
            exact hle
      dsimp only at hxy
      rw [hxy, dist_self] at hdist
      exact hu (dist_le_zero.mp hdist)
    · intro x y
      constructor
      · by_cases h : x = y
        · subst h; simp
        · by_cases hx : x.1 < k - 1
          · let j : Fin (k - 1) := ⟨x.1, hx⟩
            have hle := dist_le_pi_dist
              (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
              (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) j
            have hj : (⟨j.1, by omega⟩ : Fin k) = x := Fin.ext rfl
            rw [Real.dist_eq, hj, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
                dist_comm] at hle
            exact hle
          · have hy : y.1 < k - 1 := by
              by_contra hny
              apply h
              exact Fin.ext (by omega)
            let j : Fin (k - 1) := ⟨y.1, hy⟩
            have hle := dist_le_pi_dist
              (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
              (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) j
            have hj : (⟨j.1, by omega⟩ : Fin k) = y := Fin.ext rfl
            rw [Real.dist_eq, hj, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hle
            exact hle
      · have h1 : dist (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩))
            (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) ≤ dist (u x) (u y) := by
          rw [dist_pi_le_iff dist_nonneg]
          intro j
          rw [Real.dist_eq]
          exact abs_dist_sub_le (u x) (u y) (u ⟨j.1, by omega⟩)
        have h2 : dist (u x) (u y) ≤ D * dist (u x) (u y) := by
          nlinarith [dist_nonneg (x := u x) (y := u y)]
        exact le_trans h1 h2

end OMA.S_mo_489709_Proof

theorem OMA.solution : type_of% @OMA.S_mo_489709.main :=
  OMA.S_mo_489709_Proof.main_proof
