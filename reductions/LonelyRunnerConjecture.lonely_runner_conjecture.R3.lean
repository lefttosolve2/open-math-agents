import FormalConjectures.Wikipedia.LonelyRunnerConjecture

/-!
Reduction of `LonelyRunnerConjecture.lonely_runner_conjecture`:
1. Unconditionally discharges `n = 0`, `n = 1`, and `n = 2` (explicit witness
   `t = 1 / (2 * |speed r - speed r2|)`).
2. Eliminates the auxiliary predicate `lonely` and shifts into the stationary frame of runner `r`,
   splitting the remaining cases into `3 ≤ n ≤ 7` (`H1`) and `8 ≤ n` (`H2`).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3

/-- Stationary-frame Lonely Runner Conjecture for `3 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → n ≤ 7 → ∀ (speed : Fin n ↪ ℝ) (r : Fin n),
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r2 : Fin n, r2 ≠ r →
      dist ((t * (speed r - speed r2) : ℝ) : UnitAddCircle) 0 ≥ 1 / (n : ℝ)

/-- Stationary-frame Lonely Runner Conjecture for `8 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 8 ≤ n → ∀ (speed : Fin n ↪ ℝ) (r : Fin n),
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r2 : Fin n, r2 ≠ r →
      dist ((t * (speed r - speed r2) : ℝ) : UnitAddCircle) 0 ≥ 1 / (n : ℝ)

lemma dist_unitAddCircle_shift (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = dist ((a - b : ℝ) : UnitAddCircle) 0 := by
  rw [dist_eq_norm, dist_zero_right]
  rfl

theorem main : H1 → H2 → type_of% @LonelyRunnerConjecture.lonely_runner_conjecture := by
  intro h1 h2 n speed lonely lonely_def r
  have hiff : ∀ t : ℝ, lonely r t ↔ ∀ r2 : Fin n, r2 ≠ r →
      dist ((t * (speed r - speed r2) : ℝ) : UnitAddCircle) 0 ≥ 1 / (n : ℝ) := by
    intro t
    rw [lonely_def r t]
    refine forall_congr' fun r2 => imp_congr_right fun _ => ?_
    rw [dist_unitAddCircle_shift, ← mul_sub]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ (3 ≤ n ∧ n ≤ 7) ∨ 8 ≤ n) with
      rfl | rfl | rfl | ⟨h3, h7⟩ | h8
  · exact Fin.elim0 r
  · refine ⟨0, le_rfl, (hiff 0).mpr fun r2 hr2 => (hr2 (Subsingleton.elim r2 r)).elim⟩
  · let r1 : Fin 2 := ⟨1 - r.1, by omega⟩
    have hr1_ne : r1 ≠ r := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp [r1] at hv
      omega
    have hdiff_ne : speed r - speed r1 ≠ 0 := sub_ne_zero.mpr (fun hEq => hr1_ne (speed.injective hEq).symm)
    have habs_pos : 0 < |speed r - speed r1| := abs_pos.mpr hdiff_ne
    let t : ℝ := 1 / (2 * |speed r - speed r1|)
    refine ⟨t, by positivity, (hiff t).mpr fun r2 hr2 => ?_⟩
    have hr2_eq : r2 = r1 := by
      ext
      have hne_val : r2.1 ≠ r.1 := fun hv => hr2 (Fin.ext hv)
      dsimp [r1]
      omega
    subst hr2_eq
    have hprod_abs : |t * (speed r - speed r1)| = 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t)]
      dsimp [t]
      field_simp [habs_pos.ne']
    have hnorm : ‖((t * (speed r - speed r1) : ℝ) : UnitAddCircle)‖ = |t * (speed r - speed r1)| := by
      rw [AddCircle.norm_coe_eq_abs_iff]
      · rw [hprod_abs]; norm_num
      · norm_num
    rw [ge_iff_le, dist_zero_right, hnorm, hprod_abs]
    norm_num
  · obtain ⟨t, ht, hdist⟩ := h1 n h3 h7 speed r
    exact ⟨t, ht, (hiff t).mpr hdist⟩
  · obtain ⟨t, ht, hdist⟩ := h2 n h8 speed r
    exact ⟨t, ht, (hiff t).mpr hdist⟩

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3
