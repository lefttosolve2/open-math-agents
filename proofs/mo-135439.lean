import OMAStatements.S_mo_135439

open OMA.S_mo_135439
open scoped BigOperators

namespace OMA_Helpers

private def lower : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def upper : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private def minor (p : Amb 4) (i j k l : Fin 4) : ℝ :=
  p i k * p j l - p i l * p j k

private def wedge (p : Amb 4) : Amb 6 :=
  fun a b => minor p (lower a) (upper a) (lower b) (upper b)

private theorem minor_mul (p : Amb 4) (i j k l : Fin 4) :
    (∑ a : Fin 6, minor p i j (lower a) (upper a) *
      minor p (lower a) (upper a) k l) =
    minor (Matrix.of p * Matrix.of p) i j k l := by
  simp [Fin.sum_univ_succ, lower, upper, minor, Matrix.mul_apply]
  ring

private theorem wedge_trace (p : Amb 4) :
    2 * Matrix.trace (Matrix.of (wedge p)) =
      Matrix.trace (Matrix.of p) ^ 2 - Matrix.trace (Matrix.of p * Matrix.of p) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, wedge, lower, upper,
    minor, Matrix.mul_apply]
  ring

private theorem wedge_mem {p : Amb 4} (hp : p ∈ Grass 2 4) :
    wedge p ∈ Grass 1 6 := by
  rcases hp with ⟨hs, hi, ht⟩
  have hsym (i j : Fin 4) : p j i = p i j :=
    congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m i j) hs
  change Matrix.trace (Matrix.of p) = (2 : ℝ) at ht
  simp only [Grass, Set.mem_ofPred_eq, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    change minor p (lower b) (upper b) (lower a) (upper a) =
      minor p (lower a) (upper a) (lower b) (upper b)
    unfold minor
    rw [hsym (lower a) (lower b), hsym (upper a) (upper b),
      hsym (upper a) (lower b), hsym (lower a) (upper b)]
    ring
  · ext a b
    rw [Matrix.mul_apply]
    change (∑ c : Fin 6, minor p (lower a) (upper a) (lower c) (upper c) *
      minor p (lower c) (upper c) (lower b) (upper b)) =
      minor p (lower a) (upper a) (lower b) (upper b)
    rw [minor_mul, hi]
    rfl
  · have h := wedge_trace p
    rw [hi, ht] at h
    linarith

private theorem recover {p : Amb 4} (hp : p ∈ Grass 2 4) (i j : Fin 4) :
    (∑ t : Fin 4, minor p i t j t) = p i j := by
  rcases hp with ⟨_, hi, ht⟩
  change Matrix.trace (Matrix.of p) = (2 : ℝ) at ht
  calc
    (∑ t : Fin 4, minor p i t j t) =
        p i j * Matrix.trace (Matrix.of p) - (Matrix.of p * Matrix.of p) i j := by
      simp [Fin.sum_univ_succ, minor, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      ring
    _ = p i j := by
      rw [hi, ht]
      change p i j * 2 - p i j = p i j
      ring

private theorem pair_index :
    ∀ i j : Fin 4, i ≠ j → ∃ a : Fin 6,
      (lower a = i ∧ upper a = j) ∨ (lower a = j ∧ upper a = i) := by
  decide

private theorem minor_swap_left (p : Amb 4) (i j k l : Fin 4) :
    minor p j i k l = -minor p i j k l := by
  unfold minor
  ring

private theorem minor_swap_right (p : Amb 4) (i j k l : Fin 4) :
    minor p i j l k = -minor p i j k l := by
  unfold minor
  ring

private theorem minor_bound (p q : Amb 4) (i j k l : Fin 4) :
    ‖minor p i j k l - minor q i j k l‖ ≤ ‖wedge p - wedge q‖ := by
  by_cases hij : i = j
  · subst j
    simp [minor, mul_comm]
  by_cases hkl : k = l
  · subst l
    simp [minor]
  have coord (a b : Fin 6) :
      ‖wedge p a b - wedge q a b‖ ≤ ‖wedge p - wedge q‖ :=
    (norm_le_pi_norm ((wedge p - wedge q) a) b).trans
      (norm_le_pi_norm (wedge p - wedge q) a)
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_index i j hij
  all_goals
    obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_index k l hkl <;>
      simpa only [wedge, minor_swap_left p (lower a) (upper a),
        minor_swap_left q (lower a) (upper a),
        minor_swap_right p _ _ (lower b) (upper b),
        minor_swap_right q _ _ (lower b) (upper b),
        neg_neg, neg_sub_neg, norm_sub_rev] using coord a b

private theorem wedge_bound {p q : Amb 4} (hp : p ∈ Grass 2 4) (hq : q ∈ Grass 2 4) :
    ‖p - q‖ ≤ 4 * ‖wedge p - wedge q‖ := by
  have hnon : 0 ≤ 4 * ‖wedge p - wedge q‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hnon).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hnon).2
  intro j
  change ‖p i j - q i j‖ ≤ _
  rw [← recover hp i j, ← recover hq i j, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t : Fin 4, ‖minor p i t j t - minor q i t j t‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin 4, ‖wedge p - wedge q‖ :=
      Finset.sum_le_sum fun t _ => minor_bound p q i t j t
    _ = _ := by simp

theorem counterexample : SmoothEmbeds 2 4 0 0 1 6 := by
  refine ⟨fun x => wedge x.1, ?_, ?_, 1 / 4, by norm_num, ?_⟩
  · intro m
    apply contDiff_pi.2
    intro a
    apply contDiff_pi.2
    intro b
    have coord (i j : Fin 4) :
        ContDiff ℝ m (fun x : Amb 4 × Amb 0 => x.1 i j) := by
      fun_prop
    exact ((coord _ _).mul (coord _ _)).sub ((coord _ _).mul (coord _ _))
  · intro x hx
    exact wedge_mem hx.1
  · intro x hx y hy
    have hzero : (x - y).2 = 0 := by
      funext i
      exact Fin.elim0 i
    rw [Prod.norm_def, hzero, norm_zero, max_eq_left (norm_nonneg _)]
    change (1 / 4 : ℝ) * ‖x.1 - y.1‖ ≤ ‖wedge x.1 - wedge y.1‖
    linarith [wedge_bound hx.1 hy.1]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135439.main) := by
  intro h
  have hc := h 2 4 0 0 1 6 (by decide) (by decide) (by decide) (by decide)
    OMA_Helpers.counterexample
  rcases hc with ⟨h, _, _⟩ | ⟨m, hm, _⟩
  · norm_num [IsRP] at h
  · rcases hm with ⟨h, _⟩ | ⟨h, _⟩
    · norm_num [IsRP] at h
    · unfold IsRP at h
      omega
