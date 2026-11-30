import OMAStatements.S_mo_492416

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_492416.main := by
  let r : ℝ := 1 / 3
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hmoment (a : ℕ) :
      HasSum (fun n => (2 : ℝ)^a * (n.choose a) * r^n) (3 / 2) := by
    let w (n : ℕ) := (2 : ℝ)^a * (n.choose a) * r^n
    have htail := (hasSum_choose_mul_geometric_of_norm_lt_one (r := r) a hr).mul_left
      ((2 : ℝ)^a * r^a)
    have hprefix : ∑ n ∈ range a, w n = 0 := by
      apply sum_eq_zero
      intro n hn
      simp [w, Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
    change HasSum w _
    apply (hasSum_nat_add_iff' a).mp
    rw [hprefix, sub_zero]
    have hval : (2 : ℝ)^a * r^a * (1 / (1 - r)^(a + 1)) = 3 / 2 := by
      have h : 1 - r = 2 * r := by norm_num [r]
      have hnz : (2 * r)^a ≠ 0 := pow_ne_zero _ (by norm_num [r])
      calc
        _ = (2 * r)^a / ((2 * r)^a * (2 * r)) := by
          rw [h, pow_succ, mul_pow]
          ring
        _ = _ := by rw [div_mul_eq_div_div, div_self hnz]; norm_num [r]
    rw [hval] at htail
    have he : (fun n => w (n + a)) =
        (fun n => (2 : ℝ)^a * r^a * (((n + a).choose a : ℕ) * r^n)) := by
      funext n
      dsimp only [w]
      rw [pow_add]
      ring
    rw [he]
    exact htail
  refine ⟨fun n => r^n, fun n => pow_pos (by norm_num [r]) n, hmoment, ?_⟩
  intro a b _ _
  simpa only [sub_mul, sub_self] using (hmoment a).sub (hmoment b)
