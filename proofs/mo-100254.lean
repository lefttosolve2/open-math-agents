import OMAStatements.S_mo_100254
import Mathlib

open OMA.S_mo_100254 in
theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc0, hc⟩
  -- monotonicity and positivity of the likelihood
  have hmono : ∀ (p r : ℕ → ℝ), (∀ n, 0 ≤ p n) → (∀ n, p n ≤ r n) →
      ∀ w, likelihood p w ≤ likelihood r w := by
    intro p r hp hpr w
    induction w with
    | nil => simp [likelihood]
    | cons a w ih =>
      have h1 : likelihood p (a :: w) = p a * likelihood p w := by simp [likelihood]
      have h2 : likelihood r (a :: w) = r a * likelihood r w := by simp [likelihood]
      have hl : 0 ≤ likelihood p w := by
        unfold likelihood
        exact List.prod_nonneg (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hp b)
      rw [h1, h2]
      exact mul_le_mul (hpr a) ih hl ((hp a).trans (hpr a))
  have hpos : ∀ (p : ℕ → ℝ), (∀ n, 0 < p n) → ∀ w, 0 < likelihood p w := by
    intro p hp w
    unfold likelihood
    exact List.prod_pos (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hp b)
  -- the reference law: geometric
  set q : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1) with hqdef
  have hqpos : ∀ n, 0 < q n := fun n => by positivity
  have hq1 : HasSum q 1 := by
    have := hasSum_geometric_two' (1 : ℝ)
    convert this using 1
    funext n
    simp only [hqdef]
    rw [pow_succ]
    field_simp
    rw [← mul_pow]
    norm_num
  have hsum_m : Summable (fun n : ℕ => -(n : ℝ) * q n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num [abs_of_pos])
    have h2 := (h.mul_left (-(1 / 2 : ℝ)))
    have he : (fun n : ℕ => -(n : ℝ) * q n) = fun i : ℕ => -(1 / 2 : ℝ) * ((i : ℝ) ^ 1 * (1 / 2 : ℝ) ^ i) := by
      funext n
      simp only [hqdef]
      ring
    rw [he]
    exact h2
  set μq := ∑' n : ℕ, -(n : ℝ) * q n
  have hqlaw : UnboundedLaw q μq :=
    ⟨fun n => (hqpos n).le, hq1, hsum_m.hasSum, fun N => ⟨N, le_rfl, hqpos N⟩⟩
  have hq := hc q μq hqlaw
  -- a word with positive contribution
  obtain ⟨w0, hw0⟩ : ∃ w, 0 < c w * likelihood q w := by
    by_contra hcon
    push Not at hcon
    have hz : (fun w => c w * likelihood q w) = fun _ => 0 := by
      funext w
      exact le_antisymm (hcon w) (mul_nonneg (hc0 w) (hpos q hqpos w).le)
    rw [hz] at hq
    have := hq.unique hasSum_zero
    exact (Real.exp_pos μq).ne' this
  have hcw : 0 < c w0 := by
    rcases (hc0 w0).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hw0; exact absurd hw0 (lt_irrefl 0)
  set A := c w0 * likelihood (fun n => q n / 2) w0 with hA
  have hApos : 0 < A := mul_pos hcw (hpos _ (fun n => by have := hqpos n; positivity) w0)
  -- the perturbed laws
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μq - 2 * Real.log A < m := exists_nat_gt _
  set p : ℕ → ℝ := fun n => q n / 2 + if n = m then 1 / 2 else 0 with hpdef
  have hp1 : HasSum p 1 := by
    have h := (hq1.div_const 2).add (hasSum_ite_eq m (1 / 2 : ℝ))
    rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at h
    exact h
  have hpμ : HasSum (fun n : ℕ => -(n : ℝ) * p n) (μq / 2 + -(m : ℝ) / 2) := by
    have h1 := hsum_m.hasSum.div_const 2
    have h2 := hasSum_ite_eq m (-(m : ℝ) / 2)
    have he : (fun n : ℕ => -(n : ℝ) * p n) =
        fun n : ℕ => -(n : ℝ) * q n / 2 + (if n = m then -(m : ℝ) / 2 else 0) := by
      funext n
      simp only [hpdef]
      split_ifs with h
      · subst h; ring
      · ring
    rw [he]
    exact h1.add h2
  have hplaw : UnboundedLaw p (μq / 2 + -(m : ℝ) / 2) := by
    refine ⟨fun n => ?_, hp1, hpμ, fun N => ⟨N, le_rfl, ?_⟩⟩
    · have := hqpos n
      simp only [hpdef]
      split_ifs <;> positivity
    · have := hqpos N
      simp only [hpdef]
      split_ifs <;> positivity
  have hpsum := hc p _ hplaw
  have hle : c w0 * likelihood p w0 ≤ Real.exp (μq / 2 + -(m : ℝ) / 2) := by
    refine le_hasSum hpsum w0 (fun j _ => mul_nonneg (hc0 j) ?_)
    unfold likelihood
    exact List.prod_nonneg (by
      intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      have := hqpos b
      simp only [hpdef]
      split_ifs <;> positivity)
  have hAle : A ≤ c w0 * likelihood p w0 := by
    refine mul_le_mul_of_nonneg_left (hmono _ _ (fun n => by have := hqpos n; positivity)
      (fun n => ?_) w0) hcw.le
    simp only [hpdef]
    split_ifs <;> norm_num
  have hlt : Real.exp (μq / 2 + -(m : ℝ) / 2) < A := by
    rw [← Real.exp_log hApos]
    apply Real.exp_lt_exp.2
    linarith
  linarith
